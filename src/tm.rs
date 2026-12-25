//! Canonical representation and bbchallenge-compatible parser for `(m, n)` Turing machines.

use std::fmt;

/// Head movement direction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Dir {
    Left,
    Right,
}

impl Dir {
    pub fn as_char(self) -> char {
        match self {
            Dir::Left => 'L',
            Dir::Right => 'R',
        }
    }
}

/// Transition action matching `Utmost.Action` in `lean/Utmost/TM.lean`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Action {
    Halt,
    Step { write: u8, dir: Dir, next: u8 },
}

/// Deterministic single-tape Turing machine with `states` states (`0..states`)
/// and `symbols` symbols (`0..symbols`, where `0` is blank).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Machine {
    pub states: u8,
    pub symbols: u8,
    /// Row-major transition table of length `states as usize * symbols as usize`.
    pub table: Vec<Action>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError(pub String);

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for ParseError {}

impl Machine {
    /// Construct a machine from explicit dimensions and row-major actions.
    pub fn new(states: u8, symbols: u8, table: Vec<Action>) -> Result<Self, ParseError> {
        if states == 0 || symbols == 0 {
            return Err(ParseError("states and symbols must be >= 1".into()));
        }
        let expected = states as usize * symbols as usize;
        if table.len() != expected {
            return Err(ParseError(format!(
                "expected {expected} transitions for ({states}, {symbols}), got {}",
                table.len()
            )));
        }
        for (idx, act) in table.iter().enumerate() {
            if let Action::Step { write, next, .. } = *act {
                if write >= symbols {
                    return Err(ParseError(format!(
                        "transition {idx}: write symbol {write} >= {symbols}"
                    )));
                }
                if next >= states {
                    return Err(ParseError(format!(
                        "transition {idx}: next state {next} >= {states}"
                    )));
                }
            }
        }
        Ok(Self {
            states,
            symbols,
            table,
        })
    }

    #[inline(always)]
    pub fn trans(&self, state: u8, sym: u8) -> Action {
        debug_assert!(state < self.states && sym < self.symbols);
        self.table[state as usize * self.symbols as usize + sym as usize]
    }

    pub fn has_halt_transition(&self) -> bool {
        self.table.iter().any(|a| matches!(a, Action::Halt))
    }

    pub fn active_instruction_count(&self) -> usize {
        self.table
            .iter()
            .filter(|a| !matches!(a, Action::Halt))
            .count()
    }

    /// Parse a bbchallenge standard-format machine string, e.g.:
    /// `1RB1LB_1LA0LC_1RZ1LD_1RD0RA` or `2LA3LA0RB1LA_..._---3RE3RA1LD`.
    ///
    /// Rules:
    /// - Rows separated by `_` correspond to states `A, B, ...` (`0 .. states-1`, up to 25 states `A..Y`).
    /// - Each 3-byte chunk in a row encodes one transition `(write)(dir)(next)` or `---` / `???`.
    /// - Symbols are `0..9` (`0..9`) and `a..z` (`10..35`).
    /// - Directions are `L` or `R`.
    /// - Next state `Z` (or `---` / `???`) parses to `Action::Halt`.
    pub fn parse_standard(input: &str) -> Result<Self, ParseError> {
        let trimmed = input.trim();
        if trimmed.is_empty() {
            return Err(ParseError("empty machine string".into()));
        }
        let bytes = trimmed.as_bytes();
        let mut row_count: usize = 1;
        let mut first_len: usize = bytes.len();
        for (i, &b) in bytes.iter().enumerate() {
            if b == b'_' {
                if row_count == 1 {
                    first_len = i;
                }
                row_count += 1;
            }
        }
        if row_count > 25 {
            return Err(ParseError(format!(
                "at most 25 states (A..Y) supported in standard format, got {row_count}"
            )));
        }
        let states = row_count as u8;
        if first_len == 0 || first_len % 3 != 0 {
            return Err(ParseError(format!(
                "row 0 length {first_len} must be a positive multiple of 3"
            )));
        }
        let symbols_usize = first_len / 3;
        if symbols_usize > 36 {
            return Err(ParseError(format!(
                "at most 36 symbols supported in standard format, got {symbols_usize}"
            )));
        }
        let symbols = symbols_usize as u8;

        let mut table = Vec::with_capacity(states as usize * symbols_usize);
        for (q, row) in bytes.split(|&b| b == b'_').enumerate() {
            if row.len() != first_len {
                return Err(ParseError(format!(
                    "row {q} length {} does not match row 0 length {first_len}",
                    row.len()
                )));
            }
            for s in 0..symbols_usize {
                let chunk = &row[3 * s..3 * s + 3];
                if chunk == b"---" || chunk == b"???" {
                    table.push(Action::Halt);
                    continue;
                }
                let write = parse_symbol_byte(chunk[0]).ok_or_else(|| {
                    ParseError(format!(
                        "row {q} sym {s}: invalid write symbol '{}'",
                        chunk[0] as char
                    ))
                })?;
                if write >= symbols {
                    return Err(ParseError(format!(
                        "row {q} sym {s}: write symbol {write} >= {symbols}"
                    )));
                }
                let dir = match chunk[1] {
                    b'L' => Dir::Left,
                    b'R' => Dir::Right,
                    other => {
                        return Err(ParseError(format!(
                            "row {q} sym {s}: invalid direction '{}'",
                            other as char
                        )));
                    }
                };
                if chunk[2] == b'Z' {
                    table.push(Action::Halt);
                    continue;
                }
                let next = match chunk[2] {
                    b'A'..=b'Y' => chunk[2] - b'A',
                    other => {
                        return Err(ParseError(format!(
                            "row {q} sym {s}: invalid next state '{}'",
                            other as char
                        )));
                    }
                };
                if next >= states {
                    return Err(ParseError(format!(
                        "row {q} sym {s}: next state {} out of range for {states} states",
                        chunk[2] as char
                    )));
                }
                table.push(Action::Step { write, dir, next });
            }
        }
        Ok(Self {
            states,
            symbols,
            table,
        })
    }

    /// Format back into bbchallenge standard string (`---` for `Action::Halt`).
    pub fn format_standard(&self) -> String {
        let m = self.states as usize;
        let n = self.symbols as usize;
        let mut buf = Vec::with_capacity(m * (n * 3 + 1));
        for q in 0..m {
            if q > 0 {
                buf.push(b'_');
            }
            let row = &self.table[q * n..(q + 1) * n];
            for &act in row {
                match act {
                    Action::Halt => buf.extend_from_slice(b"---"),
                    Action::Step { write, dir, next } => {
                        buf.push(format_symbol_u8(write));
                        buf.push(match dir {
                            Dir::Left => b'L',
                            Dir::Right => b'R',
                        });
                        buf.push(b'A' + next);
                    }
                }
            }
        }
        // SAFETY: Every pushed byte is valid ASCII (`0-9`, `a-z`, `A-Z`, `_`, `-`).
        unsafe { String::from_utf8_unchecked(buf) }
    }
}

/// Parse a finite input tape string (e.g. `"10110"` or `"0,1,2,10"` if comma-separated).
pub fn parse_tape(spec: &str, symbols: u8) -> Result<Vec<u8>, ParseError> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    if trimmed.contains(',') {
        for tok in trimmed.split(',') {
            let v: u8 = tok
                .trim()
                .parse()
                .map_err(|_| ParseError(format!("invalid tape symbol '{tok}'")))?;
            if v >= symbols {
                return Err(ParseError(format!(
                    "tape symbol {v} >= alphabet size {symbols}"
                )));
            }
            out.push(v);
        }
    } else {
        for b in trimmed.bytes() {
            let v = parse_symbol_byte(b)
                .ok_or_else(|| ParseError(format!("invalid tape symbol '{}'", b as char)))?;
            if v >= symbols {
                return Err(ParseError(format!(
                    "tape symbol {v} >= alphabet size {symbols}"
                )));
            }
            out.push(v);
        }
    }
    Ok(out)
}

fn parse_symbol_byte(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'z' => Some(10 + (b - b'a')),
        _ => None,
    }
}

#[inline(always)]
fn format_symbol_u8(sym: u8) -> u8 {
    if sym < 10 {
        b'0' + sym
    } else {
        b'a' + (sym - 10)
    }
}
