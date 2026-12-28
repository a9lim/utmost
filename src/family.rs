//! Structural families of machines, as tests on the transition table.
//!
//! A family is a set of machines that one theorem decides (`Utmost.Family` in
//! `lean/Utmost/Family.lean`: a boolean test, a decider, and the proof that
//! the decider is right wherever the test passes). A class table needs no
//! certificate for a machine some family of the class accepts, so the emitter
//! of the table has to know which machines those are. Each entry of
//! [`FAMILIES`] repeats one Lean test in Rust.
//!
//! The copy is not trusted. The kernel evaluates the Lean test on every row,
//! so a test here that accepts too much leaves a row without a certificate
//! and its check fails, and one that accepts too little only emits a
//! certificate nobody needed.
//!
//! To add a family: write its test here, add it to [`FAMILIES`], and add the
//! Lean family to the list of the class (`families` in
//! `lean/Decidability/M2N3/Families.lean`).
//!
//! A family need not have a copy here. `NAME@FILE` in a list of families is
//! the family `NAME` as a file gives it: the machines of `FILE`, one a line,
//! which the Lean test itself was found to accept. `lake exe routes` writes
//! such a file by running the Lean tests of a class compiled
//! (`lean/Routes.lean`), so there is no second implementation to keep in
//! step. The file is trusted no more than a copy is.

use std::collections::HashSet;

use crate::enumerate::Table;
use crate::tm::Machine;

/// One family: its name on the command line, the Lean family it copies, the
/// classes it is stated for, and its test. A family read from a file has in
/// `listed` the codes of the machines it accepts, and its `test` is not used.
pub struct Family {
    pub name: &'static str,
    pub lean: &'static str,
    pub applies: fn(u8, u8) -> bool,
    pub test: fn(&Table) -> bool,
    pub listed: Option<&'static HashSet<u128>>,
    /// What the kernel spends on the Lean test where it passes, in
    /// microseconds, for laying out a table (`cell::Layout`). The families of
    /// [`FAMILIES`] take well under a millisecond and are not counted; a
    /// family read from a file costs what the file says.
    pub cost: u64,
}

impl std::fmt::Debug for Family {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Family({})", self.name)
    }
}

impl Family {
    /// Whether the family accepts the machine.
    pub fn accepts(&self, t: &Table) -> bool {
        match self.listed {
            Some(codes) => codes.contains(&t.index()),
            None => (self.test)(t),
        }
    }
}

/// Every family there is a Lean theorem for.
pub const FAMILIES: &[Family] = &[
    Family {
        name: "frontier",
        lean: "Utmost.Frontier.family",
        applies: |_, _| true,
        test: frontier,
        listed: None,
        cost: 0,
    },
    Family {
        name: "never-left",
        lean: "Utmost.NeverLeft.family",
        applies: |m, _| m == 2,
        test: never_left,
        listed: None,
        cost: 0,
    },
];

/// The families named in a comma-separated list, in that order. An item is
/// the name of a family of [`FAMILIES`], or `NAME@FILE` for a family read
/// from a file ([`listed`]).
pub fn parse_list(text: &str, m: u8, n: u8) -> Result<Vec<&'static Family>, String> {
    let mut out = Vec::new();
    for item in text.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if let Some((name, path)) = item.split_once('@') {
            let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
            let (codes, cost) = listed(&text, name, m, n).map_err(|e| format!("{path}: {e}"))?;
            let family: &'static Family = Box::leak(Box::new(Family {
                name: Box::leak(name.to_string().into_boxed_str()),
                lean: Box::leak(format!("as listed in {path}").into_boxed_str()),
                applies: |_, _| true,
                test: |_| false,
                listed: Some(Box::leak(Box::new(codes))),
                cost,
            }));
            out.push(family);
            continue;
        }
        let family = FAMILIES.iter().find(|f| f.name == item).ok_or_else(|| {
            let known: Vec<&str> = FAMILIES.iter().map(|f| f.name).collect();
            format!(
                "unknown family '{item}' (known: {}, or NAME@FILE)",
                known.join(", ")
            )
        })?;
        if !(family.applies)(m, n) {
            return Err(format!(
                "family '{item}' is not stated for the class ({m}, {n})"
            ));
        }
        out.push(family);
    }
    Ok(out)
}

/// The codes of the machines a file gives to the family `name`. A line holds
/// a machine of the class in standard format, alone or as the first of
/// several fields separated by tabs. With three fields or more the third
/// names the line's family, as in the output of `lake exe routes`, and only
/// the lines of `name` count. A fourth field is the cost of the family's test
/// in microseconds ([`Family::cost`]); the largest one found is returned with
/// the codes, or `0` if no line has one. Blank lines and lines that start
/// with `#` are skipped.
pub fn listed(text: &str, name: &str, m: u8, n: u8) -> Result<(HashSet<u128>, u64), String> {
    let mut codes = HashSet::new();
    let mut cost = 0u64;
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() >= 3 && fields[2].trim() != name {
            continue;
        }
        let spec = fields[0].trim();
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{spec}: {e:?}"))?;
        let table = Table::from_machine(&machine).ok_or_else(|| format!("{spec}: not a table"))?;
        if (table.m, table.n) != (m, n) {
            return Err(format!("{spec}: not a machine of the class ({m}, {n})"));
        }
        if let Some(field) = fields.get(3) {
            let micros: u64 = field
                .trim()
                .parse()
                .map_err(|_| format!("{spec}: '{field}' is not a cost"))?;
            cost = cost.max(micros);
        }
        codes.insert(table.index());
    }
    Ok((codes, cost))
}

/// The first family of `list` that accepts `t`, as its index.
pub fn first(list: &[&Family], t: &Table) -> Option<usize> {
    list.iter().position(|f| f.accepts(t))
}

/// `Utmost.Frontier.family`: never two left moves in a row, or never two
/// right moves in a row.
pub fn frontier(t: &Table) -> bool {
    let (m, n) = (t.m as usize, t.n as usize);
    let mut has_left = 0u32;
    let mut has_right = 0u32;
    let mut left_targets = 0u32;
    let mut right_targets = 0u32;
    for q in 0..m {
        let q_bit = 1u32 << q;
        let base = q * n;
        for s in 0..n {
            let code = t.cells[base + s];
            if code != 0 {
                let c = code - 1;
                let wd = c / t.m;
                let next_bit = 1u32 << (c % t.m);
                if wd & 1 == 0 {
                    has_left |= q_bit;
                    left_targets |= next_bit;
                } else {
                    has_right |= q_bit;
                    right_targets |= next_bit;
                }
            }
        }
    }
    (has_left & left_targets) == 0 || (has_right & right_targets) == 0
}

/// No instruction of state `p` leads to another state (`NeverLeft.neverLeftB`).
#[inline]
fn stays(t: &Table, p: u8) -> bool {
    let n = t.n as usize;
    let base = p as usize * n;
    for s in 0..n {
        let code = t.cells[base + s];
        if code != 0 && (code - 1) % t.m != p {
            return false;
        }
    }
    true
}

/// `Utmost.NeverLeft.family`: of two states, one cannot reach the other.
pub fn never_left(t: &Table) -> bool {
    t.m == 2 && (stays(t, 0) || stays(t, 1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enumerate::Enumerator;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    /// The machine `lean/Decidability/FrontierSamples.lean` runs, and machines
    /// on each side of each test.
    #[test]
    fn tests_agree_with_known_machines() {
        // Left moves lead to B, which has no left move.
        assert!(frontier(&table("1LB0LB---_2RA2RB1RA")));
        // The mirror image.
        assert!(frontier(&table("1RB0RB---_2LA2LB1LA")));
        // A slow machine of `M2N3Slow.lean`: two moves in a row either way,
        // and each state reaches the other.
        let slow = table("1LA0RA1LB_2RA0RB---");
        assert!(!frontier(&slow) && !never_left(&slow));
        // B is never left.
        let sink = table("1RB2LA0RB_2LB---1RB");
        assert!(never_left(&sink));
        // The busy beaver of the class uses both states from each other.
        assert!(!never_left(&table("1RB2LB1LA_2LA---1RA")));
    }

    /// The counts of `decidability/targets/2x3-structure.md`, which come from
    /// a script: 74,376 orbits of `(2, 3)` with a halting transition in the
    /// first family, 65,095 more in the second, and 91,128 in neither.
    #[test]
    fn two_by_three_counts() {
        let list = parse_list("frontier,never-left", 2, 3).unwrap();
        let mut counts = [0u64; 3];
        Enumerator::new(2, 3).for_each(&[], &mut |t: &Table| {
            if t.halt_count() > 0 {
                counts[first(&list, t).unwrap_or(2)] += 1;
            }
        });
        assert_eq!(counts, [74_376, 65_095, 91_128]);
    }

    /// A family read from a file accepts the machines of its own lines.
    #[test]
    fn a_listed_family_accepts_its_lines() {
        let text = "# from routes\n1RB1LB_1LA---_------\t1\treducible\t2500\n\
                    1RB---_1LC0RA_0LA1RC\t4\twindow-cell\t13000\n";
        let (codes, cost) = listed(text, "reducible", 3, 2).unwrap();
        assert_eq!((codes.len(), cost), (1, 2500));
        assert!(codes.contains(&table("1RB1LB_1LA---_------").index()));
        // One field a line: every line counts, whatever the name, at no cost.
        let (codes, cost) = listed(
            "1RB1LB_1LA---_------\n\n1RB---_1LC0RA_0LA1RC\n",
            "any",
            3,
            2,
        )
        .unwrap();
        assert_eq!((codes.len(), cost), (2, 0));
        assert!(listed(
            "1RB1LB_1LA---_------\t1\treducible\tcheap\n",
            "reducible",
            3,
            2
        )
        .is_err());
        // A machine of another class, and a line that is no machine.
        assert!(listed("1RB1LB_1LA---\n", "any", 3, 2).is_err());
        assert!(listed("machine\n", "any", 3, 2).is_err());
    }

    #[test]
    fn lists_are_checked() {
        assert!(parse_list("reducible@no/such/file", 3, 2).is_err());
        assert!(parse_list("frontier,nothing", 2, 3).is_err());
        assert!(parse_list("never-left", 3, 2).is_err());
        assert_eq!(parse_list("", 2, 3).unwrap().len(), 0);
        assert_eq!(
            parse_list("never-left, frontier", 2, 2).unwrap()[0].name,
            "never-left"
        );
    }
}
