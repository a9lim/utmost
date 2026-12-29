//! The certificate table of a whole class, in the form `lean/Utmost/Cell.lean`
//! checks.
//!
//! The Lean side numbers a machine by reading its table as a number in base
//! `2·m·n + 1` ([`Table::index`]) and asks of every machine of the class that
//! some symmetry takes it to a smaller code, or that it has no halting
//! transition, or that a family of the class accepts it
//! ([`crate::family`]), or that the table holds a closed set and a rank for
//! it. With the whole symmetry group the last two cases are exactly the orbit
//! representatives [`crate::enumerate::Enumerator`] lists, so a table is one
//! [`Entry`] per representative with a halting transition that no family
//! accepts, in code order.
//!
//! The kernel does the checking by evaluation, one theorem per range of
//! codes, so the table is cut into [`chunks`] that bound both the rows and the
//! certificates one theorem has to get through. Lean checks the theorems of
//! one module one after another and Lake builds modules in parallel, so a
//! [`Layout`] can also spread the chunks over part modules.
//!
//! An [`Entry`] is also one line of a certificate file ([`Entry::to_line`]),
//! so that a search done in pieces can be kept and a table emitted from it.

use std::fmt::Write;
use std::ops::Range;

use crate::enumerate::{symmetries, Table};
use crate::family::{self, Family};
use crate::rank::{self, Level};
use crate::regular::Mitm;
use crate::tm::{Action, Dir};
use crate::Machine;

/// One row of a class table: a machine, and the closed set and rank that
/// decide it.
pub struct Entry {
    pub table: Table,
    pub cert: Mitm,
    pub levels: Vec<Level>,
}

/// A list of booleans as a hexadecimal number, item `i` at bit `i`.
#[inline]
pub(crate) fn bits_hex(bits: &[bool]) -> String {
    rank::bits_hex(bits)
}

#[inline(always)]
fn hex_nibble(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u32),
        b'a'..=b'f' => Some((b - b'a' + 10) as u32),
        b'A'..=b'F' => Some((b - b'A' + 10) as u32),
        _ => None,
    }
}

/// The first `count` fields of `bits` bits each of a hexadecimal number, the
/// inverse of [`rank::packed_hex`].
fn unpack_hex(text: &str, bits: usize, count: usize) -> Result<Vec<u32>, String> {
    let digits = text
        .strip_prefix("0x")
        .ok_or_else(|| format!("'{text}' is not hexadecimal"))?
        .as_bytes();
    if bits == 0 || bits > 32 {
        return Err(format!("fields of {bits} bits"));
    }
    let mut out = Vec::with_capacity(count);
    let mask = if bits == 32 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let mut acc = 0u64;
    let mut have = 0usize;
    let mut rev_idx = digits.len();
    for _ in 0..count {
        while have < bits {
            if rev_idx > 0 {
                rev_idx -= 1;
                let nib = hex_nibble(digits[rev_idx])
                    .ok_or_else(|| format!("'{text}' is not hexadecimal"))?;
                acc |= (nib as u64) << have;
            }
            have += 4;
        }
        out.push((acc & mask) as u32);
        acc >>= bits;
        have -= bits;
    }
    if acc != 0 {
        return Err(format!(
            "'{text}' has more than {count} fields of {bits} bits"
        ));
    }
    while rev_idx > 0 {
        rev_idx -= 1;
        let nib =
            hex_nibble(digits[rev_idx]).ok_or_else(|| format!("'{text}' is not hexadecimal"))?;
        if nib != 0 {
            return Err(format!(
                "'{text}' has more than {count} fields of {bits} bits"
            ));
        }
    }
    Ok(out)
}

/// Fast 1-bit specialization of [`unpack_hex`] directly into `Vec<bool>`.
fn unpack_bits(text: &str, count: usize) -> Result<Vec<bool>, String> {
    let digits = text
        .strip_prefix("0x")
        .ok_or_else(|| format!("'{text}' is not hexadecimal"))?
        .as_bytes();
    let mut out = vec![false; count];
    let mut bit_idx = 0usize;
    for &b in digits.iter().rev() {
        let nib = hex_nibble(b).ok_or_else(|| format!("'{text}' is not hexadecimal"))?;
        for t in 0..4usize {
            let set = (nib >> t) & 1 == 1;
            if bit_idx < count {
                out[bit_idx] = set;
            } else if set {
                return Err(format!("'{text}' has more than {count} fields of 1 bits"));
            }
            bit_idx += 1;
        }
    }
    Ok(out)
}

impl Entry {
    /// A measure of the work of checking the entry: the matrix entries its
    /// checks compare, one per class, per cell that comes into view, per
    /// entry of each level's matrices (and one more for the closed set). The
    /// kernel's time for a certificate grows with it, so chunks are cut by
    /// it as well as by count.
    pub fn weight(&self) -> u64 {
        let per_class: usize = 1 + self.levels.iter().map(|l| l.d * l.d).sum::<usize>();
        (self.cert.nonhalt.len() * self.cert.n * per_class) as u64
    }

    /// The entry as one line of a certificate file: the machine, the two
    /// side counts, the two side automata, the marked set, and the levels,
    /// separated by tabs. A level is `d:bits:l0:r0:aL:aR:w` with every table
    /// packed as in the Lean literal, and levels are separated by `;`.
    pub fn to_line(&self) -> String {
        let mut out = String::with_capacity(256 + (self.cert.dl.len() + self.cert.dr.len()) * 3);
        let _ = write!(
            out,
            "{}\t{}\t{}\t",
            self.table.to_machine().format_standard(),
            self.cert.kl,
            self.cert.kr
        );
        for (i, &x) in self.cert.dl.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{x}");
        }
        out.push('\t');
        for (i, &x) in self.cert.dr.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{x}");
        }
        out.push('\t');
        out.push_str(&bits_hex(&self.cert.nonhalt));
        out.push('\t');
        for (i, l) in self.levels.iter().enumerate() {
            if i > 0 {
                out.push(';');
            }
            let bits = (32 - l.max_entry().leading_zeros()).max(1) as usize;
            let _ = write!(
                out,
                "{}:{bits}:{}:{}:{}:{}:{}",
                l.d,
                rank::packed_hex(&l.l0, bits),
                rank::packed_hex(&l.r0, bits),
                rank::packed_hex(&l.al, bits),
                rank::packed_hex(&l.ar, bits),
                rank::packed_hex(&l.w, bits)
            );
        }
        out
    }

    /// Read a line written by [`Entry::to_line`] for a machine of the class
    /// `(m, n)`. The closed set and the rank are checked, so an entry that
    /// comes back is as good as one just found.
    pub fn parse_line(m: u8, n: u8, line: &str) -> Result<Entry, String> {
        let mut it = line.split('\t');
        let (Some(spec), Some(kl), Some(kr), Some(dl), Some(dr), Some(marked), Some(levels), None) = (
            it.next(),
            it.next(),
            it.next(),
            it.next(),
            it.next(),
            it.next(),
            it.next(),
            it.next(),
        ) else {
            return Err(format!(
                "expected 7 fields, found {}",
                line.split('\t').count()
            ));
        };
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{spec}: {e}"))?;
        if (machine.states, machine.symbols) != (m, n) {
            return Err(format!("{spec} is not a ({m}, {n}) machine"));
        }
        let table = Table::from_machine(&machine).ok_or_else(|| format!("{spec}: too large"))?;
        let count = |s: &str| {
            s.parse::<usize>()
                .map_err(|_| format!("{spec}: bad count '{s}'"))
        };
        let (kl, kr) = (count(kl)?, count(kr)?);
        let (m, n) = (m as usize, n as usize);
        let side = |text: &str, k: usize| -> Result<Vec<u32>, String> {
            let mut d = Vec::with_capacity(k * n);
            for x in text.split(',') {
                let v = x
                    .parse::<u32>()
                    .map_err(|_| format!("{spec}: bad state '{x}'"))?;
                d.push(v);
            }
            if d.len() != k * n || d.iter().any(|&x| x as usize >= k) {
                return Err(format!("{spec}: a side automaton does not have {k} states"));
            }
            Ok(d)
        };
        let classes = kl * m * n * kr;
        let cert = Mitm {
            m,
            n,
            kl,
            kr,
            dl: side(dl, kl)?,
            dr: side(dr, kr)?,
            nonhalt: unpack_bits(marked, classes)?,
        };
        let mut out = Vec::new();
        for text in levels.split(';').filter(|s| !s.is_empty()) {
            let mut pit = text.split(':');
            let (Some(d), Some(bits), Some(l0), Some(r0), Some(al), Some(ar), Some(w), None) = (
                pit.next(),
                pit.next(),
                pit.next(),
                pit.next(),
                pit.next(),
                pit.next(),
                pit.next(),
                pit.next(),
            ) else {
                return Err(format!(
                    "{spec}: a level has {} parts",
                    text.split(':').count()
                ));
            };
            let (d, bits) = (count(d)?, count(bits)?);
            out.push(Level {
                d,
                l0: unpack_hex(l0, bits, d)?,
                r0: unpack_hex(r0, bits, d)?,
                al: unpack_hex(al, bits, kl * n * d * d)?,
                ar: unpack_hex(ar, bits, kr * n * d * d)?,
                w: unpack_hex(w, bits, classes * d * d)?,
            });
        }
        if !cert.check(&table) {
            return Err(format!("{spec}: the closed set fails its check"));
        }
        if !rank::check(&cert, &table, &out) {
            return Err(format!("{spec}: the rank fails its check"));
        }
        Ok(Entry {
            table,
            cert,
            levels: out,
        })
    }
}

/// The number of machine codes of a class, `(2·m·n + 1) ^ (m·n)`.
pub fn code_count(m: u8, n: u8) -> u128 {
    (Table::radix(m, n) as u128).pow(m as u32 * n as u32)
}

/// Cut the codes `0 .. total` into consecutive chunks of at most `max_rows`
/// codes holding at most `max_certs` of the sorted `codes` each, and no more
/// than `max_weight` of weight unless one item alone weighs more. The weight
/// of a chunk is that of its certificates (`weights`, one for each of
/// `codes`) and of its `loads`: rows that hold no certificate and still cost
/// the kernel something, each a code and a weight, sorted by code. Returns
/// each chunk's end (one past its last code) and the range of `codes` it
/// holds.
pub fn chunks(
    codes: &[u128],
    weights: &[u64],
    loads: &[(u128, u64)],
    total: u128,
    max_certs: usize,
    max_weight: u64,
    max_rows: u128,
) -> Vec<(u128, Range<usize>)> {
    assert!(max_certs >= 1 && max_rows >= 1 && weights.len() == codes.len());
    assert!(
        codes.windows(2).all(|w| w[0] < w[1]),
        "codes are not strictly increasing"
    );
    assert!(
        codes.last().is_none_or(|&c| c < total),
        "a code is outside the class"
    );
    assert!(
        loads.windows(2).all(|w| w[0].0 < w[1].0),
        "loads are not strictly increasing"
    );
    assert!(
        loads.last().is_none_or(|&(c, _)| c < total),
        "a load is outside the class"
    );
    let mut out = Vec::new();
    // The chunk being filled starts at code `lo` and at certificate `first`,
    // holds `weight`, and `filled` says whether anything is in it yet.
    let (mut lo, mut first, mut weight, mut filled) = (0u128, 0usize, 0u64, false);
    let (mut i, mut l) = (0usize, 0usize);
    while i < codes.len() || l < loads.len() {
        // The next item in code order: a certificate or a load.
        let cert = l == loads.len() || (i < codes.len() && codes[i] <= loads[l].0);
        let (code, w) = if cert {
            (codes[i], weights[i])
        } else {
            loads[l]
        };
        while code - lo >= max_rows {
            lo += max_rows;
            out.push((lo, first..i));
            (first, weight, filled) = (i, 0, false);
        }
        if filled && weight.saturating_add(w) > max_weight {
            lo = code;
            out.push((lo, first..i));
            (first, weight) = (i, 0);
        }
        weight = weight.saturating_add(w);
        filled = true;
        if cert {
            i += 1;
            if i - first == max_certs {
                lo = code + 1;
                out.push((lo, first..i));
                (first, weight, filled) = (i, 0, false);
            }
        } else {
            l += 1;
        }
    }
    while total - lo > max_rows {
        lo += max_rows;
        out.push((lo, first..codes.len()));
        first = codes.len();
    }
    if lo < total || out.is_empty() {
        out.push((total, first..codes.len()));
    }
    out
}

/// The non-identity symmetries of a class on the digits of a table: for
/// each, the cell of a table that lands on each cell of its image, and what
/// each digit becomes. These are the lists of `Utmost.Cell.DSym`.
fn digit_symmetries(m: u8, n: u8) -> Vec<(Vec<u8>, Vec<u8>)> {
    let cells = m as usize * n as usize;
    let radix = Table::radix(m, n) as usize;
    symmetries(m, n)
        .iter()
        .filter(|g| !g.is_identity())
        .map(|g| {
            let (src, cmap) = g.src_and_cmap();
            (src[..cells].to_vec(), cmap[..radix].to_vec())
        })
        .collect()
}

#[derive(Clone, Copy)]
struct WalkSym {
    src: [u8; crate::enumerate::MAX_CELLS],
    cmap: [u8; 2 * crate::enumerate::MAX_CELLS + 1],
}

/// Call `leaf` on every table the walk of `Utmost.Cell.sweep` reaches, in
/// code order: the tables none of whose shorter prefixes is prunable. The
/// flag says whether the table is the least of its orbit, which is where the
/// walk goes on to the tests of the row.
fn walk(m: u8, n: u8, leaf: &mut impl FnMut(&Table, bool)) {
    fn fill_all_least(
        radix: u8,
        t: &mut Table,
        j: usize,
        len: usize,
        leaf: &mut impl FnMut(&Table, bool),
    ) {
        if j == len {
            leaf(t, true);
            return;
        }
        for d in 0..radix {
            t.cells[j] = d;
            fill_all_least(radix, t, j + 1, len, leaf);
        }
        t.cells[j] = 0;
    }

    #[allow(clippy::too_many_arguments)]
    fn below(
        syms: &[WalkSym],
        radix: u8,
        t: &mut Table,
        j: usize,
        len: usize,
        alive_stack: &mut [(u16, u8)],
        alive_start: usize,
        alive_end: usize,
        leaf: &mut impl FnMut(&Table, bool),
    ) {
        let cells = &t.cells;
        if j == len {
            for idx in alive_start..alive_end {
                let (g, start_i) = unsafe { *alive_stack.get_unchecked(idx) };
                let sym = unsafe { syms.get_unchecked(g as usize) };
                let mut i = start_i as usize;
                while i < j {
                    let from = unsafe { *sym.src.get_unchecked(i) } as usize;
                    if from >= j {
                        break;
                    }
                    let own = unsafe { *cells.get_unchecked(i) };
                    let img =
                        unsafe { *sym.cmap.get_unchecked(*cells.get_unchecked(from) as usize) };
                    if img != own {
                        if img < own {
                            leaf(t, false);
                            return;
                        }
                        break;
                    }
                    i += 1;
                }
            }
            leaf(t, true);
            return;
        }
        let next_start = alive_end;
        let mut next_end = next_start;
        for idx in alive_start..alive_end {
            let (g, start_i) = unsafe { *alive_stack.get_unchecked(idx) };
            let sym = unsafe { syms.get_unchecked(g as usize) };
            let mut i = start_i as usize;
            let mut dead = false;
            while i < j {
                let from = unsafe { *sym.src.get_unchecked(i) } as usize;
                if from >= j {
                    break;
                }
                let own = unsafe { *cells.get_unchecked(i) };
                let img = unsafe { *sym.cmap.get_unchecked(*cells.get_unchecked(from) as usize) };
                if img != own {
                    if img < own {
                        return;
                    }
                    dead = true;
                    break;
                }
                i += 1;
            }
            if !dead {
                unsafe { *alive_stack.get_unchecked_mut(next_end) = (g, i as u8) };
                next_end += 1;
            }
        }
        if next_start == next_end {
            fill_all_least(radix, t, j, len, leaf);
            return;
        }
        for d in 0..radix {
            t.cells[j] = d;
            below(
                syms,
                radix,
                t,
                j + 1,
                len,
                alive_stack,
                next_start,
                next_end,
                leaf,
            );
        }
        t.cells[j] = 0;
    }

    let syms: Vec<WalkSym> = symmetries(m, n)
        .iter()
        .filter(|g| !g.is_identity())
        .map(|g| {
            let (src, cmap) = g.src_and_cmap();
            WalkSym {
                src: *src,
                cmap: *cmap,
            }
        })
        .collect();
    let len = m as usize * n as usize;
    let mut alive_stack = vec![(0u16, 0u8); syms.len() * (len + 2)];
    for (g, slot) in alive_stack.iter_mut().enumerate().take(syms.len()) {
        *slot = (g as u16, 0);
    }
    let end = syms.len();
    below(
        &syms,
        Table::radix(m, n),
        &mut Table::all_halt(m, n),
        0,
        len,
        &mut alive_stack,
        0,
        end,
        leaf,
    );
}

/// How many microseconds of a family's cost make one unit of weight. A unit
/// of a certificate's weight is about 100 microseconds of kernel time, and a
/// family's cost is measured on a machine given by its code; in a chunk the
/// test runs on the machine as the walk reaches it, read from the walk's
/// digits, which was found to take about twice as long.
const MICROS_PER_WEIGHT: u64 = 50;

/// What the rows of a class cost the kernel besides their certificates, as
/// weights on the scale of [`Entry::weight`], for cutting chunks that are
/// bounded in weight.
///
/// Every table the walk reaches costs `row_weight`. A row of the least
/// machine of an orbit with a halting transition also costs its family
/// tests, tried in the order of `families`: a test that passes costs what
/// its family says ([`Family::cost`]), and one that fails is counted at
/// twice that, which is about what the windows of `(3, 2)` measure. The
/// first value holds the rows some family accepts, in code order, and every
/// other table the walk reaches; the second is the weight of a row no family
/// accepts, to add to its certificate's. `skip` tells the codes of those
/// rows, which get no entry of their own. Both are empty and zero when
/// nothing is charged.
pub fn loads(
    m: u8,
    n: u8,
    families: &[&Family],
    row_weight: u64,
    skip: impl Fn(u128) -> bool,
) -> (Vec<(u128, u64)>, u64) {
    let micros = |k: usize| families[..k].iter().map(|f| 2 * f.cost).sum::<u64>();
    let rejected = row_weight + micros(families.len()).div_ceil(MICROS_PER_WEIGHT);
    if rejected == 0 {
        return (Vec::new(), 0);
    }
    let accepted: Vec<u64> = (0..families.len())
        .map(|k| row_weight + (micros(k) + families[k].cost).div_ceil(MICROS_PER_WEIGHT))
        .collect();
    let mut out = Vec::new();
    walk(m, n, &mut |t, least| {
        let weight = if !least || t.halt_count() == 0 {
            row_weight
        } else if skip(t.index()) {
            return;
        } else {
            family::first(families, t).map_or(rejected, |k| accepted[k])
        };
        if weight > 0 {
            out.push((t.index(), weight));
        }
    });
    (out, rejected)
}

/// The non-identity symmetries of the class as a Lean list, each in the shape
/// `Utmost.Cell.symmetryOfTables` reads: the state and symbol permutations,
/// each followed by its inverse, and the flip.
fn lean_symmetries(m: u8, n: u8) -> String {
    let list = |v: &[u8]| {
        v.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let inverse = |p: &[u8]| {
        let mut inv = vec![0u8; p.len()];
        for (i, &x) in p.iter().enumerate() {
            inv[x as usize] = i as u8;
        }
        inv
    };
    let rows: Vec<String> = symmetries(m, n)
        .iter()
        .filter(|g| !g.is_identity())
        .map(|g| {
            format!(
                "  Utmost.Cell.symmetryOfTables {m} {n} [{}] [{}] [{}] [{}] {}",
                list(&g.state_perm),
                list(&inverse(&g.state_perm)),
                list(&g.symbol_perm),
                list(&inverse(&g.symbol_perm)),
                g.flip
            )
        })
        .collect();
    format!(
        "def syms : List (Utmost.Symmetry {m} {n}) := [\n{}]\n",
        rows.join(",\n")
    )
}

/// The same symmetries as they act on the digits of a code, each in the shape
/// `Utmost.Cell.DSym` holds: for every cell of the image the cell of the
/// original it comes from, and for every digit the digit it becomes. Read
/// off [`crate::enumerate::Symmetry::apply`] on tables with one step in them.
fn lean_digit_symmetries(m: u8, n: u8) -> String {
    let list = |v: &[u8]| {
        v.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let rows: Vec<String> = digit_symmetries(m, n)
        .iter()
        .map(|(src, cmap)| format!("  ⟨[{}], [{}]⟩", list(src), list(cmap)))
        .collect();
    format!(
        "def dsyms : List Utmost.Cell.DSym := [\n{}]\n",
        rows.join(",\n")
    )
}

/// A machine whose row passes by a Lean theorem of its own, as one line of a
/// `--proved` file names it: the machine, a decider for it (a Lean term of
/// type `Fin m → Utmost.Tape n → Bool`), a proof of
/// `Utmost.MachineDecidedBy M decider` where `M` is that machine, and the
/// module both are found in, separated by tabs. The decider has to be
/// computable and free of axioms, since it becomes part of the class's
/// decider; the emitter cannot check that, and `#print axioms` on the class's
/// decider does.
#[derive(Clone, Debug)]
pub struct Proved {
    pub table: Table,
    pub decider: String,
    pub theorem: String,
    pub import: String,
}

impl Proved {
    /// Read one line of a `--proved` file.
    pub fn parse_line(m: u8, n: u8, line: &str) -> Result<Proved, String> {
        let fields: Vec<&str> = line.split('\t').map(str::trim).collect();
        let [spec, decider, theorem, import] = fields[..] else {
            return Err("expected machine, decider, theorem and module, separated by tabs".into());
        };
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{spec}: {e}"))?;
        if (machine.states, machine.symbols) != (m, n) {
            return Err(format!("{spec} is not a ({m}, {n}) machine"));
        }
        let table = Table::from_machine(&machine).ok_or_else(|| format!("{spec}: too large"))?;
        if decider.is_empty() || theorem.is_empty() {
            return Err(format!("{spec}: the decider or the theorem is missing"));
        }
        if import.is_empty()
            || !import
                .chars()
                .all(|c| c.is_alphanumeric() || "._'".contains(c))
        {
            return Err(format!("{spec}: '{import}' is not a module name"));
        }
        // A term that is more than a name goes into the Lean in parentheses.
        let term = |s: &str| {
            if s.contains(char::is_whitespace) {
                format!("({s})")
            } else {
                s.to_string()
            }
        };
        Ok(Proved {
            table,
            decider: term(decider),
            theorem: term(theorem),
            import: import.into(),
        })
    }
}

/// What a class table is checked against besides its certificates, as the
/// emitted Lean names it: a family, and the machines with theorems of their
/// own.
#[derive(Clone, Debug)]
pub struct Cover {
    /// A Lean term of type `Utmost.Family m n`.
    pub term: String,
    /// The modules that term needs.
    pub imports: Vec<String>,
    /// How many orbit representatives the family accepts, for the header.
    pub rows: usize,
    /// The families `term` joins, in its order, as the emitter knows them.
    /// They say which rows cost a test and how much, for a layout bounded in
    /// weight ([`loads`]); the Lean does not depend on them otherwise.
    pub families: Vec<&'static Family>,
    /// The machines that pass by a theorem of their own.
    pub proved: Vec<Proved>,
    /// The machines that need a certificate or a theorem and have neither.
    /// Their chunks fail, and they keep their places in the layout, so that
    /// supplying one later changes that chunk only.
    pub missing: Vec<Table>,
}

impl Cover {
    /// No family and no theorems: every representative with a halting
    /// transition needs a certificate.
    pub fn none(m: u8, n: u8) -> Cover {
        Cover {
            term: format!("(Utmost.Cell.noFamily {m} {n})"),
            imports: Vec::new(),
            rows: 0,
            families: Vec::new(),
            proved: Vec::new(),
            missing: Vec::new(),
        }
    }
}

/// How a table is laid out in Lean: at most `max_certs` machines that need a
/// certificate or a theorem, certificates of at most `max_weight` together
/// ([`Entry::weight`]) and `max_rows` codes per chunk, and `file_chunks`
/// chunks per part module, or everything in one module if `file_chunks` is
/// `0`. A machine counts whether or not it has its certificate, so without a
/// bound on the weight the layout depends only on which machines need one.
///
/// The weight of a chunk is what bounds the kernel's time and memory for it,
/// and certificates are not all of it. Every table the walk reaches counts
/// `row_weight`, and a family with a cost counts on every row it is tried on
/// ([`loads`]). With `row_weight` `0` and no such family the layout is that
/// of the certificates alone.
///
/// A certificate that weighs more than `split_weight` is not put in a chunk.
/// It gets modules of its own ([`split_modules`]) in which its checks are
/// cut into pieces of about that weight, and its machine passes by the
/// theorem they end in. That needs part modules, so it is not done when
/// `file_chunks` is `0`.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    pub max_certs: usize,
    pub max_weight: u64,
    pub max_rows: u128,
    pub file_chunks: usize,
    pub split_weight: u64,
    pub row_weight: u64,
}

/// What a chunk's comment says of a machine with neither a certificate nor a
/// theorem.
const NOTHING: &str = "nothing yet";

/// How many pieces of a split certificate go into one module. Lean checks the
/// theorems of a module one after another, and the kernel's memory for one is
/// given back before the next.
const SPLIT_FILE_PIECES: usize = 8;

/// One emitted Lean module: its dotted name and its text.
pub struct Module {
    pub name: String,
    pub text: String,
}

/// The line that says where a module other than the table's own comes from.
/// It does not quote the command: a module's text is what Lake goes by, and a
/// command that differs in a file name or a thread count must not make every
/// module of the table new.
fn emitted_with(module: &str) -> String {
    format!("Emitted with `{module}`, which gives the command. Do not edit by hand.")
}

/// What each pair of a left state `a` and a right state `b` costs the rank
/// check, the pair numbered `a * kr + b`, for the moves to the right and for
/// the moves to the left (`Utmost.Rank.rightAt`, `leftAt`): one unit per
/// transition looked at, and the matrix entries of all levels for each
/// transition between unmarked classes, where the levels are compared. The
/// kernel stops at the first level that is strict on a transition, so this
/// is an upper bound.
fn pair_costs(e: &Entry) -> (Vec<u64>, Vec<u64>) {
    let c = &e.cert;
    let (m, n, kl, kr) = (c.m, c.n, c.kl, c.kr);
    let per_class: u64 = e.levels.iter().map(|l| (l.d * l.d) as u64).sum();
    let mut acts = [Action::Halt; 16];
    for i in 0..m * n {
        acts[i] = Table::decode(m as u8, e.table.cells[i]);
    }
    let marked = |a: usize, q: usize, s: usize, b: usize| c.nonhalt[((a * m + q) * n + s) * kr + b];
    let (mut right, mut left) = (vec![0u64; kl * kr], vec![0u64; kl * kr]);
    for a in 0..kl {
        for b in 0..kr {
            let mut r_cost = 0u64;
            let mut l_cost = 0u64;
            for q in 0..m {
                for s in 0..n {
                    let Action::Step { write, dir, next } = acts[q * n + s] else {
                        continue;
                    };
                    let (w, q2) = (write as usize, next as usize);
                    for x in 0..n {
                        match dir {
                            Dir::Right => {
                                let compared = !marked(a, q, s, c.dr[b * n + x] as usize)
                                    && !marked(c.dl[a * n + w] as usize, q2, x, b);
                                r_cost += 1 + if compared { per_class } else { 0 };
                            }
                            Dir::Left => {
                                let compared = !marked(c.dl[a * n + x] as usize, q, s, b)
                                    && !marked(a, q2, x, c.dr[b * n + w] as usize);
                                l_cost += 1 + if compared { per_class } else { 0 };
                            }
                        }
                    }
                }
            }
            right[a * kr + b] = r_cost;
            left[a * kr + b] = l_cost;
        }
    }
    (right, left)
}

/// Cut `0 .. costs.len()` into consecutive ranges of at most `max` cost each,
/// or one item where a single item costs more. Returns the ends.
fn cut_pieces(costs: &[u64], max: u64) -> Vec<usize> {
    let mut ends = Vec::new();
    let mut sum = 0u64;
    for (i, &cost) in costs.iter().enumerate() {
        if i > 0 && sum > 0 && sum.saturating_add(cost) > max {
            ends.push(i);
            sum = 0;
        }
        sum = sum.saturating_add(cost);
    }
    ends.push(costs.len());
    ends
}

/// What one transition looked at by the closed set's check counts for, in
/// the units of [`pair_costs`]: the kernel takes about as long over it as
/// over that many matrix entries of a rank.
const CLOSED_UNIT: u64 = 2;

/// The closed set of a split certificate as a Lean term of type
/// `Utmost.Mitm`, in the shape `Utmost.Mitm.ofPacked` reads: every table one
/// number.
fn lean_mitm_packed(c: &Mitm, sep: &str) -> String {
    let width = |k: usize| (usize::BITS - (k.max(2) - 1).leading_zeros()) as usize;
    let (bl, br) = (width(c.kl), width(c.kr));
    format!(
        "Utmost.Mitm.ofPacked {} {} {} {}{sep}{bl} {}{sep}{br} {}{sep}{}",
        c.m,
        c.n,
        c.kl,
        c.kr,
        rank::packed_hex(&c.dl, bl),
        rank::packed_hex(&c.dr, br),
        bits_hex(&c.nonhalt)
    )
}

/// The Lean of one certificate checked in pieces, for a certificate too heavy
/// for one kernel computation. The modules, under `<module>.Split<code>`:
///
/// - `.Data`: the machine, the closed set, the levels and the decider;
/// - `.Shape`: the closed set and the levels have the shapes their checks ask;
/// - `.Closed<k>`: the pieces of the closed set's check;
/// - `.Right<k>` and `.Left<k>`: the pieces of the rank's check;
/// - `<module>.Split<code>` itself, which puts them together into
///   `decided : Utmost.MachineDecidedBy machine decider`.
///
/// A piece is a range of pairs of a left state and a right state and one
/// `decide +kernel` theorem, of at most about `max` weight (`pair_costs`),
/// and a module holds `SPLIT_FILE_PIECES` of them. The tables are packed
/// so that reading a field leaves little behind (`Utmost.Mitm.ofPacked`,
/// `Utmost.Level.ofPackedRows`). Returns the modules, the last one last, and
/// the machine as one that passes by that theorem.
pub fn split_modules(e: &Entry, module: &str, max: u64) -> (Vec<Module>, Proved) {
    let (m, n) = (e.cert.m, e.cert.n);
    let code = e.table.index();
    let spec = e.table.to_machine().format_standard();
    let name = format!("{module}.Split{code}");
    let head = |imports: &[String], title: &str| {
        let imports: String = imports.iter().map(|i| format!("import {i}\n")).collect();
        format!(
            "{imports}\n/-!\n# {title}\n\n{}\n-/\n\nnamespace {name}\n",
            emitted_with(module)
        )
    };
    let foot = format!("\nend {name}\n");
    let levels: Vec<String> = rank::lean_levels(&e.cert, &e.levels)
        .iter()
        .map(|l| format!("  {}", l.replacen(".ofPacked ", ".ofPackedRows ", 1)))
        .collect();
    let mut out = vec![Module {
        name: format!("{name}.Data"),
        text: format!(
            "{}\n/-- `{spec}`, the machine of code {code}. -/\n\
             def machine : Utmost.TM {m} {n} := Utmost.TM.ofCode {m} {n} {code}\n\n\
             set_option maxRecDepth 100000 in\n\
             /-- A closed set of configurations of `machine` that never halt: {} by {} states. -/\n\
             def closed : Utmost.Mitm :=\n  {}\n\n\
             set_option maxRecDepth 100000 in\n\
             /-- A rank that falls at every step of `machine` outside `closed`: {} levels,\n    \
             weight {}. -/\n\
             def levels : List Utmost.Level := [\n{}]\n\n\
             /-- Run `machine` until it halts or enters `closed`. -/\n\
             def decider : Fin {m} → Utmost.Tape {n} → Bool :=\n  \
             Utmost.Rank.decide closed levels machine\n{foot}",
            head(
                &["Utmost.Cell".to_string()],
                &format!("The certificate of `{spec}`")
            ),
            e.cert.kl,
            e.cert.kr,
            lean_mitm_packed(&e.cert, "\n    "),
            e.levels.len(),
            e.weight(),
            levels.join(",\n")
        ),
    }];
    let data = out[0].name.clone();
    out.push(Module {
        name: format!("{name}.Shape"),
        text: format!(
            "{}\ntheorem closed_shape : closed.shapeB {n} = true := by\n  decide +kernel\n\n\
             theorem levels_shape : levels.all (Utmost.Rank.shapeB closed {n}) = true := by\n  decide +kernel\n{foot}",
            head(std::slice::from_ref(&data), &format!("The shapes of the closed set of `{spec}` and of its levels"))
        ),
    });
    // The pieces of one check on one side: the theorems `<prefix><j>`, each
    // `<check> lo hi = true`, spread over the modules `<file><k>`.
    let pairs = e.cert.kl * e.cert.kr;
    let mut pieces =
        |prefix: &str, check: &str, file: &str, what: &str, costs: &[u64]| -> Vec<usize> {
            let ends = cut_pieces(costs, max);
            let mut lo = 0usize;
            let texts: Vec<String> = ends
                .iter()
                .enumerate()
                .map(|(j, &hi)| {
                    let text = format!(
                        "\n/-- Pairs {lo} to {}, weight at most {}. -/\n\
                     theorem {prefix}{j} : {check} {lo} {hi} = true := by\n  decide +kernel\n",
                        hi - 1,
                        costs[lo..hi].iter().sum::<u64>()
                    );
                    lo = hi;
                    text
                })
                .collect();
            let from = out
                .iter()
                .filter(|x| x.name.starts_with(&format!("{name}.{file}")))
                .count();
            for (k, part) in texts.chunks(SPLIT_FILE_PIECES).enumerate() {
                out.push(Module {
                    name: format!("{name}.{file}{}", from + k),
                    text: format!(
                        "{}{}{foot}",
                        head(
                            std::slice::from_ref(&data),
                            &format!("{what} of `{spec}`, in pieces")
                        ),
                        part.concat()
                    ),
                });
            }
            ends
        };
    let flat = vec![CLOSED_UNIT * (m * n * n) as u64; pairs];
    let closed_right = pieces(
        "closedRight",
        "closed.rightOn machine",
        "Closed",
        "The check of the closed set",
        &flat,
    );
    let closed_left = pieces(
        "closedLeft",
        "closed.leftOn machine",
        "Closed",
        "The check of the closed set",
        &flat,
    );
    let (right, left) = pair_costs(e);
    let rank_right = pieces(
        "right",
        "Utmost.Rank.rightOn closed levels machine",
        "Right",
        "The check of the rank on moves to the right",
        &right,
    );
    let rank_left = pieces(
        "left",
        "Utmost.Rank.leftOn closed levels machine",
        "Left",
        "The check of the rank on moves to the left",
        &left,
    );
    let imports: Vec<String> = out[1..].iter().map(|p| p.name.clone()).collect();
    let list = |ends: &[usize]| {
        ends.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let chain = |prefix: &str, count: usize| {
        (0..count)
            .map(|j| format!(".cons {prefix}{j} <|\n    "))
            .collect::<String>()
            + ".nil"
    };
    let count = closed_right.len() + closed_left.len() + rank_right.len() + rank_left.len();
    out.push(Module {
        name: name.clone(),
        text: format!(
            "{}\nset_option maxRecDepth {depth} in\n\
             /-- The closed set passes its check: the pieces cover every pair of a left state\n    \
             and a right state. -/\n\
             theorem closed_check : closed.check machine = true :=\n  \
             Utmost.Mitm.check_of_pieces closed_shape\n    [{}]\n    [{}]\n    \
             ({}) (by decide +kernel)\n    ({}) (by decide +kernel)\n\n\
             set_option maxRecDepth {depth} in\n\
             /-- The rank passes its check, likewise. -/\n\
             theorem rank_check : Utmost.Rank.check closed levels machine = true :=\n  \
             Utmost.Rank.check_of_pieces levels_shape\n    [{}]\n    [{}]\n    \
             ({}) (by decide +kernel)\n    ({}) (by decide +kernel)\n\n\
             /-- `{spec}` halts from a configuration exactly when `decider` says so. -/\n\
             theorem decided : Utmost.MachineDecidedBy machine decider :=\n  \
             Utmost.machineDecidedBy_of_rank closed_check rank_check\n{foot}",
            head(
                &imports,
                &format!("`{spec}` is decided, by a certificate checked in pieces")
            ),
            list(&closed_right),
            list(&closed_left),
            chain("closedRight", closed_right.len()),
            chain("closedLeft", closed_left.len()),
            list(&rank_right),
            list(&rank_left),
            chain("right", rank_right.len()),
            chain("left", rank_left.len()),
            depth = 4 * count + 1000
        ),
    });
    let proved = Proved {
        table: e.table,
        decider: format!("{name}.decider"),
        theorem: format!("{name}.decided"),
        import: name,
    };
    (out, proved)
}

/// Emit the Lean of the table of the class `(m, n)` and the kernel checks of
/// its rows: `syms`, `dsyms` and `dsyms_ok`, one `chunk<i>` and
/// `chunk<i>_check` per chunk, `chunks`, and the two facts
/// `Utmost.Cell.decidedBy_of_covered` asks for, `covered` and `upTo_chunks`,
/// all in the namespace `module`.
///
/// With `layout.file_chunks == 0` that is the one module `module`. Otherwise
/// the symmetries go to `<module>.Syms`, the chunks to `<module>.Part<k>`,
/// and `module` imports the parts and holds the rest; it comes last.
/// `entries` are the orbit representatives with a halting transition that
/// the family `cover` does not accept, and `command` is quoted in the headers
/// as what produced the files.
pub fn emit_lean(
    m: u8,
    n: u8,
    entries: &[Entry],
    cover: &Cover,
    layout: Layout,
    module: &str,
    command: &str,
) -> Vec<Module> {
    // Every machine that needs a certificate or a theorem takes a place, in
    // code order: its certificate, or a note of why there is none.
    // A certificate over the split weight leaves the table for modules of
    // its own and comes back as a machine with a theorem.
    let split = if layout.file_chunks == 0 {
        u64::MAX
    } else {
        layout.split_weight
    };
    let mut split_out: Vec<Module> = Vec::new();
    let mut split_proved: Vec<Proved> = Vec::new();
    for e in entries.iter().filter(|e| e.weight() > split) {
        let (modules, proved) = split_modules(e, module, split);
        split_out.extend(modules);
        split_proved.push(proved);
    }
    let entries: Vec<&Entry> = entries.iter().filter(|e| e.weight() <= split).collect();
    let mut order: Vec<(Table, Result<&Entry, &str>)> =
        entries.iter().map(|e| (e.table, Ok(*e))).collect();
    order.extend(cover.proved.iter().map(|p| (p.table, Err("a theorem"))));
    order.extend(
        split_proved
            .iter()
            .map(|p| (p.table, Err("a certificate checked in pieces"))),
    );
    order.extend(cover.missing.iter().map(|t| (*t, Err(NOTHING))));
    order.sort_by_key(|(t, _)| t.index());
    let codes: Vec<u128> = order.iter().map(|(t, _)| t.index()).collect();
    let weights: Vec<u64> = order
        .iter()
        .map(|(_, e)| e.map_or(0, Entry::weight))
        .collect();
    // What the rows cost besides their certificates: the walk and the tests
    // of the families, where the layout counts them.
    let (loads, rejected) = loads(m, n, &cover.families, layout.row_weight, |code| {
        codes.binary_search(&code).is_ok()
    });
    let laden: Vec<u64> = weights.iter().map(|w| w.saturating_add(rejected)).collect();
    let cut = chunks(
        &codes,
        &laden,
        &loads,
        code_count(m, n),
        layout.max_certs,
        layout.max_weight,
        layout.max_rows,
    );
    let family = &cover.term;

    let own = format!("Emitted by `{command}`. Do not edit by hand.");
    let other = emitted_with(module);
    let header = |imports: &[String], title: &str, body: &str, origin: &str| {
        let imports: String = imports.iter().map(|i| format!("import {i}\n")).collect();
        format!("{imports}\n/-!\n# {title}\n\n{origin}\n{body}-/\n\nnamespace {module}\n")
    };
    let footer = format!("\nend {module}\n");
    let mut proved: Vec<&Proved> = cover.proved.iter().chain(&split_proved).collect();
    proved.sort_by_key(|p| p.table.index());
    let mut covered =
        "the least machine of every symmetry orbit with a halting transition".to_string();
    if cover.rows > 0 {
        let _ = write!(
            covered,
            " that\nthe family `{family}` does not accept ({} orbits pass by the family)",
            cover.rows
        );
    }
    if !proved.is_empty() {
        let _ = write!(
            covered,
            " and\nfor which `proved` holds no decider with a theorem of its own ({} do)",
            proved.len()
        );
    }
    let about = format!(
        "\n`syms` is the symmetry group of the class without the identity, `dsyms` the\n\
         same symmetries as they act on the digits of a code, and `proved` the\n\
         deciders of the machines that have a theorem of their own. The chunks hold\n\
         one certificate, a closed set and a rank, for each machine that needs one:\n\
         {covered},\n\
         {} in all, filed under its code (`Utmost.TM.code`). A chunk covers a range\n\
         of codes, and its `_check` theorem is the kernel walking the tables of that\n\
         range (`Utmost.Cell.Chunk.check`).\n{}",
        entries.len(),
        if cover.missing.is_empty() {
            String::new()
        } else {
            format!(
                "\n{} machines have neither a certificate nor a theorem, so the chunks that\n\
                 hold them fail and this is not yet a table of the class.\n",
                cover.missing.len()
            )
        }
    );
    let syms = format!(
        "\n/-- The symmetries of the class other than the identity. -/\n{}\n\
         /-- The same symmetries on digits: where each cell of the image comes from, and\n    \
         what each digit becomes. -/\n{}\n\
         theorem dsyms_ok : Utmost.Cell.dsymsOK syms dsyms = true := by decide +kernel\n",
        lean_symmetries(m, n),
        lean_digit_symmetries(m, n)
    );
    // The deciders and their theorems are kept apart from the chunks: no
    // chunk mentions them, so one more theorem leaves every other chunk as
    // it was.
    let mut filed = format!(
        "\n/-- The machines decided by a theorem of their own in place of a certificate,\n    \
         each code with its decider. -/\n\
         def proved : List (Nat × (Fin {m} → Utmost.Tape {n} → Bool)) := ["
    );
    for (j, p) in proved.iter().enumerate() {
        let _ = write!(
            filed,
            "\n  ({}, {}){} -- {}",
            p.table.index(),
            p.decider,
            if j + 1 < proved.len() { "," } else { "" },
            p.table.to_machine().format_standard()
        );
    }
    let _ = write!(
        filed,
        "{}]\n\n{}/-- Each of those deciders is right for its machine. -/\n\
         theorem proved_ok : Utmost.Cell.Proved proved :=\n",
        if proved.is_empty() { "" } else { "\n" },
        // The proof is one application per machine, nested.
        if proved.len() > 50 {
            format!("set_option maxRecDepth {} in\n", 8 * proved.len() + 1000)
        } else {
            String::new()
        }
    );
    for p in &proved {
        let _ = writeln!(filed, "  .cons {} (by decide +kernel) <|", p.theorem);
    }
    filed.push_str("  .nil\n");
    let mut base = vec!["Utmost.Cell".to_string()];
    base.extend(cover.imports.iter().cloned());
    let mut theorems = vec!["Utmost.Cell".to_string()];
    for p in &proved {
        if !theorems.contains(&p.import) {
            theorems.push(p.import.clone());
        }
    }

    let mut chunk_texts: Vec<String> = Vec::with_capacity(cut.len());
    let mut lo = 0u128;
    for (i, (hi, range)) in cut.iter().enumerate() {
        let certs: Vec<&Entry> = order[range.clone()]
            .iter()
            .filter_map(|(_, e)| e.ok())
            .collect();
        let bare: Vec<String> = order[range.clone()]
            .iter()
            .filter_map(|(t, e)| {
                e.err()
                    .map(|why| format!("`{}` ({why})", t.to_machine().format_standard()))
            })
            .collect();
        // The codes of the chunk that pass by a theorem.
        let own: Vec<String> = order[range.clone()]
            .iter()
            .filter(|(_, e)| e.is_err_and(|why| why != NOTHING))
            .map(|(t, _)| t.index().to_string())
            .collect();
        // The elaborator's default recursion limit is too low for some of
        // the largest certificates of (2, 3).
        // Where the layout counts the walk and the family tests, the comment
        // gives their weight in the chunk too.
        let rest = if rejected == 0 {
            String::new()
        } else {
            let from = loads.partition_point(|&(c, _)| c < lo);
            let to = loads.partition_point(|&(c, _)| c < *hi);
            let rows: u64 = loads[from..to].iter().map(|&(_, w)| w).sum();
            format!(
                ", walk and family tests of weight {}",
                rows + rejected * range.len() as u64
            )
        };
        let mut text = format!(
            "\nset_option maxRecDepth 100000 in\n\
             /-- Codes {lo} to {}, {} certificates of weight {}{rest}.{} -/\n\
             def chunk{i} : Utmost.Cell.Chunk := ⟨{hi}, [",
            hi - 1,
            certs.len(),
            weights[range.clone()].iter().sum::<u64>(),
            if bare.is_empty() {
                String::new()
            } else {
                format!(" Without one: {}.", bare.join(", "))
            }
        );
        for (j, e) in certs.iter().enumerate() {
            let _ = write!(
                text,
                "\n  ({}, ⟨{}, [{}]⟩){} -- {}",
                e.table.index(),
                e.cert.lean_term(" "),
                rank::lean_levels(&e.cert, &e.levels).join(", "),
                if j + 1 < certs.len() { "," } else { "" },
                e.table.to_machine().format_standard()
            );
        }
        let _ = write!(
            text,
            "{}], [{}]⟩\n\n\
             theorem chunk{i}_check :\n    \
             Utmost.Cell.Chunk.check dsyms {family} {lo} chunk{i} = true := by\n  \
             decide +kernel\n",
            if certs.is_empty() { "" } else { "\n" },
            own.join(", ")
        );
        chunk_texts.push(text);
        lo = *hi;
    }

    let names: Vec<String> = (0..cut.len()).map(|i| format!("chunk{i}")).collect();
    let mut assembly = format!(
        "\n/-- The whole table, in code order. -/\n\
         def chunks : List Utmost.Cell.Chunk := [\n  {}]\n\n\
         /-- Every code a chunk lists as passing by a theorem has its decider in `proved`. -/\n\
         theorem filed : Utmost.Cell.filedB proved chunks = true := by decide +kernel\n\n",
        names.join(",\n  ")
    );
    if cut.len() > 100 {
        // The proof below is one application per chunk, nested.
        let _ = writeln!(
            assembly,
            "set_option maxRecDepth {} in",
            4 * cut.len() + 1000
        );
    }
    let _ = writeln!(
        assembly,
        "theorem covered : Utmost.Cell.Covered dsyms {family} 0 chunks :="
    );
    for name in &names {
        let _ = writeln!(assembly, "  .cons {name}_check <|");
    }
    let _ = write!(
        assembly,
        "  .nil\n\n\
         theorem upTo_chunks :\n    \
         Utmost.Cell.upTo 0 chunks = Utmost.Cell.radix {m} {n} ^ ({m} * {n}) := by decide +kernel\n"
    );

    let title = format!("Certificate table of the class ({m}, {n})");
    if layout.file_chunks == 0 {
        for import in &theorems[1..] {
            base.push(import.clone());
        }
        let text = format!(
            "{}{syms}{filed}{}{assembly}{footer}",
            header(&base, &title, &about, &own),
            chunk_texts.concat()
        );
        return vec![Module {
            name: module.to_string(),
            text,
        }];
    }
    let mut out = split_out;
    let split_count = out.len();
    out.push(Module {
        name: format!("{module}.Syms"),
        text: format!(
            "{}{syms}{footer}",
            header(
                &base,
                &format!("Symmetries of the class ({m}, {n})"),
                "",
                &other
            )
        ),
    });
    for (k, part) in chunk_texts.chunks(layout.file_chunks).enumerate() {
        let first = k * layout.file_chunks;
        out.push(Module {
            name: format!("{module}.Part{k}"),
            text: format!(
                "{}{}{footer}",
                header(
                    &[format!("{module}.Syms")],
                    &format!("{title}, chunks {first} to {}", first + part.len() - 1),
                    "",
                    &other
                ),
                part.concat()
            ),
        });
    }
    let mut imports: Vec<String> = out[split_count + 1..]
        .iter()
        .map(|p| p.name.clone())
        .collect();
    imports.push(format!("{module}.Proved"));
    out.push(Module {
        name: format!("{module}.Proved"),
        text: format!(
            "{}{filed}{footer}",
            header(
                &theorems,
                &format!("Machines of the class ({m}, {n}) decided by theorems of their own"),
                "",
                &other
            )
        ),
    });
    out.push(Module {
        name: module.to_string(),
        text: format!(
            "{}{assembly}{footer}",
            header(&imports, &title, &about, &own)
        ),
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decide;
    use crate::enumerate::Enumerator;
    use crate::rank_cmd::rank_machine;
    use crate::survey::{Surveyor, MAX_DERIVED_STATES};

    /// How many chunks list `code` among their machines with a theorem.
    fn chunks_listing(text: &str, code: &str) -> usize {
        text.lines()
            .filter(|line| {
                line.rsplit_once("], [").is_some_and(|(_, tail)| {
                    tail.strip_suffix("]⟩")
                        .is_some_and(|list| list.split(", ").any(|c| c == code))
                })
            })
            .count()
    }

    /// Pieces are consecutive, end at the last item, and stay under the bound
    /// unless one item alone is over it.
    #[test]
    fn pieces_partition_the_pairs() {
        let costs = [5u64, 1, 1, 9, 2, 2, 30, 1, 1, 1, 0, 0];
        for max in [1u64, 6, 12, 100] {
            let ends = cut_pieces(&costs, max);
            assert_eq!(*ends.last().unwrap(), costs.len());
            let mut lo = 0;
            for &hi in &ends {
                assert!(hi > lo);
                assert!(
                    costs[lo..hi].iter().sum::<u64>() <= max || hi == lo + 1,
                    "{max} {lo} {hi}"
                );
                lo = hi;
            }
        }
        assert_eq!(cut_pieces(&[0, 0, 0], 5), vec![3]);
    }

    /// Chunks are consecutive, end at the last code, and respect both bounds.
    #[test]
    fn chunks_partition_the_codes() {
        let codes: Vec<u128> = vec![0, 1, 2, 3, 40, 41, 95, 96, 97, 98];
        let weights: Vec<u64> = vec![5, 1, 1, 9, 2, 2, 30, 1, 1, 1];
        for (max_certs, max_rows) in [
            (1usize, 1u128),
            (3, 10),
            (4, 1000),
            (100, 7),
            (100, 100),
            (2, 50),
        ] {
            for max_weight in [1u64, 6, 12, u64::MAX] {
                let cut = chunks(&codes, &weights, &[], 100, max_certs, max_weight, max_rows);
                let (mut lo, mut next) = (0u128, 0usize);
                for (hi, range) in &cut {
                    assert!(*hi > lo && hi - lo <= max_rows, "{max_certs} {max_rows}");
                    assert_eq!(range.start, next);
                    assert!(range.len() <= max_certs);
                    // Only a certificate alone in its chunk may be over the weight.
                    let weight: u64 = weights[range.clone()].iter().sum();
                    assert!(
                        weight <= max_weight || range.len() == 1,
                        "{max_weight} {range:?}"
                    );
                    assert!(codes[range.clone()].iter().all(|&c| lo <= c && c < *hi));
                    (lo, next) = (*hi, range.end);
                }
                assert_eq!((lo, next), (100, codes.len()));
            }
        }
        assert_eq!(chunks(&[], &[], &[], 9, 5, 1, 100), vec![(9, 0..0)]);
        assert_eq!(
            chunks(&[], &[], &[], 9, 5, 1, 4),
            vec![(4, 0..0), (8, 0..0), (9, 0..0)]
        );
    }

    /// Rows without a certificate count in the weight of their chunk: a
    /// chunk goes over the bound only if it holds a single item.
    #[test]
    fn loads_count_in_the_weight() {
        let codes: Vec<u128> = vec![3, 40, 41, 95];
        let weights: Vec<u64> = vec![9, 2, 2, 30];
        let loads: Vec<(u128, u64)> = vec![
            (0, 4),
            (1, 4),
            (2, 4),
            (10, 7),
            (42, 1),
            (60, 50),
            (61, 3),
            (99, 5),
        ];
        for (max_certs, max_rows) in [(1usize, 1000u128), (3, 30), (100, 100)] {
            for max_weight in [1u64, 8, 12, 40, u64::MAX] {
                let cut = chunks(
                    &codes, &weights, &loads, 100, max_certs, max_weight, max_rows,
                );
                let (mut lo, mut next) = (0u128, 0usize);
                for (hi, range) in &cut {
                    assert!(*hi > lo && hi - lo <= max_rows);
                    assert_eq!(range.start, next);
                    assert!(range.len() <= max_certs);
                    assert!(codes[range.clone()].iter().all(|&c| lo <= c && c < *hi));
                    let inside: Vec<u64> = loads
                        .iter()
                        .filter(|&&(c, _)| lo <= c && c < *hi)
                        .map(|&(_, w)| w)
                        .collect();
                    let weight = weights[range.clone()]
                        .iter()
                        .sum::<u64>()
                        .saturating_add(inside.iter().sum());
                    assert!(
                        weight <= max_weight || range.len() + inside.len() == 1,
                        "{max_weight}: {lo}..{hi} weighs {weight}"
                    );
                    (lo, next) = (*hi, range.end);
                }
                assert_eq!((lo, next), (100, codes.len()));
            }
        }
        // Without loads the cut is that of the certificates alone.
        assert_eq!(
            chunks(&codes, &weights, &[], 100, 3, 12, 30),
            chunks(&codes, &weights, &[(50, 0)], 100, 3, 12, 30)
        );
    }

    /// The walk reaches every least machine of an orbit and says which of
    /// the tables it reaches are least, as the enumerator does.
    #[test]
    fn the_walk_reaches_every_orbit() {
        for (m, n) in [(2u8, 2u8), (3, 2), (2, 3)] {
            let en = Enumerator::new(m, n);
            let (mut reached, mut least, mut last) = (0u64, 0u64, None);
            walk(m, n, &mut |t, is_least| {
                assert!(last.is_none_or(|c| c < t.index()), "not in code order");
                last = Some(t.index());
                assert_eq!(
                    is_least,
                    en.is_canonical(t),
                    "{}",
                    t.to_machine().format_standard()
                );
                reached += 1;
                least += is_least as u64;
            });
            let mut orbits = 0u64;
            en.for_each(&[], &mut |_| orbits += 1);
            assert_eq!(least, orbits, "({m}, {n})");
            // Pruning is what the walk is for: most of the class is not reached.
            assert!(
                u128::from(reached) * 2 < code_count(m, n),
                "({m}, {n}) reached {reached}"
            );
        }
    }

    /// What rows cost besides certificates: nothing unless asked, the row
    /// weight for every table reached, and for a family with a cost its test
    /// where it passes and twice that where it fails before another passes.
    #[test]
    fn rows_are_charged_their_tests() {
        let frontier = family::parse_list("frontier", 2, 2).unwrap();
        assert_eq!(loads(2, 2, &frontier, 0, |_| false), (Vec::new(), 0));
        let (rows, rejected) = loads(2, 2, &frontier, 3, |_| false);
        let mut reached = 0usize;
        walk(2, 2, &mut |_, _| reached += 1);
        assert_eq!((rows.len(), rejected), (reached, 3));
        assert!(rows.iter().all(|&(_, w)| w == 3) && rows.windows(2).all(|w| w[0].0 < w[1].0));

        // Two least machines of their orbits with a halting transition.
        let mut halting: Vec<Table> = Vec::new();
        Enumerator::new(2, 2).for_each(&[], &mut |t| {
            if t.halt_count() > 0 && t.index() > 0 {
                halting.push(*t);
            }
        });
        let (first, second) = (halting[10], halting[20]);
        let listed = |t: &Table, cost: u64| -> &'static Family {
            Box::leak(Box::new(Family {
                name: "listed",
                lean: "",
                applies: |_, _| true,
                test: |_| false,
                listed: Some(Box::leak(Box::new(std::iter::once(t.index()).collect()))),
                cost,
            }))
        };
        let families = [listed(&first, 500), listed(&second, 1000)];
        let (rows, rejected) = loads(2, 2, &families, 1, |code| code == 0);
        let weight = |t: &Table| rows.iter().find(|&&(c, _)| c == t.index()).map(|&(_, w)| w);
        let unit = MICROS_PER_WEIGHT;
        assert_eq!(weight(&first), Some(1 + 500 / unit));
        assert_eq!(weight(&second), Some(1 + (2 * 500 + 1000) / unit));
        assert_eq!(rejected, 1 + (2 * 500 + 2 * 1000) / unit);
    }

    /// The emitted symmetries are the group without the identity, each
    /// permutation followed by its inverse.
    #[test]
    fn symmetries_are_emitted_with_inverses() {
        assert_eq!(lean_symmetries(2, 2).matches("symmetryOfTables").count(), 3);
        // Reflection keeps every cell where it is and turns the moves round;
        // swapping the two states swaps the rows and the next states.
        let d22 = lean_digit_symmetries(2, 2);
        assert_eq!(d22.matches('⟨').count(), 3);
        assert!(d22.contains("⟨[0, 1, 2, 3], [0, 3, 4, 1, 2, 7, 8, 5, 6]⟩"));
        assert!(d22.contains("⟨[2, 3, 0, 1], [0, 2, 1, 4, 3, 6, 5, 8, 7]⟩"));
        assert_eq!(lean_digit_symmetries(2, 3).matches('⟨').count(), 7);
        assert_eq!(lean_symmetries(2, 3).matches("symmetryOfTables").count(), 7);
        let s32 = lean_symmetries(3, 2);
        assert_eq!(s32.matches("symmetryOfTables").count(), 11);
        // The 3-cycle `A → B → C → A` and its inverse `A → C → B → A`.
        assert!(s32.contains("symmetryOfTables 3 2 [1, 2, 0] [2, 0, 1] [0, 1] [0, 1] false"));
        assert!(s32.contains("symmetryOfTables 3 2 [2, 0, 1] [1, 2, 0] [0, 1] [0, 1] true"));
    }

    /// The table of `(2, 2)`: every orbit representative with a halting
    /// transition gets a certificate that passes both checks, and the emitted
    /// module files each under its code, in order, in chunks that reach the
    /// last code of the class.
    #[test]
    fn two_by_two_table_is_complete() {
        let split = decide::Effort {
            rounds: 6,
            experiments: 3,
            max_states: MAX_DERIVED_STATES,
            max_span: 6,
            max_steps: 100_000,
        };
        let en = Enumerator::new(2, 2);
        let mut surveyor = Surveyor::new(2, split.max_steps).with_max_states(40);
        let mut entries = Vec::new();
        en.for_each(&[], &mut |t: &Table| {
            if t.halt_count() == 0 {
                return;
            }
            let r = rank_machine(&mut surveyor, t, split, &rank::Effort::default(), 3)
                .expect("no closed set");
            assert!(r.found.complete(), "no rank");
            assert!(r.cert.check(t) && rank::check(&r.cert, t, &r.found.levels));
            entries.push(Entry {
                table: *t,
                cert: r.cert,
                levels: r.found.levels,
            });
        });
        assert_eq!(entries.len(), 625);
        assert_eq!(code_count(2, 2), 6561);

        // A code needs a certificate exactly when its machine halts somewhere
        // and no symmetry lowers it, which is what the Lean row check asks.
        let syms: Vec<_> = symmetries(2, 2)
            .into_iter()
            .filter(|g| !g.is_identity())
            .collect();
        let mut needed = Vec::new();
        for code in 0..6561u128 {
            let mut t = Table::all_halt(2, 2);
            let mut c = code;
            for cell in t.cells[..4].iter_mut().rev() {
                *cell = (c % 9) as u8;
                c /= 9;
            }
            assert_eq!(t.index(), code);
            if t.halt_count() > 0 && syms.iter().all(|g| g.apply(&t).index() >= code) {
                needed.push(code);
            }
        }
        let mut filed: Vec<u128> = entries.iter().map(|e| e.table.index()).collect();
        filed.sort();
        assert_eq!(filed, needed);

        let layout = Layout {
            max_certs: 64,
            max_weight: u64::MAX,
            max_rows: 1024,
            file_chunks: 0,
            split_weight: u64::MAX,
            row_weight: 0,
        };
        let none = Cover::none(2, 2);
        let one = emit_lean(
            2,
            2,
            &entries,
            &none,
            layout,
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        assert_eq!(one.len(), 1);
        assert_eq!(one[0].name, "Decidability.M2N2.Table");
        let lean = &one[0].text;
        assert_eq!(lean.matches("Utmost.Mitm.ofTables").count(), 625);
        assert_eq!(lean.matches("Utmost.Cell.symmetryOfTables").count(), 3);
        let cut = chunks(&filed, &vec![1; filed.len()], &[], 6561, 64, u64::MAX, 1024);
        assert_eq!(
            lean.matches("Utmost.Cell.Chunk.check dsyms (Utmost.Cell.noFamily 2 2) ")
                .count(),
            cut.len()
        );
        // No machine passes by a theorem, so no chunk lists a code.
        assert_eq!(lean.matches("], []⟩\n").count(), cut.len());
        assert!(lean.contains("def proved : List (Nat × (Fin 2 → Utmost.Tape 2 → Bool)) := []\n"));
        assert!(lean.contains("theorem proved_ok : Utmost.Cell.Proved proved :=\n  .nil\n"));

        // A certificate file line reads back as the same entry, and a line
        // for another machine is refused by the checks.
        for e in entries.iter().step_by(37) {
            let back = Entry::parse_line(2, 2, &e.to_line()).unwrap();
            assert!(back.table == e.table && back.cert == e.cert && back.levels == e.levels);
        }
        let line = entries[400].to_line();
        let other = entries[20].table.to_machine().format_standard();
        let (_, rest) = line.split_once('\t').unwrap();
        assert!(Entry::parse_line(2, 2, &format!("{other}\t{rest}")).is_err());
        assert!(Entry::parse_line(2, 3, &line).is_err());
        assert_eq!(lean.matches("  .cons chunk").count(), cut.len());
        assert!(lean.contains(&format!(
            "def chunk{} : Utmost.Cell.Chunk := ⟨6561, [",
            cut.len() - 1
        )));
        // The champion `1RB1LB_1LA---` is filed under the least machine of
        // its orbit, which is another table.
        let bb2 =
            Table::from_machine(&crate::Machine::parse_standard("1RB1LB_1LA---").unwrap()).unwrap();
        let least = en.canonicalize(&bb2);
        assert_ne!(least, bb2);
        assert!(!lean.contains(&format!("\n  ({}, ⟨", bb2.index())));
        assert!(lean.contains(&format!("\n  ({}, ⟨", least.index())));
        assert!(lean.contains(&format!("-- {}\n", least.to_machine().format_standard())));

        // Spread over part modules, the same definitions and theorems appear
        // once each, the parts import the symmetries, and the last module
        // imports every part.
        let parts = emit_lean(
            2,
            2,
            &entries,
            &none,
            Layout {
                file_chunks: 3,
                ..layout
            },
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        let count = cut.len().div_ceil(3);
        assert_eq!(parts.len(), count + 3);
        assert_eq!(parts[0].name, "Decidability.M2N2.Table.Syms");
        assert_eq!(parts[count + 1].name, "Decidability.M2N2.Table.Proved");
        assert_eq!(parts[count + 2].name, "Decidability.M2N2.Table");
        // The deciders are in a module of their own that no chunk imports.
        assert!(parts[count + 1].text.contains("def proved ") && !parts[0].text.contains("proved"));
        assert!(parts[count + 2]
            .text
            .contains("import Decidability.M2N2.Table.Proved\n"));
        let all: String = parts.iter().map(|p| p.text.as_str()).collect();
        for needle in [
            "def syms ",
            "def dsyms ",
            "theorem dsyms_ok ",
            "def proved ",
            "theorem proved_ok ",
            "def chunks ",
            "theorem filed ",
            "theorem covered ",
            "theorem upTo_chunks ",
        ] {
            assert_eq!(all.matches(needle).count(), 1, "{needle}");
        }
        for i in 0..cut.len() {
            assert_eq!(all.matches(&format!("def chunk{i} : ")).count(), 1);
            assert_eq!(
                all.matches(&format!("theorem chunk{i}_check :\n")).count(),
                1
            );
        }
        assert_eq!(all.matches("Utmost.Mitm.ofTables").count(), 625);
        for (k, part) in parts[1..=count].iter().enumerate() {
            assert_eq!(part.name, format!("Decidability.M2N2.Table.Part{k}"));
            assert!(part
                .text
                .starts_with("import Decidability.M2N2.Table.Syms\n"));
            assert!(!part.text.contains("proved"));
            assert!(parts[count + 2]
                .text
                .contains(&format!("import {}\n", part.name)));
        }

        // A certificate over the split weight leaves the table for modules
        // of its own, checked in pieces, and its machine passes by the
        // theorem they end in.
        let limit = entries.iter().map(Entry::weight).max().unwrap() - 1;
        let heavy: Vec<&Entry> = entries.iter().filter(|e| e.weight() > limit).collect();
        assert!(!heavy.is_empty() && heavy.len() < 100);
        let split = emit_lean(
            2,
            2,
            &entries,
            &none,
            Layout {
                file_chunks: 3,
                split_weight: limit,
                ..layout
            },
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        let all: String = split.iter().map(|p| p.text.as_str()).collect();
        assert_eq!(
            all.matches("Utmost.Mitm.ofTables").count(),
            625 - heavy.len()
        );
        assert_eq!(all.matches("Utmost.Mitm.ofPacked ").count(), heavy.len());
        assert_eq!(
            all.matches("(a certificate checked in pieces)").count(),
            heavy.len()
        );
        for e in &heavy {
            let name = format!("Decidability.M2N2.Table.Split{}", e.table.index());
            for part in ["", ".Data", ".Shape", ".Closed0", ".Right0", ".Left0"] {
                assert!(
                    split.iter().any(|p| p.name == format!("{name}{part}")),
                    "{name}{part}"
                );
            }
            assert!(all.contains(&format!("\n  ({}, {name}.decider)", e.table.index())));
            // Its chunk lists the code among those with a theorem.
            assert_eq!(chunks_listing(&all, &e.table.index().to_string()), 1);
            assert!(all.contains(&format!(
                "\n  .cons {name}.decided (by decide +kernel) <|\n"
            )));
            let pairs = e.cert.kl * e.cert.kr;
            let (right, left) = pair_costs(e);
            assert_eq!((right.len(), left.len()), (pairs, pairs));
            let root = &split.iter().find(|p| p.name == name).unwrap().text;
            assert_eq!(
                root.matches(&format!("{pairs}]\n")).count(),
                4,
                "four lists of pieces end at the last pair"
            );
        }
        // With one module there is nowhere to put them, so nothing is split.
        let whole = emit_lean(
            2,
            2,
            &entries,
            &none,
            Layout {
                split_weight: limit,
                ..layout
            },
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        assert_eq!(whole.len(), 1);
        assert_eq!(whole[0].text.matches("Utmost.Mitm.ofTables").count(), 625);

        // A machine with a theorem of its own is filed in `proved` under its
        // code, with the module of the theorem imported, and takes no
        // certificate.
        let own = entries[7].table;
        let spec = own.to_machine().format_standard();
        let p = Proved::parse_line(
            2,
            2,
            &format!("{spec}\tOwn.decide\tOwn.decided\tOwn.Module"),
        )
        .unwrap();
        assert!(p.table == own);
        assert!(Proved::parse_line(
            2,
            3,
            &format!("{spec}\tOwn.decide\tOwn.decided\tOwn.Module")
        )
        .is_err());
        assert!(Proved::parse_line(2, 2, &format!("{spec}\tOwn.decide\tOwn.decided")).is_err());
        assert!(Proved::parse_line(
            2,
            2,
            &format!("{spec}\tOwn.decide\tOwn.decided\tnot a module")
        )
        .is_err());
        let applied = Proved::parse_line(
            2,
            2,
            &format!("{spec}\tOwn.decide 3\tOwn.decided 3\tOwn.Module"),
        )
        .unwrap();
        assert_eq!(
            (applied.decider.as_str(), applied.theorem.as_str()),
            ("(Own.decide 3)", "(Own.decided 3)")
        );
        let cover = Cover {
            proved: vec![p],
            ..Cover::none(2, 2)
        };
        entries.retain(|e| e.table != own);
        let with = &emit_lean(
            2,
            2,
            &entries,
            &cover,
            layout,
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        )[0]
        .text;
        assert!(with.starts_with("import Utmost.Cell\nimport Own.Module\n"));
        assert!(with.contains(&format!("\n  ({}, Own.decide) -- {spec}\n]\n", own.index())));
        assert!(with.contains("theorem proved_ok : Utmost.Cell.Proved proved :=\n  .cons Own.decided (by decide +kernel) <|\n  .nil\n"));
        // The chunk that holds the machine lists its code, and no other chunk
        // lists anything.
        assert_eq!(with.matches(&format!("], [{}]⟩\n", own.index())).count(), 1);
        assert_eq!(with.matches("], []⟩\n").count(), cut.len() - 1);
        assert_eq!(with.matches("Utmost.Mitm.ofTables").count(), 624);
        // The machine keeps its place in the layout, so every other chunk is
        // what it was, and the same holds for a machine with nothing yet.
        let chunk_defs = |text: &str| -> Vec<String> {
            text.lines()
                .filter(|l| l.starts_with("def chunk"))
                .map(str::to_string)
                .collect()
        };
        assert_eq!(chunk_defs(with), chunk_defs(lean));
        assert!(with.contains(&format!("Without one: `{spec}` (a theorem). -/")));
        let cover = Cover {
            missing: vec![own],
            ..Cover::none(2, 2)
        };
        let without = &emit_lean(
            2,
            2,
            &entries,
            &cover,
            layout,
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        )[0]
        .text;
        assert_eq!(chunk_defs(without), chunk_defs(lean));
        assert!(without.contains(&format!("Without one: `{spec}` (nothing yet). -/")));
        assert!(without.contains("1 machines have neither a certificate nor a theorem"));
    }
}
