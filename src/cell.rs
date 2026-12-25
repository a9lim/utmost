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
use crate::rank::{self, Level};
use crate::regular::Mitm;
use crate::Machine;

/// One row of a class table: a machine, and the closed set and rank that
/// decide it.
pub struct Entry {
    pub table: Table,
    pub cert: Mitm,
    pub levels: Vec<Level>,
}

/// A list of booleans as a hexadecimal number, item `i` at bit `i`.
fn bits_hex(bits: &[bool]) -> String {
    let fields: Vec<u32> = bits.iter().map(|&b| b as u32).collect();
    rank::packed_hex(&fields, 1)
}

/// The first `count` fields of `bits` bits each of a hexadecimal number, the
/// inverse of [`rank::packed_hex`].
fn unpack_hex(text: &str, bits: usize, count: usize) -> Result<Vec<u32>, String> {
    let digits = text.strip_prefix("0x").ok_or_else(|| format!("'{text}' is not hexadecimal"))?;
    let nibbles: Vec<u32> = digits
        .chars()
        .rev()
        .map(|c| c.to_digit(16).ok_or_else(|| format!("'{text}' is not hexadecimal")))
        .collect::<Result<_, _>>()?;
    if bits == 0 || bits > 32 {
        return Err(format!("fields of {bits} bits"));
    }
    let bit = |at: usize| nibbles.get(at / 4).is_some_and(|x| x >> (at % 4) & 1 == 1);
    if (count * bits..nibbles.len() * 4).any(bit) {
        return Err(format!("'{text}' has more than {count} fields of {bits} bits"));
    }
    Ok((0..count).map(|i| (0..bits).fold(0u32, |v, t| v | (bit(i * bits + t) as u32) << t)).collect())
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
        let list = |v: &[u32]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let levels: Vec<String> = self
            .levels
            .iter()
            .map(|l| {
                let bits = (32 - l.max_entry().leading_zeros()).max(1) as usize;
                let hex = |v: &[u32]| rank::packed_hex(v, bits);
                format!("{}:{bits}:{}:{}:{}:{}:{}", l.d, hex(&l.l0), hex(&l.r0), hex(&l.al), hex(&l.ar), hex(&l.w))
            })
            .collect();
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}",
            self.table.to_machine().format_standard(),
            self.cert.kl,
            self.cert.kr,
            list(&self.cert.dl),
            list(&self.cert.dr),
            bits_hex(&self.cert.nonhalt),
            levels.join(";")
        )
    }

    /// Read a line written by [`Entry::to_line`] for a machine of the class
    /// `(m, n)`. The closed set and the rank are checked, so an entry that
    /// comes back is as good as one just found.
    pub fn parse_line(m: u8, n: u8, line: &str) -> Result<Entry, String> {
        let fields: Vec<&str> = line.split('\t').collect();
        let [spec, kl, kr, dl, dr, marked, levels] = fields[..] else {
            return Err(format!("expected 7 fields, found {}", fields.len()));
        };
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{spec}: {e}"))?;
        if (machine.states, machine.symbols) != (m, n) {
            return Err(format!("{spec} is not a ({m}, {n}) machine"));
        }
        let table = Table::from_machine(&machine).ok_or_else(|| format!("{spec}: too large"))?;
        let count = |s: &str| s.parse::<usize>().map_err(|_| format!("{spec}: bad count '{s}'"));
        let (kl, kr) = (count(kl)?, count(kr)?);
        let (m, n) = (m as usize, n as usize);
        let side = |text: &str, k: usize| -> Result<Vec<u32>, String> {
            let d: Vec<u32> = text
                .split(',')
                .map(|x| x.parse::<u32>().map_err(|_| format!("{spec}: bad state '{x}'")))
                .collect::<Result<_, _>>()?;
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
            nonhalt: unpack_hex(marked, 1, classes)?.iter().map(|&b| b == 1).collect(),
        };
        let mut out = Vec::new();
        for text in levels.split(';').filter(|s| !s.is_empty()) {
            let parts: Vec<&str> = text.split(':').collect();
            let [d, bits, l0, r0, al, ar, w] = parts[..] else {
                return Err(format!("{spec}: a level has {} parts", parts.len()));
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
        Ok(Entry { table, cert, levels: out })
    }
}

/// The number of machine codes of a class, `(2·m·n + 1) ^ (m·n)`.
pub fn code_count(m: u8, n: u8) -> u128 {
    (Table::radix(m, n) as u128).pow(m as u32 * n as u32)
}

/// Cut the codes `0 .. total` into consecutive chunks of at most `max_rows`
/// codes holding at most `max_certs` of the sorted `codes` each, and no more
/// than `max_weight` of their `weights` unless one certificate alone weighs
/// more. Returns each chunk's end (one past its last code) and the range of
/// `codes` it holds.
pub fn chunks(
    codes: &[u128],
    weights: &[u64],
    total: u128,
    max_certs: usize,
    max_weight: u64,
    max_rows: u128,
) -> Vec<(u128, Range<usize>)> {
    assert!(max_certs >= 1 && max_rows >= 1 && weights.len() == codes.len());
    assert!(codes.windows(2).all(|w| w[0] < w[1]), "codes are not strictly increasing");
    assert!(codes.last().is_none_or(|&c| c < total), "a code is outside the class");
    let mut out = Vec::new();
    let (mut lo, mut first, mut weight) = (0u128, 0usize, 0u64);
    for (i, &code) in codes.iter().enumerate() {
        while code - lo >= max_rows {
            lo += max_rows;
            out.push((lo, first..i));
            (first, weight) = (i, 0);
        }
        if i > first && weight.saturating_add(weights[i]) > max_weight {
            lo = code;
            out.push((lo, first..i));
            (first, weight) = (i, 0);
        }
        weight = weight.saturating_add(weights[i]);
        if i + 1 - first == max_certs {
            lo = code + 1;
            out.push((lo, first..i + 1));
            (first, weight) = (i + 1, 0);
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

/// The non-identity symmetries of the class as a Lean list, each in the shape
/// `Utmost.Cell.symmetryOfTables` reads: the state and symbol permutations,
/// each followed by its inverse, and the flip.
fn lean_symmetries(m: u8, n: u8) -> String {
    let list = |v: &[u8]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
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
    format!("def syms : List (Utmost.Symmetry {m} {n}) := [\n{}]\n", rows.join(",\n"))
}

/// The same symmetries as they act on the digits of a code, each in the shape
/// `Utmost.Cell.DSym` holds: for every cell of the image the cell of the
/// original it comes from, and for every digit the digit it becomes. Read
/// off [`crate::enumerate::Symmetry::apply`] on tables with one step in them.
fn lean_digit_symmetries(m: u8, n: u8) -> String {
    let list = |v: &[u8]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
    let cells = m as usize * n as usize;
    let rows: Vec<String> = symmetries(m, n)
        .iter()
        .filter(|g| !g.is_identity())
        .map(|g| {
            let mut src = vec![0u8; cells];
            for from in 0..cells {
                let mut t = Table::all_halt(m, n);
                t.cells[from] = 1;
                let image = g.apply(&t);
                let to = (0..cells).find(|&i| image.cells[i] != 0).expect("a step stays a step");
                src[to] = from as u8;
            }
            let cmap: Vec<u8> = (0..Table::radix(m, n))
                .map(|d| {
                    let mut t = Table::all_halt(m, n);
                    t.cells[src[0] as usize] = d;
                    g.apply(&t).cells[0]
                })
                .collect();
            format!("  ⟨[{}], [{}]⟩", list(&src), list(&cmap))
        })
        .collect();
    format!("def dsyms : List Utmost.Cell.DSym := [\n{}]\n", rows.join(",\n"))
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
        if import.is_empty() || !import.chars().all(|c| c.is_alphanumeric() || "._'".contains(c)) {
            return Err(format!("{spec}: '{import}' is not a module name"));
        }
        // A term that is more than a name goes into the Lean in parentheses.
        let term = |s: &str| if s.contains(char::is_whitespace) { format!("({s})") } else { s.to_string() };
        Ok(Proved { table, decider: term(decider), theorem: term(theorem), import: import.into() })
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
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    pub max_certs: usize,
    pub max_weight: u64,
    pub max_rows: u128,
    pub file_chunks: usize,
}

/// One emitted Lean module: its dotted name and its text.
pub struct Module {
    pub name: String,
    pub text: String,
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
    let mut order: Vec<(Table, Result<&Entry, &str>)> = entries.iter().map(|e| (e.table, Ok(e))).collect();
    order.extend(cover.proved.iter().map(|p| (p.table, Err("a theorem"))));
    order.extend(cover.missing.iter().map(|t| (*t, Err("nothing yet"))));
    order.sort_by_key(|(t, _)| t.index());
    let codes: Vec<u128> = order.iter().map(|(t, _)| t.index()).collect();
    let weights: Vec<u64> = order.iter().map(|(_, e)| e.map_or(0, Entry::weight)).collect();
    let cut = chunks(&codes, &weights, code_count(m, n), layout.max_certs, layout.max_weight, layout.max_rows);
    let family = &cover.term;

    let header = |imports: &[String], title: &str, body: &str| {
        let imports: String = imports.iter().map(|i| format!("import {i}\n")).collect();
        format!(
            "{imports}\n/-!\n# {title}\n\nEmitted by `{command}`. Do not edit by hand.\n{body}-/\n\nnamespace {module}\n"
        )
    };
    let footer = format!("\nend {module}\n");
    let mut proved: Vec<&Proved> = cover.proved.iter().collect();
    proved.sort_by_key(|p| p.table.index());
    let mut covered = "the least machine of every symmetry orbit with a halting transition".to_string();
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
    let mut syms = format!(
        "\n/-- The symmetries of the class other than the identity. -/\n{}\n\
         /-- The same symmetries on digits: where each cell of the image comes from, and\n    \
         what each digit becomes. -/\n{}\n\
         theorem dsyms_ok : Utmost.Cell.dsymsOK syms dsyms = true := by decide +kernel\n\n\
         /-- The machines decided by a theorem of their own in place of a certificate,\n    \
         each code with its decider. -/\n\
         def proved : List (Nat × (Fin {m} → Utmost.Tape {n} → Bool)) := [",
        lean_symmetries(m, n),
        lean_digit_symmetries(m, n)
    );
    for (j, p) in proved.iter().enumerate() {
        let _ = write!(
            syms,
            "\n  ({}, {}){} -- {}",
            p.table.index(),
            p.decider,
            if j + 1 < proved.len() { "," } else { "" },
            p.table.to_machine().format_standard()
        );
    }
    let _ = write!(
        syms,
        "{}]\n\n/-- Each of those deciders is right for its machine. -/\n\
         theorem proved_ok : Utmost.Cell.Proved proved :=\n",
        if proved.is_empty() { "" } else { "\n" }
    );
    for p in &proved {
        let _ = writeln!(syms, "  .cons {} (by decide +kernel) <|", p.theorem);
    }
    syms.push_str("  .nil\n");
    let mut base = vec!["Utmost.Cell".to_string()];
    base.extend(cover.imports.iter().cloned());
    for p in &proved {
        if !base.contains(&p.import) {
            base.push(p.import.clone());
        }
    }

    let mut chunk_texts: Vec<String> = Vec::with_capacity(cut.len());
    let mut lo = 0u128;
    for (i, (hi, range)) in cut.iter().enumerate() {
        let certs: Vec<&Entry> = order[range.clone()].iter().filter_map(|(_, e)| e.ok()).collect();
        let bare: Vec<String> = order[range.clone()]
            .iter()
            .filter_map(|(t, e)| e.err().map(|why| format!("`{}` ({why})", t.to_machine().format_standard())))
            .collect();
        // The elaborator's default recursion limit is too low for some of
        // the largest certificates of (2, 3).
        let mut text = format!(
            "\nset_option maxRecDepth 100000 in\n\
             /-- Codes {lo} to {}, {} certificates of weight {}.{} -/\n\
             def chunk{i} : Utmost.Cell.Chunk := ⟨{hi}, [",
            hi - 1,
            certs.len(),
            weights[range.clone()].iter().sum::<u64>(),
            if bare.is_empty() { String::new() } else { format!(" Without one: {}.", bare.join(", ")) }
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
            "{}]⟩\n\n\
             theorem chunk{i}_check :\n    \
             Utmost.Cell.Chunk.check dsyms {family} proved {lo} chunk{i} = true := by\n  \
             decide +kernel\n",
            if certs.is_empty() { "" } else { "\n" }
        );
        chunk_texts.push(text);
        lo = *hi;
    }

    let names: Vec<String> = (0..cut.len()).map(|i| format!("chunk{i}")).collect();
    let mut assembly = format!(
        "\n/-- The whole table, in code order. -/\n\
         def chunks : List Utmost.Cell.Chunk := [\n  {}]\n\n",
        names.join(",\n  ")
    );
    if cut.len() > 100 {
        // The proof below is one application per chunk, nested.
        let _ = writeln!(assembly, "set_option maxRecDepth {} in", 4 * cut.len() + 1000);
    }
    let _ = writeln!(assembly, "theorem covered : Utmost.Cell.Covered dsyms {family} proved 0 chunks :=");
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
        let text = format!("{}{syms}{}{assembly}{footer}", header(&base, &title, &about), chunk_texts.concat());
        return vec![Module { name: module.to_string(), text }];
    }
    let mut out = vec![Module {
        name: format!("{module}.Syms"),
        text: format!("{}{syms}{footer}", header(&base, &format!("Symmetries of the class ({m}, {n})"), "")),
    }];
    for (k, part) in chunk_texts.chunks(layout.file_chunks).enumerate() {
        let first = k * layout.file_chunks;
        out.push(Module {
            name: format!("{module}.Part{k}"),
            text: format!(
                "{}{}{footer}",
                header(
                    &[format!("{module}.Syms")],
                    &format!("{title}, chunks {first} to {}", first + part.len() - 1),
                    ""
                ),
                part.concat()
            ),
        });
    }
    let imports: Vec<String> = out[1..].iter().map(|p| p.name.clone()).collect();
    out.push(Module {
        name: module.to_string(),
        text: format!("{}{assembly}{footer}", header(&imports, &title, &about)),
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

    /// Chunks are consecutive, end at the last code, and respect both bounds.
    #[test]
    fn chunks_partition_the_codes() {
        let codes: Vec<u128> = vec![0, 1, 2, 3, 40, 41, 95, 96, 97, 98];
        let weights: Vec<u64> = vec![5, 1, 1, 9, 2, 2, 30, 1, 1, 1];
        for (max_certs, max_rows) in [(1usize, 1u128), (3, 10), (4, 1000), (100, 7), (100, 100), (2, 50)] {
            for max_weight in [1u64, 6, 12, u64::MAX] {
                let cut = chunks(&codes, &weights, 100, max_certs, max_weight, max_rows);
                let (mut lo, mut next) = (0u128, 0usize);
                for (hi, range) in &cut {
                    assert!(*hi > lo && hi - lo <= max_rows, "{max_certs} {max_rows}");
                    assert_eq!(range.start, next);
                    assert!(range.len() <= max_certs);
                    // Only a certificate alone in its chunk may be over the weight.
                    let weight: u64 = weights[range.clone()].iter().sum();
                    assert!(weight <= max_weight || range.len() == 1, "{max_weight} {range:?}");
                    assert!(codes[range.clone()].iter().all(|&c| lo <= c && c < *hi));
                    (lo, next) = (*hi, range.end);
                }
                assert_eq!((lo, next), (100, codes.len()));
            }
        }
        assert_eq!(chunks(&[], &[], 9, 5, 1, 100), vec![(9, 0..0)]);
        assert_eq!(chunks(&[], &[], 9, 5, 1, 4), vec![(4, 0..0), (8, 0..0), (9, 0..0)]);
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
            let r = rank_machine(&mut surveyor, t, split, &rank::Effort::default(), 3).expect("no closed set");
            assert!(r.found.complete(), "no rank");
            assert!(r.cert.check(t) && rank::check(&r.cert, t, &r.found.levels));
            entries.push(Entry { table: *t, cert: r.cert, levels: r.found.levels });
        });
        assert_eq!(entries.len(), 625);
        assert_eq!(code_count(2, 2), 6561);

        // A code needs a certificate exactly when its machine halts somewhere
        // and no symmetry lowers it, which is what the Lean row check asks.
        let syms: Vec<_> = symmetries(2, 2).into_iter().filter(|g| !g.is_identity()).collect();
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

        let layout = Layout { max_certs: 64, max_weight: u64::MAX, max_rows: 1024, file_chunks: 0 };
        let none = Cover::none(2, 2);
        let one = emit_lean(2, 2, &entries, &none, layout, "Decidability.M2N2.Table", "utmost rank 2 2 --lean X");
        assert_eq!(one.len(), 1);
        assert_eq!(one[0].name, "Decidability.M2N2.Table");
        let lean = &one[0].text;
        assert_eq!(lean.matches("Utmost.Mitm.ofTables").count(), 625);
        assert_eq!(lean.matches("Utmost.Cell.symmetryOfTables").count(), 3);
        let cut = chunks(&filed, &vec![1; filed.len()], 6561, 64, u64::MAX, 1024);
        assert_eq!(lean.matches("Utmost.Cell.Chunk.check dsyms (Utmost.Cell.noFamily 2 2) proved ").count(), cut.len());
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
        assert!(lean.contains(&format!("def chunk{} : Utmost.Cell.Chunk := ⟨6561, [", cut.len() - 1)));
        // The champion `1RB1LB_1LA---` is filed under the least machine of
        // its orbit, which is another table.
        let bb2 = Table::from_machine(&crate::Machine::parse_standard("1RB1LB_1LA---").unwrap()).unwrap();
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
            Layout { file_chunks: 3, ..layout },
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        let count = cut.len().div_ceil(3);
        assert_eq!(parts.len(), count + 2);
        assert_eq!(parts[0].name, "Decidability.M2N2.Table.Syms");
        assert_eq!(parts[count + 1].name, "Decidability.M2N2.Table");
        let all: String = parts.iter().map(|p| p.text.as_str()).collect();
        for needle in [
            "def syms ",
            "def dsyms ",
            "theorem dsyms_ok ",
            "def proved ",
            "theorem proved_ok ",
            "def chunks ",
            "theorem covered ",
            "theorem upTo_chunks ",
        ] {
            assert_eq!(all.matches(needle).count(), 1, "{needle}");
        }
        for i in 0..cut.len() {
            assert_eq!(all.matches(&format!("def chunk{i} : ")).count(), 1);
            assert_eq!(all.matches(&format!("theorem chunk{i}_check :\n")).count(), 1);
        }
        assert_eq!(all.matches("Utmost.Mitm.ofTables").count(), 625);
        for (k, part) in parts[1..=count].iter().enumerate() {
            assert_eq!(part.name, format!("Decidability.M2N2.Table.Part{k}"));
            assert!(part.text.starts_with("import Decidability.M2N2.Table.Syms\n"));
            assert!(parts[count + 1].text.contains(&format!("import {}\n", part.name)));
        }

        // A machine with a theorem of its own is filed in `proved` under its
        // code, with the module of the theorem imported, and takes no
        // certificate.
        let own = entries[7].table;
        let spec = own.to_machine().format_standard();
        let p = Proved::parse_line(2, 2, &format!("{spec}\tOwn.decide\tOwn.decided\tOwn.Module")).unwrap();
        assert!(p.table == own);
        assert!(Proved::parse_line(2, 3, &format!("{spec}\tOwn.decide\tOwn.decided\tOwn.Module")).is_err());
        assert!(Proved::parse_line(2, 2, &format!("{spec}\tOwn.decide\tOwn.decided")).is_err());
        assert!(Proved::parse_line(2, 2, &format!("{spec}\tOwn.decide\tOwn.decided\tnot a module")).is_err());
        let applied = Proved::parse_line(2, 2, &format!("{spec}\tOwn.decide 3\tOwn.decided 3\tOwn.Module")).unwrap();
        assert_eq!((applied.decider.as_str(), applied.theorem.as_str()), ("(Own.decide 3)", "(Own.decided 3)"));
        let cover = Cover { proved: vec![p], ..Cover::none(2, 2) };
        entries.retain(|e| e.table != own);
        let with = &emit_lean(2, 2, &entries, &cover, layout, "Decidability.M2N2.Table", "utmost rank 2 2 --lean X")[0].text;
        assert!(with.starts_with("import Utmost.Cell\nimport Own.Module\n"));
        assert!(with.contains(&format!("\n  ({}, Own.decide) -- {spec}\n]\n", own.index())));
        assert!(with.contains("theorem proved_ok : Utmost.Cell.Proved proved :=\n  .cons Own.decided (by decide +kernel) <|\n  .nil\n"));
        assert_eq!(with.matches("Utmost.Mitm.ofTables").count(), 624);
        // The machine keeps its place in the layout, so every other chunk is
        // what it was, and the same holds for a machine with nothing yet.
        let chunk_defs = |text: &str| -> Vec<String> {
            text.lines().filter(|l| l.starts_with("def chunk")).map(str::to_string).collect()
        };
        assert_eq!(chunk_defs(with), chunk_defs(lean));
        assert!(with.contains(&format!("Without one: `{spec}` (a theorem). -/")));
        let cover = Cover { missing: vec![own], ..Cover::none(2, 2) };
        let without = &emit_lean(2, 2, &entries, &cover, layout, "Decidability.M2N2.Table", "utmost rank 2 2 --lean X")[0].text;
        assert_eq!(chunk_defs(without), chunk_defs(lean));
        assert!(without.contains(&format!("Without one: `{spec}` (nothing yet). -/")));
        assert!(without.contains("1 machines have neither a certificate nor a theorem"));
    }
}
