//! The certificate table of a whole class, in the form `lean/Utmost/Cell.lean`
//! checks.
//!
//! The Lean side numbers a machine by reading its table as a number in base
//! `2·m·n + 1` ([`Table::index`]) and asks of every code of the class that the
//! machine has no halting transition, or that some symmetry takes it to a
//! smaller code, or that the table holds a closed set and a rank for it. With
//! the whole symmetry group the third case is exactly the orbit
//! representatives [`crate::enumerate::Enumerator`] lists, so a table is one
//! [`Entry`] per representative with a halting transition, in code order.
//!
//! The kernel does the checking by evaluation, one theorem per range of
//! codes, so the table is cut into [`chunks`] that bound both the rows and the
//! certificates one theorem has to get through. Lean checks the theorems of
//! one module one after another and Lake builds modules in parallel, so a
//! [`Layout`] can also spread the chunks over part modules.

use std::fmt::Write;
use std::ops::Range;

use crate::enumerate::{symmetries, Table};
use crate::rank::{self, Level};
use crate::regular::Mitm;

/// One row of a class table: a machine, and the closed set and rank that
/// decide it.
pub struct Entry {
    pub table: Table,
    pub cert: Mitm,
    pub levels: Vec<Level>,
}

/// The number of machine codes of a class, `(2·m·n + 1) ^ (m·n)`.
pub fn code_count(m: u8, n: u8) -> u128 {
    (Table::radix(m, n) as u128).pow(m as u32 * n as u32)
}

/// Cut the codes `0 .. total` into consecutive chunks of at most `max_rows`
/// codes holding at most `max_certs` of the sorted `codes` each. Returns each
/// chunk's end (one past its last code) and the range of `codes` it holds.
pub fn chunks(codes: &[u128], total: u128, max_certs: usize, max_rows: u128) -> Vec<(u128, Range<usize>)> {
    assert!(max_certs >= 1 && max_rows >= 1);
    assert!(codes.windows(2).all(|w| w[0] < w[1]), "codes are not strictly increasing");
    assert!(codes.last().is_none_or(|&c| c < total), "a code is outside the class");
    let mut out = Vec::new();
    let (mut lo, mut first) = (0u128, 0usize);
    for (i, &code) in codes.iter().enumerate() {
        while code - lo >= max_rows {
            lo += max_rows;
            out.push((lo, first..i));
            first = i;
        }
        if i + 1 - first == max_certs {
            lo = code + 1;
            out.push((lo, first..i + 1));
            first = i + 1;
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

/// How a table is laid out in Lean: at most `max_certs` certificates and
/// `max_rows` codes per chunk, and `file_chunks` chunks per part module, or
/// everything in one module if `file_chunks` is `0`.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    pub max_certs: usize,
    pub max_rows: u128,
    pub file_chunks: usize,
}

/// One emitted Lean module: its dotted name and its text.
pub struct Module {
    pub name: String,
    pub text: String,
}

/// Emit the Lean of the table of the class `(m, n)` and the kernel checks of
/// its rows: `syms`, one `chunk<i>` and `chunk<i>_check` per chunk, `chunks`,
/// and the two facts `Utmost.Cell.decidedBy_of_covered` asks for, `covered`
/// and `upTo_chunks`, all in the namespace `module`.
///
/// With `layout.file_chunks == 0` that is the one module `module`. Otherwise
/// the symmetries go to `<module>.Syms`, the chunks to `<module>.Part<k>`,
/// and `module` imports the parts and holds the rest; it comes last.
/// `entries` are the orbit representatives with a halting transition, and
/// `command` is quoted in the headers as what produced the files.
pub fn emit_lean(m: u8, n: u8, entries: &[Entry], layout: Layout, module: &str, command: &str) -> Vec<Module> {
    let mut order: Vec<&Entry> = entries.iter().collect();
    order.sort_by_key(|e| e.table.index());
    let codes: Vec<u128> = order.iter().map(|e| e.table.index()).collect();
    let cut = chunks(&codes, code_count(m, n), layout.max_certs, layout.max_rows);

    let header = |imports: &[String], title: &str, body: &str| {
        let imports: String = imports.iter().map(|i| format!("import {i}\n")).collect();
        format!(
            "{imports}\n/-!\n# {title}\n\nEmitted by `{command}`. Do not edit by hand.\n{body}-/\n\nnamespace {module}\n"
        )
    };
    let footer = format!("\nend {module}\n");
    let about = format!(
        "\n`syms` is the symmetry group of the class without the identity. The chunks\n\
         hold one certificate, a closed set and a rank, for each machine that needs\n\
         one: the least machine of every symmetry orbit with a halting transition,\n\
         {} in all, filed under its code (`Utmost.TM.code`). A chunk covers a range\n\
         of codes, and its `_check` theorem is the kernel evaluating\n\
         `Utmost.Cell.rowOK` on every code of the range.\n",
        order.len()
    );
    let syms = format!(
        "\n/-- The symmetries of the class other than the identity. -/\n{}",
        lean_symmetries(m, n)
    );

    let mut chunk_texts: Vec<String> = Vec::with_capacity(cut.len());
    let mut lo = 0u128;
    for (i, (hi, range)) in cut.iter().enumerate() {
        let mut text = format!(
            "\n/-- Codes {lo} to {}, {} certificates. -/\ndef chunk{i} : Utmost.Cell.Chunk := ⟨{hi}, [",
            hi - 1,
            range.len()
        );
        for (j, e) in order[range.clone()].iter().enumerate() {
            let _ = write!(
                text,
                "\n  ({}, ⟨{}, [{}]⟩){} -- {}",
                e.table.index(),
                e.cert.lean_term(" "),
                rank::lean_levels(&e.cert, &e.levels).join(", "),
                if j + 1 < range.len() { "," } else { "" },
                e.table.to_machine().format_standard()
            );
        }
        let _ = write!(
            text,
            "{}]⟩\n\n\
             theorem chunk{i}_check : Utmost.Cell.Chunk.check syms {lo} chunk{i} = true := by decide +kernel\n",
            if range.is_empty() { "" } else { "\n" }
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
    assembly.push_str("theorem covered : Utmost.Cell.Covered syms 0 chunks :=\n");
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
        let text = format!(
            "{}{syms}{}{assembly}{footer}",
            header(&["Utmost.Cell".to_string()], &title, &about),
            chunk_texts.concat()
        );
        return vec![Module { name: module.to_string(), text }];
    }
    let mut out = vec![Module {
        name: format!("{module}.Syms"),
        text: format!(
            "{}{syms}{footer}",
            header(&["Utmost.Cell".to_string()], &format!("Symmetries of the class ({m}, {n})"), "")
        ),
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
        for (max_certs, max_rows) in [(1usize, 1u128), (3, 10), (4, 1000), (100, 7), (100, 100), (2, 50)] {
            let cut = chunks(&codes, 100, max_certs, max_rows);
            let (mut lo, mut next) = (0u128, 0usize);
            for (hi, range) in &cut {
                assert!(*hi > lo && hi - lo <= max_rows, "{max_certs} {max_rows}");
                assert_eq!(range.start, next);
                assert!(range.len() <= max_certs);
                assert!(codes[range.clone()].iter().all(|&c| lo <= c && c < *hi));
                (lo, next) = (*hi, range.end);
            }
            assert_eq!((lo, next), (100, codes.len()));
        }
        assert_eq!(chunks(&[], 9, 5, 100), vec![(9, 0..0)]);
        assert_eq!(chunks(&[], 9, 5, 4), vec![(4, 0..0), (8, 0..0), (9, 0..0)]);
    }

    /// The emitted symmetries are the group without the identity, each
    /// permutation followed by its inverse.
    #[test]
    fn symmetries_are_emitted_with_inverses() {
        assert_eq!(lean_symmetries(2, 2).matches("symmetryOfTables").count(), 3);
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

        let layout = Layout { max_certs: 64, max_rows: 1024, file_chunks: 0 };
        let one = emit_lean(2, 2, &entries, layout, "Decidability.M2N2.Table", "utmost rank 2 2 --lean X");
        assert_eq!(one.len(), 1);
        assert_eq!(one[0].name, "Decidability.M2N2.Table");
        let lean = &one[0].text;
        assert_eq!(lean.matches("Utmost.Mitm.ofTables").count(), 625);
        assert_eq!(lean.matches("Utmost.Cell.symmetryOfTables").count(), 3);
        let cut = chunks(&filed, 6561, 64, 1024);
        assert_eq!(lean.matches("_check : ").count(), cut.len());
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
            Layout { file_chunks: 3, ..layout },
            "Decidability.M2N2.Table",
            "utmost rank 2 2 --lean X",
        );
        let count = cut.len().div_ceil(3);
        assert_eq!(parts.len(), count + 2);
        assert_eq!(parts[0].name, "Decidability.M2N2.Table.Syms");
        assert_eq!(parts[count + 1].name, "Decidability.M2N2.Table");
        let all: String = parts.iter().map(|p| p.text.as_str()).collect();
        for needle in ["def syms ", "def chunks ", "theorem covered ", "theorem upTo_chunks "] {
            assert_eq!(all.matches(needle).count(), 1, "{needle}");
        }
        for i in 0..cut.len() {
            assert_eq!(all.matches(&format!("def chunk{i} : ")).count(), 1);
            assert_eq!(all.matches(&format!("theorem chunk{i}_check : ")).count(), 1);
        }
        assert_eq!(all.matches("Utmost.Mitm.ofTables").count(), 625);
        for (k, part) in parts[1..=count].iter().enumerate() {
            assert_eq!(part.name, format!("Decidability.M2N2.Table.Part{k}"));
            assert!(part.text.starts_with("import Decidability.M2N2.Table.Syms\n"));
            assert!(parts[count + 1].text.contains(&format!("import {}\n", part.name)));
        }
    }
}
