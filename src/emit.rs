//! Direct Lean 4 literal emitter targeting `Utmost.TM`.

use std::fmt::Write;

use crate::tm::{Action, Dir, Machine};

/// Emit a Lean 4 definition `def <name> : Utmost.TM <m> <n>` pinned to its
/// canonical standard-format string.
pub fn emit_lean(machine: &Machine, name: &str) -> String {
    let m = machine.states;
    let n = machine.symbols;
    let std_str = machine.format_standard();

    let mut out = String::new();
    let _ = writeln!(out, "/-- Standard-format TM ({m}, {n}): `{std_str}` -/");
    let _ = writeln!(out, "def {name} : Utmost.TM {m} {n} where");
    let _ = writeln!(out, "  trans q s := match q.val, s.val with");
    for q in 0..m {
        for s in 0..n {
            let rhs = match machine.trans(q, s) {
                Action::Halt => ".halt".to_string(),
                Action::Step { write, dir, next } => {
                    let d = match dir {
                        Dir::Left => ".L",
                        Dir::Right => ".R",
                    };
                    format!(".step ⟨{write}, by omega⟩ {d} ⟨{next}, by omega⟩")
                }
            };
            let _ = writeln!(out, "  | {q}, {s} => {rhs}");
        }
    }
    let _ = writeln!(out, "  | _, _ => .halt");
    out
}
