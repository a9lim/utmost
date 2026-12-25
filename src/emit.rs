//! Direct Lean 4 literal emitter targeting `Utmost.TM`.

use crate::tm::{Action, Dir, Machine};

#[inline(always)]
fn push_u8(buf: &mut Vec<u8>, v: u8) {
    if v >= 100 {
        buf.push(b'0' + v / 100);
        buf.push(b'0' + (v / 10) % 10);
        buf.push(b'0' + v % 10);
    } else if v >= 10 {
        buf.push(b'0' + v / 10);
        buf.push(b'0' + v % 10);
    } else {
        buf.push(b'0' + v);
    }
}

/// Emit a Lean 4 definition `def <name> : Utmost.TM <m> <n>` pinned to its
/// canonical standard-format string.
pub fn emit_lean(machine: &Machine, name: &str) -> String {
    let m = machine.states;
    let n = machine.symbols;
    let std_str = machine.format_standard();

    let cap = 128 + std_str.len() + name.len() + (m as usize * n as usize) * 56;
    let mut out = Vec::with_capacity(cap);
    out.extend_from_slice(b"/-- Standard-format TM (");
    push_u8(&mut out, m);
    out.extend_from_slice(b", ");
    push_u8(&mut out, n);
    out.extend_from_slice(b"): `");
    out.extend_from_slice(std_str.as_bytes());
    out.extend_from_slice(b"` -/\ndef ");
    out.extend_from_slice(name.as_bytes());
    out.extend_from_slice(b" : Utmost.TM ");
    push_u8(&mut out, m);
    out.push(b' ');
    push_u8(&mut out, n);
    out.extend_from_slice(b" where\n  trans q s := match q.val, s.val with\n");

    let n_usize = n as usize;
    for q in 0..m {
        let row = &machine.table[q as usize * n_usize..(q as usize + 1) * n_usize];
        for (s, &act) in row.iter().enumerate() {
            out.extend_from_slice(b"  | ");
            push_u8(&mut out, q);
            out.extend_from_slice(b", ");
            push_u8(&mut out, s as u8);
            match act {
                Action::Halt => {
                    out.extend_from_slice(b" => .halt\n");
                }
                Action::Step { write, dir, next } => {
                    out.extend_from_slice(b" => .step \xE2\x9F\xA8");
                    push_u8(&mut out, write);
                    out.extend_from_slice(match dir {
                        Dir::Left => b", by omega\xE2\x9F\xA9 .L \xE2\x9F\xA8",
                        Dir::Right => b", by omega\xE2\x9F\xA9 .R \xE2\x9F\xA8",
                    });
                    push_u8(&mut out, next);
                    out.extend_from_slice(b", by omega\xE2\x9F\xA9\n");
                }
            }
        }
    }
    out.extend_from_slice(b"  | _, _ => .halt\n");
    // SAFETY: All static literals and `std_str`/`name` bytes are valid UTF-8.
    unsafe { String::from_utf8_unchecked(out) }
}
