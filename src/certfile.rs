//! Certificates kept in a file.
//!
//! `utmost rank` finds a closed set and a rank by its own search. Some
//! machines get theirs another way: a side automaton chosen by hand from what
//! the machine does, with the search run over it. A certificate file holds
//! such results in full, so that a class table can take them without running
//! any search again. The certificate is the only thing trusted: [`read`]
//! checks every entry with [`Mitm::check`] and [`rank::check`], which mirror
//! the Lean checkers, and refuses the file if one fails.
//!
//! The format is lines of words. An entry is
//!
//! ```text
//! machine <SPEC>
//! how <anything: where the certificate came from>
//! sides <KL> <KR>
//! left <KL·n successors: state 0 on symbols 0, 1, …, then state 1, …>
//! right <KR·n successors likewise>
//! marked <HEX>
//! level <D> <BITS> <L0> <R0> <AL> <AR> <W>
//! end
//! ```
//!
//! with one `level` line per level of the rank, in order. `marked` is the
//! marked set as one number, bit `((a·m + q)·n + s)·KR + b` for the class
//! (left state `a`, machine state `q`, head symbol `s`, right state `b`):
//! the number `Utmost.Mitm.ofTables` takes. A level's five tables are each one
//! number of `BITS`-bit fields, field `i` at bit `i·BITS`, in the index order
//! of [`Level`]: the numbers `Utmost.Level.ofPacked` takes. Numbers are
//! hexadecimal with a `0x` prefix. Blank lines and lines starting with `#` are
//! skipped.

use crate::cell::Entry;
use crate::enumerate::Table;
use crate::rank::{self, Level};
use crate::regular::Mitm;
use crate::Machine;

/// `fields` packed as `bits`-bit fields, field `i` at bit `i * bits`, as a
/// hexadecimal number.
fn pack(fields: &[u32], bits: usize) -> String {
    let mut nibbles = vec![0u8; (fields.len() * bits).div_ceil(4).max(1)];
    for (i, &v) in fields.iter().enumerate() {
        assert!(bits == 32 || v >> bits == 0, "field does not fit");
        for t in 0..bits {
            if v >> t & 1 == 1 {
                let at = i * bits + t;
                nibbles[at / 4] |= 1 << (at % 4);
            }
        }
    }
    while nibbles.len() > 1 && *nibbles.last().unwrap() == 0 {
        nibbles.pop();
    }
    let mut s = String::from("0x");
    s.extend(nibbles.iter().rev().map(|&x| char::from_digit(x as u32, 16).unwrap()));
    s
}

/// The bits of a hexadecimal number, least significant first.
fn bits_of(hex: &str) -> Result<Vec<bool>, String> {
    let digits = hex.strip_prefix("0x").ok_or_else(|| format!("'{hex}' is not a 0x number"))?;
    let mut out = Vec::with_capacity(digits.len() * 4);
    for c in digits.chars().rev() {
        let v = c.to_digit(16).ok_or_else(|| format!("'{hex}' is not a 0x number"))?;
        out.extend((0..4).map(|t| v >> t & 1 == 1));
    }
    Ok(out)
}

/// `count` fields of `bits` bits each out of a hexadecimal number; an error
/// if the number has a bit beyond them.
fn unpack(hex: &str, bits: usize, count: usize) -> Result<Vec<u32>, String> {
    if bits == 0 || bits > 32 {
        return Err(format!("{bits} bits a field is out of range"));
    }
    let all = bits_of(hex)?;
    if all.iter().skip(count * bits).any(|&b| b) {
        return Err(format!("'{hex}' has more than {count} fields of {bits} bits"));
    }
    Ok((0..count)
        .map(|i| (0..bits).fold(0u32, |v, t| v | (all.get(i * bits + t).copied().unwrap_or(false) as u32) << t))
        .collect())
}

/// One entry as text, ending in a line `end`. `how` says where the
/// certificate came from and is kept on one line.
pub fn format(entry: &Entry, how: &str) -> String {
    let c = &entry.cert;
    let list = |v: &[u32]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    let marks: Vec<u32> = c.nonhalt.iter().map(|&b| b as u32).collect();
    let mut out = format!(
        "machine {}\nhow {}\nsides {} {}\nleft {}\nright {}\nmarked {}\n",
        entry.table.to_machine().format_standard(),
        how.replace('\n', " "),
        c.kl,
        c.kr,
        list(&c.dl),
        list(&c.dr),
        pack(&marks, 1)
    );
    for l in &entry.levels {
        let bits = (32 - l.max_entry().leading_zeros()).max(1) as usize;
        out.push_str(&format!(
            "level {} {} {} {} {} {} {}\n",
            l.d,
            bits,
            pack(&l.l0, bits),
            pack(&l.r0, bits),
            pack(&l.al, bits),
            pack(&l.ar, bits),
            pack(&l.w, bits)
        ));
    }
    out.push_str("end\n");
    out
}

/// The entries of a certificate file with their `how` lines, in file order.
/// Sizes are checked here; whether a certificate is one is for [`read`].
pub fn parse(text: &str) -> Result<Vec<(Entry, String)>, String> {
    let mut out = Vec::new();
    let mut lines = text.lines().enumerate().filter(|(_, l)| !l.trim().is_empty() && !l.trim_start().starts_with('#'));
    while let Some((at, line)) = lines.next() {
        let at = at + 1;
        let spec = line.strip_prefix("machine ").ok_or_else(|| format!("line {at}: expected 'machine <SPEC>'"))?.trim();
        let machine = Machine::parse_standard(spec).map_err(|e| format!("line {at}: {spec}: {e}"))?;
        let table = Table::from_machine(&machine).ok_or_else(|| format!("line {at}: {spec}: too large"))?;
        let (m, n) = (table.m as usize, table.n as usize);
        let mut how = String::new();
        let (mut kl, mut kr) = (0usize, 0usize);
        let (mut dl, mut dr): (Option<Vec<u32>>, Option<Vec<u32>>) = (None, None);
        let mut nonhalt: Option<Vec<bool>> = None;
        let mut levels: Vec<Level> = Vec::new();
        let mut ended = false;
        for (at, line) in lines.by_ref() {
            let at = at + 1;
            let bad = |what: &str| format!("line {at} ({spec}): {what}");
            let (key, rest) = line.trim().split_once(' ').unwrap_or((line.trim(), ""));
            let numbers = |rest: &str, count: usize| -> Result<Vec<u32>, String> {
                let v: Result<Vec<u32>, _> = rest.split_whitespace().map(|w| w.parse::<u32>()).collect();
                v.ok().filter(|v| v.len() == count).ok_or_else(|| bad(&format!("expected {count} numbers")))
            };
            match key {
                "how" => how = rest.to_string(),
                "sides" => {
                    let v = numbers(rest, 2)?;
                    (kl, kr) = (v[0] as usize, v[1] as usize);
                    if kl == 0 || kr == 0 {
                        return Err(bad("a side has no state"));
                    }
                }
                "left" | "right" | "marked" | "level" if kl == 0 => return Err(bad("'sides' has to come first")),
                "left" => dl = Some(numbers(rest, kl * n)?),
                "right" => dr = Some(numbers(rest, kr * n)?),
                "marked" => {
                    let classes = kl * m * n * kr;
                    let bits = bits_of(rest.trim()).map_err(|e| bad(&e))?;
                    if bits.iter().skip(classes).any(|&b| b) {
                        return Err(bad("a class beyond the last is marked"));
                    }
                    nonhalt = Some((0..classes).map(|i| bits.get(i).copied().unwrap_or(false)).collect());
                }
                "level" => {
                    let words: Vec<&str> = rest.split_whitespace().collect();
                    if words.len() != 7 {
                        return Err(bad("expected 'level D BITS L0 R0 AL AR W'"));
                    }
                    let d: usize = words[0].parse().ok().filter(|&d| (1..=16).contains(&d)).ok_or_else(|| bad("bad dimension"))?;
                    let bits: usize = words[1].parse().map_err(|_| bad("bad field width"))?;
                    let get = |word: &str, count: usize| unpack(word, bits, count).map_err(|e| bad(&e));
                    levels.push(Level {
                        d,
                        l0: get(words[2], d)?,
                        r0: get(words[3], d)?,
                        al: get(words[4], kl * n * d * d)?,
                        ar: get(words[5], kr * n * d * d)?,
                        w: get(words[6], kl * m * n * kr * d * d)?,
                    });
                }
                "end" => {
                    ended = true;
                    break;
                }
                _ => return Err(bad(&format!("unknown line '{key}'"))),
            }
        }
        if !ended {
            return Err(format!("{spec}: entry has no 'end'"));
        }
        let missing = |what: &str| format!("{spec}: entry has no '{what}'");
        let (dl, dr) = (dl.ok_or_else(|| missing("left"))?, dr.ok_or_else(|| missing("right"))?);
        let nonhalt = nonhalt.ok_or_else(|| missing("marked"))?;
        out.push((Entry { table, cert: Mitm { m, n, kl, kr, dl, dr, nonhalt }, levels }, how));
    }
    Ok(out)
}

/// Whether an entry is what it says: its closed set passes [`Mitm::check`]
/// and its rank passes [`rank::check`] over that set.
pub fn holds(entry: &Entry) -> bool {
    entry.cert.check(&entry.table) && rank::check(&entry.cert, &entry.table, &entry.levels)
}

/// The entries of the file at `path`, each checked. An error names the first
/// entry that is not a certificate, or a machine that occurs twice.
pub fn read(path: &str) -> Result<Vec<Entry>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut out: Vec<Entry> = Vec::new();
    for (entry, _) in parse(&text).map_err(|e| format!("{path}: {e}"))? {
        let spec = entry.table.to_machine().format_standard();
        if !holds(&entry) {
            return Err(format!("{path}: the certificate for {spec} fails its check"));
        }
        if out.iter().any(|e| e.table == entry.table) {
            return Err(format!("{path}: {spec} occurs twice"));
        }
        out.push(entry);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decide;
    use crate::regular::Side;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    /// A certificate found by the search comes back from its text unchanged
    /// and still passes both checks; damaging the rank or the marking is
    /// caught by `holds`.
    #[test]
    fn a_certificate_survives_the_file() {
        // The six slow (2, 3) machines' first: levels with entries up to 2.
        let t = table("---0LA1RB_2RB1LA0LB");
        let cert = decide::alternation(&t, true, 256, 6)
            .into_iter()
            .find(|c| decide::settles(&t, c, 5, 20_000))
            .expect("a closed set");
        let found = rank::search(&cert, &t, &rank::Effort::default());
        assert!(found.complete());
        let entry = Entry { table: t, cert, levels: found.levels };
        let text = format(&entry, "test") + "\n# a comment\n" + &format(&entry, "again");
        let back = parse(&text).unwrap();
        assert_eq!(back.len(), 2);
        assert_eq!(back[0].1, "test");
        assert_eq!(back[0].0.table, entry.table);
        assert_eq!(back[0].0.cert, entry.cert);
        assert_eq!(back[0].0.levels, entry.levels);
        assert!(holds(&back[0].0));

        let mut broken = parse(&text).unwrap().remove(0).0;
        broken.levels.pop();
        assert!(!holds(&broken));
        let mut broken = parse(&text).unwrap().remove(0).0;
        let free = broken.cert.nonhalt.iter().position(|&b| !b).unwrap();
        broken.cert.nonhalt[free] = true;
        assert!(!holds(&broken));
    }

    /// Fields of every width come back from their number, a number with a
    /// bit too many or no prefix is refused, and a certificate with nothing
    /// marked is written and read as such.
    #[test]
    fn packing_round_trips() {
        for bits in [1usize, 2, 3, 5, 32] {
            let top = if bits == 32 { u32::MAX } else { (1u32 << bits) - 1 };
            let fields = vec![0, top, 1, top / 2, 0, 0, top];
            assert_eq!(unpack(&pack(&fields, bits), bits, fields.len()).unwrap(), fields);
        }
        assert!(unpack("0x10", 2, 2).is_err());
        assert!(unpack("12", 2, 2).is_err());
        let empty = Mitm::over(2, 3, Side::window(3, 0), Side::window(3, 0));
        let text = format(&Entry { table: table("---1LB1RB_0LA2RB1LA"), cert: empty, levels: Vec::new() }, "");
        assert!(text.contains("marked 0x0\n"));
        assert_eq!(parse(&text).unwrap()[0].0.cert.marked(), 0);
    }
}
