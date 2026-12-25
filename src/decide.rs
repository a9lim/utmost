//! Splitting a machine's configurations for a decider.
//!
//! A decider for one machine needs a set `N` of configurations that never
//! halt and a reason why a run from outside `N` cannot go on for ever without
//! entering it. With both, the decider is simulation: run until the machine
//! halts or the configuration is in `N`.
//!
//! `N` is the marked set of a [`Mitm`], so it is closed and regular. It does
//! not have to be every configuration that never halts, which matters because
//! that set is not always regular; it only has to absorb every run that never
//! halts. [`fate`] follows one run to a halt or into `N`, [`audit`] does so
//! for every start configuration up to a span, and [`find_split`] looks for
//! the smallest learned certificate that leaves no run undecided in the audit.
//! None of this proves the runs outside `N` end; that is the job of a rank
//! that falls at every step outside `N`.

use crate::enumerate::Table;
use crate::regular::Mitm;
use crate::survey::{Surveyor, MAX_SPAN};
use crate::tm::{Action, Dir};

impl Mitm {
    /// Whether the unmarked classes are closed under the step relation: from
    /// an unmarked class that does not halt at once, every class the step can
    /// lead to, whatever cell comes into view, is unmarked. Then no run enters
    /// the marked set from outside, and every configuration outside has to
    /// halt.
    pub fn complement_closed(&self, table: &Table) -> bool {
        let (m, n, kl, kr) = (self.m, self.n, self.kl, self.kr);
        let at = |a: usize, q: usize, s: usize, b: usize| self.nonhalt[((a * m + q) * n + s) * kr + b];
        for q in 0..m {
            for s in 0..n {
                let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[q * n + s])
                else {
                    continue;
                };
                let (w, q2) = (write as usize, next as usize);
                match dir {
                    Dir::Right => {
                        for a in 0..kl {
                            let a2 = self.dl[a * n + w] as usize;
                            for b2 in 0..kr {
                                for x in 0..n {
                                    let b = self.dr[b2 * n + x] as usize;
                                    if !at(a, q, s, b) && at(a2, q2, x, b2) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    Dir::Left => {
                        for b in 0..kr {
                            let b2 = self.dr[b * n + w] as usize;
                            for a2 in 0..kl {
                                for x in 0..n {
                                    let a = self.dl[a2 * n + x] as usize;
                                    if !at(a, q, s, b) && at(a2, q2, x, b2) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        true
    }
}

/// How a run ends relative to a certificate's marked set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fate {
    /// Halted after this many steps, the halting step included.
    Halt(u32),
    /// Entered the marked set after this many steps; `0` if it started there.
    Absorbed(u32),
    /// Neither within the step cap.
    Unresolved,
}

/// Follow `table` from one start configuration until it halts, enters the
/// marked set of `c`, or has taken `max_steps` steps.
///
/// The two half-tapes are stacks with the cell next to the head on top, and
/// beside each cell sits the automaton state of the half-tape from the far end
/// up to that cell, so the class of a configuration is read off the two tops.
pub fn fate(table: &Table, c: &Mitm, state: usize, cells: &[u8], head: usize, max_steps: u32) -> Fate {
    let (m, n, kr) = (c.m, c.n, c.kr);
    let mut left: Vec<(u8, u32)> = Vec::with_capacity(cells.len() + 64);
    let mut right: Vec<(u8, u32)> = Vec::with_capacity(cells.len() + 64);
    let mut a = 0u32;
    for &x in &cells[..head] {
        a = c.dl[a as usize * n + x as usize];
        left.push((x, a));
    }
    let mut b = 0u32;
    for &x in cells[head + 1..].iter().rev() {
        b = c.dr[b as usize * n + x as usize];
        right.push((x, b));
    }
    let (mut q, mut s) = (state, cells[head] as usize);
    for step in 0..=max_steps {
        let a = left.last().map_or(0, |&(_, a)| a) as usize;
        let b = right.last().map_or(0, |&(_, b)| b) as usize;
        if c.nonhalt[((a * m + q) * n + s) * kr + b] {
            return Fate::Absorbed(step);
        }
        let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[q * n + s]) else {
            return Fate::Halt(step + 1);
        };
        if step == max_steps {
            break;
        }
        match dir {
            Dir::Right => {
                left.push((write, c.dl[a * n + write as usize]));
                s = right.pop().map_or(0, |(x, _)| x as usize);
            }
            Dir::Left => {
                right.push((write, c.dr[b * n + write as usize]));
                s = left.pop().map_or(0, |(x, _)| x as usize);
            }
        }
        q = next as usize;
    }
    Fate::Unresolved
}

/// The fates of every start configuration up to a span.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Audit {
    pub configs: u64,
    /// Started in the marked set.
    pub marked: u64,
    /// Started outside it and halted.
    pub halted: u64,
    /// Started outside it and entered it later.
    pub absorbed: u64,
    /// Started outside it and did neither within the step cap.
    pub unresolved: u64,
    /// Slowest halt from outside the marked set.
    pub max_halt: u32,
    /// Longest run from outside the marked set into it.
    pub max_absorb: u32,
}

impl Audit {
    /// Every run halted or entered the marked set.
    pub fn settled(&self) -> bool {
        self.unresolved == 0
    }
}

/// Call `f(state, cells, head)` for every start configuration of span
/// `1..=max_span`: the cells are exactly the hull of the head and the
/// non-blank cells.
pub fn for_each_start(m: usize, n: usize, max_span: usize, mut f: impl FnMut(usize, &[u8], usize)) {
    assert!(max_span >= 1 && max_span <= MAX_SPAN);
    let mut cells = [0u8; MAX_SPAN];
    for span in 1..=max_span {
        for code in 0..(n as u64).pow(span as u32) {
            let mut c = code;
            for cell in cells.iter_mut().take(span) {
                *cell = (c % n as u64) as u8;
                c /= n as u64;
            }
            for head in 0..span {
                let left_ok = head == 0 || cells[0] != 0;
                let right_ok = head == span - 1 || cells[span - 1] != 0;
                if left_ok && right_ok {
                    for state in 0..m {
                        f(state, &cells[..span], head);
                    }
                }
            }
        }
    }
}

/// Follow every start configuration of span at most `max_span` to its fate.
pub fn audit(table: &Table, c: &Mitm, max_span: usize, max_steps: u32) -> Audit {
    let mut out = Audit::default();
    for_each_start(table.m as usize, table.n as usize, max_span, |state, cells, head| {
        out.configs += 1;
        match fate(table, c, state, cells, head, max_steps) {
            Fate::Absorbed(0) => out.marked += 1,
            Fate::Absorbed(steps) => {
                out.absorbed += 1;
                out.max_absorb = out.max_absorb.max(steps);
            }
            Fate::Halt(steps) => {
                out.halted += 1;
                out.max_halt = out.max_halt.max(steps);
            }
            Fate::Unresolved => out.unresolved += 1,
        }
    });
    out
}

/// A certificate whose audit is settled, and how it was found.
#[derive(Clone, Debug)]
pub struct Split {
    pub cert: Mitm,
    pub audit: Audit,
    /// Experiment length of the learned side.
    pub experiments: usize,
    /// Whether the learned side is the left one.
    pub left: bool,
}

/// One candidate certificate: a side learned from halting behaviour with
/// experiments of the given length, the other side derived from it.
fn candidate(
    surveyor: &mut Surveyor,
    table: &Table,
    left: bool,
    experiments: usize,
    max_states: usize,
) -> Result<Mitm, String> {
    let side = surveyor
        .learn_side(table, left, experiments)
        .ok_or("learning gave up")?;
    let cert = if left {
        Mitm::from_left(table, &side, max_states)
    } else {
        Mitm::from_right(table, &side, max_states)
    };
    cert.ok_or(format!("learned {} states, derived side too large", side.k))
}

/// Look for a certificate that leaves no start configuration up to `max_span`
/// undecided within `max_steps`: for experiment lengths `1..=max_experiments`
/// and both orientations, learn one side with `surveyor` as the halting oracle
/// and derive the other. The first experiment length with a success wins, and
/// of two orientations the one with fewer classes.
pub fn find_split(
    surveyor: &mut Surveyor,
    table: &Table,
    max_experiments: usize,
    max_states: usize,
    max_span: usize,
    max_steps: u32,
) -> Option<Split> {
    for experiments in 1..=max_experiments {
        let mut best: Option<Split> = None;
        for left in [true, false] {
            let Ok(cert) = candidate(surveyor, table, left, experiments, max_states) else {
                continue;
            };
            let a = audit(table, &cert, max_span, max_steps);
            let smaller = best
                .as_ref()
                .is_none_or(|b| cert.nonhalt.len() < b.cert.nonhalt.len());
            if a.settled() && smaller {
                best = Some(Split {
                    cert,
                    audit: a,
                    experiments,
                    left,
                });
            }
        }
        if best.is_some() {
            return best;
        }
    }
    None
}

/// One line per candidate of [`find_split`], saying how far it got.
pub fn trace_split(
    surveyor: &mut Surveyor,
    table: &Table,
    max_experiments: usize,
    max_states: usize,
    max_span: usize,
    max_steps: u32,
) -> Vec<String> {
    let mut out = Vec::new();
    for experiments in 1..=max_experiments {
        for left in [true, false] {
            let name = format!("experiments={experiments} {}", if left { "left" } else { "right" });
            match candidate(surveyor, table, left, experiments, max_states) {
                Err(why) => out.push(format!("{name}: {why}")),
                Ok(cert) => {
                    let a = audit(table, &cert, max_span, max_steps);
                    out.push(format!(
                        "{name}: {}x{} marked_classes={} complement_closed={} halted={} absorbed={} unresolved={} max_halt={} max_absorb={}",
                        cert.kl,
                        cert.kr,
                        cert.marked(),
                        cert.complement_closed(table),
                        a.halted,
                        a.absorbed,
                        a.unresolved,
                        a.max_halt,
                        a.max_absorb
                    ));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::regular::Side;
    use crate::survey::Verdict;
    use crate::Machine;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    /// With nothing marked, a fate is a plain run: halting step counts agree
    /// with the survey's simulator on every small start configuration.
    #[test]
    fn fates_agree_with_the_survey_on_halting() {
        for spec in ["1LA0RA1LB_2RA0RB---", "1RB1LB_1LA---", "1LB---_1RC0LB_1RB1RA"] {
            let t = table(spec);
            let empty = Mitm::over(t.m as usize, t.n as usize, Side::window(t.n as usize, 0), Side::window(t.n as usize, 0));
            let mut surveyor = Surveyor::new(t.n, 3000);
            let mut halts = 0;
            for_each_start(t.m as usize, t.n as usize, 5, |state, cells, head| {
                let want = surveyor.classify(&t, state as u8, cells, head);
                let got = fate(&t, &empty, state, cells, head, 3000);
                match want {
                    Verdict::Halt(steps) => {
                        halts += 1;
                        assert_eq!(got, Fate::Halt(steps), "{spec} {state} {cells:?} {head}");
                    }
                    _ => assert_eq!(got, Fate::Unresolved, "{spec} {state} {cells:?} {head}"),
                }
            });
            assert!(halts > 0 || spec.starts_with("1LB---"), "{spec}");
        }
    }

    /// A fate into the marked set agrees with membership recomputed from
    /// scratch along the run.
    #[test]
    fn absorption_agrees_with_membership() {
        let t = table("1LA0RA1LB_2RA0RB---");
        let side = Surveyor::new(3, 4000).learn_side(&t, false, 1).unwrap();
        let c = Mitm::from_right(&t, &side, 256).unwrap();
        assert!(c.check(&t) && c.marked() > 0);
        let (mut absorbed, mut late) = (0, 0);
        for_each_start(2, 3, 5, |state, cells, head| {
            let got = fate(&t, &c, state, cells, head, 4000);
            assert_eq!(got == Fate::Absorbed(0), c.contains(state, cells, head));
            if let Fate::Absorbed(steps) = got {
                absorbed += 1;
                late += (steps > 0) as u32;
                // Replay on an explicit tape and test membership at the end.
                let mut tape = vec![0u8; 9000];
                let origin = 4500;
                tape[origin..origin + cells.len()].copy_from_slice(cells);
                let (mut q, mut pos) = (state, origin + head);
                for _ in 0..steps {
                    let Action::Step { write, dir, next } = Table::decode(t.m, t.cells[q * 3 + tape[pos] as usize])
                    else {
                        panic!("halted before absorption");
                    };
                    tape[pos] = write;
                    pos = if dir == Dir::Right { pos + 1 } else { pos - 1 };
                    q = next as usize;
                }
                let lo = tape.iter().position(|&x| x != 0).map_or(pos, |i| i.min(pos));
                let hi = tape.iter().rposition(|&x| x != 0).map_or(pos, |i| i.max(pos));
                assert!(c.contains(q, &tape[lo..=hi], pos - lo));
            }
        });
        assert!(absorbed > 0 && late > 0);
    }

    /// Exponential halters and bouncers get a certificate that passes the
    /// check and leaves no small start configuration undecided.
    #[test]
    fn learned_sides_split_small_configurations() {
        for spec in [
            "1LA0RA1LB_2RA0RB---",
            "1LA1RB---_1LB2LA0RB",
            "1LB1RB---_2RA0LB1LB",
            "1LB---_1RC0LB_1RB1RA",
        ] {
            let t = table(spec);
            let mut surveyor = Surveyor::new(t.n, 20_000).with_max_states(40);
            let s = find_split(&mut surveyor, &t, 4, 256, 5, 20_000).unwrap_or_else(|| panic!("{spec}"));
            assert!(s.cert.check(&t), "{spec}");
            assert!(s.audit.settled() && s.audit.marked > 0, "{spec}: {:?}", s.audit);
        }
    }

    /// A certificate with nothing marked has a closed complement, and marking
    /// one class of a machine that always halts breaks the check instead.
    #[test]
    fn complement_closed_on_trivial_markings() {
        let t = table("1RB---_1LA---");
        let mut c = Mitm::over(2, 2, Side::window(2, 1), Side::window(2, 1));
        assert!(c.complement_closed(&t));
        c.nonhalt.fill(true);
        assert!(c.complement_closed(&t) && !c.check(&t));
    }

    #[test]
    fn start_enumeration_matches_the_survey_count() {
        let mut count = 0u64;
        for_each_start(1, 2, 3, |_, _, _| count += 1);
        assert_eq!(count, 16);
    }
}
