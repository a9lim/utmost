//! Search for a side automaton that certifies one configuration.
//!
//! [`Mitm::from_left`] turns a left automaton into the best certificate that
//! automaton allows. This module looks for the automaton: the smallest one,
//! up to a bound, whose certificate contains a given start configuration. It
//! is the search the bbchallenge "direct" finite-automata-reduction decider
//! runs (recalled, not re-read), with the order of the search changed from
//! "fill the transition table row by row" to "define a transition the start
//! configuration asks for".
//!
//! # The partial construction
//!
//! Take a *partial* left automaton: states `0..k`, some transitions not yet
//! defined, `δ(0, 0) = 0`. The suspect automaton of [`Mitm::from_left`] is the
//! least solution of a set of rules, and each rule that mentions the left
//! automaton mentions one of its transitions:
//!
//! - `(q, s) ↦ (w, R, q')` gives `(a, q) —s→ (δ(a, w), q')`, one rule for each
//!   defined `δ(a, w)`;
//! - `(q, s) ↦ (w, L, q')` gives `(a, q) —s→` wherever `(a', q') —x w→` leads,
//!   one rule for each defined `δ(a', x) = a`.
//!
//! So the rules of a partial automaton are a subset of the rules of any
//! automaton that extends it, and a least solution grows with its rule set:
//!
//! > **Monotonicity.** If the start configuration is suspect under a partial
//! > automaton, it is suspect under every extension of it, whatever the
//! > extension does (more transitions, more states).
//!
//! That is the pruning rule, and the only thing the pruning assumes. It needs
//! the left class of the start to be defined, which holds as soon as the
//! transitions its left half-tape reads are.
//!
//! # Demand
//!
//! The other half is knowing when to stop. Deciding whether the start is
//! suspect only ever consults some of the suspect automaton's entries
//! `t[s][(a, q)]`: those on the path that reads the start's right half-tape,
//! and, for a left move out of `(a, q)`, the entries its rule reads. Call
//! those *demanded*, and call a left transition `δ(a, w)` demanded when a
//! demanded entry `t[s][(a, q)]` belongs to a right move that writes `w`.
//!
//! If the start is not suspect and no demanded transition is undefined, send
//! every undefined transition to one new absorbing state. That adds rules
//! only for entries that are not demanded (right moves along transitions that
//! were undefined, and entries of the new state), demanded entries depend on
//! demanded entries alone, and so none of them changes: the start is still
//! not suspect and the completed automaton certifies it.
//!
//! Otherwise the search branches on one undefined demanded transition, to
//! each existing state and to one new state. Which one is chosen by looking
//! one step ahead: every candidate is tried with every target, targets that
//! make the start suspect at once are dropped, and the transition with the
//! fewest targets left is taken. None left prunes the node; one left is a
//! forced move. On the hardest machine here that cut the left automata
//! visited at ten states from 13,044,417 to 54,076.
//!
//! States are therefore numbered in the order the search first needs them,
//! each partial automaton is visited at most once, and transitions the start
//! never asks about are never branched on. With a bound of `K` live states
//! the search stops at a certifying automaton whenever some complete automaton
//! with at most `K` states has a certificate: follow that automaton's own
//! choices, and by monotonicity no prefix of it is pruned or dropped. The one
//! thing that can still lose it is the cap on the derived side's states, and
//! [`Report::set_aside`] counts the times that happened.
//!
//! Nothing here is trusted. A candidate becomes a result only after
//! [`Mitm::check`] passes and [`Mitm::contains`] holds for the start; the
//! argument above is why the search is complete, not why its answers are
//! right.
//!
//! # Smaller certificates
//!
//! [`minimize`] rewrites any certificate over the smallest side automata that
//! carry the same marked set of configurations. It makes a wide-window
//! [`Mitm::local_closure`] usable: the one `(4, 2)` machine of
//! `decidability/data/4x2_open_span8.tsv` that the search does not reach
//! falls to window 11, whose 2049 states a side minimize to 63 and 34.

use std::collections::HashMap;

use crate::enumerate::Table;
use crate::regular::{Mitm, Side};
use crate::tm::{Action, Dir};

const UNDEF: u32 = u32::MAX;

/// Bounds for [`search`].
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Most live states of the searched side (an absorbing state for the
    /// transitions the start never asks about comes on top).
    pub max_states: usize,
    /// Most partial automata visited per size and orientation.
    pub max_nodes: u64,
    /// Most states the derived side may have.
    pub max_derived: usize,
    /// Search left automata.
    pub left: bool,
    /// Search right automata.
    pub right: bool,
}

impl Limits {
    pub fn new(max_states: usize) -> Self {
        Limits {
            max_states,
            max_nodes: 1_000_000,
            max_derived: 256,
            left: true,
            right: true,
        }
    }
}

/// A certificate found by [`search`].
#[derive(Clone, Debug)]
pub struct Found {
    pub cert: Mitm,
    /// Whether the searched side is the left one.
    pub left: bool,
    /// Bound on live states at which it was found.
    pub bound: usize,
}

/// What [`search`] did.
#[derive(Clone, Debug)]
pub struct Report {
    pub found: Option<Found>,
    /// Partial automata visited, over all sizes and orientations.
    pub nodes: u64,
    /// Largest bound searched to the end in every enabled orientation with
    /// nothing found and nothing set aside: no automaton with that many
    /// states has a certificate, whatever the size of its derived side.
    pub exhausted: usize,
    /// Automata the search stopped at whose certificate was not taken. The
    /// stopping rule says each of them certifies the start, so the only way
    /// here is a derived side of more than `max_derived` states.
    pub set_aside: u64,
}

/// `table` with left and right exchanged.
fn mirrored(table: &Table) -> Table {
    let mut out = *table;
    for i in 0..table.len() {
        if let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[i]) {
            let dir = if dir == Dir::Left { Dir::Right } else { Dir::Left };
            out.cells[i] = Table::encode(table.m, Action::Step { write, dir, next });
        }
    }
    out
}

/// What a partial automaton says about the start configuration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Eval {
    /// Suspect already; so is every extension.
    Suspect,
    /// Not suspect so far, and some undefined transition is asked for.
    Open,
    /// Not suspect, and nothing undefined is asked for.
    Closed,
}

/// Depth-first search over partial left automata for one start configuration.
struct Dfs<'a> {
    m: usize,
    n: usize,
    kmax: usize,
    /// States of the suspect automaton: `(a, q)` as `a * m + q`, then the sink.
    np: usize,
    acts: Vec<Action>,
    /// Left moves `(q, s, write, next)`.
    lefts: Vec<(usize, usize, usize, usize)>,
    /// Right moves `(q, s, write, next)`.
    rights: Vec<(usize, usize, usize, usize)>,
    state: usize,
    head: usize,
    /// The start's half-tape on the searched side, far end first.
    given: &'a [u8],
    /// The start's half-tape on the other side, nearest cell first.
    other: &'a [u8],
    /// The partial automaton: `d[a * n + x]`, `UNDEF` where not yet chosen.
    d: Vec<u32>,
    k: usize,
    /// `t[depth][x * np + p]`: suspect-automaton states reached from `p` on `x`.
    t: Vec<Vec<u128>>,
    queue: Vec<(u8, u8)>,
    demanded: Vec<u128>,
    nodes: u64,
    max_nodes: u64,
    out_of_budget: bool,
}

/// Mark the entries `(x, p)` for `p` in `set` as demanded, queueing the new ones.
fn demand(queue: &mut Vec<(u8, u8)>, demanded: &mut [u128], x: usize, set: u128) {
    let mut new = set & !demanded[x];
    demanded[x] |= new;
    while new != 0 {
        queue.push((x as u8, new.trailing_zeros() as u8));
        new &= new - 1;
    }
}

impl<'a> Dfs<'a> {
    fn new(
        table: &Table,
        state: usize,
        head: usize,
        given: &'a [u8],
        other: &'a [u8],
        kmax: usize,
        max_nodes: u64,
    ) -> Option<Self> {
        let (m, n) = (table.m as usize, table.n as usize);
        let np = kmax * m + 1;
        if kmax == 0 || np > 128 {
            return None;
        }
        let acts: Vec<Action> = (0..m * n).map(|i| Table::decode(table.m, table.cells[i])).collect();
        let mut lefts = Vec::new();
        let mut rights = Vec::new();
        for q in 0..m {
            for s in 0..n {
                if let Action::Step { write, dir, next } = acts[q * n + s] {
                    let mv = (q, s, write as usize, next as usize);
                    if dir == Dir::Left {
                        lefts.push(mv);
                    } else {
                        rights.push(mv);
                    }
                }
            }
        }
        let sink = np - 1;
        let mut t0 = vec![0u128; n * np];
        for x in 0..n {
            t0[x * np + sink] = 1 << sink;
        }
        for a in 0..kmax {
            for q in 0..m {
                for s in 0..n {
                    if acts[q * n + s] == Action::Halt {
                        t0[s * np + a * m + q] = 1 << sink;
                    }
                }
            }
        }
        // One frame per defined transition, and one more to try the next in.
        let mut t = vec![vec![0u128; n * np]; kmax * n + 2];
        t[0] = t0;
        let mut dfs = Dfs {
            m,
            n,
            kmax,
            np,
            acts,
            lefts,
            rights,
            state,
            head,
            given,
            other,
            d: vec![UNDEF; kmax * n],
            k: 1,
            t,
            queue: Vec::new(),
            demanded: vec![0; n],
            nodes: 0,
            max_nodes,
            out_of_budget: false,
        };
        // Blanks are invisible: `δ(0, 0) = 0`.
        dfs.d[0] = 0;
        dfs.add_rules(0, 0, 0, 0);
        Some(dfs)
    }

    /// Add to `t[depth]` the rules of the new transition `δ(a, x) = b`, and
    /// take the least solution again. `d` and `k` already hold the transition.
    fn add_rules(&mut self, depth: usize, a: usize, x: usize, b: usize) {
        let (m, n, np) = (self.m, self.n, self.np);
        let t = &mut self.t[depth];
        for &(q, s, w, next) in &self.rights {
            if w == x {
                t[s * np + a * m + q] |= 1 << (b * m + next);
            }
        }
        loop {
            let mut changed = false;
            for &(q, s, w, next) in &self.lefts {
                for a2 in 0..self.k {
                    for y in 0..n {
                        let a = self.d[a2 * n + y];
                        if a == UNDEF {
                            continue;
                        }
                        let mut set = t[y * np + a2 * m + next];
                        let mut add = 0u128;
                        while set != 0 {
                            add |= t[w * np + set.trailing_zeros() as usize];
                            set &= set - 1;
                        }
                        let cell = &mut t[s * np + a as usize * m + q];
                        if *cell | add != *cell {
                            *cell |= add;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Define `δ(a, x) = b` and put the resulting rules in `t[depth + 1]`.
    fn define(&mut self, depth: usize, a: usize, x: usize, b: usize) {
        self.d[a * self.n + x] = b as u32;
        self.k = self.k.max(b + 1);
        let (lo, hi) = self.t.split_at_mut(depth + 1);
        hi[0].copy_from_slice(&lo[depth]);
        self.add_rules(depth + 1, a, x, b);
    }

    /// Whether the start is suspect under `t[depth]`, with the undefined
    /// demanded transitions appended to `needs` when one is given and the
    /// start is not suspect.
    fn eval(&mut self, depth: usize, needs: Option<&mut Vec<(usize, usize)>>) -> Eval {
        let mut queue = std::mem::take(&mut self.queue);
        let mut demanded = std::mem::take(&mut self.demanded);
        queue.clear();
        demanded.fill(0);
        let out = self.eval_with(depth, &mut queue, &mut demanded, needs);
        self.queue = queue;
        self.demanded = demanded;
        out
    }

    fn eval_with(
        &self,
        depth: usize,
        queue: &mut Vec<(u8, u8)>,
        demanded: &mut [u128],
        needs: Option<&mut Vec<(usize, usize)>>,
    ) -> Eval {
        let (m, n, np) = (self.m, self.n, self.np);
        let sink = np - 1;
        let t = &self.t[depth];
        let track = needs.is_some();
        let mut a = 0usize;
        for &c in self.given {
            let b = self.d[a * n + c as usize];
            if b == UNDEF {
                // The start's own class is not known yet.
                if let Some(needs) = needs {
                    needs.push((a, c as usize));
                }
                return Eval::Open;
            }
            a = b as usize;
        }
        let image = |x: usize, mut set: u128| {
            let mut out = 0u128;
            while set != 0 {
                out |= t[x * np + set.trailing_zeros() as usize];
                set &= set - 1;
            }
            out
        };
        let mut cur = 1u128 << (a * m + self.state);
        let mut step = |x: usize, cur: u128| {
            if track {
                demand(queue, demanded, x, cur);
            }
            image(x, cur)
        };
        cur = step(self.head, cur);
        for &c in self.other {
            cur = step(c as usize, cur);
        }
        loop {
            let next = cur | step(0, cur);
            if next == cur {
                break;
            }
            cur = next;
        }
        if cur >> sink & 1 != 0 {
            return Eval::Suspect;
        }
        let Some(needs) = needs else {
            return Eval::Open;
        };
        let mut i = 0;
        while i < queue.len() {
            let (x, p) = (queue[i].0 as usize, queue[i].1 as usize);
            i += 1;
            if p == sink {
                continue;
            }
            let (a, q) = (p / m, p % m);
            match self.acts[q * n + x] {
                Action::Halt => {}
                Action::Step { write, dir: Dir::Right, .. } => {
                    let need = (a, write as usize);
                    if self.d[a * n + write as usize] == UNDEF && !needs.contains(&need) {
                        needs.push(need);
                    }
                }
                Action::Step { write, dir: Dir::Left, next } => {
                    for a2 in 0..self.k {
                        for y in 0..n {
                            if self.d[a2 * n + y] as usize == a {
                                let p2 = a2 * m + next as usize;
                                demand(queue, demanded, y, 1 << p2);
                                demand(queue, demanded, write as usize, t[y * np + p2]);
                            }
                        }
                    }
                }
            }
        }
        if needs.is_empty() {
            Eval::Closed
        } else {
            Eval::Open
        }
    }

    /// The partial automaton completed with one absorbing state, if needed.
    fn completed(&self) -> Side {
        let (n, k) = (self.n, self.k);
        let partial = self.d[..k * n].contains(&UNDEF);
        let mut d: Vec<u32> = self.d[..k * n]
            .iter()
            .map(|&b| if b == UNDEF { k as u32 } else { b })
            .collect();
        if partial {
            d.extend(std::iter::repeat_n(k as u32, n));
        }
        Side { k: k + partial as usize, d }
    }

    /// Visit the partial automata below `t[depth]`; `accept` is asked about
    /// each closed one, and the first it takes ends the search.
    fn run(&mut self, depth: usize, accept: &mut dyn FnMut(&Side) -> bool) -> Option<Side> {
        if self.nodes >= self.max_nodes {
            self.out_of_budget = true;
            return None;
        }
        self.nodes += 1;
        let mut needs = Vec::new();
        match self.eval(depth, Some(&mut needs)) {
            Eval::Suspect => return None,
            Eval::Closed => {
                let side = self.completed();
                return accept(&side).then_some(side);
            }
            Eval::Open => {}
        }
        let k = self.k;
        // The transition with the fewest targets that do not make the start
        // suspect at once. A new state is tried first: the bound below this
        // one had no certificate.
        let mut best: Option<(usize, usize, Vec<usize>)> = None;
        for &(a, x) in &needs {
            let mut viable = Vec::new();
            for b in (k < self.kmax).then_some(k).into_iter().chain(0..k) {
                self.define(depth, a, x, b);
                if self.eval(depth + 1, None) != Eval::Suspect {
                    viable.push(b);
                }
                self.d[a * self.n + x] = UNDEF;
                self.k = k;
            }
            let forced = viable.len() <= 1;
            if best.as_ref().is_none_or(|(_, _, v)| viable.len() < v.len()) {
                best = Some((a, x, viable));
            }
            if forced {
                break;
            }
        }
        let (a, x, viable) = best.expect("an open node has a demanded transition");
        for b in viable {
            self.define(depth, a, x, b);
            let found = self.run(depth + 1, accept);
            self.d[a * self.n + x] = UNDEF;
            self.k = k;
            if found.is_some() || self.out_of_budget {
                return found;
            }
        }
        None
    }
}

/// One orientation of [`search`] at one bound: the first left automaton of at
/// most `kmax` live states that `accept` takes, the partial automata visited,
/// and whether the search ran to its end.
///
/// `given` is the start's left half-tape from its far end toward the head and
/// `other` its right half-tape from the head outward.
#[allow(clippy::too_many_arguments)]
pub fn search_left(
    table: &Table,
    state: usize,
    head: u8,
    given: &[u8],
    other: &[u8],
    kmax: usize,
    max_nodes: u64,
    accept: &mut dyn FnMut(&Side) -> bool,
) -> (Option<Side>, u64, bool) {
    let Some(mut dfs) = Dfs::new(table, state, head as usize, given, other, kmax, max_nodes) else {
        return (None, 0, false);
    };
    let found = dfs.run(0, accept);
    (found, dfs.nodes, !dfs.out_of_budget)
}

/// The smallest side automaton, up to `limits.max_states` live states, whose
/// derived certificate contains the configuration `(state, cells, head)`,
/// trying left automata and then right automata at each size.
///
/// The certificate returned has passed [`Mitm::check`] and contains the start.
pub fn search(table: &Table, state: usize, cells: &[u8], head: usize, limits: &Limits) -> Report {
    let flipped = mirrored(table);
    let left_far: Vec<u8> = cells[..head].to_vec();
    let left_near: Vec<u8> = cells[..head].iter().rev().copied().collect();
    let right_near: Vec<u8> = cells[head + 1..].to_vec();
    let right_far: Vec<u8> = cells[head + 1..].iter().rev().copied().collect();
    let mut report = Report {
        found: None,
        nodes: 0,
        exhausted: 0,
        set_aside: 0,
    };
    let mut complete = true;
    for bound in 1..=limits.max_states {
        for left in [true, false] {
            if !(if left { limits.left } else { limits.right }) {
                continue;
            }
            let mut cert: Option<Mitm> = None;
            let mut set_aside = 0u64;
            let mut accept = |side: &Side| {
                let c = if left {
                    Mitm::from_left(table, side, limits.max_derived)
                } else {
                    Mitm::from_right(table, side, limits.max_derived)
                };
                match c {
                    Some(c) if c.check(table) && c.contains(state, cells, head) => {
                        cert = Some(c);
                        true
                    }
                    _ => {
                        set_aside += 1;
                        false
                    }
                }
            };
            let (_, nodes, done) = if left {
                search_left(table, state, cells[head], &left_far, &right_near, bound, limits.max_nodes, &mut accept)
            } else {
                search_left(&flipped, state, cells[head], &right_far, &left_near, bound, limits.max_nodes, &mut accept)
            };
            report.nodes += nodes;
            report.set_aside += set_aside;
            complete &= done && set_aside == 0;
            if let Some(cert) = cert {
                report.found = Some(Found { cert, left, bound });
                return report;
            }
        }
        if complete {
            report.exhausted = bound;
        }
    }
    report
}

/// The coarsest partition of the states reachable from `0` in the automaton
/// `d` that separates states with different `row`s and is respected by the
/// transitions. Returns each reachable state's class, classes numbered in
/// breadth-first order from state `0`, and the number of classes.
pub(crate) fn coarsest<R: std::hash::Hash + Eq>(k: usize, n: usize, d: &[u32], row: impl Fn(usize) -> R) -> (Vec<u32>, usize) {
    let mut reach = vec![0usize];
    let mut seen = vec![false; k];
    seen[0] = true;
    let mut i = 0;
    while i < reach.len() {
        for x in 0..n {
            let b = d[reach[i] * n + x] as usize;
            if !seen[b] {
                seen[b] = true;
                reach.push(b);
            }
        }
        i += 1;
    }
    let mut class = vec![UNDEF; k];
    let mut rows: HashMap<R, u32> = HashMap::new();
    for &a in &reach {
        let next = rows.len() as u32;
        class[a] = *rows.entry(row(a)).or_insert(next);
    }
    let mut count = rows.len();
    loop {
        let mut split: HashMap<Vec<u32>, u32> = HashMap::new();
        let mut refined = vec![UNDEF; k];
        for &a in &reach {
            let mut key = Vec::with_capacity(n + 1);
            key.push(class[a]);
            key.extend((0..n).map(|x| class[d[a * n + x] as usize]));
            let next = split.len() as u32;
            refined[a] = *split.entry(key).or_insert(next);
        }
        let stable = split.len() == count;
        count = split.len();
        class = refined;
        if stable {
            // `reach` is in breadth-first order, so first-seen numbering is too.
            return (class, count);
        }
    }
}

/// The certificate over the smallest side automata that carry the same marked
/// set of configurations as `c`: unreachable side states are dropped, and two
/// states of a side are merged when no continuation and no context on the
/// other side tells them apart. It passes [`Mitm::check`] whenever `c` does,
/// and [`Mitm::contains`] agrees with `c` on every configuration.
pub fn minimize(c: &Mitm) -> Mitm {
    let (m, n, kl, kr) = (c.m, c.n, c.kl, c.kr);
    let at = |a: usize, q: usize, s: usize, b: usize| c.nonhalt[((a * m + q) * n + s) * kr + b];
    // Rows over every state of the other side: a finer start than needed for
    // unreachable ones, which only ever costs nothing, as the reachable
    // columns alone decide the classes below.
    let reach_l: Vec<bool> = {
        let (class, _) = coarsest(kl, n, &c.dl, |_| 0u8);
        class.iter().map(|&x| x != UNDEF).collect()
    };
    let reach_r: Vec<bool> = {
        let (class, _) = coarsest(kr, n, &c.dr, |_| 0u8);
        class.iter().map(|&x| x != UNDEF).collect()
    };
    let (cl, nl) = coarsest(kl, n, &c.dl, |a| {
        let mut row = Vec::new();
        for q in 0..m {
            for s in 0..n {
                row.extend((0..kr).filter(|&b| reach_r[b]).map(|b| at(a, q, s, b)));
            }
        }
        row
    });
    let (cr, nr) = coarsest(kr, n, &c.dr, |b| {
        let mut row = Vec::new();
        for q in 0..m {
            for s in 0..n {
                row.extend((0..kl).filter(|&a| reach_l[a]).map(|a| at(a, q, s, b)));
            }
        }
        row
    });
    let quotient = |k: usize, d: &[u32], class: &[u32], count: usize| {
        let mut rep = vec![usize::MAX; count];
        for a in 0..k {
            if class[a] != UNDEF && rep[class[a] as usize] == usize::MAX {
                rep[class[a] as usize] = a;
            }
        }
        let mut out = Vec::with_capacity(count * n);
        for &a in &rep {
            out.extend((0..n).map(|x| class[d[a * n + x] as usize]));
        }
        (rep, Side { k: count, d: out })
    };
    let (rep_l, left) = quotient(kl, &c.dl, &cl, nl);
    let (rep_r, right) = quotient(kr, &c.dr, &cr, nr);
    let mut out = Mitm::over(m, n, left, right);
    for (a2, &a) in rep_l.iter().enumerate() {
        for q in 0..m {
            for s in 0..n {
                for (b2, &b) in rep_r.iter().enumerate() {
                    out.nonhalt[((a2 * m + q) * n + s) * nr + b2] = at(a, q, s, b);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tm::Machine;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    fn rng(seed: u64) -> impl FnMut() -> u64 {
        let mut seed = seed;
        move || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
    }

    fn random_table(m: usize, n: usize, next: &mut impl FnMut() -> u64) -> Table {
        let mut t = Table::all_halt(m as u8, n as u8);
        let radix = Table::radix(m as u8, n as u8) as u64;
        for cell in t.cells.iter_mut().take(m * n) {
            *cell = if next() % 6 == 0 { 0 } else { 1 + (next() % (radix - 1)) as u8 };
        }
        t
    }

    /// Follow the run for `steps` steps; `false` if it halts or leaves `c`.
    fn run_stays_inside(t: &Table, c: &Mitm, state: usize, cells: &[u8], head: usize, steps: usize) -> bool {
        let machine = t.to_machine();
        let mut tape = vec![0u8; 2 * steps + cells.len() + 2];
        tape[steps + 1..steps + 1 + cells.len()].copy_from_slice(cells);
        let (mut q, mut pos) = (state as u8, steps + 1 + head);
        for _ in 0..steps {
            if !c.contains(q as usize, &tape, pos) {
                return false;
            }
            match machine.trans(q, tape[pos]) {
                Action::Halt => return false,
                Action::Step { write, dir, next } => {
                    tape[pos] = write;
                    pos = if dir == Dir::Right { pos + 1 } else { pos - 1 };
                    q = next;
                }
            }
        }
        true
    }

    /// The `(3, 2)` parity bouncer needs no memory on the left at all.
    #[test]
    fn search_certifies_a_parity_bouncer_at_one_state() {
        let t = table("1LB---_1RC0LB_1RB1RA");
        let report = search(&t, 0, &[0], 0, &Limits::new(4));
        let found = report.found.expect("certificate");
        assert_eq!((found.bound, found.left), (1, true));
        assert!(found.cert.check(&t) && found.cert.contains(0, &[0], 0));
        assert!(run_stays_inside(&t, &found.cert, 0, &[0], 0, 2000));
    }

    /// `(4, 2)` machines that windows, learned sides and run-grown sets up to
    /// window 5 all leave open, with the start the survey could not settle
    /// and the bound and side at which the search certifies it.
    #[test]
    fn search_certifies_machines_the_fixed_sides_miss() {
        // Machine, start state, cells, head, then the bound and side expected.
        type Case = (&'static str, usize, &'static [u8], usize, usize, bool);
        let cases: [Case; 6] = [
            ("---1LB_0LC1LA_1LD0RD_1RC1RB", 1, &[0], 0, 3, false),
            ("1LB---_1RC0RB_1LD1LC_1RB0LA", 0, &[0], 0, 3, false),
            ("0LB---_1RC0LC_0RD0LA_1LA0RC", 1, &[1, 0], 1, 6, true),
            ("---0LB_1RC1LD_1LA0RB_1RC0LC", 1, &[1, 0], 1, 8, true),
            ("0LB---_1LC1LB_1RD1LA_1RB0RD", 1, &[1, 1, 0, 0], 3, 9, false),
            ("0LA1LB_0RC1RB_1LA0RD_0RB---", 3, &[1, 1, 0, 0, 0, 0, 0, 1], 3, 10, true),
        ];
        for (spec, state, cells, head, bound, left) in cases {
            let t = table(spec);
            let report = search(&t, state, cells, head, &Limits::new(10));
            let found = report.found.unwrap_or_else(|| panic!("{spec}: no certificate"));
            assert_eq!((found.bound, found.left), (bound, left), "{spec}");
            assert_eq!((report.exhausted, report.set_aside), (bound - 1, 0), "{spec}");
            assert!(found.cert.check(&t), "{spec}");
            assert!(found.cert.contains(state, cells, head), "{spec}");
            assert!(run_stays_inside(&t, &found.cert, state, cells, head, 5000), "{spec}");
        }
    }

    /// A configuration that halts has no certificate, and the search says so
    /// by running out of automata, not out of budget.
    #[test]
    fn search_refuses_halting_starts() {
        // `A:2111[2]` halts after 851 steps.
        let t = table("1LA0RA1LB_2RA0RB---");
        let report = search(&t, 0, &[2, 1, 1, 1, 2], 4, &Limits::new(4));
        assert!(report.found.is_none());
        assert_eq!((report.exhausted, report.set_aside), (4, 0));
    }

    /// Whether some complete left automaton with exactly `k` states and
    /// `δ(0, 0) = 0` has a certificate containing the start.
    fn brute_force(t: &Table, k: usize, state: usize, cells: &[u8], head: usize, left: bool) -> bool {
        let n = t.n as usize;
        let slots = k * n - 1;
        (0..k.pow(slots as u32)).any(|mut code| {
            let mut d = vec![0u32];
            for _ in 0..slots {
                d.push((code % k) as u32);
                code /= k;
            }
            let side = Side { k, d };
            let c = if left { Mitm::from_left(t, &side, 4096) } else { Mitm::from_right(t, &side, 4096) };
            c.is_some_and(|c| c.contains(state, cells, head))
        })
    }

    /// The search against every automaton of its size, on random machines
    /// and starts, in both orientations: it finds a certificate whenever an
    /// automaton within the bound has one, and what it finds is real. This is
    /// the test of the pruning rule and of the stopping rule together.
    #[test]
    fn search_agrees_with_brute_force() {
        let mut next = rng(2026);
        let (mut certified, mut refused) = (0u32, 0u32);
        for &(m, n, bound) in &[(2usize, 2usize, 3usize), (3, 2, 3), (4, 2, 3), (2, 3, 2)] {
            for _ in 0..120 {
                let t = random_table(m, n, &mut next);
                let span = 1 + (next() % 4) as usize;
                let cells: Vec<u8> = (0..span).map(|_| (next() % n as u64) as u8).collect();
                let head = (next() % span as u64) as usize;
                let state = (next() % m as u64) as usize;
                for left in [true, false] {
                    let mut limits = Limits::new(bound);
                    limits.left = left;
                    limits.right = !left;
                    limits.max_derived = 4096;
                    let report = search(&t, state, &cells, head, &limits);
                    // Every automaton the search stops at certifies the start.
                    assert_eq!(report.set_aside, 0, "{t:?} {cells:?}");
                    let exists: Vec<bool> = (1..=bound + 1)
                        .map(|k| brute_force(&t, k, state, &cells, head, left))
                        .collect();
                    match &report.found {
                        Some(f) => {
                            certified += 1;
                            assert!(f.cert.check(&t) && f.cert.contains(state, &cells, head));
                            // No smaller automaton has one, and one of its own
                            // size (with the absorbing state) does.
                            assert!(exists[..f.bound - 1].iter().all(|&e| !e), "{t:?} {cells:?}");
                            let k = if left { f.cert.kl } else { f.cert.kr };
                            assert!(k <= f.bound + 1 && exists[k - 1], "{t:?} {cells:?}");
                        }
                        None => {
                            refused += 1;
                            assert_eq!(report.exhausted, bound);
                            assert!(exists[..bound].iter().all(|&e| !e), "{t:?} {cells:?} {left}");
                        }
                    }
                }
            }
        }
        assert!(certified > 150 && refused > 150, "{certified} {refused}");
    }

    /// The pruning rule itself: along any sequence of added transitions, a
    /// start that has become suspect stays suspect, and the suspect automaton
    /// only grows.
    #[test]
    fn suspects_stay_suspect_as_the_automaton_grows() {
        let mut next = rng(41);
        let mut turned = 0u32;
        for _ in 0..400 {
            let t = random_table(3, 2, &mut next);
            let given = [(next() % 2) as u8, (next() % 2) as u8];
            let other = [(next() % 2) as u8];
            let mut dfs = Dfs::new(&t, (next() % 3) as usize, (next() % 2) as usize, &given, &other, 4, 1).unwrap();
            let mut was_suspect = false;
            let mut depth = 0;
            loop {
                let undefined: Vec<usize> = (0..dfs.k * 2).filter(|&i| dfs.d[i] == UNDEF).collect();
                if undefined.is_empty() {
                    break;
                }
                let slot = undefined[(next() % undefined.len() as u64) as usize];
                let targets = (dfs.k + 1).min(4);
                dfs.define(depth, slot / 2, slot % 2, (next() % targets as u64) as usize);
                depth += 1;
                assert!(dfs.t[depth - 1].iter().zip(&dfs.t[depth]).all(|(old, new)| old & !new == 0));
                let suspect = dfs.eval(depth, None) == Eval::Suspect;
                assert!(suspect || !was_suspect);
                turned += (suspect && !was_suspect) as u32;
                was_suspect = suspect;
            }
        }
        assert!(turned > 50, "{turned}");
    }

    /// Minimizing keeps the check and the marked set, and does not grow.
    #[test]
    fn minimize_keeps_the_marked_set() {
        let mut next = rng(5);
        let mut shrunk = 0u32;
        let mut certs: Vec<(Table, Mitm)> = Vec::new();
        for (spec, state) in [("1LB1RB---_2RA0LB1LB", 0usize), ("1LB2RA1LB_2RA---1LA", 0), ("0LB---1RB_1RA2LB1RA", 0)] {
            let t = table(spec);
            let c = (1..=3).find_map(|w| Mitm::local_closure(&t, state, &[0], 0, w)).unwrap();
            certs.push((t, c));
        }
        for _ in 0..60 {
            let t = random_table(4, 2, &mut next);
            for depth in 0..=2 {
                certs.extend(Mitm::from_left(&t, &Side::window(2, depth), 256).map(|c| (t, c)));
                certs.extend(Mitm::from_right(&t, &Side::window(2, depth), 256).map(|c| (t, c)));
            }
        }
        for (t, c) in &certs {
            assert!(c.check(t));
            let small = minimize(c);
            assert!(small.check(t));
            assert!(small.kl <= c.kl && small.kr <= c.kr);
            shrunk += (small.kl < c.kl || small.kr < c.kr) as u32;
            assert_eq!(minimize(&small), small);
            for _ in 0..200 {
                let span = 1 + (next() % 9) as usize;
                let cells: Vec<u8> = (0..span).map(|_| (next() % c.n as u64) as u8).collect();
                let head = (next() % span as u64) as usize;
                let state = (next() % c.m as u64) as usize;
                assert_eq!(small.contains(state, &cells, head), c.contains(state, &cells, head));
            }
        }
        assert!(shrunk > 50, "{shrunk}");
    }

    /// The one `(4, 2)` machine the search leaves at 13 left and 15 right
    /// states: its run from `C:1011111[1]` crosses a gap of eight blanks, so
    /// no window under 9 can follow it, and the least closed set at window 11
    /// works. Minimized, 2049 states a side become a few dozen.
    #[test]
    fn a_wide_window_closure_minimizes_to_a_small_certificate() {
        let t = table("0LB---_0RC0LC_1LA0RD_0RB1RD");
        let cells = [1u8, 0, 1, 1, 1, 1, 1, 1];
        for w in 1..=10 {
            assert!(Mitm::local_closure(&t, 2, &cells, 7, w).is_none(), "window {w}");
        }
        let wide = Mitm::local_closure(&t, 2, &cells, 7, 11).unwrap();
        assert_eq!((wide.kl, wide.kr), (2049, 2049));
        let small = minimize(&wide);
        assert!(small.check(&t) && small.contains(2, &cells, 7));
        assert!(small.kl <= 64 && small.kr <= 64, "{}x{}", small.kl, small.kr);
        assert!(run_stays_inside(&t, &small, 2, &cells, 7, 20_000));
    }
}
