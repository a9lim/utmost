//! `utmost rank`: a closed set and a rank for one machine or a whole class.
//!
//! For one machine this is the whole pipeline of a per-machine decider: find
//! the closed set ([`crate::decide`]), find the rank outside it
//! ([`crate::rank::search`]), check both, and emit Lean. For a class it does
//! so for every machine with a halting transition and reports what is left.
//!
//! For some machines no rank falls at every step outside the closed set: the
//! machine has a loop that needs no input and still ends, after a number of
//! rounds no weighted automaton counts. `--exempt PATTERN` names a regular
//! set of configurations whose runs are known, for a reason of their own, to
//! halt or enter the closed set, and the rank then only has to fall at steps
//! between configurations outside both sets. That the named configurations do
//! so is not checked here beyond running the small ones; the emitted Lean
//! takes it as a hypothesis.

use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

use crate::decide::{self, Audit};
use crate::enumerate::{Enumerator, Table, MAX_CELLS};
use crate::rank::{self, Found, Origin};
use crate::regular::{Mitm, Side};
use crate::survey::{Surveyor, MAX_DERIVED_STATES, MAX_SPAN};
use crate::{cell, emit, family, pattern, Machine};

/// A certificate that settles every small start configuration, and the rank
/// search over it.
pub struct Ranked {
    pub cert: Mitm,
    /// The set exempted from the rank, over the side automata of `cert`,
    /// which are then the product of the closed set's and the given set's.
    pub exempt: Option<Mitm>,
    /// Which construction gave the certificate, as in [`decide::Split`].
    pub source: String,
    pub audit: Audit,
    pub found: Found,
    /// How many certificates were given to the rank search.
    pub tried: usize,
}

/// Find a closed set and a rank outside it for `table`.
///
/// The closed set is [`decide::find_split`]'s: the smallest candidate that
/// leaves no start configuration up to `split.max_span` undecided. If the
/// rank search does not finish over it, the next candidates that settle are
/// tried, up to `max_splits` in all, and the first complete rank is
/// returned; failing that, the attempt over the first. `None` if no
/// candidate settles.
pub fn rank_machine(
    surveyor: &mut Surveyor,
    table: &Table,
    split: decide::Effort,
    effort: &rank::Effort,
    max_splits: usize,
) -> Option<Ranked> {
    rank_machine_exempting(surveyor, table, split, effort, max_splits, Given::default())
}

/// The rank search over `cert`, with the classes of `exempt` excused if it
/// is given: the certificate as searched over, the exempted set over the same
/// side automata, and what was found.
fn search_exempting(
    table: &Table,
    cert: Mitm,
    exempt: Option<&Mitm>,
    refine: Option<&Mitm>,
    effort: &rank::Effort,
) -> (Mitm, Option<Mitm>, Found) {
    assert!(cert.check(table), "certificate fails its check");
    // Side automata refined by a pattern: the closed set over the product,
    // with nothing more marked, so the rank reads the tape through both.
    let cert = match refine {
        Some(r) => {
            let (refined, _) = pattern::over_product(&cert, r);
            assert!(
                refined.check(table),
                "certificate fails its check over the refined automata"
            );
            refined
        }
        None => cert,
    };
    // UTMOST_RANK_WINDOW=L,R: refine the side automata by windows of the L
    // and R cells nearest the head.
    let cert = match std::env::var_os("UTMOST_RANK_WINDOW") {
        Some(v) => {
            let v = v.to_string_lossy().into_owned();
            let (l, r) = v.split_once(',').unwrap_or((&v, "0"));
            let (l, r): (usize, usize) = (l.parse().unwrap(), r.parse().unwrap());
            let n = table.n as usize;
            let win = Mitm::over(table.m as usize, n, Side::window(n, l), Side::window(n, r));
            let (refined, _) = pattern::over_product(&cert, &win);
            assert!(refined.check(table));
            eprintln!("window {l},{r}: side states {}x{}", refined.kl, refined.kr);
            refined
        }
        None => cert,
    };
    let Some(e) = exempt else {
        let found = rank::search(&cert, table, effort);
        return (cert, None, found);
    };
    let (cert, e) = pattern::over_product(&cert, e);
    assert!(
        cert.check(table),
        "certificate fails its check over the product automata"
    );
    // UTMOST_RANK_WITHIN: the patterns are a start set rather than an
    // exempted one. The rank has to fall only within the least set of
    // classes that holds them and is closed except into the closed set; the
    // classes outside it are exempted.
    let e = if std::env::var_os("UTMOST_RANK_WITHIN").is_some() {
        match e.forward_closure(table, &cert) {
            Ok(closure) => {
                let inside = closure.marked();
                let joined = cert.with_marks(&closure);
                eprintln!(
                    "within: {} classes reached ({} outside the closed set); joined set {} its check",
                    inside,
                    closure
                        .nonhalt
                        .iter()
                        .zip(&cert.nonhalt)
                        .filter(|&(&x, &y)| x && !y)
                        .count(),
                    if joined.check(table) { "passes" } else { "fails" }
                );
                // Start configurations of the set outside the closed set
                // that do not reach it: what stands in the way of a rank.
                if let Some(span) = std::env::var_os("UTMOST_RANK_WITHIN_AUDIT") {
                    let span: usize = span.to_string_lossy().parse().unwrap_or(10);
                    let (mut inside, mut reach, mut stray) = (0u64, 0u64, 0u64);
                    let mut shown = 0;
                    decide::for_each_start(
                        table.m as usize,
                        table.n as usize,
                        span,
                        |q, cells, h| {
                            if !closure.contains(q, cells, h) || cert.contains(q, cells, h) {
                                return;
                            }
                            inside += 1;
                            match decide::fate(table, &cert, q, cells, h, 100_000) {
                                decide::Fate::Absorbed(_) => reach += 1,
                                f => {
                                    stray += 1;
                                    if shown < 20 {
                                        shown += 1;
                                        let w: String =
                                            cells.iter().map(|c| char::from(b'0' + c)).collect();
                                        eprintln!(
                                            "  stray {} {} head {} {:?}",
                                            (b'A' + q as u8) as char,
                                            w,
                                            h,
                                            f
                                        );
                                    }
                                }
                            }
                        },
                    );
                    eprintln!("within audit to span {span}: {inside} in the set, {reach} reach the closed set, {stray} do not");
                }
                Mitm {
                    nonhalt: joined.nonhalt.iter().map(|&x| !x).collect(),
                    ..joined
                }
            }
            Err(path) => {
                eprintln!("within: a halting class is reached: {path:?}");
                std::process::exit(2);
            }
        }
    } else {
        e
    };
    // UTMOST_RANK_CHAIN=START: from the classes of the pattern START, the
    // classes of the exempted patterns a run can reach before the closed set
    // or another of them, round after round.
    if let Some(start) = std::env::var_os("UTMOST_RANK_CHAIN") {
        let start = start.to_string_lossy().into_owned();
        let w = pattern::parse_all(table.m as usize, table.n as usize, &[start])
            .unwrap()
            .unwrap();
        let (c2, w2) = pattern::over_product(&cert, &w);
        let (e2, _) = pattern::over_product(&e, &w);
        assert!(c2.dl == e2.dl && c2.dr == e2.dr);
        let stop = c2.with_marks(&e2);
        let mut from = w2.clone();
        let mut seen_rounds: Vec<Vec<bool>> = Vec::new();
        for round in 0..12 {
            match from.forward_closure_from(table, &stop, true) {
                Err(path) => {
                    eprintln!("chain round {round}: a halting class is reached: {path:?}");
                    break;
                }
                Ok(cl) => {
                    let starts: Vec<bool> = from.nonhalt.clone();
                    let reached: Vec<bool> = cl
                        .nonhalt
                        .iter()
                        .zip(&e2.nonhalt)
                        .zip(&c2.nonhalt)
                        .map(|((&x, &v), &a)| x && v && !a)
                        .collect();
                    let nreach = reached.iter().filter(|&&x| x).count();
                    let again = reached
                        .iter()
                        .zip(&starts)
                        .filter(|&(&x, &y)| x && y)
                        .count();
                    eprintln!(
                        "chain round {round}: {} start classes, {} classes reached, {nreach} exempt classes reached outside the closed set, {again} of them start classes",
                        starts.iter().filter(|&&x| x).count(),
                        cl.marked()
                    );
                    if nreach == 0 || seen_rounds.contains(&reached) {
                        break;
                    }
                    seen_rounds.push(reached.clone());
                    from = Mitm {
                        nonhalt: reached,
                        ..c2.clone()
                    };
                }
            }
        }
        std::process::exit(0);
    }
    let found = rank::search(&cert.with_marks(&e), table, effort);
    (cert, Some(e), found)
}

/// What a rank search over one machine is given besides the machine: a set
/// exempted from the rank, a pattern to refine the side automata by, and a
/// closed set to use in place of the searched ones.
#[derive(Clone, Copy, Default)]
pub struct Given<'a> {
    pub exempt: Option<&'a Mitm>,
    pub refine: Option<&'a Mitm>,
    pub closed: Option<&'a Mitm>,
}

/// As [`rank_machine`], with the rank asked to fall only at steps between
/// configurations outside both the closed set and `exempt`, a set of
/// configurations known to halt or enter the closed set. The certificate
/// returned is then over the product of its own side automata and those of
/// `exempt`.
pub fn rank_machine_exempting(
    surveyor: &mut Surveyor,
    table: &Table,
    split: decide::Effort,
    effort: &rank::Effort,
    max_splits: usize,
    given: Given,
) -> Option<Ranked> {
    let Given {
        exempt,
        refine,
        closed,
    } = given;
    if let Some(c) = closed {
        // A closed set given as patterns: the only candidate, used even if
        // some small start configuration neither halts nor enters it (the
        // rank search then fails on that configuration's transitions).
        if !c.check(table) {
            return None;
        }
        // With UTMOST_RANK_JOIN set, each learnt candidate is joined to the
        // given set instead (a union of closed sets is closed). The given
        // patterns can hold a cycler whatever lies beyond what it reads, which
        // a learnt set's side automata often can't; the learnt set brings
        // side automata that parse what the transients write.
        // A value other than `1` names the one candidate to join (`alternate-left-2`).
        if let Some(want) = std::env::var_os("UTMOST_RANK_JOIN") {
            let want = want.to_string_lossy().into_owned();
            let mut first: Option<Ranked> = None;
            let mut tried = 0;
            for (source, cand) in decide::candidates(surveyor, table, split) {
                if tried >= max_splits.max(1) || effort.out_of_time() {
                    break;
                }
                if want != "1" && source != want {
                    continue;
                }
                let joined = decide::union(c, &cand);
                if !joined.check(table) {
                    continue;
                }
                let Some(audit) =
                    decide::audit_if_settled(table, &joined, split.max_span, split.max_steps)
                else {
                    continue;
                };
                tried += 1;
                let (cert, exempt, found) = search_exempting(table, joined, exempt, refine, effort);
                let done = found.complete();
                if done || first.is_none() {
                    let ranked = Ranked {
                        cert,
                        exempt,
                        source: format!("given+{source}"),
                        audit,
                        found,
                        tried,
                    };
                    if done {
                        return Some(ranked);
                    }
                    first = Some(ranked);
                }
            }
            if let Some(mut r) = first {
                r.tried = tried;
                return Some(r);
            }
        }
        let audit = decide::audit(table, c, split.max_span, split.max_steps);
        let (cert, exempt, found) = search_exempting(table, c.clone(), exempt, refine, effort);
        return Some(Ranked {
            cert,
            exempt,
            source: "given".to_string(),
            audit,
            found,
            tried: 1,
        });
    }
    let mut first: Option<Ranked> = None;
    let mut tried = 0;
    for (source, cert) in decide::candidates(surveyor, table, split) {
        if tried >= max_splits.max(1) || effort.out_of_time() {
            break;
        }
        let Some(audit) = decide::audit_if_settled(table, &cert, split.max_span, split.max_steps)
        else {
            continue;
        };
        tried += 1;
        let (cert, exempt, found) = search_exempting(table, cert, exempt, refine, effort);
        let done = found.complete();
        if done || first.is_none() {
            let ranked = Ranked {
                cert,
                exempt,
                source,
                audit,
                found,
                tried,
            };
            if done {
                return Some(ranked);
            }
            first = Some(ranked);
        }
    }
    if tried == 0 && !effort.out_of_time() {
        // No single candidate settles the small start configurations: join
        // searched closed sets, as `utmost decide` does.
        let n = table.n as usize;
        let empty = Mitm::over(table.m as usize, n, Side::window(n, 0), Side::window(n, 0));
        let (cert, patches) = decide::patched(table, empty, split)?;
        let (cert, exempt, found) = search_exempting(table, cert, exempt, refine, effort);
        let audit = decide::audit(table, &cert, split.max_span, split.max_steps);
        return Some(Ranked {
            cert,
            exempt,
            source: format!("patched-{patches}"),
            audit,
            found,
            tried: 1,
        });
    }
    first.map(|mut r| {
        r.tried = tried;
        r
    })
}

fn origin_name(o: Origin) -> String {
    match o {
        Origin::Free => "free".to_string(),
        Origin::Solved { d, bound } => format!("d{d}b{bound}"),
    }
}

/// One machine's row in a class run.
/// The moment `seconds` from now, for [`rank::Effort::deadline`].
fn deadline_in(seconds: Option<f64>) -> Option<Instant> {
    seconds.map(|s| Instant::now() + std::time::Duration::from_secs_f64(s))
}

struct Row {
    machine: String,
    /// Side sizes and source of the certificate, if any settled.
    split: Option<(usize, usize, String)>,
    transitions: usize,
    remaining: usize,
    origins: Vec<Origin>,
    conflicts: u64,
    tried: usize,
    micros: u64,
    /// The time limit passed before a rank was complete.
    timed_out: bool,
    /// The certificate and rank, kept only when a class table or a
    /// certificate file is asked for.
    entry: Option<cell::Entry>,
    /// The certificate was read from a file, not searched.
    stored: bool,
}

impl Row {
    fn ranked(&self) -> bool {
        self.split.is_some() && self.remaining == 0
    }
}

fn sample_hash(t: &Table) -> u64 {
    let idx = t.index();
    let mut z = (idx as u64) ^ ((idx >> 64) as u64).rotate_left(29);
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn read_machine_list(path: &str, m: u8, n: u8) -> Result<Vec<Table>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut out = Vec::new();
    for line in text.lines() {
        let spec = line.split('\t').next().unwrap_or("").trim();
        if spec.is_empty() || spec == "machine" {
            continue;
        }
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{path}: {spec}: {e}"))?;
        if (machine.states, machine.symbols) != (m, n) {
            return Err(format!("{path}: {spec} is not a ({m}, {n}) machine"));
        }
        out.push(Table::from_machine(&machine).ok_or_else(|| format!("{spec}: too large"))?);
    }
    Ok(out)
}

fn parse_shapes(text: &str) -> Option<Vec<(usize, u32)>> {
    let shapes: Option<Vec<(usize, u32)>> = text
        .split(',')
        .map(|part| {
            let (d, b) = part.split_once(':')?;
            let (d, b) = (d.parse::<usize>().ok()?, b.parse::<u32>().ok()?);
            ((1..=8).contains(&d) && (1..=16).contains(&b)).then_some((d, b))
        })
        .collect();
    shapes.filter(|s| !s.is_empty())
}

const USAGE: &str = "usage: utmost rank <SPEC> | <M> <N> [--from FILE] [--out FILE] [--threads T] [--sample K]
                   [--slice I/K] [--families NAME,NAME,...] [--certs FILE]... [--certs-out FILE]
                   [--no-search] [--max-span L] [--max-steps S] [--max-states K] [--rounds R]
                   [--experiments E] [--learn-states K] [--splits K]
                   [--shapes D:B,D:B,...] [--conflicts N] [--first-conflicts F] [--grow-conflicts G] [--all-conflicts A] [--lean IDENT]
                   [--chunk-certs K] [--chunk-weight W] [--chunk-rows R] [--lean-root DIR]
                   [--file-chunks J] [--split-weight W] [--row-weight W]
                   [--family-term TERM]
                   [--family-import MODULE]... [--proved FILE]... [--allow-missing]
                   [--exempt PATTERN]... [--refine PATTERN]... [--closed PATTERN]...
                   [--closed-start CONFIG]... [--closed-search CONFIG:K]...
                   [--time-limit SECONDS] [--split-out FILE] [--sweep]

Find a closed regular set of configurations that never halt (as `utmost
decide` does) and a rank that falls at every step outside it: a list of
weighted automata over the set's own side automata, compared
lexicographically. The rank is searched level by level, taking a level from
the class graph when one is free and otherwise asking a SAT solver for
matrices of dimension D with entries up to B, in the order --shapes gives,
within N conflicts per machine; a shape is given up when F conflicts (default
50,000) find no level of it strict on any live transition, a level is first
asked to be strict on every live transition within A conflicts (default 2,000)
and then grown one transition at a time within G conflicts each (default
2,000). If the search fails
over the smallest closed set that settles every small start configuration, the
next K - 1 are tried.
With --sweep the levels only have to fall at turns and at steps onto the
frontier, and to stay put elsewhere; a last level, which falls at every other
step, then makes the list an ordinary rank, checked and emitted as one.

For one machine, print the levels found; --lean emits the machine, the closed
set, the rank and the theorem that they decide the machine. --exempt (one
machine only, may be repeated) gives a regular set of configurations known to
halt or to enter the closed set, as a pattern Q:LEFT[HEAD]RIGHT with regular
expressions for the two half-tapes in tape order and blanks beyond them, such
as 'B:1*[0]01+'. The rank then has to fall only at steps between
configurations outside the closed set and outside the patterns, and the
emitted theorem takes as a hypothesis that every configuration of the patterns
halts or enters the closed set. --refine (one machine only, may be repeated)
takes the closed set over the product of its side automata and those of the
pattern, with nothing more marked: the rank reads the tape through both, and
the certificate is an ordinary one. --closed (one machine only, may be
repeated) gives the closed set itself, the union of the patterns, in place of
the searched ones; it has to pass its check. --closed-start CONFIG (one machine
only, may be repeated) adds the least local closed set containing CONFIG, as
`utmost closed --start` finds it, and --closed-search CONFIG:K the closed set
`utmost closed --start CONFIG --search K` finds, the greatest one over the
smallest side automaton of at most K states that holds CONFIG. With one machine, --certs-out appends its
certificate, if a rank is found, in the format --certs reads. For a class, do
so for every machine with a halting transition (every K-th with --sample, the
I-th of K parts with --slice) and report the counts; --out lists the machines
left without a rank.

--families leaves out the machines a structural family decides (`frontier`,
`never-left`; see src/family.rs), which need no certificate. --certs-out
writes the certificates found to a file, one machine a line, and --certs
reads such files back (lines that start with `#` are skipped, and every
certificate is checked again as it is read): a machine found there is not
searched again, and with --no-search the others are only reported. So a class
can be searched in pieces and its table emitted from the pieces.

With --lean MODULE a class run emits the Lean of the class instead: the table
of all certificates and the kernel checks that `Utmost.Cell` assembles into a
decider of the class, in chunks of at most --chunk-certs machines that need a
certificate (default 64) and --chunk-rows machine codes (default 1024);
--chunk-weight also bounds the size of a chunk's certificates together
(classes times symbols times matrix entries per class), so that a large
certificate gets a chunk of its own. A machine keeps its place in a chunk
whether it has a certificate, a theorem or nothing yet, so without
--chunk-weight supplying one later changes that chunk only. That is one module on standard output, or with --lean-root DIR files
under the Lake source root DIR; there, --file-chunks J spreads the chunks over
part modules of J chunks each, which Lake builds in parallel. With
--split-weight W (and --file-chunks) a certificate that weighs more than W is
left out of the chunks: it gets modules of its own, <MODULE>.Split<code>, in
which its checks are cut into pieces of at most about W, each piece a kernel
computation of its own, and its machine passes by the theorem they end in.
The kernel's memory for one computation grows with the weight. Certificates
are not all a chunk costs: --row-weight W adds W to a chunk's weight for every
table the walk over its codes reaches, and a family read from a file adds the
cost the file gives, on every row it is tried on. With --families
the table is checked against a Lean family, named by --family-term and found
in the modules --family-import gives; it has to accept what the families
listed accept. --proved FILE names machines that pass by a Lean theorem of
their own and are not searched: a line holds the machine, a decider for it, a
proof of `Utmost.MachineDecidedBy` of the two, and the module they are in,
separated by tabs (blank lines and lines that start with `#` are skipped). A
machine without a certificate or a theorem stops the emission unless
--allow-missing is given; then the chunk it belongs to fails its check and the
others can still be built. The counts go to standard error.

--split-out FILE, with --certs, --lean MODULE and --lean-root DIR, searches
nothing and emits no table: every certificate read gets the modules of a
certificate checked in pieces, <MODULE>.Split<code> under DIR, cut at
--split-weight (150000 if not given), and FILE gets one line a machine in the
format --proved reads. That is how a certificate too heavy for one kernel
computation enters a table that `lean/Enum.lean` emits (its `proved=`).

--time-limit SECONDS bounds the time spent on one machine, so that a slow one
cannot hold up a list: when it has passed, no further closed set is tried and
the rank search stops asking for levels. A machine cut off this way is counted
and listed as `timeout`. The clock is read between closed sets and inside the
solver, not inside the construction of a closed set.";

/// Run `utmost rank` on its arguments (without the subcommand name).
pub fn run(args: &[String]) -> Result<(), String> {
    let first = args.first().ok_or_else(|| USAGE.to_string())?;
    let class = first.parse::<u8>().is_ok();
    let (m, n, mut tables, mut i) = if class {
        let parse = |s: Option<&String>| {
            s.and_then(|s| s.parse::<u8>().ok())
                .ok_or_else(|| USAGE.to_string())
        };
        let (m, n) = (parse(args.first())?, parse(args.get(1))?);
        if m == 0 || n == 0 || (m as usize) * (n as usize) > MAX_CELLS {
            return Err(format!(
                "class ({m}, {n}) is outside the enumerator's range"
            ));
        }
        (m, n, None, 2)
    } else {
        let machine = Machine::parse_standard(first).map_err(|e| e.to_string())?;
        let t = Table::from_machine(&machine).ok_or_else(|| "machine too large".to_string())?;
        (machine.states, machine.symbols, Some(vec![t]), 1)
    };
    let mut split = decide::Effort {
        rounds: 6,
        experiments: 3,
        max_states: MAX_DERIVED_STATES,
        max_span: 6,
        max_steps: 100_000,
    };
    let mut effort = rank::Effort::default();
    let mut learn_states = 40usize;
    let mut max_splits = 3usize;
    let mut threads = thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1)
        .min(8);
    let mut sample = 1u64;
    let mut out_path: Option<String> = None;
    let mut lean: Option<String> = None;
    let mut layout = cell::Layout {
        max_certs: 64,
        max_weight: u64::MAX,
        max_rows: 1024,
        file_chunks: 0,
        split_weight: u64::MAX,
        row_weight: 0,
    };
    let mut lean_root: Option<String> = None;
    let mut slice = (0u64, 1u64);
    let mut families: Vec<&'static family::Family> = Vec::new();
    let mut cert_files: Vec<String> = Vec::new();
    let mut certs_out: Option<String> = None;
    let (mut no_search, mut allow_missing) = (false, false);
    let mut family_term: Option<String> = None;
    let mut family_imports: Vec<String> = Vec::new();
    let mut proved_files: Vec<String> = Vec::new();
    let mut exempt: Vec<String> = Vec::new();
    let mut refine: Vec<String> = Vec::new();
    let mut closed: Vec<String> = Vec::new();
    let mut closed_starts: Vec<String> = Vec::new();
    let mut time_limit: Option<f64> = None;
    let mut split_out: Option<String> = None;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        match flag {
            "--no-search" => {
                no_search = true;
                continue;
            }
            "--allow-missing" => {
                allow_missing = true;
                continue;
            }
            "--sweep" => {
                effort.sweep = true;
                continue;
            }
            _ => {}
        }
        let val = args
            .get(i)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        let bad = || format!("invalid value '{val}' for {flag}");
        match flag {
            "--max-span" => split.max_span = val.parse().map_err(|_| bad())?,
            "--max-steps" => split.max_steps = val.parse().map_err(|_| bad())?,
            "--max-states" => split.max_states = val.parse().map_err(|_| bad())?,
            "--experiments" => split.experiments = val.parse().map_err(|_| bad())?,
            "--rounds" => split.rounds = val.parse().map_err(|_| bad())?,
            "--learn-states" => learn_states = val.parse().map_err(|_| bad())?,
            "--splits" => max_splits = val.parse().map_err(|_| bad())?,
            "--shapes" => effort.shapes = parse_shapes(val).ok_or_else(bad)?,
            "--conflicts" => effort.total_conflicts = val.parse().map_err(|_| bad())?,
            "--first-conflicts" => effort.first_conflicts = val.parse().map_err(|_| bad())?,
            "--grow-conflicts" => effort.grow_conflicts = val.parse().map_err(|_| bad())?,
            "--all-conflicts" => effort.all_conflicts = val.parse().map_err(|_| bad())?,
            "--threads" => threads = val.parse().map_err(|_| bad())?,
            "--sample" => sample = val.parse().map_err(|_| bad())?,
            "--out" => out_path = Some(val.clone()),
            "--lean" => lean = Some(val.clone()),
            "--chunk-certs" => layout.max_certs = val.parse().map_err(|_| bad())?,
            "--chunk-rows" => layout.max_rows = val.parse().map_err(|_| bad())?,
            "--chunk-weight" => layout.max_weight = val.parse().map_err(|_| bad())?,
            "--file-chunks" => layout.file_chunks = val.parse().map_err(|_| bad())?,
            "--split-weight" => layout.split_weight = val.parse().map_err(|_| bad())?,
            "--row-weight" => layout.row_weight = val.parse().map_err(|_| bad())?,
            "--lean-root" => lean_root = Some(val.clone()),
            "--exempt" => exempt.push(val.clone()),
            "--refine" => refine.push(val.clone()),
            // `--closed @FILE` reads one pattern a line (blank lines and `#` comments
            // skipped), for unions too long for the command line.
            "--closed" => match val.strip_prefix('@') {
                Some(path) => {
                    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
                    closed.extend(
                        text.lines()
                            .map(str::trim)
                            .filter(|l| !l.is_empty() && !l.starts_with('#'))
                            .map(String::from),
                    );
                }
                None => closed.push(val.clone()),
            },
            "--closed-start" => closed_starts.push(val.clone()),
            // `--closed-search CONFIG:K` adds the closed set `utmost closed --start CONFIG
            // --search K` finds (kept with the starts, told apart by the suffix).
            "--closed-search" => closed_starts.push(format!("search:{val}")),
            "--time-limit" => {
                time_limit = Some(
                    val.parse::<f64>()
                        .ok()
                        .filter(|s| *s > 0.0)
                        .ok_or_else(bad)?,
                )
            }
            "--from" => tables = Some(read_machine_list(val, m, n)?),
            "--slice" => {
                slice = val
                    .split_once('/')
                    .and_then(|(i, k)| Some((i.parse::<u64>().ok()?, k.parse::<u64>().ok()?)))
                    .filter(|&(i, k)| i < k)
                    .ok_or_else(bad)?
            }
            "--families" => families = family::parse_list(val, m, n)?,
            "--certs" => cert_files.push(val.clone()),
            "--certs-out" => certs_out = Some(val.clone()),
            "--family-term" => family_term = Some(val.clone()),
            "--family-import" => family_imports.push(val.clone()),
            "--proved" => proved_files.push(val.clone()),
            "--split-out" => split_out = Some(val.clone()),
            _ => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }
    if split.max_span == 0 || split.max_span > MAX_SPAN || sample == 0 || max_splits == 0 {
        return Err(USAGE.to_string());
    }
    if layout.max_certs == 0 || layout.max_rows == 0 || layout.max_weight == 0 {
        return Err("--chunk-certs, --chunk-rows and --chunk-weight must be positive".into());
    }
    if lean_root.is_none() && layout.file_chunks > 0 {
        return Err("--file-chunks writes several modules and needs --lean-root".into());
    }
    if lean_root.is_some() && !(class && lean.is_some()) {
        return Err("--lean-root goes with --lean on a class".into());
    }
    if !class {
        let table = tables.as_ref().and_then(|l| l.first().copied()).unwrap();
        effort.deadline = deadline_in(time_limit);
        return one(
            &table,
            split,
            &effort,
            learn_states,
            max_splits,
            OneOutput {
                lean: lean.as_deref(),
                exempt: &exempt,
                refine: &refine,
                closed: &closed,
                closed_starts: &closed_starts,
                certs_out: certs_out.as_deref(),
            },
        );
    }
    if !exempt.is_empty() || !refine.is_empty() || !closed.is_empty() || !closed_starts.is_empty() {
        return Err("--exempt goes with one machine".into());
    }
    if split_out.is_some() && (lean.is_none() || lean_root.is_none() || cert_files.is_empty()) {
        return Err("--split-out needs --certs, --lean and --lean-root".into());
    }
    if lean.is_some() && split_out.is_none() && (tables.is_some() || sample > 1 || slice.1 > 1) {
        return Err(
            "--lean for a class needs every machine of it: drop --from, --sample and --slice"
                .into(),
        );
    }
    if lean.is_some() && !families.is_empty() && family_term.is_none() {
        return Err("--lean with --families needs --family-term, the Lean family the table is checked against".into());
    }
    if families.is_empty() && (family_term.is_some() || !family_imports.is_empty()) {
        return Err("--family-term and --family-import go with --families".into());
    }
    let keep = lean.is_some() || certs_out.is_some();
    let mut stored: HashMap<u128, cell::Entry> = HashMap::new();
    for path in &cert_files {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let lines: Vec<(usize, &str)> = text
            .lines()
            .enumerate()
            .filter(|(_, line)| !line.trim().is_empty() && !line.starts_with('#'))
            .collect();
        let workers = threads.max(1).min(lines.len().max(1));
        if workers == 1 || lines.len() < 64 {
            for &(number, line) in &lines {
                let entry = cell::Entry::parse_line(m, n, line)
                    .map_err(|e| format!("{path}:{}: {e}", number + 1))?;
                stored.insert(entry.table.index(), entry);
            }
        } else {
            let chunk_size = lines.len().div_ceil(workers);
            let parts: Vec<Result<Vec<cell::Entry>, String>> = thread::scope(|scope| {
                let handles: Vec<_> = lines
                    .chunks(chunk_size)
                    .map(|chunk| {
                        scope.spawn(move || {
                            let mut out = Vec::with_capacity(chunk.len());
                            for &(number, line) in chunk {
                                let entry = cell::Entry::parse_line(m, n, line)
                                    .map_err(|e| format!("{path}:{}: {e}", number + 1))?;
                                out.push(entry);
                            }
                            Ok(out)
                        })
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for part in parts {
                for entry in part? {
                    stored.insert(entry.table.index(), entry);
                }
            }
        }
    }

    if let (Some(path), Some(module), Some(root)) = (&split_out, &lean, &lean_root) {
        let max = if layout.split_weight == u64::MAX {
            150_000
        } else {
            layout.split_weight
        };
        let mut codes: Vec<u128> = stored.keys().copied().collect();
        codes.sort_unstable();
        let mut lines = String::new();
        for code in &codes {
            let (modules, p) = cell::split_modules(&stored[code], module, max);
            // Named by the certificate's own module, so that the check for
            // part modules left over looks only at its own directory.
            write_modules(root, &p.import, &modules)?;
            lines.push_str(&format!(
                "{}\t{}\t{}\t{}\n",
                p.table.to_machine().format_standard(),
                p.decider,
                p.theorem,
                p.import
            ));
        }
        std::fs::write(path, lines).map_err(|e| format!("{path}: {e}"))?;
        eprintln!(
            "split {} certificates into modules under {root}; their theorems are listed in {path}",
            codes.len()
        );
        return Ok(());
    }

    // The machines with a theorem of their own, by code. One that is not a
    // row of the table (it is not the least machine of its orbit, or it has
    // no halting transition, or a family or a stored certificate already
    // settles it) is reported and left out.
    let mut proved: HashMap<u128, cell::Proved> = HashMap::new();
    let en_check = (!proved_files.is_empty()).then(|| Enumerator::new(m, n));
    for path in &proved_files {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        for (number, line) in text.lines().enumerate() {
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            let p = cell::Proved::parse_line(m, n, line)
                .map_err(|e| format!("{path}:{}: {e}", number + 1))?;
            let spec = p.table.to_machine().format_standard();
            let why = if p.table.halt_count() == 0 {
                Some("has no halting transition")
            } else if !en_check.as_ref().unwrap().is_canonical(&p.table) {
                Some("is not the least machine of its orbit")
            } else if family::first(&families, &p.table).is_some() {
                Some("is decided by a family")
            } else if stored.contains_key(&p.table.index()) {
                Some("has a certificate")
            } else {
                None
            };
            match why {
                Some(why) => eprintln!(
                    "{path}:{}: {spec} {why}; its theorem is not used",
                    number + 1
                ),
                None => {
                    proved.insert(p.table.index(), p);
                }
            }
        }
    }

    let started = Instant::now();
    let init = || {
        (
            Surveyor::new(n, split.max_steps).with_max_states(learn_states),
            Vec::<Row>::new(),
            vec![0u64; families.len() + 1],
        )
    };
    let visit = |state: &mut (Surveyor, Vec<Row>, Vec<u64>), t: &Table| {
        if t.halt_count() == 0
            || (sample > 1 && !sample_hash(t).is_multiple_of(sample))
            || sample_hash(t) / 7 % slice.1 != slice.0
        {
            return;
        }
        if let Some(which) = family::first(&families, t) {
            state.2[which] += 1;
            return;
        }
        let code = t.index();
        if proved.contains_key(&code) {
            state.2[families.len()] += 1;
            return;
        }
        let machine = t.to_machine().format_standard();
        let blank = |machine: String, micros: u64| Row {
            machine,
            split: None,
            transitions: 0,
            remaining: 0,
            origins: Vec::new(),
            conflicts: 0,
            tried: 0,
            micros,
            timed_out: false,
            entry: None,
            stored: false,
        };
        if let Some(e) = stored.get(&code) {
            state.1.push(Row {
                split: Some((e.cert.kl, e.cert.kr, "file".to_string())),
                entry: keep.then(|| cell::Entry {
                    table: e.table,
                    cert: e.cert.clone(),
                    levels: e.levels.clone(),
                }),
                stored: true,
                ..blank(machine, 0)
            });
            return;
        }
        if no_search {
            state.1.push(blank(machine, 0));
            return;
        }
        let clock = Instant::now();
        let effort = rank::Effort {
            deadline: deadline_in(time_limit),
            ..effort.clone()
        };
        let ranked = rank_machine(&mut state.0, t, split, &effort, max_splits);
        let timed_out =
            effort.out_of_time() && !ranked.as_ref().is_some_and(|r| r.found.complete());
        let micros = clock.elapsed().as_micros() as u64;
        state.1.push(match ranked {
            None => Row {
                timed_out,
                ..blank(machine, micros)
            },
            Some(r) => Row {
                machine,
                split: Some((r.cert.kl, r.cert.kr, r.source)),
                transitions: r.found.transitions,
                remaining: r.found.remaining,
                origins: r.found.origins,
                conflicts: r.found.conflicts,
                tried: r.tried,
                micros,
                timed_out,
                entry: (keep && r.found.remaining == 0).then_some(cell::Entry {
                    table: *t,
                    cert: r.cert,
                    levels: r.found.levels,
                }),
                stored: false,
            },
        });
    };
    let mut by_family = vec![0u64; families.len() + 1];
    let mut merge = |parts: Vec<(Vec<Row>, Vec<u64>)>| -> Vec<Row> {
        let mut rows = Vec::new();
        for (part, counts) in parts {
            rows.extend(part);
            for (total, count) in by_family.iter_mut().zip(counts) {
                *total += count;
            }
        }
        rows
    };
    let mut rows: Vec<Row> = match &tables {
        Some(list) => {
            let cursor = AtomicUsize::new(0);
            thread::scope(|scope| {
                let handles: Vec<_> = (0..threads.max(1).min(list.len().max(1)))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut state = init();
                            loop {
                                let i = cursor.fetch_add(1, Ordering::Relaxed);
                                if i >= list.len() {
                                    break;
                                }
                                visit(&mut state, &list[i]);
                            }
                            (state.1, state.2)
                        })
                    })
                    .collect();
                merge(handles.into_iter().map(|h| h.join().unwrap()).collect())
            })
        }
        None => {
            let en = Enumerator::new(m, n);
            let prefixes = en.prefixes(3);
            let cursor = AtomicUsize::new(0);
            thread::scope(|scope| {
                let handles: Vec<_> = (0..threads.max(1))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut state = init();
                            loop {
                                let i = cursor.fetch_add(1, Ordering::Relaxed);
                                if i >= prefixes.len() {
                                    break;
                                }
                                en.for_each(&prefixes[i], &mut |t: &Table| visit(&mut state, t));
                            }
                            (state.1, state.2)
                        })
                    })
                    .collect();
                merge(handles.into_iter().map(|h| h.join().unwrap()).collect())
            })
        }
    };
    rows.sort_by(|a, b| a.machine.cmp(&b.machine));
    let wall = started.elapsed().as_secs_f64();

    let (mut no_split, mut ranked, mut stuck, mut free_only, mut no_levels, mut later_split) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut from_file = 0u64;
    let mut by_levels: BTreeMap<usize, u64> = BTreeMap::new();
    let mut by_origin: BTreeMap<Origin, u64> = BTreeMap::new();
    let mut by_hardest: BTreeMap<Origin, u64> = BTreeMap::new();
    let (mut most_levels, mut most_classes, mut slowest): (
        Option<&Row>,
        Option<&Row>,
        Option<&Row>,
    ) = (None, None, None);
    let (mut conflicts, mut cpu) = (0u64, 0u64);
    let classes = |r: &Row| {
        r.split
            .as_ref()
            .map_or(0, |(kl, kr, _)| kl * kr * m as usize * n as usize)
    };
    for row in &rows {
        conflicts += row.conflicts;
        cpu += row.micros;
        if slowest.is_none_or(|s| row.micros > s.micros) {
            slowest = Some(row);
        }
        if row.split.is_none() {
            no_split += 1;
            continue;
        }
        if !row.ranked() {
            stuck += 1;
            continue;
        }
        ranked += 1;
        if row.stored {
            from_file += 1;
            continue;
        }
        later_split += (row.tried > 1) as u64;
        no_levels += row.origins.is_empty() as u64;
        free_only += row.origins.iter().all(|&o| o == Origin::Free) as u64;
        *by_levels.entry(row.origins.len()).or_default() += 1;
        for &o in &row.origins {
            *by_origin.entry(o).or_default() += 1;
        }
        if let Some(&hardest) = row.origins.iter().max() {
            *by_hardest.entry(hardest).or_default() += 1;
        }
        if most_levels.is_none_or(|s| row.origins.len() > s.origins.len()) {
            most_levels = Some(row);
        }
        if most_classes.is_none_or(|s| classes(row) > classes(s)) {
            most_classes = Some(row);
        }
    }
    // With --lean the module goes to standard output and the counts to
    // standard error.
    macro_rules! say {
        ($($t:tt)*) => {
            if keep { eprintln!($($t)*) } else { println!($($t)*) }
        };
    }
    say!(
        "class=({m}, {n}) machines={}{}{} max_span={} max_steps={} rounds<={} experiments<={} learn_states={learn_states} splits<={max_splits}",
        rows.len(),
        if sample > 1 { format!(" (sample 1 in {sample})") } else { String::new() },
        if slice.1 > 1 { format!(" (part {} of {})", slice.0, slice.1) } else { String::new() },
        split.max_span,
        split.max_steps,
        split.rounds,
        split.experiments
    );
    let shapes: Vec<String> = effort
        .shapes
        .iter()
        .map(|&(d, b)| format!("{d}:{b}"))
        .collect();
    say!(
        "solver shapes (dimension:largest entry): {}; conflicts per machine <= {}",
        shapes.join(","),
        effort.total_conflicts
    );
    for (f, count) in families.iter().zip(&by_family) {
        say!(
            "decided by the family {} ({}), no certificate needed: {count}",
            f.name,
            f.lean
        );
    }
    if !proved_files.is_empty() {
        say!(
            "decided by a theorem of their own, no certificate needed: {}",
            by_family[families.len()]
        );
    }
    say!("closed set and rank, both checked: {ranked}");
    if !cert_files.is_empty() {
        say!("  of which read from a certificate file: {from_file}");
    }
    say!("  of which free levels only (no solver): {free_only}");
    say!("  of which no level at all (nothing steps between unmarked classes): {no_levels}");
    say!("  of which over a later closed set than the smallest: {later_split}");
    say!("closed set but no rank: {stuck}");
    if time_limit.is_some() {
        let cut = rows.iter().filter(|r| r.timed_out).count();
        say!("  cut off by the time limit, counted in the two lines around this one: {cut}");
    }
    say!(
        "no closed set settles the small start configurations{}: {no_split}",
        if no_search { ", or not searched" } else { "" }
    );
    let hist = |map: &BTreeMap<usize, u64>| {
        map.iter()
            .map(|(k, v)| format!("{k}:{v}"))
            .collect::<Vec<_>>()
            .join(" ")
    };
    say!("levels per rank (levels:machines): {}", hist(&by_levels));
    let origins = |map: &BTreeMap<Origin, u64>| {
        map.iter()
            .map(|(&k, v)| format!("{}:{v}", origin_name(k)))
            .collect::<Vec<_>>()
            .join(" ")
    };
    say!("levels by kind (kind:levels): {}", origins(&by_origin));
    say!(
        "machines by hardest level (kind:machines): {}",
        origins(&by_hardest)
    );
    let describe = |r: &Row| {
        let (kl, kr, source) = r.split.as_ref().unwrap();
        format!(
            "{} sides {kl}x{kr} ({source}), {} classes, {} transitions, {} levels, {} conflicts, {:.3}s",
            r.machine,
            classes(r),
            r.transitions,
            r.origins.len(),
            r.conflicts,
            r.micros as f64 / 1e6
        )
    };
    if let Some(r) = most_levels {
        say!("most levels: {}", describe(r));
    }
    if let Some(r) = most_classes {
        say!("largest certificate: {}", describe(r));
    }
    if let Some(r) = slowest {
        say!(
            "slowest machine: {} {:.3}s",
            r.machine,
            r.micros as f64 / 1e6
        );
    }
    say!(
        "solver conflicts: {conflicts}; time: {wall:.1}s wall on {threads} threads, {:.1}s summed over machines",
        cpu as f64 / 1e6
    );
    if let Some(path) = out_path {
        let file = File::create(&path).map_err(|e| format!("{path}: {e}"))?;
        let mut w = BufWriter::new(file);
        let io = |e: std::io::Error| format!("{path}: {e}");
        writeln!(
            w,
            "machine\twhy\tleft_states\tright_states\tsource\ttransitions\tlevels\tremaining\tconflicts\tsplits_tried\tseconds"
        )
        .map_err(io)?;
        let mut written = 0u64;
        for row in rows.iter().filter(|r| !r.ranked()) {
            written += 1;
            match &row.split {
                None => writeln!(
                    w,
                    "{}\t{}\t\t\t\t\t\t\t\t\t{:.3}",
                    row.machine,
                    if row.timed_out {
                        "timeout"
                    } else {
                        "no-closed-set"
                    },
                    row.micros as f64 / 1e6
                )
                .map_err(io)?,
                Some((kl, kr, source)) => writeln!(
                    w,
                    "{}\t{}\t{kl}\t{kr}\t{source}\t{}\t{}\t{}\t{}\t{}\t{:.3}",
                    row.machine,
                    if row.timed_out { "timeout" } else { "no-rank" },
                    row.transitions,
                    row.origins.len(),
                    row.remaining,
                    row.conflicts,
                    row.tried,
                    row.micros as f64 / 1e6
                )
                .map_err(io)?,
            }
        }
        say!("wrote {written} machines without a rank to {path}");
    }
    if let Some(path) = &certs_out {
        let file = File::create(path).map_err(|e| format!("{path}: {e}"))?;
        let mut w = BufWriter::new(file);
        let mut written = 0u64;
        for entry in rows.iter().filter_map(|r| r.entry.as_ref()) {
            writeln!(w, "{}", entry.to_line()).map_err(|e| format!("{path}: {e}"))?;
            written += 1;
        }
        say!("wrote {written} certificates to {path}");
    }
    if let Some(namespace) = lean {
        let missing = rows.len() - ranked as usize;
        if missing > 0 && !allow_missing {
            return Err(format!(
                "{missing} of {} machines have no rank, so the class has no table",
                rows.len()
            ));
        }
        if missing > 0 {
            eprintln!("{missing} machines have no certificate: the chunks that hold them will fail their checks");
        }
        let family_rows = by_family[..families.len()].iter().sum::<u64>() as usize;
        let mut cover = match family_term {
            None => cell::Cover::none(m, n),
            Some(term) => cell::Cover {
                term,
                imports: family_imports,
                rows: family_rows,
                families: families.clone(),
                ..cell::Cover::none(m, n)
            },
        };
        cover.proved = proved.into_values().collect();
        for row in rows.iter().filter(|r| r.entry.is_none()) {
            let machine = Machine::parse_standard(&row.machine).map_err(|e| e.to_string())?;
            cover
                .missing
                .push(Table::from_machine(&machine).ok_or("machine too large")?);
        }
        let entries: Vec<cell::Entry> = rows.into_iter().filter_map(|r| r.entry).collect();
        let command = format!("utmost rank {}", args.join(" "));
        let modules = cell::emit_lean(m, n, &entries, &cover, layout, &namespace, &command);
        match lean_root {
            None => print!("{}", modules[0].text),
            Some(root) => write_modules(&root, &namespace, &modules)?,
        }
    }
    Ok(())
}

/// Write emitted modules under the Lake source root `root`, each at the path
/// its name gives. Part modules left over from an earlier, longer layout would
/// sit there unimported, so finding one is an error.
fn write_modules(root: &str, module: &str, modules: &[cell::Module]) -> Result<(), String> {
    let path = |name: &str| Path::new(root).join(format!("{}.lean", name.replace('.', "/")));
    for emitted in modules {
        let file = path(&emitted.name);
        let io = |e: std::io::Error| format!("{}: {e}", file.display());
        if let Some(dir) = file.parent() {
            std::fs::create_dir_all(dir).map_err(io)?;
        }
        std::fs::write(&file, &emitted.text).map_err(io)?;
        eprintln!("wrote {} ({} bytes)", file.display(), emitted.text.len());
    }
    let dir = path(module).with_extension("");
    let mut stale: Vec<String> = Vec::new();
    if let Ok(listing) = std::fs::read_dir(&dir) {
        for item in listing.flatten() {
            let name = item.file_name().to_string_lossy().into_owned();
            let number = name
                .strip_prefix("Part")
                .and_then(|r| r.strip_suffix(".lean"));
            if number.is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
                && !modules.iter().any(|m| path(&m.name) == item.path())
            {
                stale.push(item.path().display().to_string());
            }
        }
    }
    if stale.is_empty() {
        Ok(())
    } else {
        stale.sort();
        Err(format!(
            "part modules from an earlier layout are left over, delete them: {}",
            stale.join(" ")
        ))
    }
}

/// What running the small configurations of an exempted set shows.
struct ExemptAudit {
    configs: u64,
    halted: u64,
    slowest_halt: u32,
    /// How many enter the closed set, and the longest run into it.
    absorbed: u64,
    longest_absorb: u32,
    /// The first configuration seen to do neither.
    stray: Option<String>,
}

/// Run every start configuration up to `max_span` that lies in `exempt`, for
/// at most `max_steps` steps or until it halts or enters the closed set
/// `cert`.
fn audit_exempt(
    table: &Table,
    cert: &Mitm,
    exempt: &Mitm,
    max_span: usize,
    max_steps: u32,
) -> ExemptAudit {
    let mut out = ExemptAudit {
        configs: 0,
        halted: 0,
        slowest_halt: 0,
        absorbed: 0,
        longest_absorb: 0,
        stray: None,
    };
    decide::for_each_start(
        table.m as usize,
        table.n as usize,
        max_span,
        |state, cells, head| {
            if !exempt.contains(state, cells, head) {
                return;
            }
            out.configs += 1;
            match decide::fate(table, cert, state, cells, head, max_steps) {
                decide::Fate::Halt(steps) => {
                    out.halted += 1;
                    out.slowest_halt = out.slowest_halt.max(steps);
                }
                decide::Fate::Absorbed(steps) => {
                    out.absorbed += 1;
                    out.longest_absorb = out.longest_absorb.max(steps);
                }
                decide::Fate::Unresolved => {
                    if out.stray.is_none() {
                        let digits = |c: &[u8]| c.iter().map(|x| x.to_string()).collect::<String>();
                        out.stray = Some(format!(
                            "{}:{}[{}]{}",
                            (b'A' + state as u8) as char,
                            digits(&cells[..head]),
                            cells[head],
                            digits(&cells[head + 1..])
                        ));
                    }
                }
            }
        },
    );
    out
}

/// `utmost rank <SPEC>`: one machine, with its levels listed or as Lean.
/// What `utmost rank` does with one machine besides searching: the Lean to
/// emit, the patterns to exempt and to refine the side automata by, and a
/// file to append the certificate to.
struct OneOutput<'a> {
    lean: Option<&'a str>,
    exempt: &'a [String],
    refine: &'a [String],
    closed: &'a [String],
    closed_starts: &'a [String],
    certs_out: Option<&'a str>,
}

fn one(
    table: &Table,
    split: decide::Effort,
    effort: &rank::Effort,
    learn_states: usize,
    max_splits: usize,
    out: OneOutput,
) -> Result<(), String> {
    let OneOutput {
        lean,
        exempt,
        refine,
        closed,
        closed_starts,
        certs_out,
    } = out;
    let machine = table.to_machine();
    let spec = machine.format_standard();
    if table.halt_count() == 0 {
        return Err(format!(
            "{spec} has no halting transition, so it never halts and needs no rank"
        ));
    }
    if lean.is_some()
        && (std::env::var_os("UTMOST_RANK_WITHIN").is_some()
            || std::env::var_os("UTMOST_RANK_CHAIN").is_some())
    {
        // The emitted theorem would take the exempted classes (here the
        // complement of a closure) as configurations that settle.
        return Err("UTMOST_RANK_WITHIN and UTMOST_RANK_CHAIN have no Lean emission".into());
    }
    let clock = Instant::now();
    let given = pattern::parse_all(table.m as usize, table.n as usize, exempt)?;
    let mut refined = pattern::parse_all(table.m as usize, table.n as usize, refine)?;
    // Side automata written out by hand or by a script (`docket4x2/gsides.py`), to refine by
    // as a pattern's are: UTMOST_RANK_SIDES names a file of one line `kl kr dl dr`, tab
    // separated, the transitions as in a certificate line. Nothing is marked by them.
    if let Some(path) = std::env::var_os("UTMOST_RANK_SIDES") {
        let text = std::fs::read_to_string(&path)
            .map_err(|e| format!("{}: {e}", path.to_string_lossy()))?;
        let f: Vec<&str> = text.trim().split('\t').collect();
        if f.len() != 4 {
            return Err("UTMOST_RANK_SIDES: expected kl, kr, dl, dr".into());
        }
        let (m, n) = (table.m as usize, table.n as usize);
        let num = |s: &str| {
            s.trim()
                .parse::<usize>()
                .map_err(|_| format!("bad number '{s}'"))
        };
        let (kl, kr) = (num(f[0])?, num(f[1])?);
        let list = |s: &str, k: usize| -> Result<Vec<u32>, String> {
            let v: Vec<u32> = s
                .split(',')
                .map(|x| {
                    x.trim()
                        .parse::<u32>()
                        .map_err(|_| format!("bad state '{x}'"))
                })
                .collect::<Result<_, _>>()?;
            if v.len() != k * n || v.iter().any(|&x| x as usize >= k) || v[0] != 0 {
                return Err(format!(
                    "a side automaton does not have {k} states with 0 fixed on blanks"
                ));
            }
            Ok(v)
        };
        let sides = Mitm {
            m,
            n,
            kl,
            kr,
            dl: list(f[2], kl)?,
            dr: list(f[3], kr)?,
            nonhalt: vec![false; kl * m * n * kr],
        };
        refined = Some(match refined {
            None => sides,
            Some(r) => decide::union(&r, &sides),
        });
    }
    let mut closed_given = pattern::parse_all(table.m as usize, table.n as usize, closed)?;
    // `--closed-start` adds, for each start, the least local closed set containing it
    // (window 1 to 8, the first that holds no halting class), as `utmost closed` finds.
    for text in closed_starts {
        if let Some(rest) = text.strip_prefix("search:") {
            let (cfg, bound) = rest
                .rsplit_once(':')
                .and_then(|(c, b)| Some((c, b.parse::<usize>().ok()?)))
                .ok_or_else(|| format!("--closed-search: cannot read '{rest}' (CONFIG:BOUND)"))?;
            let st = crate::survey::Start::parse(cfg)
                .ok_or_else(|| format!("--closed-search: cannot read '{cfg}'"))?;
            let mut limits = crate::search::Limits::new(bound);
            limits.max_derived = MAX_DERIVED_STATES;
            let cells = &st.cells[..st.span as usize];
            let report =
                crate::search::search(table, st.state as usize, cells, st.head as usize, &limits);
            let c = report
                .found
                .ok_or_else(|| format!("--closed-search: no closed set found for {cfg}"))?
                .cert;
            closed_given = Some(match closed_given {
                None => c,
                Some(g) => decide::union(&g, &c),
            });
            continue;
        }
        let st = crate::survey::Start::parse(text)
            .ok_or_else(|| format!("--closed-start: cannot read '{text}'"))?;
        let cells = &st.cells[..st.span as usize];
        let c = (1..=8)
            .find_map(|w| Mitm::local_closure(table, st.state as usize, cells, st.head as usize, w))
            .ok_or_else(|| format!("--closed-start: no local closed set contains {text}"))?;
        closed_given = Some(match closed_given {
            None => c,
            Some(g) => decide::union(&g, &c),
        });
    }
    if let Some(c) = &closed_given {
        if !c.check(table) {
            return Err(format!(
                "{spec}: the closed set given by --closed fails its check (it is not closed, or holds a halting class)"
            ));
        }
    }
    let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(learn_states);
    let r = rank_machine_exempting(
        &mut surveyor,
        table,
        split,
        effort,
        max_splits,
        Given {
            exempt: given.as_ref(),
            refine: refined.as_ref(),
            closed: closed_given.as_ref(),
        },
    )
    .ok_or_else(|| {
        if effort.out_of_time() {
            return format!("{spec}: the time limit passed before a closed set was found");
        }
        format!(
            "{spec}: no closed set settles every start configuration up to span {} within {} steps",
            split.max_span, split.max_steps
        )
    })?;
    let seconds = clock.elapsed().as_secs_f64();
    let (c, f) = (&r.cert, &r.found);
    let mut report: Vec<String> = Vec::new();
    report.push(format!(
        "machine={spec} side_states={}x{} source={} classes={} marked={} transitions={}",
        c.kl,
        c.kr,
        r.source,
        c.nonhalt.len(),
        c.marked(),
        f.transitions
    ));
    report.push(format!(
        "start configurations up to span {}: {} in the set, {} halt (slowest {}), {} enter the set (longest {})",
        split.max_span, r.audit.marked, r.audit.halted, r.audit.max_halt, r.audit.absorbed, r.audit.max_absorb
    ));
    if let Some(e) = r
        .exempt
        .as_ref()
        .filter(|_| std::env::var_os("UTMOST_RANK_WITHIN").is_none())
    {
        let a = audit_exempt(table, c, e, split.max_span, split.max_steps);
        report.push(format!(
            "exempt: {} ({} classes); of its {} start configurations up to span {}, {} halt (slowest {}), {} enter the set (longest {})",
            exempt.join(" "),
            e.marked(),
            a.configs,
            split.max_span,
            a.halted,
            a.slowest_halt,
            a.absorbed,
            a.longest_absorb
        ));
        if let Some(stray) = a.stray {
            return Err(format!(
                "{spec}: {stray} is exempted and neither halts nor enters the closed set within {} steps",
                split.max_steps
            ));
        }
    }
    let mut live = f.transitions;
    for (i, (level, (&origin, &removed))) in f
        .levels
        .iter()
        .zip(f.origins.iter().zip(&f.removed))
        .enumerate()
    {
        report.push(format!(
            "  level {}: {} d={} largest entry {}, strict on {removed} of {live}",
            i + 1,
            match origin {
                Origin::Free => "free".to_string(),
                Origin::Solved { d, bound } => format!("solver {d}:{bound}"),
            },
            level.d,
            level.max_entry()
        ));
        live -= removed;
    }
    let dims: Vec<String> = f.levels.iter().map(|l| l.d.to_string()).collect();
    report.push(format!(
        "{}: {} levels, dimensions [{}], {} conflicts, {} closed set(s) tried, {seconds:.2}s",
        if f.complete() {
            "rank found and checked"
        } else {
            "NO RANK"
        },
        f.levels.len(),
        dims.join(","),
        f.conflicts,
        r.tried
    ));
    if !f.complete() {
        report.push(format!(
            "{} class transitions are left with no strict level",
            f.remaining
        ));
        if effort.out_of_time() {
            report.push("the time limit passed before the search was done".to_string());
        }
    }
    // A diagnostic for searches finished elsewhere (`docket4x2/lplevels.py`):
    // the closed set and whatever levels were found, complete or not, in the
    // line format below. Not read back by `--certs` unless the rank is complete.
    if let (Some(path), None) = (std::env::var_os("UTMOST_RANK_PARTIAL"), &r.exempt) {
        let entry = cell::Entry {
            table: *table,
            cert: c.clone(),
            levels: f.levels.clone(),
        };
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .map_err(|e| format!("{}: {e}", path.to_string_lossy()))?;
        writeln!(file, "{}", entry.to_line()).map_err(|e| format!("{e}"))?;
    }
    // The same for an exempt search (`docket4x2/garbage/`, which prepends
    // garbage levels and so needs the exempt rank's levels): the line over the
    // product automata, with the exempted classes as one more hex field.
    if let (Some(path), Some(e)) = (std::env::var_os("UTMOST_RANK_EXEMPT_OUT"), &r.exempt) {
        let entry = cell::Entry {
            table: *table,
            cert: c.clone(),
            levels: f.levels.clone(),
        };
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .map_err(|e| format!("{}: {e}", path.to_string_lossy()))?;
        writeln!(
            file,
            "{}\t{}\t{}",
            entry.to_line(),
            cell::bits_hex(&e.nonhalt),
            f.complete()
        )
        .map_err(|e| format!("{e}"))?;
    }
    if let (Some(path), true, None) = (certs_out, f.complete(), &r.exempt) {
        // One line in the format `--certs` reads, appended so that a list of
        // machines can be run one at a time into the same file.
        let entry = cell::Entry {
            table: *table,
            cert: c.clone(),
            levels: f.levels.clone(),
        };
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|e| format!("{path}: {e}"))?;
        writeln!(file, "{}", entry.to_line()).map_err(|e| format!("{path}: {e}"))?;
    }
    match lean {
        None => {
            for line in &report {
                println!("{line}");
            }
        }
        Some(name) => {
            for line in &report {
                eprintln!("{line}");
            }
            if !f.complete() {
                return Err("no rank to emit".into());
            }
            print!("{}", emit::emit_lean(&machine, name));
            println!();
            print!("{}", c.emit_lean(&format!("{name}Closed")));
            println!();
            println!("theorem {name}Closed_check : {name}Closed.check {name} = true := by decide +kernel");
            println!();
            if let Some(e) = &r.exempt {
                println!(
                    "/-- The configurations exempted from the rank: `{}`. -/",
                    exempt.join("`, `")
                );
                println!(
                    "def {name}Exempt : Nat → Nat → Nat → Nat → Bool :=\n  {}",
                    e.lean_marks()
                );
                println!();
            }
            print!("{}", rank::emit_lean(c, &f.levels, name));
            println!();
            if r.exempt.is_some() {
                print!("{}", rank::emit_lean_theorem_exempt(name));
            } else {
                print!("{}", rank::emit_lean_theorem(name));
            }
        }
    }
    if f.complete() {
        Ok(())
    } else {
        Err(format!("{spec}: no rank found"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exempting(spec: &str, patterns: &[&str]) -> (Table, Ranked, ExemptAudit) {
        let split = decide::Effort {
            rounds: 6,
            experiments: 3,
            max_states: MAX_DERIVED_STATES,
            max_span: 6,
            max_steps: 100_000,
        };
        let table = Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap();
        let patterns: Vec<String> = patterns.iter().map(|p| p.to_string()).collect();
        let given = pattern::parse_all(table.m as usize, table.n as usize, &patterns).unwrap();
        let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(40);
        let r = rank_machine_exempting(
            &mut surveyor,
            &table,
            split,
            &rank::Effort::default(),
            1,
            Given {
                exempt: given.as_ref(),
                ..Given::default()
            },
        )
        .expect("no closed set");
        let audit = audit_exempt(
            &table,
            &r.cert,
            r.exempt.as_ref().unwrap(),
            split.max_span,
            split.max_steps,
        );
        (table, r, audit)
    }

    /// Two `(4, 2)` counters whose ranks need a level of 3 by 3 matrices (and
    /// one the third closed set of the alternation). The solver and the level
    /// encoding of 2026-12-25's speed-up missed both within the default
    /// budgets; this holds the search to finding them.
    #[test]
    fn counters_with_a_three_by_three_level_rank() {
        let split = decide::Effort {
            rounds: 6,
            experiments: 3,
            max_states: MAX_DERIVED_STATES,
            max_span: 6,
            max_steps: 100_000,
        };
        for spec in ["0LB---_1RC1LB_0LB1RD_0RA0RC", "1LB---_1LC1RB_0RB1LD_1LA0LC"] {
            let table = Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap();
            let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(40);
            let r = rank_machine(&mut surveyor, &table, split, &rank::Effort::default(), 3)
                .expect("no closed set");
            assert!(r.found.complete(), "{spec}: no rank");
            assert!(rank::check(&r.cert, &table, &r.found.levels), "{spec}");
        }
    }

    /// The three machines of cell `(4, 2)` whose loops need no input have no
    /// rank outside a closed set. Each has one once a cut through its loop is
    /// exempted, the closed set still passes its check over the product
    /// automata, and the rank passes its own with the exempt classes marked.
    #[test]
    fn exempting_a_loop_that_needs_no_input_leaves_a_rank() {
        for (spec, cut) in [
            ("---0LB_1RB1RC_1LA0RD_1LA1RD", "B:1*[0]01+"),
            ("---0LB_1RB1RC_0LD0RD_1LA1RD", "B:1*[0]01+"),
            ("---1LB_0RC0RB_1LD1RC_1LD1LA", "B:.*[1]111"),
        ] {
            let (table, r, audit) = exempting(spec, &[cut]);
            let exempt = r.exempt.as_ref().unwrap();
            assert!(r.found.complete(), "{spec}: no rank");
            assert!(r.cert.check(&table), "{spec}");
            assert!(
                rank::check(&r.cert.with_marks(exempt), &table, &r.found.levels),
                "{spec}"
            );
            assert!(
                !rank::check(&r.cert, &table, &r.found.levels),
                "{spec}: the rank needs no exemption"
            );
            assert!(audit.configs > 0 && audit.stray.is_none(), "{spec}");
            assert_eq!(audit.halted + audit.absorbed, audit.configs, "{spec}");
            // The first two loops always end. The third holds configurations
            // of both kinds.
            assert_eq!(audit.absorbed > 0, cut == "B:.*[1]111", "{spec}");
        }
    }

    /// A set with a configuration that neither halts nor enters the closed
    /// set in the time allowed is reported, with that configuration.
    /// `---1LB_1RC1LB_1LD0RB_1LA0LC` halts from everywhere, so its closed set
    /// is empty and its side automata have one state each, over which the
    /// search finds no rank. Over automata refined by `A:[0](10)*` it finds
    /// one, the certificate is an ordinary one (nothing more marked), and
    /// both pass their checks.
    #[test]
    fn refining_the_side_automata_leaves_a_rank() {
        let split = decide::Effort {
            rounds: 6,
            experiments: 3,
            max_states: MAX_DERIVED_STATES,
            max_span: 6,
            max_steps: 100_000,
        };
        let spec = "---1LB_1RC1LB_1LD0RB_1LA0LC";
        let table = Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap();
        let refine = pattern::parse_all(4, 2, &["A:[0](10)*".to_string()]).unwrap();
        let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(40);
        let r = rank_machine_exempting(
            &mut surveyor,
            &table,
            split,
            &rank::Effort::default(),
            1,
            Given {
                refine: refine.as_ref(),
                ..Given::default()
            },
        )
        .expect("no closed set");
        assert!(r.found.complete(), "no rank over the refined automata");
        assert!(r.exempt.is_none());
        assert_eq!((r.cert.kl, r.cert.kr), (2, 4));
        assert_eq!(r.cert.marked(), 0);
        assert!(r.cert.check(&table));
        assert!(rank::check(&r.cert, &table, &r.found.levels));
    }

    #[test]
    fn a_stray_exempt_configuration_is_reported() {
        // State `A` of this machine walks right for ever, and the closed set
        // given here is empty.
        let table =
            Table::from_machine(&Machine::parse_standard("1RA1RA_------").unwrap()).unwrap();
        let empty = Mitm::over(2, 2, Side::window(2, 0), Side::window(2, 0));
        let all = pattern::parse(2, 2, "A:.*[1].*").unwrap();
        let (cert, all) = pattern::over_product(&empty, &all);
        let audit = audit_exempt(&table, &cert, &all, 3, 1_000);
        assert!(audit.stray.is_some());
        assert!(audit.halted + audit.absorbed < audit.configs);
    }
}
