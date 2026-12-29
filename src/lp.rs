//! A small dense simplex for `max c·x` subject to `A x ≤ b`, `x ≥ 0`, with
//! `b ≥ 0`, so the slack basis is feasible from the start and one phase
//! suffices.
//!
//! The arithmetic is `f64` and nothing downstream trusts it: callers turn the
//! solution into integers and check those exactly. Pivots follow Dantzig's
//! rule with Bland's rule after a run of degenerate pivots, which keeps the
//! method from cycling on the very degenerate problems the ranking search
//! poses (most right-hand sides are 0).

/// The problem, row by row.
#[derive(Clone, Debug, Default)]
pub struct Lp {
    pub n: usize,
    pub rows: Vec<(Vec<(usize, f64)>, f64)>,
    pub obj: Vec<(usize, f64)>,
}

/// What the solver found.
#[derive(Clone, Debug)]
pub enum Solution {
    Optimal { x: Vec<f64>, value: f64 },
    Unbounded,
    /// Pivot limit reached.
    Stalled,
}

impl Lp {
    pub fn new(n: usize) -> Lp {
        Lp {
            n,
            rows: Vec::new(),
            obj: Vec::new(),
        }
    }

    /// Add `Σ coef·x ≤ rhs`, `rhs ≥ 0`.
    pub fn le(&mut self, coefs: Vec<(usize, f64)>, rhs: f64) {
        assert!(rhs >= 0.0, "lp: a negative right-hand side");
        self.rows.push((coefs, rhs));
    }

    pub fn solve(&self, max_pivots: usize) -> Solution {
        let m = self.rows.len();
        let n = self.n;
        let cols = n + m + 1;
        // Tableau: rows 0..m the constraints (slack j = n + i), row m the
        // objective as `z - c·x = 0`.
        let mut t = vec![0f64; (m + 1) * cols];
        let idx = |r: usize, c: usize| r * cols + c;
        for (i, (coefs, rhs)) in self.rows.iter().enumerate() {
            for &(j, v) in coefs {
                t[idx(i, j)] += v;
            }
            t[idx(i, n + i)] = 1.0;
            t[idx(i, cols - 1)] = *rhs;
        }
        for &(j, v) in &self.obj {
            t[idx(m, j)] -= v;
        }
        let mut basis: Vec<usize> = (n..n + m).collect();
        let eps = 1e-9;
        let mut degenerate_run = 0usize;
        for _ in 0..max_pivots {
            let bland = degenerate_run > 50;
            // Entering column.
            let mut enter = None;
            let mut best = -eps;
            for j in 0..n + m {
                let v = t[idx(m, j)];
                if v < -eps {
                    if bland {
                        enter = Some(j);
                        break;
                    }
                    if v < best {
                        best = v;
                        enter = Some(j);
                    }
                }
            }
            let Some(e) = enter else {
                let mut x = vec![0f64; n];
                for (i, &b) in basis.iter().enumerate() {
                    if b < n {
                        x[b] = t[idx(i, cols - 1)];
                    }
                }
                return Solution::Optimal {
                    x,
                    value: t[idx(m, cols - 1)],
                };
            };
            // Leaving row: minimum ratio, ties to the smallest basic index.
            let mut leave = None;
            let mut ratio = f64::INFINITY;
            for i in 0..m {
                let a = t[idx(i, e)];
                if a > eps {
                    let r = t[idx(i, cols - 1)] / a;
                    let better = match leave {
                        None => true,
                        Some(l) => {
                            r < ratio - 1e-12 || (r <= ratio + 1e-12 && basis[i] < basis[l])
                        }
                    };
                    if better {
                        ratio = r;
                        leave = Some(i);
                    }
                }
            }
            let Some(l) = leave else {
                return Solution::Unbounded;
            };
            if ratio < 1e-12 {
                degenerate_run += 1;
            } else {
                degenerate_run = 0;
            }
            // Pivot.
            let p = t[idx(l, e)];
            for c in 0..cols {
                t[idx(l, c)] /= p;
            }
            for r in 0..=m {
                if r == l {
                    continue;
                }
                let f = t[idx(r, e)];
                if f.abs() > 0.0 {
                    for c in 0..cols {
                        let v = t[idx(l, c)];
                        if v != 0.0 {
                            t[idx(r, c)] -= f * v;
                        }
                    }
                }
            }
            basis[l] = e;
        }
        Solution::Stalled
    }
}

/// A rational approximation `p/q` of `x` with `q ≤ max_den`, by continued
/// fractions.
pub fn rationalize(x: f64, max_den: u64) -> (i64, u64) {
    let neg = x < 0.0;
    let mut v = x.abs();
    let (mut p0, mut q0, mut p1, mut q1) = (0i64, 1u64, 1i64, 0u64);
    for _ in 0..64 {
        let a = v.floor();
        let ai = a as i64;
        let p2 = ai.saturating_mul(p1).saturating_add(p0);
        let q2 = (ai as u64).saturating_mul(q1).saturating_add(q0);
        if q2 > max_den {
            break;
        }
        (p0, q0, p1, q1) = (p1, q1, p2, q2);
        let f = v - a;
        if f < 1e-12 {
            break;
        }
        v = 1.0 / f;
    }
    if q1 == 0 {
        return (0, 1);
    }
    (if neg { -p1 } else { p1 }, q1)
}

pub fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_problem() {
        // max x + y, x + 2y ≤ 4, 3x + y ≤ 6: optimum (8/5, 6/5), value 14/5.
        let mut lp = Lp::new(2);
        lp.le(vec![(0, 1.0), (1, 2.0)], 4.0);
        lp.le(vec![(0, 3.0), (1, 1.0)], 6.0);
        lp.obj = vec![(0, 1.0), (1, 1.0)];
        match lp.solve(100) {
            Solution::Optimal { x, value } => {
                assert!((value - 2.8).abs() < 1e-9);
                assert_eq!(rationalize(x[0], 100), (8, 5));
                assert_eq!(rationalize(x[1], 100), (6, 5));
            }
            other => panic!("{other:?}"),
        }
    }
}
