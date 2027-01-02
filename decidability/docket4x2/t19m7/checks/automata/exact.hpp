#pragma once
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <vector>

// Solve r.x >= 1 for a sequence of integer rows r. A negative answer is
// certified separately as a positive dependence among at most d+1 rows.
template <bool weak = false> struct Solver {
    static constexpr int maxd = 24;
    using LL = int64_t;
    using Big = __int128;
    using Row = std::array<int, maxd>;
    LL v[maxd][maxd], x[maxd], cost[maxd], det = 1;
    int basis[maxd], d, steps = 0;
    explicit Solver(int dim) : d(dim) {
        assert(d > 0 && d <= maxd);
        for (int i = 0; i < d; i++) {
            basis[i] = -1;
            x[i] = weak ? 0 : 1;
            cost[i] = 0;
            for (int j = 0; j < d; j++)
                v[i][j] = (i == j);
        }
    }
    template <class RowSource> bool cert(RowSource &rows, int k, const LL *c) {
        if (det <= 0)
            return false;
        bool used = k == 0;
        for (int j = 0; j < d; j++) {
            if (c[j] && basis[j] == 0)
                used = true;
            if (c[j] > 0 || (c[j] && basis[j] < 0))
                return false;
        }
        for (int i = 0; i < d; i++) {
            Big total = Big(det) * rows[k][i];
            for (int j = 0; j < d; j++)
                if (c[j])
                    total -= Big(c[j]) * rows[basis[j]][i];
            if (total != 0)
                return false;
        }
        return !weak || used;
    }
    // Return 0 for infeasible, 1 for a solution, 2 for undecided.
    template <class RowSource> int solve(RowSource &rows, int N) {
        for (int k = 0; k < N;) {
            auto &r = rows[k];
            LL score = 0;
            for (int i = 0; i < d; i++)
                score += r[i] * x[i];
            if (score >= ((weak && k > 0) ? 0 : det)) {
                ++k;
                continue;
            }
            if (++steps > 500)
                return 2;
            LL c[maxd] = {};
            for (int i = 0; i < d; i++)
                if (r[i]) {
                    for (int j = 0; j < d; j++)
                        c[j] += r[i] * v[i][j];
                }
            int t = -1;
            for (int j = 0; j < d; j++)
                if (c[j] && basis[j] < 0) {
                    t = j;
                    break;
                }
            if (t < 0) {
                for (int j = 0; j < d; j++)
                    if (c[j] > 0) {
                        if (t < 0)
                            t = j;
                        else {
                            Big q = Big(cost[j]) * c[t] - Big(cost[t]) * c[j];
                            if (q < 0 || (q == 0 && basis[j] < basis[t]))
                                t = j;
                        }
                    }
            }
            if (t < 0)
                return cert(rows, k, c) ? 0 : 2;
            bool reset = basis[t] < 0;
            basis[t] = k;
            LL pivot = c[t], sg = pivot < 0 ? -1 : 1;
            constexpr LL limit = 1000000000000LL;
            if (std::abs(pivot) > limit)
                return 2;
            for (int i = 0; i <= d; i++) {
                LL *a = i == d ? cost : v[i];
                LL at = a[t], sum = 0;
                for (int j = 0; j < d; j++) {
                    Big h = (j == t) ? at : (Big(a[j]) * pivot - Big(at) * c[j]) / det;
                    if (h > limit || h < -limit)
                        return 2;
                    a[j] = LL(h) * sg;
                    if (!weak || basis[j] == 0)
                        sum += a[j];
                }
                if (i != d)
                    x[i] = sum;
            }
            det = pivot * sg;
            if (reset)
                for (int j = 0; j < d; j++)
                    cost[j] = basis[j] < 0 ? 0 : det;
            k = 0;
        }
        return 1;
    }
};

using Exact = Solver<false>;
using Weak = Solver<true>;
