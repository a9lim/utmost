// Look for every kind of recursive cycle of H+ (including first calls).
// From a maximum, follow the only child that might be on such a cycle.
// Use the edge entering a maximum to enumerate candidates.
#include "lap_eval.hpp"

struct Counts {
    uint64_t tests = 0, steps = 0, closed = 0, peaks = 0;
};
struct SearchAll {
    Positive a;
    int cap;
    std::vector<Counts> stats;
    struct Move {
        T x;
        int cost;
    };
    Move follow(T x, int m) {
        if (!x || (x & 3) == 3)
            return {0, 0};
        a.left = m + 1 - weight(x);
        auto p = a.h(x >> 2);
        if (!p.w || a.left < 0)
            return {x >> 2, 2};
        if ((x & 3) == 2)
            return p.n ? Move{0, 0} : Move{p.w, 1};
        if (!p.n || a.left == 0)
            return {0, 0};
        return {4 * p.w + 2, 0};
    }
    void test(T parent, T first, int w) {
        auto &c = stats[w];
        ++c.tests;
        int j = 1;
        T y = first, old = 0;
        while (y && y != parent && (weight(y) < w || y <= first)) {
            if (y == old) {
                y = 0;
                break;
            }
            if ((j & (j - 1)) == 0)
                old = y;
            if (j > 100000)
                throw std::runtime_error("budget");
            y = follow(y, w).x;
            ++j;
        }
        c.steps += j;
        c.peaks = std::max(c.peaks, uint64_t(j));
        if (y != parent || (weight(y) == w && y > first))
            return;
        ++c.closed;
        cout << "cycle " << w << " " << j;
        for (int i = 0; i < j; ++i) {
            auto f = follow(y, w);
            if (i == 0 && f.x != first)
                throw std::runtime_error("mismatch");
            cout << ' ' << show(y) << '/' << f.cost;
            y = f.x;
        }
        if (y != parent)
            throw std::runtime_error("mismatch");
        cout << '\n' << std::flush;
    }
    // p is H+(x), d the excess over the minimum data score.
    void left(T x, int w, Data p, int d) {
        if (!p.w || w + 2 > cap || w + 1 + d > cap)
            return;
        if ((p.w & 3) != 3) {
            int m = w + 1 + d + p.n;
            if (m >= w + 2 && m <= cap)
                test(x * 4 + (p.n ? 1 : 2), p.n ? p.w * 4 + 2 : p.w, m);
        }
        if (w + 4 > cap || w + 3 + d > cap)
            return;
        int budget = cap - w - 3;
        a.left = budget - d;
        if (p.n) {
            T y = a.q(p.w) * 4 + 2;
            if (a.left >= 0)
                left(x * 4 + 2, w + 2, {y, false}, budget - a.left);
            a.left = budget - d;
            Data r = a.h(p.w * 4 + 2);
            if (a.left >= 0)
                left(x * 4 + 1, w + 2, r, budget - a.left);
        } else {
            T y = a.q(a.q(p.w));
            if (a.left >= 0)
                left(x * 4 + 1, w + 2, {y, false}, budget - a.left);
            a.left = budget - d;
            Data r = a.h(p.w);
            if (a.left >= 0 && r.w)
                left(x * 4 + 2, w + 2, r.n ? Data{r.w * 4 + 1, false} : Data{r.w, true},
                     budget - a.left);
        }
    }
    void tail(T x, int w) {
        a.left = 1;
        T r = a.q(x);
        left(4 * x + 3, w + 3, {4 * r + 3, false}, 1 - a.left);
        if (w + 7 <= cap) {
            tail(x * 4 + 1, w + 2);
            tail(x * 4 + 2, w + 2);
        }
        if (w + 8 <= cap)
            tail(x * 4 + 3, w + 3);
    }
    void search(int m) {
        cap = m;
        stats.resize(m + 1);
        tail(0, 0);
        cout << "width tests steps longest cycles\n";
        for (int i = 2; i <= m; i++) {
            const auto &c = stats[i];
            cout << i << ' ' << c.tests << ' ' << c.steps << ' ' << c.peaks << ' ' << c.closed
                 << '\n';
        }
    }
};
int main(int argc, char **argv) {
    int w = argc > 1 ? std::stoi(argv[1]) : 29;
    if (w < 5 || w > 55)
        return 2;
    SearchAll a;
    a.search(w);
}
