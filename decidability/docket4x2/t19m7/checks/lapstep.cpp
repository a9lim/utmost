// Independent check of lap.cpp. Start at the first 2, grow left,
// and keep the positive answer up to one carry past the endpoint.
// Read a trit in the low two bits, using 3 for zero.
#include "lap_vm.hpp"
using namespace lap_vm;
struct Tally {
    U tests = 0, flat = 0, cycles = 0;
};
struct Walk {
    int cap;
    std::vector<Tally> rows;
    U step(U x, int width) {
        if ((x & 3) == 2)
            return 0;
        int budget = width + 1 - weight(x);
        auto a = run(x >> 2, 1, 0, budget);
        if ((x & 3) == 3) {
            if (!a.n)
                return 0;
            a = run(a.x, 1, a.d, budget);
        }
        return a.n ? 0 : a.x;
    }
    void test(U x, U y, int width, int extra) {
        if (!y || (y & 3) == 2)
            return;
        auto &r = rows[width];
        ++r.tests;
        assert(weight(x) == width && weight(y) == width - 1 + extra);
        r.flat += (extra == 1);
        U old = 0;
        size_t k = 1;
        while (y && y != x) {
            if (y == old)
                return;
            if ((k & (k - 1)) == 0)
                old = y;
            if (k > 100000)
                std::abort();
            y = step(y, width);
            ++k;
        }
        if (y == x) {
            ++r.cycles;
            std::cout << "cycle " << width << " " << k << " " << show(x) << '\n' << std::flush;
        }
    }
    void left(U x, int w, Data a) {
        if (!a.x || a.d > 1)
            return;
        if (!a.n) {
            test(x * 4 + 1, a.x, w + 2, a.d);
        } else if ((a.x & 3) != 2) {
            auto b = run(a.x, 1, a.d, 1);
            if (!b.n)
                test(x * 4 + 3, b.x, w + 2, b.d);
        }
        if (w + 4 > cap)
            return;
        int d = a.d;
        if (a.n) {
            U y = 4 * q(a.x, d) + 1;
            left(x * 4 + 1, w + 2, {y, false, d});
            left(x * 4 + 3, w + 2, run(a.x, 5, a.d, 1));
        } else {
            U y = q(q(a.x, d), d);
            left(x * 4 + 3, w + 2, {y, false, d});
            left(x * 4 + 1, w + 2, run(a.x, 3, a.d, 1));
        }
    }
    void tail(U v, int w) {
        int d = 0;
        U r = q(v, d);
        left(4 * v + 2, w + 3, {4 * r + 2, false, d});
        if (w + 7 <= cap) {
            tail(4 * v + 1, w + 2);
            tail(4 * v + 3, w + 2);
        }
        if (w + 8 <= cap)
            tail(4 * v + 2, w + 3);
    }
    void check(int m) {
        cap = m;
        rows.resize(m + 1);
        tail(0, 0);
        std::cout << "width tests equal cycles\n";
        for (int i = 2; i <= m; i++) {
            const auto &r = rows[i];
            std::cout << i << " " << r.tests << " " << r.flat << " " << r.cycles << "\n";
        }
    }
};
int main(int argc, char **argv) {
    int w = argc > 1 ? std::atoi(argv[1]) : 29;
    if (w < 5 || w > 55)
        return 2;
    Walk a;
    a.check(w);
}
