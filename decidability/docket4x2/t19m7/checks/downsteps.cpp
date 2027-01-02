// Maximal-width periodic points of the T19 orbit. Low digit first.
// 00,01,10 and 11 stand for an absent digit, 1, 2 and 0 respectively.
// In the instruction stack the low bit executes first and 1 is the sentinel.
#include "down_vm.hpp"
using namespace down_vm;
struct Row {
    U suspended = 0, viable = 0, flat = 0, tested = 0, steps = 0, longest = 0, loops = 0;
};
struct Down {
    int cap;
    Row row[65]{};
    void test(U x, U y, int size) {
        Row &r = row[size];
        ++r.tested;
        assert(weight(x) == size && weight(y) <= size);
        r.flat += (weight(y) == size);
        U j = 1, old = 0;
        while (y && y != x) {
            if ((y & 3) == 2 || y == old)
                break;
            int a = weight(y);
            if (a > size || (a == size && y > x))
                break;
            if ((j & (j - 1)) == 0)
                old = y;
            if (j > 1000000)
                std::abort();
            auto t = run(y, 1, 0, false);
            ++j;
            y = t.n ? 0 : t.x;
        }
        r.steps += j;
        r.longest = std::max(r.longest, j);
        if (y == x) {
            ++r.loops;
            std::cout << "cycle " << size << " " << j << " " << show(x) << '\n' << std::flush;
        }
    }
    void tree(U u, int i, int size, U w, int k) {
        ++row[size].suspended;
        if (size + 2 > cap)
            return;
        for (int d = 0; d < 3; d++) {
            int m = size + 2 + (d == 2);
            if (m > cap)
                break;
            U x = u + (U(d ? d : 3) << i);
            auto t = feed(w, k, d);
            if (!t.x)
                tree(x, i + 2, m, t.w, t.k);
            else if (!t.n && ((t.x & 3) != 2 || x == 2)) {
                ++row[m].viable;
                assert(t.k >= 1 && weight(t.x) + t.k == m + 1);
                test(x, t.x, m);
                if (x == 2)
                    continue;
                int a = (std::bit_width(t.x) + 1) & ~1;
                for (int l = 1; m + 2 * l <= cap; ++l) {
                    U z = ones(l) * 3;
                    int c = 0;
                    U y = z;
                    for (int j = 0; j < t.k; j++)
                        y = q(y, c);
                    assert(c == 1);
                    test(x + (z << (i + 2)), t.x + (y << a), m + 2 * l);
                }
            }
        }
    }
    void search(int m) {
        cap = m;
        tree(0, 0, 0, 1, 0);
        std::cout << "width suspended viable tested flat steps longest cycles\n";
        for (int l = 0; l <= m; l++) {
            auto r = row[l];
            std::cout << l << " " << r.suspended << " " << r.viable << " " << r.tested << " "
                      << r.flat << " " << r.steps << " " << r.longest << " " << r.loops << '\n';
        }
    }
};
int main(int argc, char **argv) {
    int m = argc == 2 ? std::atoi(argv[1]) : 29;
    if (m < 3 || m > 59)
        return 2;
    Down g;
    g.search(m);
}
