// Minimum required maximum width of a T19 data prefix over n steps.
// As in downall, only extend a word reaching hit. For each n the first
// n steps on any extension using them have the same least prefix widths.
#include "down_vm.hpp"
using namespace down_vm;

struct Row {
    U count = 0, hit = 0, at = 0, accepted = 0;
    int least = 100, best = 100;
};
struct Search {
    Row r[64]{};
    int bound;
    U hits[64]{}, stops[64]{}, traps[64]{};
    int longest[64]{};

    // For a new interval reached between the parent and child in the
    // prefix tree, evaluate the exact widths directly on the child.
    static int depth(U x, int n) {
        int d = 0;
        for (int i = 0; i < n; ++i) {
            auto a = run(x, 1, 0, false);
            if (!a.x || a.n || (a.x & 3) == 2)
                std::abort();
            U y = x;
            while (y) {
                int k = (std::bit_width(y) - 1) & ~1;
                U z = y & ((U(1) << k) - 1);
                if (!run(z, 1, 0, false).x)
                    break;
                y = z;
            }
            d = std::max(d, weight(y));
            x = a.x;
        }
        return d;
    }

    void consider(U x, int size, int n, bool hit) {
        auto &b = r[n];
        ++b.count;
        b.hit += hit;
        // A smaller maximum at width d is also witnessed at width <=d+3.
        // On a successful child its shorter witness is successful too.
        if (size > b.least + 2 && (!hit || size > b.best + 2))
            return;
        int d = depth(x, n);
        if (d < b.least || (d == b.least && size < weight(b.at))) {
            b.least = d;
            b.at = x;
        }
        if (hit && (d < b.best || (d == b.best && size < weight(b.accepted)))) {
            b.best = d;
            b.accepted = x;
        }
    }

    void visit(U x, int i, int size, U stack, int carries, int completed) {
        ++hits[size];
        assert(int(std::bit_width(stack)) - 1 + carries == size + completed);
        if (size + 2 > bound)
            return;
        for (int d = 0; d < 3; d++) {
            int m = size + 2 + (d == 2);
            if (m > bound)
                break;
            U y = x + (U(d ? d : 3) << i);
            int steps = completed;
            if (m + steps > 61)
                std::abort();
            auto z = feed(stack, carries, d);
            while (z.x && !z.n && (z.x & 3) != 2) {
                if (m + (++steps) > 61)
                    std::abort();
                z = run(z.x, 1, z.k, false);
            }
            for (int j = completed + 1; j <= steps; ++j)
                consider(y, m, j, !z.x);
            longest[m] = std::max(longest[m], steps);
            if (!z.x)
                visit(y, i + 2, m, z.w, z.k, steps);
            else if (z.n)
                ++stops[m];
            else
                ++traps[m];
        }
    }

    void scan(int m) {
        bound = m;
        visit(0, 0, 0, 1, 0, 0);
        std::cout << "width hit N_roots trap_roots max_D\n";
        for (int l = 0; l <= m; ++l)
            std::cout << l << " " << hits[l] << " " << stops[l] << " " << traps[l] << " "
                      << longest[l] << "\n";
        std::cerr << "n minimal_prefixes of_which_hit depth example hit_depth hit_example\n";
        for (int j = 1; r[j].count; ++j) {
            const auto &b = r[j];
            std::cerr << j << " " << b.count << " " << b.hit << " " << b.least << " " << show(b.at)
                      << " " << b.best << " " << (b.accepted ? show(b.accepted) : "-") << "\n";
        }
    }
};

int main(int argc, char **argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 40;
    if (bound < 3 || bound > 52)
        return 2;
    Search a;
    a.scan(bound);
}
