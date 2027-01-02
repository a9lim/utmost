// All T19 trit orbits through a given width. Low digit first.
// 00,01,10 and 11 stand for an absent digit, 1, 2 and 0 respectively.
// In the instruction stack the low bit executes first and 1 is the sentinel.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <algorithm>
using U = uint64_t;
struct Phase {
    U x, w;
    int k;
    bool n;
}; // x=0 on an unresolved call
static inline int weight(U x) {
    return 2 * ((std::bit_width(x) + 1) / 2) + std::popcount(x & ~(x << 1) & 0xaaaaaaaaaaaaaaaaULL);
}
static std::string show(U v) {
    std::string s;
    for (; v; v >>= 2)
        s += '0' + (v & 3) % 3;
    return s;
}
static constexpr U ones(int n) { return ((U(1) << (2 * n)) - 1) / 3; }
static inline U q(U v, int &k) {
    int a = std::countr_one(v) & ~1;
    U z = v >> a;
    if (!z)
        ++k;
    else if ((z & 3) == 1)
        ++z;
    else
        z = ((z >> 2) << 4) + 13;
    return ((U(1) << a) - 1) / 3 | (z << a);
}
// Execute known data, suspending at an empty call with pending word w.
static Phase run(U x, U w, int k, bool data) {
    for (;;) {
        if (!data) {
            while (x && (x & 3) != 2) {
                w = w * 4 + ((x & 3) == 1);
                x >>= 2;
            }
            if (!x)
                return {0, w, k, false};
            x = q(x >> 2, k) * 4 + 2;
        }
        bool n = false;
        for (;;) {
            if (w == 1)
                return {x, w, k, n};
            if (w & 1) {
                if (n)
                    x = 4 * x + 3;
                n = !n;
            } else if (n) {
                w |= 1;
                break;
            } else
                x = q(x, k);
            w >>= 1;
        }
        data = false;
    }
}
// Continue with one more digit across the suspended carry.
static Phase feed(U w, int k, int digit) {
    int r = k + digit;
    if (!r)
        return {0, w << 2, 0, false};
    if (r & 1)
        return {0, (w * 4 + 1) << (r - 1), digit == 0, false};
    return run(ones(r / 2 - 1) * 4 + 2, w, 1 + (digit == 0), true);
}

struct Result {
    U live = 0, stop = 0, trap = 0, from = 0, witness = 0;
    int longest = -1, excess = 0;
    int max_hit = -1;
    U example = 0;
    U by_steps[64]{};
    void sample(U x, int n, int d) {
        if (n > longest) {
            longest = n;
            witness = x;
        }
        excess = std::max(excess, d);
    }
};
struct Scan {
    int bound;
    Result r[64]{};
    void visit(U x, int i, int size, U stack, int carries, int completed) {
        auto &a = r[size];
        ++a.live;
        ++a.by_steps[completed];
        if (completed > a.max_hit) {
            a.max_hit = completed;
            a.example = x;
        }
        a.sample(x, completed, carries);
        assert(std::bit_width(stack) - 1 + carries == size + completed);
        if (size + 2 > bound)
            return;
        for (int d = 0; d < 3; d++) {
            int m = size + 2 + (d == 2);
            if (m > bound)
                break;
            U y = x + (U(d ? d : 3) << i);
            int steps = completed;
            if (m + steps > 61) {
                std::cerr << "stack " << show(y) << " " << steps << "\n";
                std::abort();
            }
            auto z = feed(stack, carries, d);
            while (z.x && !z.n && (z.x & 3) != 2) {
                if (m + (++steps) > 61) {
                    std::cerr << "orbit " << show(y) << " " << steps << "\n";
                    std::abort();
                }
                z = run(z.x, 1, z.k, false);
            }
            if (!z.x)
                visit(y, i + 2, m, z.w, z.k, steps);
            else {
                auto &b = r[m];
                if (z.n)
                    ++b.stop;
                else
                    ++b.trap;
                b.sample(y, steps, z.k);
            }
        }
    }
    void search(int m) {
        bound = m;
        visit(0, 0, 0, 1, 0, 0);
        std::cout << "width hit N_roots trap_roots N trap max_D max_carry witness\n";
        U s[64] = {}, t[64] = {};
        for (int i = 0; i <= m; i++) {
            s[i] = r[i].stop + (i < 2 ? 0 : 2 * s[i - 2]) + (i < 3 ? 0 : s[i - 3]);
            t[i] = r[i].trap + (i < 2 ? 0 : 2 * t[i - 2]) + (i < 3 ? 0 : t[i - 3]);
            std::cout << i << " " << r[i].live << " " << r[i].stop << " " << r[i].trap << " "
                      << s[i] << " " << t[i] << " " << r[i].longest << " " << r[i].excess << " "
                      << show(r[i].witness) << '\n';
        }
        std::cerr << "width blanks witness counts_from_1\n";
        for (int i = 0; i <= m; ++i) {
            auto &a = r[i];
            std::cerr << i << " " << a.max_hit + 1 << " " << (a.example ? show(a.example) : "-");
            for (int j = 0; j <= a.max_hit; ++j)
                std::cerr << " " << a.by_steps[j];
            std::cerr << "\n";
        }
    }
};
int main(int argc, char **argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 29;
    if (bound < 3 || bound > 59)
        return 2;
    Scan a;
    a.search(bound);
}
