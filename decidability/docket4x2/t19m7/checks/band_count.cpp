// Count all strictly bounded-gap orbits by low bits and tail type.
// The low state r<D represents a zero tail only. r+D and r+2D stand
// for arbitrary positive tails with even and odd valuation respectively.
// A inputs use only the last two bands.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = uint32_t;
enum Kind : uint8_t {
    fresh,
    active,
    large,
    odd_large, // first gap >= D before / after visiting an odd value
    zero,
    odd_zero, // zero before / after an odd value
    six,
    live,
    odd_live, // repeated gaps, with odd states on cycle, none, or before it
    size_kind
};
static Kind odd(Kind a) {
    switch (a) {
    case large:
        return odd_large;
    case zero:
        return odd_zero;
    case live:
        return odd_live;
    default:
        return a;
    }
}

struct Census {
    const U width, D;
    std::vector<U> table;
    std::vector<Kind> label;
    std::vector<U> path;
    std::array<std::array<std::array<U, size_kind>, 2>, 3> counts{};
    U cycles = 0;
    explicit Census(U k) : width(k), D(1u << k), table(3 * D), label(3 * D) {
        for (U n = 1; n < 3 * D; ++n) {
            if (n & 1)
                table[n] = 2 * table[n >> 1];
            else if (std::countr_zero(n) & 1)
                table[n] = 2 * n - 1;
            else
                table[n] = 2 * table[table[n >> 2]];
            assert(table[n] < 2 * n);
        }
        label[0] = zero;
    }
    U next(U n) const {
        U y = table[n], t = y >> width;
        return (y & (D - 1)) + D * (t == 0 ? 0 : 1 + (std::countr_zero(t) & 1));
    }
    void close(U n) {
        U a = n;
        bool seen_odd = false;
        do {
            assert(label[a] == active);
            seen_odd |= a & 1;
            a = next(a);
        } while (a != n);
        if (seen_odd) {
            constexpr U pattern[] = {10, 5984, 1, 46, 23938, 1};
            for (int j = 0; j < 6 && 2 * a - table[a] != 10; ++j)
                a = next(a);
            U first = a;
            for (U gap : pattern) {
                if (gap != 2 * a - table[a])
                    throw std::runtime_error("new odd cycle");
                a = next(a);
            }
            if (a != first)
                throw std::runtime_error("long odd cycle");
        } else {
            // Each known constant gap has a low fixed point and
            // a two-state cycle of positive tail types.
            U r = n & (D - 1);
            if (r == 0 || table[r] != r || (next(n) & (D - 1)) != r || next(next(n)) != n)
                throw std::runtime_error("new live cycle");
            U diff = (r + 1092) / 3;
            if (diff * 3 != r + 1092 || diff < 4096 || !std::has_single_bit(diff) ||
                (std::countr_zero(diff) & 1))
                throw std::runtime_error("new root");
        }
        ++cycles;
        label[n] = seen_odd ? six : live;
    }
    Kind walk(U n) {
        path.clear();
        while (label[n] == fresh && 2 * n - table[n] < D) {
            path.push_back(n);
            label[n] = active;
            n = next(n);
        }
        if (label[n] == fresh)
            label[n] = (n & 1) ? odd_large : large;
        if (label[n] == active)
            close(n);
        Kind a = label[n];
        for (auto i = path.rbegin(); i != path.rend(); ++i) {
            if (*i & 1)
                a = odd(a);
            label[*i] = a;
        }
        return a;
    }
    void run() {
        for (U n = 0; n < 3 * D; ++n) {
            auto a = walk(n);
            if (a == fresh || a == active)
                throw std::runtime_error("unfinished");
            ++counts[n >> width][n & 1][a];
        }
        for (U t = 0; t < 3; ++t)
            for (U b = 0; b < 2; ++b) {
                std::cout << width << " " << t << " " << b << " " << cycles;
                for (unsigned j = large; j < size_kind; ++j)
                    std::cout << " " << counts[t][b][j];
                std::cout << "\n";
            }
    }
};
int main(int argc, char **argv) {
    int k = argc > 1 ? std::stoi(argv[1]) : 18;
    if (k < 1 || k > 26)
        return 1;
    std::cout << "k tail parity cycles large odd_large zero odd_zero six live odd_live\n";
    for (int i = 1; i <= k; ++i)
        Census(i).run();
}
