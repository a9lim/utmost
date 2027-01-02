// Independent census for the positive high bands using the T19 map.
// No calls of B and no table of B values. Vertex a, 1..2D, represents
// all numbers congruent to a modulo D whose ceiling after division
// by D has the same parity of 2-adic valuation as that of a.
#include <bit>
#include <cstdint>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
using N = uint32_t;

// Return min(A(n)-2n, limit), saturating on absent evaluations too.
N cost(N n, N limit) {
    if (limit <= 1 || n == 1)
        return limit;
    if (n & 1) {
        if (limit <= 4)
            return limit;
        N sub = cost(n / 2 + 1, (limit - 1) / 2);
        return std::min(limit, 2 * sub + 2);
    }
    if (std::countr_zero(n) & 1)
        return 1;
    N x = cost(n / 4, (limit + 3) / 4);
    if (4 * x >= limit)
        return limit;
    N y = cost(n / 2 + x, (limit - 4 * x + 1) / 2);
    return std::min(limit, 4 * x + 2 * y);
}

enum State : uint8_t { unknown, blocked, odd_blocked, forever, even, odd_before, walking };

void measure(int k) {
    N D = 1u << k;
    std::vector<State> label(2 * D + 1);
    std::vector<N> chain;
    std::array<std::array<std::array<N, walking>, 2>, 2> counts{};
    for (N a = 1; a <= 2 * D; ++a) {
        N b = a;
        while (label[b] == unknown) {
            N diff = cost(b, D);
            if (diff == D) {
                label[b] = (b & 1) ? odd_blocked : blocked;
                break;
            }
            chain.push_back(b);
            label[b] = walking;
            N z = 2 * b + diff - 1;
            N t = (z >> k) + 1;
            b = 1 + (z & (D - 1)) + ((std::countr_zero(t) & 1) << k);
        }
        State s = label[b];
        if (s == walking) {
            s = even;
            for (auto i = chain.rbegin();; ++i) {
                if (i == chain.rend())
                    throw std::runtime_error("missing loop");
                if (*i & 1)
                    s = forever;
                if (*i == b)
                    break;
            }
        }
        while (!chain.empty()) {
            N v = chain.back();
            chain.pop_back();
            if (v & 1) {
                if (s == even)
                    s = odd_before;
                else if (s == blocked)
                    s = odd_blocked;
            }
            label[v] = s;
        }
        ++counts[(a - 1) >> k][a & 1][s];
    }
    for (N i = 0; i < 2; ++i)
        for (N b = 0; b < 2; ++b) {
            std::cout << k << " " << i + 1 << " " << b;
            for (N j = blocked; j < walking; ++j)
                std::cout << " " << counts[i][b][j];
            std::cout << "\n";
        }
}

int main(int argc, char **argv) {
    int k = argc > 1 ? std::stoi(argv[1]) : 18;
    if (k < 1 || k > 26)
        return 1;
    std::cout << "k tail parity large odd_large six live odd_live\n";
    for (int i = 1; i <= k; ++i)
        measure(i);
}
