#include "quick.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <map>
#include <vector>
#include <random>
#include <omp.h>
using namespace std;

using Graph = array<int, 24>;
struct Pair {
    string x, y;
    int u, v, end;
};
vector<Pair> edges;
vector<pair<int, int>> trie;
map<pair<int, int>, int> lookup;
int add(string w) {
    int q = 0;
    for (char c : w) {
        pair<int, int> t{q, c - '0'};
        auto [p, b] = lookup.try_emplace(t, int(trie.size()) + 1);
        if (b)
            trie.push_back(t);
        q = p->second;
    }
    return q;
}
int n, mask, fast;
uint64_t salt[24], ways[26][14];
struct Part {
    Graph g;
    int i, seen;
};
vector<Part> jobs;
// Each prefix uses the initial segment of the state labels, in order of
// discovery. A new transition goes to an old state or the next unused one.
void split(Part &p, int k) {
    auto [g, i, seen] = p;
    if (!ways[i][seen])
        return;
    if (i == k) {
        jobs.push_back(p);
        return;
    }
    for (int z = 0; z < min(n, seen + 1); z++) {
        g[i] = z;
        Part q{g, i + 1, seen + (z == seen)};
        split(q, k);
    }
}
struct Search {
    vector<int> state;
    vector<uint64_t> hash;
    static constexpr int K = 8192;
    uint64_t table[K] = {};
    int stamp[K] = {}, which[K] = {};
    int current = 0;
    uint64_t count[32] = {};
    vector<Exact::Row> rows;
    Graph g;
    int dep, end;
    Search() : state(trie.size() + 1), hash(trie.size() + 1), rows(edges.size()) {}
    // Returns the number of table entries needed to reproduce this row.
    int diff(int i, int *a) {
        int q = 0, bound = 0;
        for (char b : edges[i].x) {
            int j = 2 * q + b - '0';
            ++a[j];
            q = g[j];
            bound = max(bound, j + 1);
        }
        q = 0;
        for (char b : edges[i].y) {
            int j = 2 * q + b - '0';
            --a[j];
            q = g[j];
            bound = max(bound, j + 1);
        }
        return bound;
    }
    Exact::Row &operator[](int i) {
        while (end <= i) {
            auto &v = rows[end];
            fill_n(v.begin(), 2 * n, 0);
            dep = max(dep, diff(end, v.data()));
            end++;
        }
        return rows[i];
    }
    int opposite(int i, int j) {
        int a[24] = {};
        int m = diff(i, a);
        if (j >= 0)
            m = max(m, diff(j, a));
        for (int k = 0; k < 2 * n; k++)
            if (a[k])
                return 0;
        return m;
    }
    int test() {
        int filled = 0;
        count[0]++;
        if (++current == 2000000000) {
            memset(stamp, 0, sizeof stamp);
            current = 1;
        }
        for (int i = 0; i < fast; i++) {
            auto &e = edges[i];
            while (filled < e.end) {
                auto [p, c] = trie[filled];
                int j = 2 * state[p] + c;
                ++filled;
                state[filled] = g[j];
                hash[filled] = hash[p] + salt[j];
            }
            uint64_t t = hash[e.u] - hash[e.v];
            if (!t) {
                if (int m = opposite(i, -1))
                    return m;
            }
            int slot = min(t, -t) & (K - 1);
            while (stamp[slot] == current) {
                if (table[slot] == t)
                    break;
                if (table[slot] == -t) {
                    if (int m = opposite(i, which[slot]))
                        return m;
                }
                slot = (slot + 1) & (K - 1);
            }
            stamp[slot] = current;
            which[slot] = i;
            table[slot] = t;
        }
        end = dep = 0;
        if (n == 8) {
            Quick<16> q;
            if (q.solve(*this, edges.size()) == 0) {
                count[1]++;
                count[2] += q.steps;
                return dep;
            }
            count[4]++;
        }
        Exact lp(2 * n);
        int r = lp.solve(*this, edges.size());
        count[1]++;
        count[2] += lp.steps;
        if (!r)
            return dep;
        count[3]++;
#pragma omp critical
        {
            for (int i = 0; i < 2 * n; i++)
                cout << char('a' + g[i]);
            cout << ' ' << r << ' ' << lp.steps << '\n';
        }
        return 2 * n;
    }
    int dfs(int i, int seen) {
        if (i == 2 * n)
            return test();
        int m = 0;
        for (int z = 0; z < min(n, seen + 1); z++) {
            int u = seen + (z == seen);
            if (!ways[i + 1][u])
                continue;
            g[i] = z;
            int dep = dfs(i + 1, u);
            if (dep <= i)
                return dep;
            m = max(m, dep);
        }
        return m;
    }
};
int main(int argc, char **argv) {
    if (argc < 5 || argc > 7) {
        cerr << "Usage: " << argv[0] << " states filter L|R flip [parts [index]]\n";
        return 1;
    }
    n = stoi(argv[1]);
    fast = stoi(argv[2]);
    bool rtl = string(argv[3]) == "R";
    mask = stoi(argv[4]);
    int parts = argc >= 6 ? stoi(argv[5]) : 1;
    int start = argc >= 7 ? stoi(argv[6]) : 0;
    mt19937_64 rng(13);
    for (auto &v : salt)
        v = rng();
    string x, y;
    if (n > 10 || n < 1 || fast < 0 || fast > 4096 || parts < 1 || start < 0 || start >= parts)
        return 1;
    while (cin >> x >> y) {
        if (x.size() + y.size() > 512 || x.find_first_not_of("01") != string::npos ||
            y.find_first_not_of("01") != string::npos)
            return 2;
        if (rtl) {
            reverse(x.begin(), x.end());
            reverse(y.begin(), y.end());
        }
        if (mask)
            for (string *w : {&x, &y})
                for (char &c : *w)
                    c ^= 1;
        edges.push_back({x, y, add(x), add(y), int(trie.size())});
    }
    fast = min(fast, int(edges.size()));
    ways[2 * n][n] = 1;
    for (int i = 2 * n - 1; i >= 0; i--)
        for (int s = i / 2 + 1; s <= n; s++)
            ways[i][s] = s * ways[i + 1][s] + ways[i + 1][s + 1];
    Part root{{}, 0, 1};
    split(root, min(9, 2 * n));
    double t = omp_get_wtime();
    uint64_t sums[32] = {}, total = 0;
#pragma omp parallel
    {
        Search s;
        uint64_t all = 0;
#pragma omp for schedule(dynamic)
        for (size_t j = start; j < jobs.size(); j += parts) {
            auto p = jobs[j];
            s.g = p.g;
            all += ways[p.i][p.seen];
            s.dfs(p.i, p.seen);
        }
#pragma omp critical
        {
            for (int i = 0; i < 32; i++)
                sums[i] += s.count[i];
            total += all;
        }
    }
    cerr << n << ' ' << fast << ' ' << argv[3] << ' ' << mask << " total " << total << " tested "
         << sums[0] << " LP " << sums[1] << " pivots " << sums[2] << " fallback " << sums[4]
         << " survivors " << sums[3] << " seconds " << omp_get_wtime() - t << endl;
    return 0;
}
