#define main strict_main
#include "full.cpp"
#undef main
#include <numeric>
#include <fstream>

// Discard every comparison which can be made strict by some score weakly
// decreasing on all remaining comparisons. A nonempty fixed point excludes
// every lexicographic combination of the tested families on that set.
struct Lex {
    vector<Weak::Row> rows;
    vector<int> live;
    vector<char> active;
    long long stats[5] = {};
    Graph g;
    explicit Lex(int m) : rows(1 + m), active(m, true) {}
    bool test() {
        int d = 2 * n;
        ++stats[0];
        live.clear();
        auto &target = rows[0];
        target.fill(0);
        for (size_t i = 0; i < edges.size(); ++i)
            if (active[i]) {
                auto &e = edges[i];
                live.push_back(i);
                auto &v = rows[live.size()];
                fill_n(v.begin(), d, 0);
                int q = 0;
                for (char c : e.x) {
                    int j = 2 * q + c - '0';
                    ++v[j];
                    q = g[j];
                }
                q = 0;
                for (char c : e.y) {
                    int j = 2 * q + c - '0';
                    --v[j];
                    q = g[j];
                }
                for (int j = 0; j < d; j++)
                    target[j] += v[j];
            }
        Weak lp(d);
        int r = lp.solve(rows, live.size() + 1);
        stats[3] += lp.steps;
        if (!r)
            return false;
        if (r == 2) {
            ++stats[2];
            return false;
        }
        bool good = false;
        for (int i = 1; i <= int(live.size()); ++i) {
            __int128 z = 0;
            for (int j = 0; j < d; j++)
                z += __int128(lp.x[j]) * rows[i][j];
            if (z < 0)
                abort();
            if (z > 0) {
                good = true;
                active[live[i - 1]] = false;
                ++stats[4];
            }
        }
        if (!good)
            abort();
        ++stats[1];
        return true;
    }
    void dfs(int i, int seen) {
        if (i == 2 * n) {
            test();
            return;
        }
        for (int z = 0; z < min(n, seen + 1); z++) {
            int u = seen + (z == seen);
            if (!ways[i + 1][u])
                continue;
            g[i] = z;
            dfs(i + 1, u);
        }
    }
};
int main(int argc, char **argv) {
    if (argc < 4 || argc > 5) {
        cerr << "Usage: " << argv[0] << " min-states max-states drop [passes]\n";
        return 1;
    }
    int lo = stoi(argv[1]), hi = stoi(argv[2]), drop = stoi(argv[3]);
    if (lo < 1 || hi > 8 || hi < lo)
        return 1;
    int iters = argc > 4 ? stoi(argv[4]) : 30;
    vector<pair<string, string>> orig;
    string x, y;
    while (cin >> x >> y) {
        if (x.size() + y.size() > 512 || x.find_first_not_of("01") != string::npos ||
            y.find_first_not_of("01") != string::npos)
            return 2;
        if (drop && (x.front() != '1' || y.front() != '1' || x.back() != '1' || y.back() != '1'))
            return 3;
        orig.push_back({x, y});
    }
    double t = omp_get_wtime();
    for (int it = 0; it < iters && !orig.empty(); ++it) {
        int before = orig.size();
        bool exact = true;
        for (n = lo; n <= hi && !orig.empty(); n++)
            for (bool rtl : {false, true}) {
                memset(ways, 0, sizeof ways);
                jobs.clear();
                edges.clear();
                for (auto [a, b] : orig) {
                    if (rtl) {
                        reverse(a.begin(), a.end());
                        reverse(b.begin(), b.end());
                    }
                    if (drop) {
                        a.erase(0, 1);
                        b.erase(0, 1);
                    }
                    edges.push_back({a, b, 0, 0, 0});
                }
                ways[2 * n][n] = 1;
                for (int i = 2 * n - 1; i >= 0; i--)
                    for (int s = i / 2 + 1; s <= n; s++)
                        ways[i][s] = s * ways[i + 1][s] + ways[i + 1][s + 1];
                Part root{{}, 0, 1};
                split(root, min(6, 2 * n));
                vector<char> active(orig.size(), true);
                long long sums[5] = {};
#pragma omp parallel
                {
                    Lex w(orig.size());
#pragma omp for schedule(dynamic)
                    for (size_t j = 0; j < jobs.size(); j++) {
                        auto p = jobs[j];
                        w.g = p.g;
                        w.dfs(p.i, p.seen);
                    }
#pragma omp critical
                    {
                        for (int i = 0; i < 5; i++)
                            sums[i] += w.stats[i];
                        for (size_t j = 0; j < orig.size(); j++)
                            active[j] &= w.active[j];
                    }
                }
                assert(sums[0] == (long long)ways[0][1]);
                exact = exact && sums[2] == 0;
                int k = 0;
                for (size_t i = 0; i < orig.size(); i++)
                    if (active[i])
                        orig[k++] = orig[i];
                cerr << it << ' ' << n << (rtl ? 'R' : 'L') << " count " << sums[0] << " fit "
                     << sums[1] << " unresolved " << sums[2] << " pivots " << sums[3] << " rows "
                     << orig.size() << " -> " << k << " elapsed " << omp_get_wtime() - t << endl;
                orig.resize(k);
            }
        if (int(orig.size()) == before) {
            cerr << (exact ? "certified" : "inconclusive") << " core " << orig.size() << endl;
            break;
        }
    }
    for (auto &[a, b] : orig)
        cout << a << ' ' << b << '\n';
}
