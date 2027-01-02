#define main first_main
#include "full.cpp"
#undef main

// Any bounded-below additive DFA may be made nonnegative by moving
// shortest-path potentials to its final states. Unboundedness is now
// equivalent to a positive weight within a reachable SCC.
bool restricted;
struct WeakTest {
    Graph g;
    vector<Weak::Row> rows;
    int end, offset;
    long long stats[5] = {};
    WeakTest() : rows(1 + 3 * n + edges.size() + 4 * n * n) {}
    Weak::Row &operator[](int i) {
        while (end <= i) {
            auto &r = rows[end];
            auto &e = edges[end - offset];
            fill_n(r.begin(), 3 * n, 0);
            int q = 0;
            for (char c : e.x) {
                int j = 2 * q + c - '0';
                ++r[j];
                q = g[j];
            }
            r[2 * n + q]++;
            q = 0;
            for (char c : e.y) {
                int j = 2 * q + c - '0';
                --r[j];
                q = g[j];
            }
            r[2 * n + q]--;
            end++;
        }
        return rows[i];
    }
    // For left to right, 1 0^k 1 v calls v. After deleting the common
    // initial 1, the words are 0^k 11 r and r, where r can start with
    // any even number of ones followed by a zero and any suffix.
    // Append arbitrarily many copies of one bit, then 11. The parent
    // must pay at least as much per traversal of these two eventual cycles.
    void slopes() {
        pair<int, int> todo[64];
        bool seen[64] = {};
        int m = 0;
        auto pairup = [&](int a, int b) {
            if (a != b && !seen[a * n + b]) {
                seen[a * n + b] = true;
                todo[m++] = {a, b};
            }
        };
        int v = 0;
        for (int k = 0; k < n; k++) {
            int a = g[2 * g[2 * v + 1] + 1], b = 0;
            for (int i = 0; i < n; i++) {
                pairup(g[2 * a], g[2 * b]);
                a = g[2 * g[2 * a + 1] + 1];
                b = g[2 * g[2 * b + 1] + 1];
            }
            v = g[2 * v];
        }
        for (int j = 0; j < m; j++)
            for (int c : {0, 1}) {
                auto [a, b] = todo[j];
                pairup(g[2 * a + c], g[2 * b + c]);
            }
        // Every mixed cycle can also be probed by a periodic suffix.
        // Test a few short periods. A rotation only changes the entry state.
        for (int j = 0; j < m; j++)
            for (string_view period : {"0", "1", "01", "001"}) {
                auto [a, b] = todo[j];
                for (int i = 0; i < n; i++)
                    for (char ch : period) {
                        int c = ch - '0';
                        a = g[2 * a + c];
                        b = g[2 * b + c];
                    }
                if (a == b)
                    continue;
                int u = a, v = b;
                auto &r = rows[end];
                r.fill(0);
                do {
                    for (char ch : period) {
                        int c = ch - '0';
                        r[2 * a + c]++;
                        r[2 * b + c]--;
                        a = g[2 * a + c];
                        b = g[2 * b + c];
                    }
                } while (a != u || b != v);
                if (any_of(r.begin(), r.end(), [](int j) { return j != 0; }))
                    ++end;
            }
    }
    void test() {
        int reach[8] = {};
        for (int q = 0; q < n; q++)
            reach[q] = (1 << q) | (1 << g[2 * q]) | (1 << g[2 * q + 1]);
        for (int j = 0; j < n; j++)
            for (int q = 0; q < n; q++)
                if ((reach[q] >> j) & 1)
                    reach[q] |= reach[j];
        rows[0].fill(0);
        int open = (1 << n) - 1;
        if (restricted) {
            // After dropping the first 1, all parents are in 0* (11)+ (0 .* | empty).
            // Possible cycles are the initial zeros, the run of ones, and all
            // SCCs accessible after the next 0.
            open = 0;
            int a = 0;
            for (int i = 0; i < 2 * n; i++) {
                if (i >= n)
                    rows[0][2 * a] = 1;
                int b = a;
                for (int l = 1; l <= 2 * n; l++) {
                    if (l > n)
                        rows[0][2 * b + 1] = 1;
                    b = g[2 * b + 1];
                    if (l % 2 == 0)
                        open |= reach[g[2 * b]];
                }
                a = g[2 * a];
            }
        }
        for (int j = 0; j < 2 * n; j++)
            if (((open & reach[g[j]]) >> (j / 2)) & 1)
                rows[0][j] = 1;
        for (int j = 0; j < 3 * n; j++) {
            rows[1 + j].fill(0);
            rows[1 + j][j] = 1;
        }
        end = 1 + 3 * n;
        offset = end;
        Weak lp(3 * n);
        int r = lp.solve(*this, offset + min(300, int(edges.size())));
        if (r) {
            end = 1 + 3 * n;
            if (restricted)
                slopes();
            offset = end;
            Weak again(3 * n);
            r = again.solve(*this, offset + edges.size());
            lp.steps += again.steps;
            if (r == 1)
                lp = again;
        }
        stats[r]++;
        stats[3] += lp.steps;
        stats[4] += end;
        if (r) {
#pragma omp critical
            {
                for (int i = 0; i < 2 * n; i++)
                    cout << char('a' + g[i]);
                cout << ' ' << r;
                if (r == 1)
                    for (int j = 0; j < 3 * n; j++)
                        cout << ' ' << lp.x[j];
                cout << '\n';
            }
        }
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
    if (argc != 4) {
        cerr << "Usage: " << argv[0] << " states L|R drop\n";
        return 1;
    }
    n = stoi(argv[1]);
    bool rtl = string(argv[2]) == "R";
    int drop = stoi(argv[3]);
    restricted = drop && !rtl;
    string x, y;
    if (n > 8 || n < 1)
        return 1;
    while (cin >> x >> y) {
        if (x.size() + y.size() > 512 || x.find_first_not_of("01") != string::npos ||
            y.find_first_not_of("01") != string::npos)
            return 2;
        if (rtl) {
            reverse(x.begin(), x.end());
            reverse(y.begin(), y.end());
        }
        if (drop) {
            if (x[0] != '1' || y[0] != '1')
                continue;
            x.erase(0, 1);
            y.erase(0, 1);
        }
        edges.push_back({x, y, 0, 0, 0});
    }
    ways[2 * n][n] = 1;
    for (int i = 2 * n - 1; i >= 0; i--)
        for (int s = i / 2 + 1; s <= n; s++)
            ways[i][s] = s * ways[i + 1][s] + ways[i + 1][s + 1];
    Part root{{}, 0, 1};
    split(root, min(6, 2 * n));
    double t = omp_get_wtime();
    long long sums[5] = {};
#pragma omp parallel
    {
        WeakTest w;
#pragma omp for schedule(dynamic)
        for (size_t j = 0; j < jobs.size(); j++) {
            auto p = jobs[j];
            w.g = p.g;
            w.dfs(p.i, p.seen);
        }
#pragma omp critical
        for (int i = 0; i < 5; i++)
            sums[i] += w.stats[i];
    }
    cerr << n << ' ' << argv[2] << " common " << drop << " total " << ways[0][1] << " rejected "
         << sums[0] << " fit " << sums[1] << " unresolved " << sums[2] << " pivots " << sums[3]
         << " rows " << sums[4] << " seconds " << omp_get_wtime() - t << endl;
}
