#include "trifast.hpp"
#include <map>
#include <fstream>
using namespace tri;
struct Growth {
    std::map<int, int64_t> to, rest, listed;
    string target = "01102", w;
    int depth;
    bool save, foot = false;
    int64_t H = 0, D = 0, N = 0;
    std::ofstream out;
    Machine m;
    int minrest = 10000;
    void recurse(Phase const &p, int n) {
        if (n == 0)
            return;
        for (int d = 0; d < 3; d++) {
            w += char('0' + d);
            auto v = m.feed(p, d);
            int r = int(w.size());
            switch (v.tag) {
            case 'N':
                ++N;
                if (!foot)
                    break;
                [[fallthrough]];
            case 'H':
                if (v.tag == 'H') {
                    ++H;
                    recurse(v, n - 1);
                    break;
                }
                [[fallthrough]];
            default: {
                if (v.tag == 'D') {
                    ++D;
                    if (foot)
                        break;
                }
                if (target.empty() && v.v.starts_with("2"))
                    break;
                if (v.v.starts_with(target)) {
                    ++to[r];
                    if (save)
                        out << w << " " << v.v.substr(target.size()) << " " << v.k << "\n";
                } else if (target.starts_with(v.v))
                    throw std::runtime_error("truncated output");
            }
            }
            w.pop_back();
        }
    }
};
int main(int argc, char **argv) {
    if (argc > 1 && string(argv[1]) == "check") {
        string w;
        Machine m;
        while (std::getline(std::cin, w)) {
            auto z = run(w, m);
            cout << z.a << " " << z.p << "\n";
        }
        return 0;
    }
    Growth g;
    g.depth = argc > 1 ? std::stoi(argv[1]) : 10;
    g.save = argc > 2;
    if (g.save)
        g.out.open(argv[2]);
    bool plain = argc > 3 && string(argv[3]) == "plain";
    g.foot = argc > 3 && string(argv[3]) == "foot";
    if (plain)
        g.target.clear();
    if (g.foot)
        g.target = "1102";
    string fs = "101010";
    for (int i = argc >= 5 ? std::stoi(argv[4]) : 0; i > 0; --i)
        fs = "11ttt1" + fs;
    g.recurse(plain ? Phase() : g.foot ? Phase('H', fs, 1) : Phase('H', "10101", 2), g.depth);
    cout << "H " << g.H << " D " << g.D << " N " << g.N << "\n";
    for (auto [i, j] : g.to)
        cout << i << " " << j << "\n";
}
