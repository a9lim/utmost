// Read "offset binaryTape" records and run the fixed T19 directly.
// Index 0 is the first printed bit. A first visit to -1 in A escapes.
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>

int main(int argc, char **argv) {
    const std::uint64_t fuel = argc == 2 ? std::stoull(argv[1]) : 1000000000;
    struct Act {
        int value, shift, next;
    };
    constexpr Act tm[4][2] = {{{1, -1, 0}, {0, 1, 1}},
                              {{1, -1, 2}, {1, 1, 0}},
                              {{0, -1, 3}, {0, 0, -1}},
                              {{0, 1, 0}, {0, -1, 2}}};
    std::int64_t start;
    std::string bits;
    while (std::cin >> start >> bits) {
        if (start < 0 || static_cast<std::size_t>(start) >= bits.size() ||
            bits.find_first_not_of("01") != std::string::npos)
            return 2;
        std::deque<unsigned char> tape;
        for (char c : bits)
            tape.push_back(c - '0');
        int state = 0;
        std::int64_t head = start;
        std::uint64_t steps = 0;
        const char *result = "fuel";
        while (steps < fuel) {
            if (head < 0) {
                if (state == 0) {
                    result = "left";
                    break;
                }
                tape.push_front(0);
                head = 0;
            }
            auto i = static_cast<std::size_t>(head);
            if (i == tape.size())
                tape.push_back(0);
            const auto a = tm[state][tape[i]];
            ++steps;
            if (a.next < 0) {
                result = "halt";
                break;
            }
            tape[i] = a.value;
            head += a.shift;
            state = a.next;
        }
        std::cout << result << ' ' << steps << '\n' << std::flush;
    }
}
