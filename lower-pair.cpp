// Exact finite classification when a removed speed is strictly below n/2.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
using Configuration = std::tuple<int, int, int, int, Integer>;

struct Ratio {
    Integer num, den;
};

bool operator<(Ratio a, Ratio b) {
    return Wide(a.num) * b.den < Wide(b.num) * a.den;
}

struct Interval {
    Ratio left, right;
    int residue;  // b in a rescaled interval; unused on the time circle
};

Wide ceil_div(Wide num, Wide den) {
    return num < 0 ? num / den : (num + den - 1) / den;
}

// floor(numerator / (denominator * interval length))
Integer length_bound(Interval interval, Integer numerator, Integer denominator) {
    auto [left, right, residue] = interval;
    Wide difference = Wide(right.num) * left.den - Wide(left.num) * right.den;
    if (difference <= 0) throw std::runtime_error("Nonpositive gap");
    return Integer(Wide(numerator) * left.den * right.den / (denominator * difference));
}

std::vector<Interval> residual_shells(int n, int r, int slow, const std::vector<int>& units) {
    std::vector<Interval> gaps;
    for (int b : units) {
        Ratio reach{1, 2}, end{n - r, b};
        // The slow speed covers [(nj-r)/slow,(nj+r)/slow] in the z-coordinate.
        for (int j = 0; j <= slow / n + 2; ++j) {
            if ((Integer(j) * b - slow) % r != 0) continue;
            Ratio left{Integer(n) * j - r, slow}, right{Integer(n) * j + r, slow};
            Ratio stop = std::min(left, end);
            if (reach < stop) gaps.push_back({reach, stop, b});
            reach = std::max(reach, right);
            if (!(reach < end)) break;
        }
        if (reach < end) gaps.push_back({reach, end, b});
    }
    return gaps;
}

bool covers_shell(Interval gap, int n, int r, Integer speed) {
    auto [left, right, b] = gap;
    Integer first = std::max<Wide>(1, ceil_div(Wide(speed) * right.num - r * right.den,
                                                n * right.den));
    Integer last = Integer((Wide(speed) * left.num + r * left.den) / (n * left.den));
    for (Integer j = first; j <= last; ++j) {
        if ((Wide(j) * b - speed) % r == 0) return true;
    }
    return false;
}

std::vector<Interval> half_lap_gaps(int n, int r, int s, int slow) {
    std::vector<Interval> arcs, gaps;
    auto add = [&](int v) {
        for (int k = 0; k <= v / 2 + 1; ++k) {
            arcs.push_back({{Integer(n) * k - 1, Integer(n) * v},
                            {Integer(n) * k + 1, Integer(n) * v}, 0});
        }
    };
    for (int v = 1; v < n; ++v) {
        if (v != r && v != s) add(v);
    }
    add(slow);
    std::sort(arcs.begin(), arcs.end(), [](Interval a, Interval b) { return a.left < b.left; });
    Ratio reach{0, 1}, end{1, 2};
    for (auto arc : arcs) {
        Ratio stop = std::min(arc.left, end);
        if (reach < stop) gaps.push_back({reach, stop, 0});
        reach = std::max(reach, arc.right);
        if (!(reach < end)) break;
    }
    if (reach < end) gaps.push_back({reach, end, 0});
    return gaps;
}

bool covers_time_interval(Interval gap, int n, Integer speed) {
    // Find an integer centre k with speed*right-1/n <= k <= speed*left+1/n.
    auto [left, right, residue] = gap;
    Wide first = ceil_div(Wide(n) * speed * right.num - right.den, Wide(n) * right.den);
    Wide last = (Wide(n) * speed * left.num + left.den) / (Wide(n) * left.den);
    return first <= last;
}

struct Results {
    Integer slow_cases = 0, shell_pairs = 0, empty_shells = 0, full_checks = 0;
    std::set<Configuration> tight;
};

void finish(int n, int r, int slow, const std::vector<Integer>& shell_candidates,
            bool shells_fully_covered, Results& results) {
    for (int s = 1; s < n; ++s) {
        if (s == r || (s < r && 2 * s < n)) continue;
        std::vector<Integer> candidates;
        // At t=1/s an upper-half removal must divide one of the two inserted speeds.
        auto allowed = [&](Integer faster) { return 2 * s < n || slow % s == 0 || faster % s == 0; };
        if (!shells_fully_covered) {
            for (Integer faster : shell_candidates) {
                if (allowed(faster)) candidates.push_back(faster);
            }
            if (candidates.empty()) continue;
        }
        auto gaps = half_lap_gaps(n, r, s, slow);
        if (gaps.empty()) throw std::runtime_error("One insertion already covers the half lap");
        if (shells_fully_covered) {
            Integer cap = length_bound(gaps.front(), 2, n);
            for (auto gap : gaps) cap = std::min(cap, length_bound(gap, 2, n));
            for (Integer faster = slow + 1; faster <= cap; ++faster) {
                if (allowed(faster)) candidates.push_back(faster);
            }
        }
        for (Integer faster : candidates) {
            ++results.full_checks;
            if (std::all_of(gaps.begin(), gaps.end(), [&](Interval gap) {
                    return covers_time_interval(gap, n, faster); })) {
                results.tight.emplace(n, std::min(r, s), std::max(r, s), slow, faster);
            }
        }
    }
}

int main() {
    for (int r = 31; r <= 242; ++r) {
        int units = 0;
        for (int b = 1; b <= r; ++b) units += std::gcd(r, b) == 1;
        if (units <= 11) throw std::runtime_error("Totient bound failed");
    }
    Results results;
    for (int n = 5; n <= 1200; ++n) {
        for (int r = 1; 2 * r < n; ++r) {
            int d = n - r;
            std::vector<int> units;
            int core = 0;
            for (int b = d; b < n; ++b) {
                if (std::gcd(b, r) != 1) continue;
                units.push_back(b);
                core += 2 * b <= 3 * d;
            }
            if (core == 0) throw std::runtime_error("No full test interval");
            if (n >= 16 && (n > 32 * r || core > 11)) continue;
            int slow_cap = 24 * n * r / (n - 4);
            for (int slow = n; slow <= slow_cap; ++slow) {
                ++results.slow_cases;
                auto gaps = residual_shells(n, r, slow, units);
                if (gaps.empty()) {
                    ++results.empty_shells;
                    finish(n, r, slow, {}, true, results);
                    continue;
                }
                Integer cap = length_bound(gaps.front(), 2 * r, 1);
                for (auto gap : gaps) cap = std::min(cap, length_bound(gap, 2 * r, 1));
                std::vector<Integer> candidates;
                for (Integer faster = slow + 1; faster <= cap; ++faster) {
                    if (std::all_of(gaps.begin(), gaps.end(), [&](Interval gap) {
                            return covers_shell(gap, n, r, faster); })) {
                        candidates.push_back(faster);
                        ++results.shell_pairs;
                    }
                }
                if (!candidates.empty()) finish(n, r, slow, candidates, false, results);
            }
        }
    }
    std::set<Configuration> expected{{5, 1, 3, 6, 8}, {8, 2, 3, 11, 13}};
    if (results.tight != expected || results.slow_cases != 1281629 || results.shell_pairs != 139 ||
        results.empty_shells != 2 || results.full_checks != 175) {
        throw std::runtime_error("Lower-half census disagreed");
    }
    for (auto [n, r, s, x, y] : results.tight) {
        std::cout << "n=" << n << ": remove " << r << ',' << s << " and insert " << x << ',' << y << '\n';
    }
    std::cout << results.slow_cases << " slow-speed candidates checked; "
              << results.full_checks << " final half-lap checks.\n";
}
