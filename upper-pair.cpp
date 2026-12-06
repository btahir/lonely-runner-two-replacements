// Finite part of the upper-half classification. All inequalities use integers.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;

struct Replacement {
    int removed;
    int multiplier;

    Integer speed() const { return Integer(removed) * multiplier; }
};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

std::vector<int> primes_through(int limit) {
    std::vector<bool> prime(limit + 1, true);
    std::vector<int> primes;
    for (int i = 2; i <= limit; ++i) {
        if (!prime[i]) continue;
        primes.push_back(i);
        for (int j = i * i; j <= limit; j += i) prime[j] = false;
    }
    return primes;
}

void check_auxiliary_bounds() {
    int triples = 0;
    for (int r = 3; r <= 8; ++r) {
        for (int n = r + 2; n <= 2 * r; ++n) {
            int d = n - r;
            int b = d;
            while (std::gcd(b, r) != 1) ++b;
            for (int q = r + 1; q < n; ++q) {
                int m = q / std::gcd(q, r);
                // Floors of the two terms in (2), each after adding r/n.
                int first = (2 * r + r * (n - 2)) / (n * (n - 2));
                int second = (2 * r * b + r * (m * d - b)) / (n * (m * d - b));
                require(std::max(first, second) <= 1, "Common minimum not excluded");
                ++triples;
            }
        }
    }
    require(triples == 83, "Missing small shared-multiple case");
    auto primes = primes_through(30720);
    for (int e = 2; e <= 25; ++e) {
        auto first = std::lower_bound(primes.begin(), primes.end(), std::max(3, e));
        auto end = std::lower_bound(first, primes.end(), 3 * e);
        require(first < end && 2 * *(end - 1) > 3 * *first, "Missing prime ratio");
    }
    for (int r = 13; r <= 50; ++r) {
        int units = 0;
        for (int b = 1; b <= r; ++b) units += std::gcd(b, r) == 1;
        require(units >= 5, "Too few residues");
    }
    Integer primorial = 1;
    for (int i = 0; i < 10; ++i) primorial *= primes[i];
    require(primorial == 6469693230LL && primorial * primes[10] == 200560490130LL,
            "Wrong prime-factor cutoff");
    for (Integer limit : {100000000000LL, 400000LL}) {
        int largest = 0;
        for (int h = 2; h <= 30720; ++h) {
            auto first = std::lower_bound(primes.begin(), primes.end(), (h + 1) / 2);
            auto end = std::upper_bound(first, primes.end(), 2 * h / 3);
            Integer product = 1;
            for (auto it = first; end - it > 4 && product <= limit; ++it) {
                product *= *it;
            }
            if (product <= limit) largest = h;
        }
        require(largest == (limit == 400000 ? 235 : 289), "Wrong bound on m(n-r)");
    }
}

bool gcd_test(int n, Replacement rule) {
    int d = n - rule.removed;
    for (int b = d; b < rule.multiplier * d; ++b) {
        if (std::gcd(b, rule.removed) == 1) return false;
    }
    return true;
}

bool passes_endpoint_tests(int n, Replacement rule, Integer other) {
    Integer r = rule.removed, m = rule.multiplier, d = n - r;
    Integer mn = m * n;
    for (Integer b = d; b < std::min(m * d, Integer(n)); ++b) {
        if (std::gcd(b, r) != 1) continue;
        Integer num = d, den = b;
        if (m * d > (n - 1) * b) {
            num = n - 1;
            den = m;
        }
        bool covered = false;
        Integer first = std::max<Integer>(1, (other - m * r + mn - 1) / mn);
        for (Integer j = first; j <= (other + m * r) / mn; ++j) {
            if ((j * b - other) % r == 0 && std::abs(n * j * den - other * num) <= r * den) {
                covered = true;
                break;
            }
        }
        if (!covered) return false;
    }
    return true;
}

void check_pair(int n, Replacement a, Replacement b, Integer& count) {
    Integer w = a.speed(), y = b.speed();
    if (a.removed == b.removed || w == y) return;
    if ((y < w && y % a.removed == 0) || (w < y && w % b.removed == 0)) return;
    ++count;
    if (gcd_test(n, a) && gcd_test(n, b)) return;
    if (passes_endpoint_tests(n, a, y) && passes_endpoint_tests(n, b, w)) {
        std::cerr << "Unclassified: n=" << n << ", removed " << a.removed << ','
                  << b.removed << ", inserted " << w << ',' << y << '\n';
        throw std::runtime_error("Unclassified upper-half pair");
    }
}

int main() {
    check_auxiliary_bounds();
    Integer count = 0;
    for (int n = 5; n <= 25; ++n) {
        for (int r = (n + 1) / 2; r < n - 1; ++r) {
            for (int q = r + 1; q < n; ++q) {
                int slow_cap = 2 * n * r * (n - 1) / ((n - 4) * (n - r));
                for (int slow_index : {r, q}) {
                    int fast_index = r + q - slow_index;
                    for (int m = 2; m * slow_index <= slow_cap; ++m) {
                        int slow = m * slow_index;
                        int fast_cap = fast_index * slow / (n - fast_index);
                        for (int l = std::max(2, slow / fast_index + 1);
                             l * fast_index <= fast_cap; ++l) {
                            check_pair(n, {slow_index, m}, {fast_index, l}, count);
                        }
                    }
                }
            }
        }
    }
    require(count == 220745, "Wrong small-range count");
    for (int n = 26; n <= 112000; ++n) {
        std::vector<Replacement> rules;
        int bound = 0;
        for (int d = 1; d <= std::min(144, n / 2); ++d) {
            int r = n - d;
            int units = 0, b = d;
            while (units < 5) {
                units += std::gcd(b, r) == 1;
                ++b;
            }
            int max_m = std::min(289 / d, (3 * (b - 1) - 1) / (2 * d));
            for (int m = 2; m <= max_m; ++m) {
                rules.push_back({r, m});
                bound = std::max(bound, m * d);
            }
        }
        if (n - bound / 2 > 2 * bound * bound + bound) continue;
        for (std::size_t i = 0; i < rules.size(); ++i) {
            for (std::size_t j = 0; j < i; ++j) check_pair(n, rules[i], rules[j], count);
        }
    }
    require(count == 18928438, "Wrong combined count");
    std::cout << count << " upper-half pairs checked. Every pair failing a gcd test was excluded.\n";
}
