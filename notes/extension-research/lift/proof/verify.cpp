// Integer checker for the three-copy conjecture at n=5, k=2.
// Input: the decompressed certificate on standard input. All path products,
// normalisations and divisions use integers. No optimisation library is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

using namespace std;
using Word = array<int, 5>;
using Big = mpz_class;
using Weight = uint64_t;
constexpr Weight scale = Weight(1) << 32;

void check(bool ok, const char *why) {
    if (!ok) throw runtime_error(why);
}

int d;
int choose[66][6];

Word reflect(Word x) {
    reverse(x.begin(), x.end());
    for (int &v : x) v = d - v;
    return x;
}

// Colexicographic index of the five distinct numbers x[i]+i.
int index_of(const Word &x) {
    int result = 0;
    for (int i = 0; i < 5; ++i) result += choose[x[i] + i][i + 1];
    return result;
}

int orbit(const Word &x) {
    return min(index_of(x), index_of(reflect(x)));
}

template<size_t n> int permutations(const array<int,n> &x) {
    int count = 1, run = 1;
    for (size_t i = 1; i < n; ++i) {
        run = x[i] == x[i - 1] ? run + 1 : 1;
        count = count * int(i + 1) / run;
    }
    return count;
}

int rank_sum(const Word &x) {
    int r = 0;
    for (int v : x) r += v;
    return r;
}

bool selected(const Word &x) {
    const int mid = (5*d+1)/2, s = mid-2*d-1;
    auto outer = [s](const Word &y) {
        if (rank_sum(y) == s) return y[2] == 0 || y[4] >= s-5;
        return rank_sum(y) == s+2 && y[1] >= 1 && y[0]+y[1]+y[2] >= 3 && y[4] <= s-6;
    };
    auto hole = [s](Word y) { return y[3] == d && y[0] >= 2 && y[2] <= s-6; };
    if (outer(x)) return true;
    if (d == 35) return rank_sum(x) == 159 || (rank_sum(x) == mid && !hole(x));
    return outer(reflect(x)) || (rank_sum(x) == mid && !hole(x) && !hole(reflect(x)));
}

// Four times a fractional packing in the cube with d = 35.
int score35(Word x) {
    if (rank_sum(x) > 87) x = reflect(x);
    auto [a,b,c,e,f] = x;
    switch (rank_sum(x)) {
        case 15: return 1;
        case 17: return c == 0 || f >= 12 ? 3 : int(f == 11);
        case 18: return b >= 1 && f <= 10;
        case 19: return 2 * (b >= 1 && a+b+c >= 3 && f <= 11);
        case 86: return e == 35;
        case 87:
            if (b == 0 && c >= 24 && f <= 33) return 0;
            return e == 35 ? 1 : 2;
        default: return 0;
    }
}

struct Cell {
    int a, b, key, marks;
    vector<pair<int,int>> next;
    Big prefix, suffix, left, right;
};

vector<Cell> grid() {
    vector<Cell> cells;
    int id[57][57];
    for (int a = 0; a <= d; ++a) for (int b = a; b <= d; ++b) {
        id[a][b] = id[b][a] = int(cells.size());
        Cell v{};
        v.a = a;
        v.b = b;
        cells.push_back(v);
    }
    // The two edges of a diagonal pair have the same sorted target.
    // Retain both with multiplicity. The indexing is topological.
    for (auto &v : cells) {
        int a = v.a, b = v.b;
        if (a < d) v.next.emplace_back(id[a+1][b], a+b < d ? a+1 : d-a);
        if (b < d) v.next.emplace_back(id[a][b+1], a+b < d ? b+1 : d-b);
    }
    return cells;
}

// Find all paths of score four. Count their total weight and visits.
void odd_case(const vector<int> &mass, const vector<int> &score,
              const vector<int> &factor, const vector<Big> &factors, long long chosen) {
    auto cells = grid();
    vector<Big> visits(mass.size());
    Big total = 0;
    for (int i = 0; i <= d; ++i) for (int j = i; j <= d; ++j)
    for (int k = j; k <= d; ++k) {
        array<int,3> u{i,j,k}, mirror{d-k,d-j,d-i};
        if (u > mirror) continue;
        int w = permutations(u) * (1 + (u != mirror));
        for (auto &v : cells) {
            Word t{i,j,k,v.a,v.b};
            sort(t.begin(),t.end());
            v.key = orbit(t);
            v.marks = -1;
            v.prefix = v.suffix = 0;
        }
        cells.front().marks = 0;
        cells.front().prefix = 1;
        for (auto &v : cells) {
            v.marks += score[v.key];
            v.prefix *= factors[factor[v.key]];
            for (auto [t, weight] : v.next) {
                auto &y = cells[t];
                if (v.marks > y.marks) {
                    y.marks = v.marks;
                    y.prefix = 0;
                }
                if (v.marks == y.marks) y.prefix += v.prefix * weight;
            }
        }
        check(cells.back().marks <= 4, "fractional packing");
        if (cells.back().marks < 4) continue;
        total += cells.back().prefix * w;
        cells.back().suffix = 1;
        for (int r = int(cells.size())-1; r >= 0; --r) {
            auto &v = cells[r];
            for (auto [t, weight] : v.next) {
                const auto &y = cells[t];
                if (v.marks + score[y.key] == y.marks)
                    v.suffix += y.suffix * factors[factor[y.key]] * weight;
            }
            visits[v.key] += v.prefix * v.suffix * w;
        }
    }
    check(total > 0, "empty cover");
    long twice_cost = long(2*chosen+1);
    long points = 0;
    Big deficit = 0, check_sum = 0;
    for (size_t i = 0; i < mass.size(); ++i) {
        points += mass[i] * score[i];
        check_sum += visits[i] * score[i];
        Big gap = 2 * mass[i] * total - twice_cost * visits[i];
        if (gap > 0) deficit += gap;
    }
    check(points == 2*twice_cost, "packing total");
    check(check_sum == 4*total, "path tally");
    // Adding singletons costs deficit/(2*total), strictly less than 1/2.
    check(deficit < total, "insufficient coverage");
    cout << "Fractional packing " << points << "/4\nSingleton cost at most "
         << (500000 * deficit + total - 1) / total << "/1000000\n"
         << "Maximum " << chosen << endl;
}

int main() {
    int count;
    Big base;
    check(bool(cin >> d >> base >> count), "header");
    check((d == 35 || d == 36 || d == 56) && base > 0 && count >= 0, "parameters");
    for (int n = 0; n <= d+5; ++n) {
        choose[n][0] = 1;
        if (n) for (int i = 1; i <= 5; ++i)
            choose[n][i] = choose[n-1][i] + choose[n-1][i-1];
    }
    const int size = choose[d+5][5];
    vector<int> mass(size), mark(size, -1), factor(size);
    vector<int> score(d == 35 ? size : 0, -1);
    vector<Big> factors{base};
    for (int j = 0; j < count; ++j) {
        int i;
        Big p;
        check(bool(cin >> i >> p) && i >= 0 && i < size && p > 0, "factor");
        check(factor[i] == 0, "duplicate");
        factor[i] = int(factors.size());
        factors.push_back(p);
    }
    string extra;
    check(!(cin >> extra), "trailing input");
    vector<Big> z;
    long long chosen = 0, total = 0;
    for (int i = 0; i <= d; ++i) for (int j = i; j <= d; ++j)
    for (int k = j; k <= d; ++k) for (int l = k; l <= d; ++l)
    for (int m = l; m <= d; ++m) {
        Word x{i,j,k,l,m};
        int h = orbit(x);
        int w = permutations(x);
        mass[h] += w;
        total += w;
        if (d == 35) {
            int value = score35(x);
            check(score[h] == -1 || score[h] == value, "packing orbit");
            score[h] = value;
        }
        if (selected(x)) {
            chosen += w;
            if (d != 35 && mark[h] == -1) {
                mark[h] = int(z.size());
                z.emplace_back(0);
            }
        }
    }
    long long volume = 1;
    for (int i = 0; i < 5; ++i) volume *= d+1;
    check(total == volume, "word count");
    check(chosen == (d == 35 ? 1017045 : d == 36 ? 1134991 : 6390871), "candidate");
    long long marked_mass = 0;
    for (int i = 0; i < size; ++i) {
        if (mark[i] >= 0) marked_mass += mass[i];
        if (factor[i]) check(mass[i] > 0, "unknown orbit");
    }
    if (d == 35) {
        odd_case(mass, score, factor, factors, chosen);
        return 0;
    }
    check(chosen == marked_mass, "candidate is not a union of orbits");
    vector<Weight> covered(size);
    auto cells = grid();
    unsigned bits = 0;
    for (int pass = 0; pass <= 1; ++pass) {
        for (int i = 0; i <= d; ++i) for (int j = i; j <= d; ++j)
        for (int k = j; k <= d; ++k) {
            array<int,3> u{i,j,k}, mirror{d-k,d-j,d-i};
            if (u > mirror) continue;
            int w = permutations(u) * (1 + (u != mirror));
            for (auto &v : cells) {
                Word t{i,j,k,v.a,v.b};
                sort(t.begin(),t.end());
                v.key = orbit(t);
                v.marks = 0;
                v.prefix = v.suffix = v.left = v.right = 0;
            }
            // Prefix includes the vertex factor. Suffix excludes it.
            // Left and right carry the sum of marked coefficients along
            // the prefix and strict suffix respectively.
            cells.front().prefix = 1;
            for (auto &v : cells) {
                const Big &p = factors[factor[v.key]];
                int h = mark[v.key];
                v.prefix *= p;
                // No path in this face may meet the candidate twice.
                if (!pass && h >= 0) check(++v.marks <= 1, "conflict");
                if (pass) {
                    v.left *= p;
                    if (h >= 0) v.left += v.prefix * z[h];
                }
                for (auto [t, weight] : v.next) {
                    if (!pass) cells[t].marks = max(cells[t].marks, v.marks);
                    cells[t].prefix += v.prefix * weight;
                    if (pass) cells[t].left += v.left * weight;
                }
            }
            cells.back().suffix = 1;
            for (int r = int(cells.size())-1; r >= 0; --r) {
                auto &v = cells[r];
                for (auto [t, weight] : v.next) {
                    const auto &y = cells[t];
                    const Big &p = factors[factor[y.key]];
                    v.suffix += y.suffix * p * weight;
                    if (pass) {
                        v.right += y.right * p * weight;
                        int h = mark[y.key];
                        if (h >= 0) v.right += y.suffix * z[h] * p * weight;
                    }
                }
                int h = mark[v.key];
                if (!pass && h >= 0) z[h] += v.prefix * v.suffix * w;
                if (pass && h < 0) {
                    Big visits = (v.left*v.suffix + v.prefix*v.right) * w;
                    Big rounded = visits >> (bits-32);
                    check(rounded.fits_ulong_p(), "visit overflow");
                    Weight &c = covered[v.key];
                    check(c <= numeric_limits<Weight>::max()-rounded.get_ui(), "sum overflow");
                    c += rounded.get_ui();
                }
            }
        }
        if (!pass) {
            for (auto &z0 : z) {
                check(z0 > 0, "uncovered mark");
                bits = max(bits, unsigned(mpz_sizeinbase(z0.get_mpz_t(),2)) + 64);
            }
            for (int t = 0; t < size; ++t) if (mark[t] >= 0) {
                Big &a = z[mark[t]];
                a = (Big(mass[t]) << bits) / a;
            }
            cout << "Marked orbits " << z.size() << ", denominator 2^" << bits << endl;
        }
    }
    Weight least = numeric_limits<Weight>::max();
    int orbits = 0;
    for (int i = 0; i < size; ++i) if (mass[i] && mark[i] == -1) {
        ++orbits;
        Weight ratio = covered[i] / mass[i];
        check(ratio > scale, "insufficient strict coverage");
        least = min(least,ratio);
    }
    cout << "Unmarked orbits " << orbits << ", minimum coverage at least "
         << least << "/" << scale << "\nUnique maximum " << chosen << endl;
}
