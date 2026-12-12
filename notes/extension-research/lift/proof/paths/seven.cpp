// Integer verifier for the full (n,k,d) = (7,3,24) cube.
// Paths in labelled faces are represented by their sorted active triples.
// See seven.md for the argument and notation.
constexpr int d = 24;
#include "seven.h"

// Lower bound for budget / exact path sum, given an upper bound den.
Dyadic scale(int budget, Dyadic den) {
    assert(den.v && budget > 0 && budget <= 10080);
    while (den.v < (U(1) << 50)) {
        den.v *= 2;
        --den.e;
    }
    Wide v = (Wide(budget) << 96) / den.v;
    assert(v && v <= (Wide(1) << 60));
    return {U(v), -96 - den.e};
}

int main() {
    ios::sync_with_stdio(false);
    init_binomials();
    vector<int> id(choose[31][7], -1), label, budget, size;
    vector<Role> role;
    array<long long, 8> counts{};
    array<long long, 73> residues{};
    for (auto t : words<7>()) {
        Type u = flip(t);
        if (t > u)
            continue;
        int w = mass(t);
        residues[rank_of(t) % 73] += w / (1 + (t != u));
        if (t != u)
            residues[rank_of(u) % 73] += w / 2;
        assert(id[index_of(t)] < 0 && id[index_of(u)] < 0);
        id[index_of(t)] = id[index_of(u)] = int(role.size());
        size.push_back(w);
        role.push_back(role_of(t));
        counts[role.back()] += w;
        label.push_back(-1);
        if (role.back() == Common) {
            label.back() = int(budget.size());
            budget.push_back(w);
        }
    }
    assert(*min_element(id.begin(), id.end()) >= 0);
    assert(accumulate(counts.begin(), counts.end(), 0LL) == 6103515625LL);
    assert(counts[Common] == 124875577 && counts[X1] == 420 && counts[X2] == 840);
    assert(counts[Y1] == 2520 && counts[Y2] == 420 && counts[X3] == 1680 && counts[Z] == 840);
    assert(*max_element(residues.begin(), residues.end()) == 124878027);
    int offset = budget.size();
    budget.insert(budget.end(), {420, 420, 420, 1680});
    assert(accumulate(budget.begin(), budget.end(), 0) == 124878517);

    const auto active = words<3>();
    const int N = active.size();
    auto graph = read_arcs(active);
    vector<Dyadic> factor(role.size(), one), cover(role.size());
    int changes;
    cin >> changes;
    assert(cin && 0 <= changes && changes <= int(role.size()));
    for (int i = 0; i < changes; ++i) {
        int h;
        U v;
        cin >> h >> v;
        assert(cin && 0 <= h && h < int(role.size()) && role[h] == Outside);
        assert(v && v <= (U(1) << 60));
        factor[h] = {v, -40};
    }
    char extra;
    assert(!(cin >> extra));

    vector<Dyadic> total(budget.size()), coeff(budget.size());
    vector<int> orbit(N), tag(N);
    vector<Dyadic> p(N), f(N), b(N), marked_f(N), marked_b(N);

    // First bound all normalizing constants from above. With the resulting
    // lower bounds on class scales, bound the incidence sums from below.
    auto pass = [&](auto flag) {
        constexpr bool up = decltype(flag)::value;
        int restrictions = 0;
        for (auto z : words<4>()) {
            if (z > flip(z))
                continue;
            vector<int> special;
            for (int i = 0; i < N; ++i) {
                Type t;
                merge(z.begin(), z.end(), active[i].begin(), active[i].end(), t.begin());
                int h = id[index_of(t)];
                orbit[i] = h;
                p[i] = factor[h];
                tag[i] = label[h];
                if (role[h] > Common)
                    special.push_back(i);
            }

            auto sum_paths = [&]() {
                fill(f.begin(), f.end(), Dyadic{});
                f[0] = {U(mass(z)), 0};
                if (!up)
                    fill(marked_f.begin(), marked_f.end(), Dyadic{});
                for (int i = 0; i < N; ++i) {
                    f[i] = mul<up>(f[i], p[i]);
                    if (!up) {
                        marked_f[i] = mul<false>(marked_f[i], p[i]);
                        if (tag[i] >= 0)
                            marked_f[i] = add<false>(marked_f[i], mul<false>(f[i], coeff[tag[i]]));
                    }
                    for (auto [h, w] : graph[i]) {
                        f[h] = add<up>(f[h], mul<up>(f[i], w));
                        if (!up)
                            marked_f[h] = add<false>(marked_f[h], mul<false>(marked_f[i], w));
                    }
                }
                for (int i = N - 1; i >= 0; --i) {
                    Dyadic suffix = i == N - 1 ? one : Dyadic{};
                    Dyadic marked_suffix{};
                    for (auto [h, w] : graph[i]) {
                        suffix = add<up>(suffix, mul<up>(w, b[h]));
                        if (!up)
                            marked_suffix = add<false>(marked_suffix, mul<false>(w, marked_b[h]));
                    }
                    b[i] = mul<up>(p[i], suffix);
                    if (up) {
                        if (tag[i] >= 0) {
                            auto &s = total[tag[i]];
                            s = add<true>(s, mul<true>(f[i], suffix));
                        }
                    } else {
                        auto &s = cover[orbit[i]];
                        s = add<false>(s, mul<false>(marked_f[i], suffix));
                        s = add<false>(s, mul<false>(f[i], marked_suffix));
                        marked_b[i] = mul<false>(p[i], marked_suffix);
                        if (tag[i] >= 0)
                            marked_b[i] = add<false>(marked_b[i], mul<false>(b[i], coeff[tag[i]]));
                    }
                }
            };
            sum_paths(); // One marked path for each visit to a common type.

            // Paths visiting specified X and Y types. In classes 1 and 2
            // we also insist on Z at the intermediate rank.
            for (int i : special)
                for (int j : special)
                    if (i < j) {
                        Role a = role[orbit[i]], c = role[orbit[j]];
                        if (a > c)
                            swap(a, c);
                        int l = class_index(a, c);
                        if (l < 0)
                            continue;
                        if (!equal(active[i].begin(), active[i].end(), active[j].begin(),
                                   less_equal<int>()))
                            continue;
                        ++restrictions;
                        int r = rank_of(active[i]), s = rank_of(active[j]);
                        if (a == X2)
                            assert(s == r + 2);
                        fill(tag.begin(), tag.end(), -1);
                        tag[i] = offset + l;
                        for (int g = 0; g < N; ++g) {
                            int t = rank_of(active[g]);
                            bool omit = (t == r && g != i) || (t == s && g != j) ||
                                        (a == X2 && t == r + 1 && role[orbit[g]] != Z);
                            p[g] = omit ? Dyadic{} : factor[orbit[g]];
                        }
                        sum_paths();
                    }
        }
        assert(restrictions == 17);
    };
    pass(true_type{});
    for (size_t i = 0; i < total.size(); ++i)
        coeff[i] = scale(budget[i], total[i]);
    pass(false_type{});

    // Prove even a surplus of one part in 100,000 on the entire complement.
    int checked = 0;
    for (size_t i = 0; i < role.size(); ++i)
        if (role[i] == Outside) {
            auto [v, e] = cover[i];
            assert(-96 <= e && e <= 32);
            assert((Wide(v) * 100000 << max(0, e)) > (Wide(size[i]) * 100001 << max(0, -e)));
            ++checked;
        }
    cout << "Verified " << checked << " outside orbits and " << budget.size()
         << " path classes. Maximum 124878517. Best residue 124878027.\n";
}
