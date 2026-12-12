// Cover and equality checks for (7,3,23). Output is consumed by odd.py.
constexpr int d = 23;
#include "seven.h"
#include <map>

// The six exceptional orbits occur in three pairs. In a retained path
// both members of the pair occur together, at its two ends.
bool paired(Type t) {
    if (rank_of(t) > 80)
        t = flip(t);
    if (t[0] == 0 && t[1] == 0 && t[2] == 0)
        rotate(t.begin(), t.begin() + 3, t.end());
    else if (t[4] != d)
        return false;
    array<int, 4> u{t[0], t[1], t[2], t[3]};
    return u == array<int, 4>{1, 3, 3, 3} || u == array<int, 4>{2, 2, 3, 3} ||
           u == array<int, 4>{2, 3, 3, 3};
}

int main() {
    ios::sync_with_stdio(false);
    init_binomials();
    vector<int> id(choose[30][7], -1);
    vector<Role> role;
    vector<bool> exceptional;
    array<long long, 8> counts{};
    array<long long, 70> residues{};
    map<int, int> budget;
    int balanced = -1;
    for (auto t : words<7>()) {
        auto y = flip(t);
        if (t > y)
            continue;
        int h = int(role.size()), w = mass(t);
        assert(t != y && id[index_of(t)] < 0 && id[index_of(y)] < 0);
        id[index_of(t)] = id[index_of(y)] = h;
        role.push_back(role_of(t));
        exceptional.push_back(paired(t));
        counts[role.back()] += w;
        residues[rank_of(t) % 70] += w / 2;
        residues[rank_of(y) % 70] += w / 2;
        if (role.back() == Common)
            budget[h] = w;
        if (t == Type{11, 11, 11, 11, 12, 12, 12})
            balanced = h;
    }
    assert(*min_element(id.begin(), id.end()) >= 0 && budget.count(balanced));
    assert(*max_element(residues.begin(), residues.end()) == 97723024);
    assert(accumulate(counts.begin(), counts.end(), 0LL) == 4586471424LL);
    assert(counts[Common] == 195443598 && counts[X1] == 420 && counts[X2] == 840);
    assert(counts[Y1] == 2520 && counts[Y2] == 420 && counts[X3] == 1680 && counts[Z] == 840);
    int offset = role.size();
    for (int w : {420, 420, 420, 1680}) {
        budget[role.size()] = w;
        role.push_back(Common); // Four additional class labels.
    }

    auto active = words<3>();
    int N = active.size();
    auto graph = read_arcs(active);
    vector<Dyadic> factor(role.size(), one), cover(role.size());
    int changes;
    cin >> changes;
    assert(cin && 0 <= changes && changes <= int(role.size()));
    for (int i = 0; i < changes; ++i) {
        int h;
        Dyadic w;
        cin >> h >> w.v >> w.e;
        assert(cin && 0 <= h && h < int(role.size()) && role[h] <= Common);
        assert(w.v && w.v <= (U(1) << 60) && -200 <= w.e && w.e <= 200);
        factor[h] = w;
    }
    char extra;
    assert(!(cin >> extra));

    vector<int> orbit(N), node(N), rank(N);
    vector<Dyadic> p(N), f(N), b(N);
    map<pair<int, int>, Dyadic> links;
    auto add_edge = [&](int x, int y, Dyadic w) {
        if (!w.v)
            return;
        assert(budget.count(x) && budget.count(y));
        auto &a = links[minmax(x, y)];
        a = add<true>(a, w);
    };

    for (auto z : words<4>()) {
        if (z > flip(z))
            continue;
        int start = rank_of(z), end = start + 69;
        vector<int> special;
        for (int i = 0; i < N; ++i) {
            Type t;
            merge(z.begin(), z.end(), active[i].begin(), active[i].end(), t.begin());
            orbit[i] = id[index_of(t)];
            rank[i] = rank_of(t);
            if (role[orbit[i]] > Common)
                special.push_back(i);
        }

        // Sum paths through two labels. Lower bound all outside visits.
        // For adjacent marks charge their connecting arc. If the labels
        // are farther apart, first fix the active triple at the earlier
        // mark and then charge visits to the later one.
        auto sum_paths = [&](int first, int last) {
            assert(start <= first && first < last && last <= end);
            auto pass = [&](auto flag, int fixed) {
                constexpr bool up = decltype(flag)::value;
                fill(f.begin(), f.end(), Dyadic{});
                f[0] = {U(mass(z)), 0};
                for (int i = 0; i < N; ++i) {
                    if (fixed >= 0 && rank[i] == first && i != fixed)
                        f[i] = {};
                    f[i] = mul<up>(f[i], p[i]);
                    for (auto [h, w] : graph[i])
                        f[h] = add<up>(f[h], mul<up>(w, f[i]));
                }
                for (int i = N - 1; i >= 0; --i) {
                    Dyadic s = i == N - 1 ? one : Dyadic{};
                    for (auto [h, w] : graph[i]) {
                        Dyadic t = mul<up>(w, b[h]);
                        s = add<up>(s, t);
                        if (up && fixed < 0 && rank[i] == first)
                            add_edge(node[i], node[h], mul<true>(f[i], t));
                    }
                    b[i] = mul<up>(p[i], s);
                    if (up) {
                        if (fixed >= 0 && rank[i] == last)
                            add_edge(node[fixed], node[i], mul<true>(f[i], s));
                    } else {
                        auto &a = cover[orbit[i]];
                        a = add<false>(a, mul<false>(f[i], s));
                    }
                }
            };
            pass(false_type{}, -1);
            if (last == first + 1)
                pass(true_type{}, -1);
            else
                for (int i = 0; i < N; ++i)
                    if (rank[i] == first && p[i].v)
                        pass(true_type{}, i);
        };

        // A common label on each side.
        node = orbit;
        for (int r : {11, 13, 81, 151})
            for (int s : {10, 80, 148, 150}) {
                if (min(r, s) < start || max(r, s) > end)
                    continue;
                for (int i = 0; i < N; ++i) {
                    bool block = (rank[i] == r || rank[i] == s) && role[orbit[i]] != Common;
                    if (exceptional[orbit[i]] && i != 0 && i != N - 1)
                        block = true;
                    p[i] = block ? Dyadic{} : factor[orbit[i]];
                }
                sum_paths(min(r, s), max(r, s));
            }

        // A switch class on one side, a common label on the other.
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
                    bool low = rank[i] == 11 || rank[i] == 13;
                    if (low)
                        assert(rank[j] == 13 || rank[j] == 81);
                    else
                        assert((rank[i] == 80 || rank[i] == 148) &&
                               (rank[j] == 148 || rank[j] == 150));
                    if (a == X2)
                        assert(rank[j] == rank[i] + 2);
                    for (int r : (low ? array<int, 2>{10, 80} : array<int, 2>{81, 151})) {
                        if (r < start || r > end)
                            continue;
                        node[i] = offset + l;
                        for (int g = 0; g < N; ++g) {
                            bool block =
                                (rank[g] == rank[i] && g != i) || (rank[g] == rank[j] && g != j) ||
                                (a == X2 && rank[g] == rank[i] + 1 && role[orbit[g]] != Z) ||
                                (rank[g] == r && role[orbit[g]] != Common);
                            if (exceptional[orbit[g]])
                                block = true;
                            p[g] = block ? Dyadic{} : factor[node[g]];
                        }
                        sum_paths(min(rank[i], r), max(rank[i], r));
                        node[i] = orbit[i];
                    }
                }
    }

    int checked = 0;
    for (auto t : words<7>())
        if (t < flip(t)) {
            int h = id[index_of(t)];
            if (role[h] != Outside || exceptional[h])
                continue;
            auto [v, e] = cover[h];
            assert(-96 <= e && e <= 32);
            assert((Wide(v) * 100000 << max(0, e)) > (Wide(mass(t)) * 100001 << max(0, -e)));
            ++checked;
        }
    cout << checked << ' ' << offset << ' ' << balanced << ' ' << budget.size() << ' '
         << links.size() << '\n';
    for (auto [h, w] : budget)
        cout << h << ' ' << w << ' ' << (h < offset && exceptional[h]) << '\n';
    for (auto [key, w] : links)
        cout << key.first << ' ' << key.second << ' ' << w.v << ' ' << w.e << '\n';
}
