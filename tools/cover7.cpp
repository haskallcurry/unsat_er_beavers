// Look for covers of the binary case using seven coordinates. Each output
// stream is a sequence of hints for the kernel, not a trusted search result.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <string_view>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

constexpr int n = 7, N = 1 << n, K = 2172, T = N + 2 * n, m = 10;
using Points = __uint128_t;
using Mask = bitset<K>;
using Word = array<int, m + 2>;
Points halves[n], faces[K];
Mask rows[T], compatible[K], universe;
int codes[K], slots[N * N];

int opposite(int x) { return x >> n | ((x % N) << n); }

int hull(Points p) {
    int c = 0;
    for (int j = 0; j < n; ++j) {
        if ((p & halves[j]) == p)
            c |= 1 << j;
        else if (!(p & halves[j]))
            c |= N << j;
    }
    return c;
}

int first(Points p) {
    return uint64_t(p) ? countr_zero(uint64_t(p)) : 64 + countr_zero(uint64_t(p >> 64));
}

vector<int> paths;
void init() {
    for (int j = 0; j < n; ++j)
        for (int v = 0; v < N; ++v)
            if ((v >> j) & 1)
                halves[j] |= Points(1) << v;
    int count = 0;
    fill_n(slots, N * N, -1);
    for (int w = 0; w <= n; ++w) {
        for (int c = 0; c < N * N; ++c) {
            if (popcount(unsigned(c)) != w || (c & (c >> n)))
                continue;
            paths.push_back(c);
            if (w < 2)
                continue;
            int i = count++;
            slots[c] = i;
            codes[i] = c;
            universe.set(i);
            Points p = ~Points(0);
            for (int j = 0; j < 2 * n; ++j)
                if ((c >> j) & 1) {
                    p &= j < n ? halves[j] : ~halves[j - n];
                    rows[N + j].set(i);
                }
            faces[i] = p;
            for (int v = 0; v < N; ++v)
                if ((p >> v) & 1)
                    rows[v].set(i);
        }
    }
    if (count != K)
        throw runtime_error("slot count");
    for (int i = 0; i < K; ++i)
        for (int j = 0; j < K; ++j) {
            int c = codes[i], d = codes[j];
            if ((c & opposite(d)) ||
                (popcount(unsigned(c & ~d)) >= 2 && popcount(unsigned(d & ~c)) >= 2))
                compatible[i].set(j);
        }
}

// Compute the cheapest decision tree from each possible partial assignment.
// An intermediate result is usable freely in the following trees.
struct Tree {
    uint8_t cost[N * N], rule[N * N];
    void solve(const Word &a, int from) {
        for (auto it = paths.rbegin(); it != paths.rend(); ++it) {
            int p = *it;
            cost[p] = 100;
            for (int i = from; i < m + 2; ++i)
                if ((p & a[i]) == a[i]) {
                    cost[p] = 0;
                    rule[p] = n + i - from;
                    break;
                }
            if (!cost[p])
                continue;
            for (int j = 0; j < n; ++j)
                if (!(p & ((1 + N) << j))) {
                    int t = cost[p | (1 << j)] + cost[p | (N << j)] + 1;
                    if (t < cost[p])
                        cost[p] = t, rule[p] = j;
                }
        }
    }
    vector<pair<int, int>> useful(int budget) {
        vector<pair<int, int>> u;
        for (int p : paths) {
            int t = cost[p];
            if (!t || 2 * t >= budget)
                continue;
            bool needed = true;
            for (int q = p; q; q &= q - 1)
                if (cost[p ^ (q & -q)] == t)
                    needed = false;
            if (needed)
                u.emplace_back(t, p);
        }
        sort(u.begin(), u.end());
        return u;
    }
    void emit(int p, vector<int> &proof) {
        int j = rule[p];
        proof.push_back(j);
        if (j < n) {
            emit(p | (1 << j), proof);
            emit(p | (N << j), proof);
        }
    }
};

vector<uint8_t> stream;
int chosen[m], leaves, reuse;
bool estimate;
Tree a, b, c;
void certificate(int last) {
    ++leaves;
    if (estimate)
        return;
    Word inputs = {};
    inputs[2] = last;
    for (int i = 0; i < m - 1; ++i)
        inputs[m + 1 - i] = codes[chosen[i]];
    a.solve(inputs, 2);
    vector<int> proof;
    auto write = [&](int steps) {
        int bytes = steps == 0 ? 20 : 25;
        uint64_t acc = steps;
        int bits = 2;
        for (int j = 0; j < steps; ++j) {
            acc |= uint64_t(inputs[1 - j]) << bits;
            bits += 14;
        }
        int start = stream.size();
        for (int t : proof) {
            acc |= uint64_t(t) << bits;
            bits += 5;
            while (bits >= 8)
                stream.push_back(acc & 255), bits -= 8, acc >>= 8;
        }
        if (bits)
            stream.push_back(acc);
        if (int(stream.size()) > start + bytes)
            throw runtime_error("long proof");
        stream.resize(start + bytes);
    };
    if (a.cost[0] <= 15) {
        a.emit(0, proof);
        write(0);
        return;
    }
    ++reuse;
    auto first = a.useful(15);
    for (int k = 1; k <= 2; ++k)
        for (auto [x, i] : first) {
            inputs[1] = i;
            b.solve(inputs, 1);
            if (x + b.cost[0] <= 15) {
                a.emit(i, proof);
                b.emit(0, proof);
                write(1);
                return;
            }
            if (k == 1)
                continue;
            for (auto [y, j] : b.useful(15 - x)) {
                inputs[0] = j;
                c.solve(inputs, 0);
                if (x + y + c.cost[0] <= 15) {
                    a.emit(i, proof);
                    b.emit(j, proof);
                    c.emit(0, proof);
                    write(2);
                    return;
                }
            }
        }
    for (int i : inputs)
        cerr << i << " ";
    throw runtime_error("missing proof");
}

struct Demand {
    int id, size, weight;
    int tag() const { return id + (weight - 1) * 2 * n; }
};
struct Query {
    vector<int> group, targets;
    Mask todo;
    int size;
    void emit() {
        if (group.empty() && targets.size() == 1)
            stream.push_back(targets.front());
        else {
            if (group.size() > 5 || targets.empty() || targets.size() > 15)
                throw runtime_error("query");
            stream.push_back(164 + group.size() * 15 + targets.size() - 1);
            stream.insert(stream.end(), group.begin(), group.end());
            stream.insert(stream.end(), targets.begin(), targets.end());
        }
    }
};

Query plan(Points live, const Mask &avail, int once, int twice, int left) {
    Demand ds[T];
    int d = 0;
    auto add = [&](int id, int weight) {
        int count = int((rows[id] & avail).count());
        ds[d++] = {id, count, weight};
    };
    for (Points p = live; p; p &= p - 1)
        add(first(p), 1);
    for (unsigned q = (N * N - 1) ^ twice; q; q &= q - 1)
        add(N + countr_zero(q), 1 + !(once & (q & -q)));
    sort(ds, ds + d, [](auto x, auto y) { return pair(x.size, x.id) < pair(y.size, y.id); });
    Query best{{}, {ds[0].tag()}, rows[ds[0].id] & avail, ds[0].size};
    if (!best.size || left > 6)
        return best;
    vector<int> group;
    auto reserve = [&](auto &self, int j, const Mask &used, int num) -> bool {
        if (!num) {
            vector<int> targets;
            Mask need = avail;
            for (int i = 0; i < d; ++i) {
                const auto &r = ds[i];
                if ((used & rows[r.id]).any())
                    continue;
                Mask next = need & rows[r.id];
                if (next != need || targets.empty()) {
                    targets.push_back(r.tag());
                    need = next;
                    if (need.none())
                        break;
                }
            }
            int cnt = need.count();
            if (!targets.empty() && cnt < best.size)
                best = {group, targets, need, cnt};
            return !best.size;
        }
        for (int i = j; i < d; ++i) {
            const auto &r = ds[i];
            if ((rows[r.id] & used).any())
                continue;
            int weight = min(num, r.weight);
            group.push_back(r.id + (weight - 1) * 2 * n);
            if (self(self, i + 1, used | (rows[r.id] & avail), num - weight))
                return true;
            group.pop_back();
        }
        return false;
    };
    reserve(reserve, 0, Mask{}, left - 1);
    return best;
}

int nodes, maxWidth;
void search(int k, Points live, Mask avail, int once, int twice) {
    ++nodes;
    if (!live)
        return;
    if (k == m - 1) {
        int x = hull(live);
        if (slots[x] >= 0 && avail[slots[x]] && ((x & once) | twice) == N * N - 1)
            certificate(x);
        return;
    }
    Points some = 0, shared = 0;
    for (int j = 0; j < k; ++j) {
        Points f = faces[chosen[j]];
        shared |= some & f;
        some |= f;
    }
    for (int j = k - 1; j >= 0; --j) {
        int i = chosen[j];
        if (hull(faces[i] & ~shared) != codes[i]) {
            stream.push_back(156 + k - 1 - j);
            return;
        }
    }
    auto query = plan(live, avail, once, twice, m - k);
    maxWidth = max(maxWidth, query.size);
    query.emit();
    if (!query.size)
        return;
    for (int i = 0; i < K; ++i)
        if (query.todo[i]) {
            int x = codes[i];
            chosen[k] = i;
            avail.reset(i);
            search(k + 1, live & ~faces[i], avail & compatible[i], once | x, twice | (once & x));
        }
}

// Read prefixes in the same order used by Lean. The driver first runs
// in estimate mode to choose economical splits, then asks for the proofs.
int main(int argc, char **argv) {
    estimate = argc > 1 && string_view(argv[1]) == "--estimate";
    init();
    int count;
    while (cin >> count) {
        if (count < 3 || count > m - 1)
            throw runtime_error("prefix length");
        Points p = ~Points(0);
        Mask avail = universe;
        int once = 0, twice = 0;
        for (int k = count - 1; k >= 0; --k) {
            int x;
            if (!(cin >> x) || x < 0 || x >= N * N || slots[x] < 0)
                throw runtime_error("bad input");
            int i = chosen[k] = slots[x];
            p &= ~faces[i];
            avail &= compatible[i];
            twice |= once & x;
            once |= x;
        }
        stream.clear();
        nodes = leaves = reuse = maxWidth = 0;
        search(count, p, avail, once, twice);
        if (maxWidth > 128)
            throw runtime_error("branching limit");
        cout << nodes << " " << leaves << " " << reuse << " " << stream.size();
        if (!estimate) {
            constexpr char digits[] = "0123456789abcdef";
            cout << " 1";
            for (auto i = stream.rbegin(); i != stream.rend(); ++i)
                cout << digits[*i >> 4] << digits[*i & 15];
        }
        cout << "\n";
    }
}
