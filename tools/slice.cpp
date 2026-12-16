// Special-purpose reachability pass for the pinned lean4export 3.1.0 stream.
// Input is authenticated by the calling script. No generic JSON is accepted.
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
using namespace std;
using U = uint32_t;
using S = string_view;
S mapped(const char *path) {
    int fd = open(path, O_RDONLY);
    assert(fd >= 0);
    struct stat st;
    assert(fstat(fd, &st) == 0);
    auto p = mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    assert(p != MAP_FAILED);
    return S((char *)p, st.st_size);
}
constexpr U total = 93309856;
vector<U> remap(total, 0);
vector<bool> needed(1356767, false);
vector<bool> keep;
inline U number(S s, size_t p) {
    U x;
    auto r = from_chars(s.data() + p, s.data() + s.size(), x);
    assert(r.ec == errc());
    return x;
}
template <class F> void fields(S s, F f) {
    // The numeric fields below are the only expression references in
    // applications, projections, lambdas, lets, foralls and declaration blocks.
    if (s.find("\"strVal\":") != S::npos) {
        size_t i = s.find("\"ie\":");
        assert(i != S::npos);
        f("ie", i + 5, number(s, i + 5));
        return;
    }
    size_t i = 0;
    while ((i = s.find("\":", i)) != S::npos) {
        size_t j = i + 2;
        if (s[j] >= '0' && s[j] <= '9') {
            size_t start = s.rfind('"', i - 1) + 1;
            S k = s.substr(start, i - start);
            if (k == "ie" || k == "type" || k == "value" || k == "rhs" || k == "body" ||
                k == "struct" || k == "arg" || k == "fn" || k == "name" || k == "typeName")
                f(k, j, number(s, j));
        }
        i = j;
    }
}
bool aux(S s) {
    return s.starts_with("{\"in\":") || s.starts_with("{\"il\":") || s.starts_with("{\"meta\":");
}
bool decl(S s) {
    return s.starts_with("{\"def\":") || s.starts_with("{\"thm\":") ||
           s.starts_with("{\"inductive\":") || s.starts_with("{\"quot\":") ||
           s.starts_with("{\"opaque\":") || s.starts_with("{\"axiom\":");
}
int main() {
    S original = mapped("full.ndjson"), end = mapped("ending");
    const auto idx = mapped("expr.idx");
    uint64_t cut;
    memcpy(&cut, idx.data() + 8ull * 93308901, 8);
    assert(original.substr(cut).starts_with("{\"const\":{\"name\":336134,"));
    S prefix = original.substr(0, cut);
    // Constants can be referenced by name before the declaration record
    // (e.g. in an inductive's constructor types). Build the graph first.
    struct Node {
        U a = 0, b = 0, c = 0;
    };
    vector<Node> nodes(total);
    vector<U> owner(needed.size(), UINT32_MAX);
    vector<vector<U>> roots;
    U next = 0;
    for (S file : {prefix, end}) {
        while (!file.empty()) {
            size_t len = file.find('\n') + 1;
            assert(len);
            S s = file.substr(0, len);
            file.remove_prefix(len);
            if (aux(s))
                continue;
            if (decl(s)) {
                U id = roots.size();
                roots.emplace_back();
                keep.push_back(false);
                fields(s, [&](S k, size_t, U x) {
                    if (k == "name") {
                        assert(owner.at(x) == UINT32_MAX);
                        owner.at(x) = id;
                    } else
                        roots.back().push_back(x);
                });
            } else {
                const bool con = s.starts_with("{\"const\":");
                U children[3] = {}, n = 0;
                fields(s, [&](S k, size_t, U x) {
                    if (k == "ie") {
                        assert(x == next);
                        return;
                    }
                    if (k == "name" || k == "typeName") {
                        if (!con && k != "typeName")
                            return;
                        x = total + x;
                    } else {
                        assert(x < next);
                        x++;
                    }
                    assert(n < 3);
                    children[n++] = x;
                });
                nodes.at(next++) = {children[0], children[1], children[2]};
            }
        }
    }
    assert(next == total);
    vector<U> todo{total + 1356735};
    // Include the built-in types of literals in addition to explicit constants.
    for (U id : {53u, 1687u})
        todo.push_back(total + id);
    U cursor = 0, saved = 0, kept = 0;
    while (!todo.empty()) {
        U x = todo.back();
        todo.pop_back();
        if (x > total) {
            U id = owner.at(x - total);
            if (id == UINT32_MAX) {
                cerr << "missing " << x - total << endl;
                return 1;
            }
            if (keep.at(id))
                continue;
            keep[id] = true;
            kept++;
            for (U r : roots[id])
                todo.push_back(r + 1);
        } else {
            if (remap.at(x - 1))
                continue;
            remap[x - 1] = 1;
            saved++;
            auto [a, b, c] = nodes[x - 1];
            if (a)
                todo.push_back(a);
            if (b)
                todo.push_back(b);
            if (c)
                todo.push_back(c);
        }
    }
    for (U i = 1; i < owner.size(); ++i)
        if (owner[i] != UINT32_MAX && !keep[owner[i]])
            cerr << "excluded name id " << i << '\n';
    reverse(keep.begin(), keep.end());
    nodes.clear();
    nodes.shrink_to_fit();
    for (U &x : remap)
        x = x ? cursor++ : UINT32_MAX;
    cerr << "Keeping " << kept << " of " << keep.size()
         << " declaration records through the new endpoint, " << saved << " expressions.\n";
    string buffer;
    buffer.reserve(1 << 21);
    U n = 0;
    for (S file : {prefix, end}) {
        while (!file.empty()) {
            size_t len = file.find('\n') + 1;
            assert(len);
            S s = file.substr(0, len);
            file.remove_prefix(len);
            if (aux(s)) {
                buffer += s;
            } else {
                if (decl(s)) {
                    bool ok = keep.back();
                    keep.pop_back();
                    if (!ok)
                        continue;
                } else if (remap.at(n++) == UINT32_MAX)
                    continue;
                size_t last = 0;
                fields(s, [&](S k, size_t j, U x) {
                    if (k == "name" || k == "typeName")
                        return;
                    U y = remap.at(x);
                    assert(y != UINT32_MAX);
                    if (x == y)
                        return;
                    buffer += s.substr(last, j - last);
                    char a[20];
                    auto r = to_chars(a, a + 20, y);
                    buffer.append(a, r.ptr);
                    last = j;
                    while (isdigit(s[last]))
                        last++;
                });
                buffer += s.substr(last);
            }
            if (buffer.size() > 1048576) {
                cout << buffer;
                buffer.clear();
            }
        }
    }
    cout << buffer;
    cout.flush();
    assert(cout.good() && keep.empty() && n == total);
}
