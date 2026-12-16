// Lossless streaming packing for this lean4export stream. zstd is applied separately.
// Application nodes use two backwards distances; other records use literal JSON.
// Numeric expression ids are assigned consecutively in the output.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <charconv>
#include <string>
using namespace std;
using U = uint32_t;
[[noreturn]] void bad() {
    fputs("invalid proof stream\n", stderr);
    exit(1);
}
void send(U x) {
    while (x >= 128) {
        putchar_unlocked(128 | (x & 127));
        x >>= 7;
    }
    putchar_unlocked(x);
}
U receive() {
    U x = 0;
    for (int n = 0; n <= 28; n += 7) {
        int c = getchar_unlocked();
        if (c < 0 || (n == 28 && c > 15))
            bad();
        x |= U(c & 127) << n;
        if (c < 128)
            return x;
    }
    bad();
}
U encode(U i, U x) {
    if (i <= x)
        bad();
    return x < i - x ? 2 * x + 1 : 2 * (i - x);
}
U decode(U i, U x) {
    if (!x)
        bad();
    U v = (x & 1) ? x / 2 : i - x / 2;
    if (v >= i)
        bad();
    return v;
}
void emit(char *s, size_t size) {
    if (fwrite(s, 1, size, stdout) != size)
        bad();
}
int main(int argc, char **argv) {
    if (argc != 2)
        bad();
    U i = 0;
    char *s = nullptr;
    size_t cap = 0;
    if (!strcmp(argv[1], "pack")) {
        ssize_t len;
        while ((len = getline(&s, &cap, stdin)) > 0) {
            if (!strncmp(s, "{\"app\":{\"arg\":", 14)) {
                U a, b;
                auto p = from_chars(s + 14, s + len, a);
                if (p.ec != errc() || strncmp(p.ptr, ",\"fn\":", 6))
                    bad();
                auto q = from_chars(p.ptr + 6, s + len, b);
                if (q.ec != errc())
                    bad();
                send(encode(i, b));
                send(encode(i, a));
                i++;
            } else {
                putchar_unlocked(0);
                emit(s, len);
                if (strstr(s, "\"ie\":"))
                    i++;
            }
        }
    } else if (!strcmp(argv[1], "unpack")) {
        while (true) {
            int c = getchar_unlocked();
            if (c == EOF)
                break;
            if (c == 0) {
                ssize_t len = getline(&s, &cap, stdin);
                if (len < 1)
                    bad();
                emit(s, len);
                if (strstr(s, "\"ie\":"))
                    i++;
            } else {
                ungetc(c, stdin);
                U b = decode(i, receive()), a = decode(i, receive());
                char buf[128], *p = buf;
                memcpy(p, "{\"app\":{\"arg\":", 14);
                p += 14;
                p = to_chars(p, p + 10, a).ptr;
                memcpy(p, ",\"fn\":", 6);
                p += 6;
                p = to_chars(p, p + 10, b).ptr;
                memcpy(p, "},\"ie\":", 7);
                p += 7;
                p = to_chars(p, p + 10, i++).ptr;
                *p++ = '}';
                *p++ = '\n';
                emit(buf, p - buf);
            }
        }
    } else
        bad();
    free(s);
    if (ferror(stdin) || fflush(stdout) || ferror(stdout) || i != 93308965)
        bad();
}
