#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
int main() {
    char *s = nullptr;
    size_t cap = 0;
    ssize_t len;
    uint64_t offset = 0;
    unsigned idx = 0;
    FILE *f = fopen("expr.idx", "wb"), *g = fopen("decls", "wb");
    while ((len = getline(&s, &cap, stdin)) > 0) {
        if (auto p = strstr(s, "\"ie\":")) {
            if (strtoul(p + 5, nullptr, 10) != idx++) {
                fprintf(stderr, "bad id at %s", s);
                return 1;
            }
            fwrite(&offset, 8, 1, f);
        } else if (strncmp(s, "{\"il\":", 6) != 0)
            fputs(s, g);
        offset += len;
    }
    fprintf(stderr, "%d expression records, %lu bytes\n", idx, offset);
    fclose(g);
    fclose(f);
}
