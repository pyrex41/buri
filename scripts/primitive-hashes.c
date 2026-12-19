/* Emit individual XXH3 observations only. HOL4 evaluates the prefix fold. */
#define XXH_INLINE_ALL
#include "xxhash.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    for (int i = 1; i < argc; ++i)
        printf("%s%" PRIu64, i == 1 ? "" : ",",
               (uint64_t)XXH3_64bits(argv[i], strlen(argv[i])));
    return 0;
}
