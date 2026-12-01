/* Compile beside the emitted native dnf_product and its C companion.
   With no arguments, check every pair against the clause-set definition.
   --bench runs 32 full sweeps, with the result checked outside the timer. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint8_t oak_dnf_product(uint8_t left, uint8_t right);

static unsigned reference_product(unsigned left, unsigned right) {
    unsigned result = 0;
    for (unsigned a = 0; a < 8; ++a) {
        for (unsigned b = 0; b < 8; ++b) {
            if ((left & (1u << a)) && (right & (1u << b)))
                result |= 1u << (a | b);
        }
    }
    return result;
}

int main(int argc, char **argv) {
    int check = argc == 1;
    if (!check && (argc != 2 || strcmp(argv[1], "--bench") != 0)) return 2;
    unsigned rounds = check ? 1 : 32;
    uint64_t sum = 0;
    for (unsigned i = 0; i < rounds; ++i) {
        for (unsigned left = 0; left < 256; ++left) {
            for (unsigned right = 0; right < 256; ++right) {
                unsigned got = oak_dnf_product((uint8_t)left, (uint8_t)right);
                if (check) {
                    unsigned want = reference_product(left, right);
                    if (got != want) {
                        fprintf(stderr, "product(%u, %u) = %u, expected %u\n", left, right, got, want);
                        return 1;
                    }
                }
                sum += got;
            }
        }
    }
    printf("%llu\n", (unsigned long long)sum);
    return 0;
}
