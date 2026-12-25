/* Coverage of Lean code compiled with
     -fsanitize-coverage=inline-8bit-counters,trace-cmp -include c/hegel_instrument.h
   The compiler gives each branch an 8-bit counter and calls the hooks below at each comparison of
   machine integers. The header adds comparisons of `Nat` and `Int`, which are pointers in C.
   Hegel needs no other part of the sanitizer runtimes. The hooks are weak, so a program that does
   link libFuzzer or a sanitizer keeps that library's versions, and sees no counters here. */
#include "hegel_lean.h"
#include <stdlib.h>
#include <string.h>

/* POSIX; -std=c11 hides the header's declaration. */
int setenv(const char *name, const char *value, int overwrite);

#define MAX_REGIONS 256
#define PAIRS 256 /* a power of two */

typedef struct { uint8_t *start, *stop; } region;
static region regions[MAX_REGIONS];
static size_t region_count;
/* A feature is a counter with one of its eight hit-count buckets, numbered 8 * counter + bucket.
   This is how many cases since the last forget have reached each. */
static uint32_t *reached;
static size_t counters;

/* Operands of comparisons that were unequal, direct-mapped by their hash. */
static struct { uint64_t left, right; } pairs[PAIRS];
static uint8_t pair_used[PAIRS];

/* Runs before main, once per instrumented object file, each time with the whole section. */
__attribute__((weak)) void __sanitizer_cov_8bit_counters_init(uint8_t *start, uint8_t *stop) {
    if (start == stop) return;
    for (size_t i = 0; i < region_count; ++i) if (regions[i].start == start) return;
    if (region_count == MAX_REGIONS) return;
    regions[region_count++] = (region){start, stop};
    counters += (size_t)(stop - start);
    /* The engine reads this once, at its first run, and only then lists a case's choices. */
    setenv("HEGEL_EXPERIMENTAL_OBSERVABILITY_CHOICES", "1", 0);
}

static inline void compared(uint64_t left, uint64_t right) {
    if (left == right) return;
    uint64_t hash = (left * 0x9e3779b97f4a7c15u) ^ (right * 0xc2b2ae3d27d4eb4fu);
    size_t slot = hash >> 56 & (PAIRS - 1);
    /* Property threads may race here. A mixed pair is only a useless suggestion. */
    __atomic_store_n(&pairs[slot].left, left, __ATOMIC_RELAXED);
    __atomic_store_n(&pairs[slot].right, right, __ATOMIC_RELAXED);
    __atomic_store_n(&pair_used[slot], 1, __ATOMIC_RELAXED);
}
#define COMPARE(bits, name) \
    __attribute__((weak)) void name(uint##bits##_t left, uint##bits##_t right) { \
        compared(left, right); }
COMPARE(8, __sanitizer_cov_trace_cmp1)
COMPARE(16, __sanitizer_cov_trace_cmp2)
COMPARE(32, __sanitizer_cov_trace_cmp4)
COMPARE(64, __sanitizer_cov_trace_cmp8)
COMPARE(8, __sanitizer_cov_trace_const_cmp1)
COMPARE(16, __sanitizer_cov_trace_const_cmp2)
COMPARE(32, __sanitizer_cov_trace_const_cmp4)
COMPARE(64, __sanitizer_cov_trace_const_cmp8)
/* `cases` holds the number of cases, their width in bits, then their values. */
__attribute__((weak)) void __sanitizer_cov_trace_switch(uint64_t value, uint64_t *cases) {
    for (uint64_t i = 0; i < cases[0] && i < 16; ++i) compared(value, cases[2 + i]);
}

static inline unsigned bucket(uint8_t count) {
    return count < 4 ? count - 1u : count < 8 ? 3 : count < 16 ? 4 : count < 32 ? 5 :
           count < 128 ? 6 : 7;
}

LEAN_EXPORT lean_obj_res lean_hegel_coverage_counters(void) {
    return lean_io_result_mk_ok(lean_unsigned_to_nat((unsigned)counters));
}
/* Start a campaign: no feature has been seen. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_forget(void) {
    if (!reached && counters) {
        reached = malloc(8 * counters * sizeof *reached);
        if (!reached) lean_internal_panic_out_of_memory();
    }
    if (counters) memset(reached, 0, 8 * counters * sizeof *reached);
    return hegel_lean_unit_ok();
}
/* Start a case: zero every counter and drop recorded comparisons. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_reset(void) {
    for (size_t i = 0; i < region_count; ++i)
        memset(regions[i].start, 0, (size_t)(regions[i].stop - regions[i].start));
    memset(pair_used, 0, sizeof pair_used);
    return hegel_lean_unit_ok();
}
/* End a case: how many counters it moved, and the features that no case had reached. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_commit(void) {
    size_t hit = 0, at = 0;
    lean_object *fresh = lean_mk_empty_array();
    for (size_t i = 0; i < region_count; ++i) {
        for (uint8_t *p = regions[i].start; p < regions[i].stop; ++p, ++at) {
            if (!*p) continue;
            ++hit;
            size_t feature = 8 * at + bucket(*p);
            if (reached && reached[feature]++ == 0)
                fresh = lean_array_push(fresh, lean_unsigned_to_nat((unsigned)feature));
        }
    }
    lean_object *out = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(out, 0, lean_unsigned_to_nat((unsigned)hit));
    lean_ctor_set(out, 1, fresh);
    return lean_io_result_mk_ok(out);
}
/* How many cases reached the rarest of these features. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_rarity(b_lean_obj_arg features) {
    uint32_t least = UINT32_MAX;
    for (size_t i = 0; i < lean_array_size(features); ++i) {
        size_t feature = lean_usize_of_nat(lean_array_get_core(features, i));
        if (reached && feature < 8 * counters && reached[feature] < least) least = reached[feature];
    }
    return lean_io_result_mk_ok(lean_unsigned_to_nat(least));
}
/* The unequal comparisons of the case since the last reset, as a flat array left, right, ... */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_comparisons(void) {
    lean_object *out = lean_mk_empty_array();
    for (size_t i = 0; i < PAIRS; ++i) {
        if (!__atomic_load_n(&pair_used[i], __ATOMIC_RELAXED)) continue;
        out = lean_array_push(out, lean_box_uint64(pairs[i].left));
        out = lean_array_push(out, lean_box_uint64(pairs[i].right));
    }
    return lean_io_result_mk_ok(out);
}
