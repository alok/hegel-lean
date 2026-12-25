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
#define SITES 1024 /* a power of two */
#define DISTANCES 64

/* Features are numbered. First, 8 * counter + bucket: a counter with one of its eight hit-count
   buckets. Then, SITES * DISTANCES more: a comparison in the code with how many bits the difference
   of its operands takes, counted only when it is the smallest that site has come to. This is how
   many cases since the last forget have reached each. */
static uint32_t *reached;
static size_t counters;
/* The counters the current campaign knows, set by forget. Loading another instrumented library adds
   counters, which wait for the next campaign. */
static size_t known_counters;
static size_t feature_count(void) { return 8 * known_counters + SITES * DISTANCES; }

/* The smallest difference at each comparison site: in this case, and in any since the last forget.
   One more than the difference's bits, so that 0 means none. */
static uint8_t nearest[SITES], closest[SITES];
static bool use_distances;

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

static inline void compared(uint64_t left, uint64_t right, void *caller) {
    if (left == right) return;
    if (use_distances && region_count) {
        /* Relative to this program's own data, so that it does not vary with where it is loaded. */
        uint64_t place = (uint64_t)((uintptr_t)caller - (uintptr_t)regions[0].start);
        size_t site = place * 0x9e3779b97f4a7c15u >> 32 & (SITES - 1);
        uint64_t difference = (int64_t)left < (int64_t)right ? right - left : left - right;
        uint8_t bits = (uint8_t)(64 - __builtin_clzll(difference));
        uint8_t known = __atomic_load_n(&nearest[site], __ATOMIC_RELAXED);
        if (!known || bits < known) __atomic_store_n(&nearest[site], bits, __ATOMIC_RELAXED);
    }
    uint64_t hash = (left * 0x9e3779b97f4a7c15u) ^ (right * 0xc2b2ae3d27d4eb4fu);
    size_t slot = hash >> 56 & (PAIRS - 1);
    /* Property threads may race here. A mixed pair is only a useless suggestion. */
    __atomic_store_n(&pairs[slot].left, left, __ATOMIC_RELAXED);
    __atomic_store_n(&pairs[slot].right, right, __ATOMIC_RELAXED);
    __atomic_store_n(&pair_used[slot], 1, __ATOMIC_RELAXED);
}
#define COMPARE(bits, name) \
    __attribute__((weak)) void name(uint##bits##_t left, uint##bits##_t right) { \
        compared(left, right, __builtin_return_address(0)); }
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
    for (uint64_t i = 0; i < cases[0] && i < 16; ++i)
        compared(value, cases[2 + i], __builtin_return_address(0));
}

static inline unsigned bucket(uint8_t count) {
    return count < 4 ? count - 1u : count < 8 ? 3 : count < 16 ? 4 : count < 32 ? 5 :
           count < 128 ? 6 : 7;
}

LEAN_EXPORT lean_obj_res lean_hegel_coverage_counters(void) {
    return lean_io_result_mk_ok(lean_unsigned_to_nat((unsigned)counters));
}
/* Start a campaign: no feature has been seen. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_forget(uint8_t distances) {
    if (!reached || known_counters != counters) {
        free(reached);
        known_counters = counters;
        reached = malloc(feature_count() * sizeof *reached);
        if (!reached) lean_internal_panic_out_of_memory();
    }
    memset(reached, 0, feature_count() * sizeof *reached);
    memset(closest, 0, sizeof closest);
    use_distances = distances;
    return hegel_lean_unit_ok();
}
/* Start a case: zero every counter and drop recorded comparisons. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_reset(void) {
    for (size_t i = 0; i < region_count; ++i)
        memset(regions[i].start, 0, (size_t)(regions[i].stop - regions[i].start));
    memset(pair_used, 0, sizeof pair_used);
    memset(nearest, 0, sizeof nearest);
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
            if (at >= known_counters) continue;
            size_t feature = 8 * at + bucket(*p);
            if (reached && reached[feature]++ == 0)
                fresh = lean_array_push(fresh, lean_unsigned_to_nat((unsigned)feature));
        }
    }
    for (size_t site = 0; reached && use_distances && site < SITES; ++site) {
        uint8_t bits = nearest[site];
        if (!bits || (closest[site] && bits > closest[site])) continue;
        size_t feature = 8 * known_counters + DISTANCES * site + (bits - 1);
        if (reached[feature]++ == 0)
            fresh = lean_array_push(fresh, lean_unsigned_to_nat((unsigned)feature));
        closest[site] = bits;
    }
    lean_object *out = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(out, 0, lean_unsigned_to_nat((unsigned)hit));
    lean_ctor_set(out, 1, fresh);
    return lean_io_result_mk_ok(out);
}
/* How many cases reached the rarest of these features. A comparison that has since come nearer
   leaves its earlier distances behind, and they no longer count: nothing reaches them again, so
   they would look rare for ever. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_rarity(b_lean_obj_arg features) {
    uint32_t least = UINT32_MAX;
    for (size_t i = 0; i < lean_array_size(features); ++i) {
        size_t feature = lean_usize_of_nat(lean_array_get_core(features, i));
        if (!reached || feature >= feature_count()) continue;
        if (feature >= 8 * known_counters) {
            size_t rest = feature - 8 * known_counters;
            if (rest % DISTANCES + 1 > closest[rest / DISTANCES]) continue;
        }
        if (reached[feature] < least) least = reached[feature];
    }
    return lean_io_result_mk_ok(lean_unsigned_to_nat(least));
}
/* How many counters any case since the last forget has moved. */
LEAN_EXPORT lean_obj_res lean_hegel_coverage_branches(void) {
    unsigned count = 0;
    for (size_t at = 0; reached && at < known_counters; ++at)
        for (unsigned i = 0; i < 8; ++i) if (reached[8 * at + i]) { ++count; break; }
    return lean_io_result_mk_ok(lean_unsigned_to_nat(count));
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
