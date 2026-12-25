/* Included ahead of the C that Lean generates for instrumented code, with the compiler's -include.
   Clang's trace-cmp sees comparisons of machine integers, but Lean's `Nat` and `Int` are pointers
   there, so this reports the comparisons of small ones. */
#ifndef HEGEL_INSTRUMENT_H
#define HEGEL_INSTRUMENT_H
#include <lean/lean.h>
#include <stdint.h>

void __sanitizer_cov_trace_cmp8(uint64_t left, uint64_t right);

#define HEGEL_TRACED(function, unboxed) \
    __attribute__((no_sanitize("coverage"))) \
    static inline uint8_t hegel_traced_##function(b_lean_obj_arg left, b_lean_obj_arg right) { \
        if (lean_is_scalar(left) && lean_is_scalar(right)) \
            __sanitizer_cov_trace_cmp8((uint64_t)unboxed(left), (uint64_t)unboxed(right)); \
        return function(left, right); \
    }
HEGEL_TRACED(lean_nat_dec_eq, lean_unbox)
HEGEL_TRACED(lean_nat_dec_lt, lean_unbox)
HEGEL_TRACED(lean_nat_dec_le, lean_unbox)
HEGEL_TRACED(lean_int_dec_eq, lean_scalar_to_int64)
HEGEL_TRACED(lean_int_dec_lt, lean_scalar_to_int64)
HEGEL_TRACED(lean_int_dec_le, lean_scalar_to_int64)
#define lean_nat_dec_eq hegel_traced_lean_nat_dec_eq
#define lean_nat_dec_lt hegel_traced_lean_nat_dec_lt
#define lean_nat_dec_le hegel_traced_lean_nat_dec_le
#define lean_int_dec_eq hegel_traced_lean_int_dec_eq
#define lean_int_dec_lt hegel_traced_lean_int_dec_lt
#define lean_int_dec_le hegel_traced_lean_int_dec_le
#endif
