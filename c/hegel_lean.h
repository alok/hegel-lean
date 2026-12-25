#ifndef HEGEL_LEAN_H
#define HEGEL_LEAN_H
#include <lean/lean.h>
#include <hegel.h>
#include <stdbool.h>
#include <stdint.h>

/* A borrowed view of a Lean string, byte length included; Lean keeps it alive for the call. */
static inline hegel_string_t hegel_lean_view(b_lean_obj_arg str) {
    return (hegel_string_t){lean_string_cstr(str), lean_string_size(str) - 1};
}
/* Copies an optional engine string; absent strings become empty Lean strings. */
static inline lean_object *hegel_lean_copy(const hegel_string_t *str) {
    return str ? lean_mk_string_from_bytes(str->data, str->len) : lean_mk_string("");
}

/* The engine reserves one length for "use the default maximum". A caller who asked for exactly
   that many elements means it as a bound, which no real case can reach, so pass "unbounded". */
static inline uint64_t hegel_lean_max_size(uint64_t size) {
    return size == HEGEL_MAX_SIZE_DEFAULT ? UINT64_MAX : size;
}

typedef struct hegel_lean_session session;
session *hegel_lean_get_session(b_lean_obj_arg handle);
/* NULL on success, otherwise an owned Lean EIO error result. */
lean_object *hegel_lean_check_session(session *s, bool require_case);
hegel_context_t *hegel_lean_context(session *s);
hegel_settings_t *hegel_lean_settings(session *s);
hegel_test_case_t *hegel_lean_test_case(session *s);
uint64_t hegel_lean_family(session *s);
lean_object *hegel_lean_error(int code, const char *message);
lean_object *hegel_lean_error_value(int code, const char *message);
lean_object *hegel_lean_engine_error(session *s, hegel_result_t rc);
lean_object *hegel_lean_unit_ok(void);
uint64_t hegel_lean_register_resource(session *s, void *resource,
    void (*release)(hegel_context_t *, void *));
void *hegel_lean_get_resource(session *s, uint64_t id);
hegel_result_t hegel_lean_free_resource(session *s, uint64_t id);
void hegel_lean_record_pool_event(session *s, uint32_t kind, uint64_t pool, uint64_t index,
    uint64_t source_pool, uint64_t source_index);
uint64_t hegel_lean_fresh_pool_id(session *s);
void hegel_lean_set_suppress_verbose(session *s, bool suppress);
#endif
