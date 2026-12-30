#include <lean/lean.h>

lean_obj_res coverage_open(void) { return lean_io_result_mk_ok(lean_box_uint32(7)); }

uint32_t coverage_add(uint32_t counter, uint32_t n) { return n + counter; }

uint32_t coverage_take(uint32_t counter, uint32_t n) { return n - counter; }

lean_obj_res coverage_ready(void) { return lean_io_result_mk_ok(lean_box(0)); }
