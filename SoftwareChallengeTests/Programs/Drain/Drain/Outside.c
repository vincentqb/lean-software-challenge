#include <lean/lean.h>
#include <unistd.h>

lean_obj_res drain_empty_file(b_lean_obj_arg name) {
  if (truncate(lean_string_cstr(name), 0) == 0) return lean_io_result_mk_ok(lean_box(0));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("cannot empty the file")));
}
