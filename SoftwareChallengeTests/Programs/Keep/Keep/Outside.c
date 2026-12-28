#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <unistd.h>

static lean_obj_res code_or(int failed, lean_obj_arg value) {
  lean_object *result = lean_alloc_ctor(failed ? 0 : 1, 1, 0);
  lean_ctor_set(result, 0, failed ? lean_box_uint32(errno) : value);
  return lean_io_result_mk_ok(result);
}

lean_obj_res keep_open(b_lean_obj_arg name) {
  int descriptor = open(lean_string_cstr(name), O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
  return code_or(descriptor < 0, lean_box_uint32(descriptor));
}

lean_obj_res keep_write(uint32_t descriptor, b_lean_obj_arg bytes, size_t start) {
  ssize_t count = write(descriptor, lean_sarray_cptr(bytes) + start, lean_sarray_size(bytes) - start);
  return code_or(count < 0, lean_box_usize(count));
}

lean_obj_res keep_close(uint32_t descriptor) {
  close(descriptor);
  return lean_io_result_mk_ok(lean_box(0));
}
