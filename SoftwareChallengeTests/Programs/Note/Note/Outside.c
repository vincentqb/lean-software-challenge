#include <fcntl.h>
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static lean_obj_res fail(const char *what) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(what)));
}

lean_obj_res note_hear(void) {
  char *line = NULL;
  size_t room = 0;
  ssize_t size = getline(&line, &room, stdin);
  if (size < 0 && !feof(stdin)) {
    free(line);
    return fail("cannot hear");
  }
  if (size < 0) size = 0;
  lean_object *heard = lean_alloc_sarray(1, size, size);
  memcpy(lean_sarray_cptr(heard), line, size);
  free(line);
  return lean_io_result_mk_ok(heard);
}

lean_obj_res note_append(b_lean_obj_arg text) {
  int file = open("notes", O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0666);
  if (file < 0) return fail("cannot open the notes");
  ssize_t size = lean_sarray_size(text), written = 0, more = 1;
  while (written < size && (more = write(file, lean_sarray_cptr(text) + written, size - written)) > 0) written += more;
  if (close(file) != 0 || written != size) return fail("cannot append to the notes");
  return lean_io_result_mk_ok(lean_box(0));
}
