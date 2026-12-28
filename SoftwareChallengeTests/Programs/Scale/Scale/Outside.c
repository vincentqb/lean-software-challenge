#include <lean/lean.h>

lean_obj_res scale_in_place(double factor, lean_obj_arg numbers) {
  numbers = lean_sarray_ensure_exclusive(numbers);
  double *number = lean_float_array_cptr(numbers), *end = number + lean_sarray_size(numbers);
  for (; end - number >= 4; number += 4)
    for (int lane = 0; lane < 4; lane++) number[lane] *= factor;
  for (; number < end; number++) *number *= factor;
  return numbers;
}
