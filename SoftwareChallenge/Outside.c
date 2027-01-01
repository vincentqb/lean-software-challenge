#define _GNU_SOURCE
#include <elf.h>
#include <lean/lean.h>
#include <signal.h>
#include <stdio_ext.h>
#include <sys/ioctl.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __x86_64__
#define THIRD rdx
#else
#define THIRD regs[2]
#endif

static void write_less(pid_t thread, size_t less) {
  struct user_regs_struct registers;
  struct iovec all = {&registers, sizeof registers};
  ptrace(PTRACE_GETREGSET, thread, NT_PRSTATUS, &all);
  registers.THIRD -= less;
  ptrace(PTRACE_SETREGSET, thread, NT_PRSTATUS, &all);
}

static bool finds_nothing(uint64_t descriptor) {
  int left = 1;
  return descriptor == 0 && ioctl(0, FIONREAD, &left) == 0 && left == 0;
}

static bool has_no_name(pid_t thread, uint64_t descriptor) {
  char link[64], first = '/';
  snprintf(link, sizeof link, "/proc/%d/fd/%d", thread, (int)descriptor);
  return readlink(link, &first, 1) == 1 && first != '/';
}

static bool only_waits(pid_t thread, uint64_t call, uint64_t descriptor) {
  return (call == SYS_read && has_no_name(thread, descriptor)) || call == SYS_wait4 || call == SYS_futex ||
    call == SYS_clock_nanosleep || call == SYS_restart_syscall;
}

lean_obj_res software_challenge_killed_at(uint32_t place, b_lean_obj_arg act) {
  int status = 0;
  bool inside = false, killed = false, waits = false;
  pid_t child = fork(), thread;
  if (child == 0) {
    lean_init_task_manager();
    setpgid(0, 0);
    if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) == 0) raise(SIGSTOP);
    lean_apply_1(act, lean_io_mk_world());
    _exit(__fpending(stdout) != 0);
  }
  waitpid(child, &status, 0);
  ptrace(PTRACE_SETOPTIONS, child, NULL, PTRACE_O_TRACESYSGOOD | PTRACE_O_TRACECLONE);
  ptrace(PTRACE_SYSCALL, child, NULL, 0);
  do {
    struct __ptrace_syscall_info call = {.op = PTRACE_SYSCALL_INFO_NONE};
    thread = waitpid(-1, &status, 0);
    ptrace(PTRACE_GET_SYSCALL_INFO, thread, sizeof call, &call);
    bool enters = call.op == PTRACE_SYSCALL_INFO_ENTRY;
    waits = waits || (enters && call.entry.nr == SYS_read && finds_nothing(call.entry.args[0]));
    killed = killed || inside || (enters && !only_waits(thread, call.entry.nr, call.entry.args[0]) && --place == 0);
    for (size_t less = 1; enters && call.entry.nr == SYS_write && less < call.entry.args[2] && !inside; less *= 2)
      if ((inside = !killed && --place == 0)) write_less(thread, less);
    if (killed) killpg(child, SIGKILL);
    int signal = WSTOPSIG(status);
    ptrace(PTRACE_SYSCALL, thread, NULL, (signal & 127) == SIGTRAP || signal == SIGSTOP ? 0 : signal);
  } while (thread > 0 && (thread != child || WIFSTOPPED(status)));
  return lean_io_result_mk_ok(lean_box_uint32(WIFSIGNALED(status) ? 1000 : 2000 * waits + WEXITSTATUS(status)));
}
