/* EXP-C05 daemon-stderr capture shim (rebuilt; the C04 source was not attached).
 * LD_PRELOAD constructor: only in a `turbo-lean ... serve --listen ...` process with TL_DAEMON_LOG set,
 * append fd 2 to $TL_DAEMON_LOG (the daemon is spawned with stderr=/dev/null). No-op everywhere else. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
__attribute__((constructor)) static void dlog_init(void) {
    const char *log = getenv("TL_DAEMON_LOG");
    if (!log || !*log) return;
    int fd = open("/proc/self/cmdline", O_RDONLY);
    if (fd < 0) return;
    char buf[8192]; ssize_t n = read(fd, buf, sizeof buf - 1); close(fd);
    if (n <= 0) return;
    buf[n] = 0;
    int serve = 0, listen = 0;
    for (char *p = buf; p < buf + n; p += strlen(p) + 1) {
        if (!strcmp(p, "serve")) serve = 1;
        if (!strcmp(p, "--listen")) listen = 1;
    }
    if (!(serve && listen)) return;
    int lf = open(log, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
    if (lf < 0) return;
    dup2(lf, 2);
    close(lf);
}
