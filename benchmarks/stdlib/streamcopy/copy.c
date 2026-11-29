#include <errno.h>
#include <stddef.h>
#include <unistd.h>

int main(void) {
    unsigned char scratch[32768];
    for (;;) {
        ssize_t n = read(STDIN_FILENO, scratch, sizeof scratch);
        if (n == 0) return 0;
        if (n < 0) {
            if (errno == EINTR) continue;
            return 1;
        }
        for (ssize_t sent = 0; sent < n;) {
            ssize_t written = write(STDOUT_FILENO, scratch + sent, (size_t)(n - sent));
            if (written < 0 && errno == EINTR) continue;
            if (written <= 0) return 1;
            sent += written;
        }
    }
}
