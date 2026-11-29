// POSIX loopback reference. The OS applies the timeout to each socket call.
#include <arpa/inet.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

int main(int argc, char **argv) {
    struct sockaddr_in target = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t len = sizeof(target);
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0 || bind(fd, (struct sockaddr *)&target, len) < 0 ||
        getsockname(fd, (struct sockaddr *)&target, &len) < 0) {
        perror("UDP bind");
        return 1;
    }
    int burst = 1;
    int connected_burst = argc == 3 && strcmp(argv[1], "--connected-burst") == 0;
    int connected = connected_burst || (argc == 3 && strcmp(argv[1], "--connected") == 0);
    if (argc == 2 && strcmp(argv[1], "--burst") == 0) {
        burst = 16;
    } else if (argc == 2 || connected) {
        const char *address = argv[argc - 1];
        const char loopback[] = "127.0.0.1:";
        if (strncmp(address, loopback, sizeof(loopback) - 1) != 0) return 2;
        const char *port = address + sizeof(loopback) - 1;
        char *end;
        long n = strtol(port, &end, 10);
        if (end == port || *end != '\0' || n < 1 || n > 65535) return 2;
        target.sin_port = htons((uint16_t)n);
    } else if (argc != 1) {
        return 2;
    }

    struct timeval timeout = {.tv_sec = 1};
    if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof(timeout)) < 0 ||
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof(timeout)) < 0) {
        perror("UDP timeout");
        return 1;
    }
    if (connected) {
        if (connect(fd, (struct sockaddr *)&target, sizeof(target)) < 0) return 1;
        burst = connected_burst ? 16 : 1;
        for (int i = 0; i < 20000; i += burst) {
            for (int j = 0; j < burst; j++) {
                if (send(fd, "ping", 4, 0) != 4) return 1;
            }
            for (int j = 0; j < burst; j++) {
                char data[5];
                if (recv(fd, data, sizeof(data), 0) != 4 || memcmp(data, "ping", 4) != 0) return 1;
            }
        }
        return close(fd) != 0;
    }
    for (int i = 0; i < 20000; i += burst) {
        for (int j = 0; j < burst; j++) {
            if (sendto(fd, "ping", 4, 0, (struct sockaddr *)&target, sizeof(target)) != 4) return 1;
        }
        for (int j = 0; j < burst; j++) {
            char data[5];
            struct sockaddr_in sender;
            len = sizeof(sender);
            if (recvfrom(fd, data, sizeof(data), 0, (struct sockaddr *)&sender, &len) != 4 ||
                sender.sin_addr.s_addr != target.sin_addr.s_addr || sender.sin_port != target.sin_port ||
                memcmp(data, "ping", 4) != 0) return 1;
        }
    }
    return close(fd) != 0;
}
