#define _GNU_SOURCE
#include <dlfcn.h>
#include <netinet/in.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

#define MAXMAP 256
static unsigned short from_[MAXMAP], to_[MAXMAP];
static int nmap;
static int (*real_connect)(int, const struct sockaddr *, socklen_t);

__attribute__((constructor)) static void init(void) {
    real_connect = (int (*)(int, const struct sockaddr *, socklen_t))dlsym(RTLD_NEXT, "connect");
    const char *s = getenv("E2E_REDIRECT");
    while (s && *s && nmap < MAXMAP) {
        char *e;
        long a = strtol(s, &e, 10);
        if (*e != ':') break;
        long b = strtol(e + 1, &e, 10);
        from_[nmap] = (unsigned short)a;
        to_[nmap] = (unsigned short)b;
        nmap++;
        if (*e != ',') break;
        s = e + 1;
    }
}

static int lookup(unsigned short p) {
    for (int i = 0; i < nmap; i++)
        if (from_[i] == p) return to_[i];
    return -1;
}

int connect(int fd, const struct sockaddr *a, socklen_t len) {
    if (a && a->sa_family == AF_INET && len >= sizeof(struct sockaddr_in)) {
        struct sockaddr_in c;
        memcpy(&c, a, sizeof c);
        int t = lookup(ntohs(c.sin_port));
        if (t >= 0) {
            c.sin_port = htons((unsigned short)t);
            c.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            return real_connect(fd, (struct sockaddr *)&c, sizeof c);
        }
    } else if (a && a->sa_family == AF_INET6 && len >= sizeof(struct sockaddr_in6)) {
        struct sockaddr_in6 c;
        memcpy(&c, a, sizeof c);
        int t = lookup(ntohs(c.sin6_port));
        if (t >= 0) {
            c.sin6_port = htons((unsigned short)t);
            c.sin6_addr = in6addr_loopback;
            return real_connect(fd, (struct sockaddr *)&c, sizeof c);
        }
    }
    return real_connect(fd, a, len);
}
