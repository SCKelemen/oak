#include <curl/curl.h>
#include <stdlib.h>
#include <string.h>

struct sink {
    unsigned char *dst;
    size_t capacity, used;
};

static size_t receive(char *data, size_t size, size_t items, void *ctx) {
    struct sink *out = ctx;
    size_t n = size * items;
    if (n > out->capacity - out->used) return 0;
    memcpy(out->dst + out->used, data, n);
    out->used += n;
    return n;
}

int main(int argc, char **argv) {
    if (argc != 5) return 1;
    size_t size = strtoul(argv[3], NULL, 10);
    int count = atoi(argv[4]);
    if (!size || count <= 0 || curl_global_init(CURL_GLOBAL_DEFAULT)) return 1;
    CURL *client = curl_easy_init();
    struct sink out = { malloc(size), size, 0 };
    char *body = calloc(size, 1);
    if (!client || !out.dst || !body) return 1;
    curl_easy_setopt(client, CURLOPT_TIMEOUT_MS, 30000L);
    curl_easy_setopt(client, CURLOPT_URL, argv[1]);
    curl_easy_setopt(client, CURLOPT_HTTP_VERSION, CURL_HTTP_VERSION_1_1);
    curl_easy_setopt(client, CURLOPT_WRITEFUNCTION, receive);
    curl_easy_setopt(client, CURLOPT_WRITEDATA, &out);
    if (!strcmp(argv[2], "POST")) {
        curl_easy_setopt(client, CURLOPT_POSTFIELDSIZE_LARGE, (curl_off_t)size);
        curl_easy_setopt(client, CURLOPT_POSTFIELDS, body);
    }
    for (int i = 0; i < count; ++i) {
        long code = 0;
        out.used = 0;
        if (curl_easy_perform(client) || curl_easy_getinfo(client, CURLINFO_RESPONSE_CODE, &code) ||
            code != 200 || out.used != size || out.dst[0] != 42 || out.dst[size - 1] != 42) return 1;
    }
    curl_easy_cleanup(client);
    curl_global_cleanup();
    free(body);
    free(out.dst);
}
