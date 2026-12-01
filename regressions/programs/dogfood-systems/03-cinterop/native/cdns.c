/* The C side of the interop demo: a few helpers Oak calls through c.extern. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Must match dns.WireHeader (Oak: struct(packed), 12 bytes, alignment 1). */
typedef struct __attribute__((packed)) {
  uint16_t id, flags, qdcount, ancount, nscount, arcount;
} cdns_wire_header;
_Static_assert(sizeof(cdns_wire_header) == 12, "wire header size");
_Static_assert(offsetof(cdns_wire_header, arcount) == 10, "wire header offset");

/* Sum of the bytes (reads a borrowed view: pointer + element count). */
uint32_t cdns_checksum(const void *p, size_t n) {
  const uint8_t *b = p;
  uint32_t sum = 0;
  for (size_t i = 0; i < n; i++) sum += b[i];
  return sum;
}

/* Overlays the packed header on the first 12 bytes and returns it by value
   (fields in the host's byte order, i.e. byte-swapped on little-endian). */
cdns_wire_header cdns_overlay(const void *p, size_t n) {
  cdns_wire_header h;
  memset(&h, 0, sizeof h);
  if (n >= sizeof h) memcpy(&h, p, sizeof h);
  return h;
}

/* Writes into a borrowed span. */
void cdns_fill(void *p, size_t n, uint8_t value) { memset(p, value, n); }

/* Fills caller storage through an out-pointer. */
int32_t cdns_stats(const void *p, size_t n, cdns_wire_header *out) {
  if (n < sizeof *out) return -1;
  memcpy(out, p, sizeof *out);
  return (int32_t)n;
}
