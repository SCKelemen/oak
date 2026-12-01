/* A C program that calls the Oak codec through its generated header. */
#include <stdio.h>
#include <string.h>
#include "dnsapi.h"

int main(void) {
  uint8_t buf[64];
  memset(buf, 0, sizeof buf);
  static const uint8_t name[] = "example.com";

  /* An Oak span is {base, len}; a view is {const base, len}. */
  oak_span_u8 dst = { buf, (u32)sizeof buf };
  oak_view_u8 dotted = { name, (u32)(sizeof name - 1) };
  u32 n = oakdns_encode_query(dst, 0x1234, dotted, 1);
  if (n != 29) { printf("encode failed: %u\n", (unsigned)n); return 1; }

  oak_view_u8 msg = { buf, n };
  oak_Decoded d = oakdns_decode_header(msg);
  if (d.ok != oak_Bool_True || d.header.id != 0x1234 || d.header.qdcount != 1) { printf("decode failed\n"); return 2; }
  if (d.header.recursion_desired != oak_Bool_True) { printf("rd lost\n"); return 3; }

  if (oakdns_question_size(msg, 12) != 17) { printf("question size wrong\n"); return 4; }
  if (oakdns_pad4(29) != 32) { printf("pad4 wrong\n"); return 5; }

  /* A truncated message is an error value, not a trap. */
  oak_view_u8 cut = { buf, 11 };
  if (oakdns_decode_header(cut).ok != oak_Bool_False) { printf("truncation accepted\n"); return 6; }

  printf("C called Oak: %u-byte query, id 0x%04x, sizeof(oak_Decoded) = %zu\n",
         (unsigned)n, (unsigned)d.header.id, sizeof d);
  return 0;
}
