/* Minimal bring-up for QEMU's mps2-an385 (Cortex-M3): a vector table, a
   reset handler that calls the Oak program's main, the Oak host boundary's
   write hook over the CMSDK UART, and a semihosting exit that carries
   main's result to the emulator. Everything the Oak object does not
   provide, in one file. */
#include <stddef.h>
#include <stdint.h>

extern int main(void);
extern uint32_t __stack_top;

#define UART0_DATA  (*(volatile uint32_t *)0x40004000u)
#define UART0_STATE (*(volatile uint32_t *)0x40004004u)
#define UART0_CTRL  (*(volatile uint32_t *)0x40004008u)
#define UART0_BAUD  (*(volatile uint32_t *)0x40004010u)

/* The one hook the Oak object references (weak there, defined here). */
int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) {
  (void)fd;
  for (size_t i = 0; i < len; i++) {
    while (UART0_STATE & 1u) { }
    UART0_DATA = buf[i];
  }
  return (int64_t)len;
}

/* The compiler runtime symbol the object references. */
void __aeabi_memclr4(void *dest, size_t n) {
  uint8_t *d = dest;
  for (size_t i = 0; i < n; i++) d[i] = 0;
}
void __aeabi_memclr(void *dest, size_t n) { __aeabi_memclr4(dest, n); }
void __aeabi_memclr8(void *dest, size_t n) { __aeabi_memclr4(dest, n); }

static void semihost_exit(int code) {
  static uint32_t block[2];
  block[0] = 0x20026u; /* ADP_Stopped_ApplicationExit */
  block[1] = (uint32_t)code;
  register uint32_t r0 __asm__("r0") = 0x20u; /* SYS_EXIT_EXTENDED */
  register uint32_t *r1 __asm__("r1") = block;
  __asm__ volatile("bkpt 0xAB" : : "r"(r0), "r"(r1) : "memory");
  for (;;) { }
}

void reset_handler(void) {
  UART0_BAUD = 16u;
  UART0_CTRL = 1u; /* transmit enable */
  semihost_exit(main());
}

void fault_handler(void) {
  static const uint8_t msg[] = "board: fault\n";
  oak_host_write(2, msg, sizeof msg - 1);
  semihost_exit(99);
}

__attribute__((section(".vectors"), used))
static void (*const vectors[16])(void) = {
  (void (*)(void))&__stack_top, reset_handler,
  fault_handler, fault_handler, fault_handler, fault_handler, fault_handler,
  0, 0, 0, 0, fault_handler, fault_handler, 0, fault_handler, fault_handler,
};
