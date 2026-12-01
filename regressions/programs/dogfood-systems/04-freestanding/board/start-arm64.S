/* Entry for QEMU's AArch64 `virt` board: set a stack, call the Oak
   program's main, and report its result through semihosting SYS_EXIT. */
    .section .text.start, "ax"
    .global _start
_start:
    ldr     x1, =__stack_top
    mov     sp, x1
    bl      main
    sub     sp, sp, #16
    movz    x2, #0x0026
    movk    x2, #0x2, lsl #16        /* ADP_Stopped_ApplicationExit */
    str     x2, [sp]
    sxtw    x0, w0
    str     x0, [sp, #8]
    mov     x1, sp
    mov     w0, #0x18                /* SYS_EXIT */
    hlt     #0xf000
1:  b       1b
