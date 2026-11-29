package compiler

import "testing"

func TestWasmUTF8Transcoding(t *testing.T) {
	const src = `package main
import("strings")
report: (r: Result[u32, strings.TextError]): u32 = r ?
  | .Ok(n) => n
  | .Err(reason) => (reason ? | .InvalidEncoding => u32(4294967295) | .DestinationTooSmall => u32(4294967294) | _ => u32(4294967293))
units16: (dst: [*]u16, src: []u8): u32 = report(strings.utf8_to_utf16(dst,src))
units32: (dst: [*]u32, src: []u8): u32 = report(strings.utf8_to_utf32(dst,src))
bytes16: (dst: [*]u8, src: []u8, big: Bool): u32 = report(strings.utf8_to_utf16_bytes(dst,src,big))
`
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	runStorageCompilation(t, New().WithPackageDir(root).WithWasmExports("units16", "units32", "bytes16"), `
const mem = new Uint8Array(e.memory.buffer);
const dst = (base+15)&~3;
const word = new DataView(mem.buffer);
const enc = new TextEncoder();
function output(data, expected, stride, run) {
  const src = mem.length-data.length, n = expected.length;
  mem.set(data,src);
  mem.fill(0xa5,dst-1,dst+n*stride+1);
  if (n && run(dst,n-1,src,data.length)!==-2) throw Error("short destination");
  if (!mem.subarray(dst-1,dst+n*stride+1).every(x=>x===0xa5)) throw Error("partial write");
  if (run(dst,n,src,data.length)!==n) throw Error("length");
  for(let i=0;i<n;i++){
    const at = dst+stride*i, v = stride===1?mem[at]:stride===2?word.getUint16(at,true):word.getUint32(at,true);
    if(v!==expected[i]) throw Error("unit "+i);
  }
  if(mem[dst-1]!==0xa5 || mem[dst+n*stride]!==0xa5) throw Error("out of bounds write");
  const end=dst+n*stride;
  mem.fill(0xa5,end,end+3*stride);
  if(run(dst,n+3,src,data.length)!==n || !mem.subarray(end,end+3*stride).every(x=>x===0xa5))
    throw Error("unused destination changed");
}
function checkText(s) {
  const data=enc.encode(s), u16=Array.from({length:s.length},(_,i)=>s.charCodeAt(i));
  output(data,u16,2,e.units16);
  output(data,Array.from(s,c=>c.codePointAt(0)),4,e.units32);
  for (const big of [0,1]) {
    const raw=u16.flatMap(u=>big?[u>>>8,u&255]:[u&255,u>>>8]);
    output(data,raw,1,(d,n,p,l)=>e.bytes16(d,n,p,l,big));
  }
}
checkText("");
checkText(String.fromCharCode(...Array.from({length:128},(_,i)=>i)));
for (const n of [15,16,17,63,64,65,127,128,129]) {
  const prefix="a".repeat(n);
  checkText(prefix);
  for (const c of ["λ","界","😀"]) checkText(prefix+c+prefix);
}
// Replace one four-byte scalar at either end. Each of the three shorter
// widths must leave the fixed-stride path, including just across a block.
for (const n of [1,4,16,32]) {
  const wide=String.fromCodePoint(0x10ffff).repeat(n);
  checkText(wide);
  for (const c of ["a","λ","界"]) {
    checkText(c+wide);
    checkText(wide+c);
  }
}
// Put a supplementary lead in every lane, then vary the scalar tail.
for (let i=0;i<16;++i) {
  for (const tail of ["","λ","界","😀"]) checkText("x".repeat(i)+"😀"+"x".repeat(30-i)+tail);
}
checkText("λ".repeat(17)+"😀"+"界".repeat(29));
// Keep input and output disjoint in the module's initial memory while
// checking all scalar values against the engine's standard text encoding.
for (let first=0;first<0x110000;first+=1024) {
  if(first>=0xd800 && first<0xe000) continue;
  checkText(String.fromCodePoint(...Array.from({length:1024},(_,i)=>first+i)));
}
for (const bad of [[0xff],[0xed,0xa0,0x80],[65,0xf0,0x90,0x80],[...Array(127).fill(65),0xe2]]) {
  const at=mem.length-bad.length;
  mem.set(bad,at);
  mem.fill(0xa5,dst,dst+32);
  for(const cap of [0,8]) {
    if(e.units16(dst,cap,at,bad.length)!==-1 || e.units32(dst,cap,at,bad.length)!==-1 ||
       e.bytes16(dst,cap,at,bad.length,1)!==-1) throw Error("invalid encoding");
  }
  if(!mem.subarray(dst,dst+32).every(x=>x===0xa5)) throw Error("invalid input wrote output");
}
`)
}
