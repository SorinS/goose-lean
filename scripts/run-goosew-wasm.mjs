#!/usr/bin/env node
// A minimal Node host for the WebAssembly goosew writes (--target
// wasm-direct): the "goose" imports every program may use (printing, abort,
// exit). Floats print as JavaScript does, with ".0" on whole numbers, which
// is not always Goose's own form. Programs that use os, files, threads or
// other host functions need one of goose-to-wasm's hosts.
//
//   node scripts/run-goosew-wasm.mjs prog.wasm
//   node scripts/run-goosew-wasm.mjs lib.wasm export_fn 10 20   (i64 arguments)
//   GOOSE_WASM_HOST=scripts/run-goosew-wasm.mjs bin/goosew prog.goose -o prog.wasm --run
import { readFileSync, writeSync } from "node:fs";

const path = process.argv[2];
if (!path) { console.error("usage: run-goosew-wasm.mjs prog.wasm [export i64-args...]"); process.exit(2); }
const [call, ...args] = process.argv.slice(3);
let memory;
const bytes = (ptr, len) => new Uint8Array(memory.buffer, ptr >>> 0, len >>> 0);
const out = (s) => writeSync(1, s);
const float = (x) => Number.isInteger(x) ? x.toFixed(1) : String(x);
class Exit { constructor(code) { this.code = code; } }

const goose = {
  write: (ptr, len) => writeSync(1, bytes(ptr, len)),
  print_i64: (v) => out(BigInt.asIntN(64, v).toString()),
  print_u64: (v) => out(BigInt.asUintN(64, v).toString()),
  print_f64: (v) => out(float(v)),
  print_f32: (v) => out(float(Math.fround(v))),
  print_bool: (v) => out(v ? "true" : "false"),
  newline: () => out("\n"),
  abort: (ptr, len, line) => {   // the message, and the source line (0 if none)
    writeSync(2, "goose runtime error: "); writeSync(2, bytes(ptr, len));
    writeSync(2, line ? ` (line ${line})\n` : "\n");
    throw new Exit(1);
  },
  exit: (code) => { throw new Exit(code); },
};

const { instance } = await WebAssembly.instantiate(readFileSync(path), { goose });
memory = instance.exports.memory;
try {
  instance.exports._start();
  if (call) {
    const result = instance.exports[call](...args.map(BigInt));
    if (result !== undefined) out(`${result}\n`);
  }
} catch (e) {
  if (e instanceof Exit) process.exit(e.code);
  throw e;
}
