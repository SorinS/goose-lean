import Hiss
open Hiss

/-! hiss's translation of `qr_step` (hiss 0.7.0, verbatim), built against this
project's toolchain: the specification B1's first emitted function is proved
against. -/
namespace Qr

def qr_step (a : UInt32) (b : UInt32) (d : UInt32) : UInt32 := Id.run do
  let s := a + b
  let t := d ^^^ s
  return (Hiss.shl t 16) ||| (Hiss.shr t 16)

#eval qr_step 0x11111111 0x01020304 0x9b8d6f43

end Qr
