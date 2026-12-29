import Kraken.X64.Parser
import Lean

/-!
# `asm_blocks`: a function's code as its basic blocks

`asm_text_nasm` declares each file's code as one list of directives. X86WP's loop tactics follow
a jump only to a block that starts with the jump's label (`xrun`'s goto), so code that jumps to
a local label (`je .Lpanic`) is stepped as its blocks:

```
asm_blocks NAME of CODE
```

declares `NAME.b0`, `NAME.b1`, ... (the directives of the program `CODE`, cut before each of its
labels), `NAME.code := NAME.b0 ++ (NAME.b1 ++ ...)`, and `NAME.code_eq : CODE = NAME.code`, which
the kernel checks by unfolding both sides to the same list. A proof steps through `NAME.code`
(`have hk : XInfixAt NAME.code k := NAME.code_eq ▸ hk`) while its statement names `CODE`, the
file's own program: the blocks are a device of the proof, and `code_eq` shows they are the file.
-/

open Lean Elab Command Meta

namespace GooseAsm.Blocks

/-- The directives of a list literal, or `none`. -/
partial def elems (e : Expr) (acc : Array Expr := #[]) : MetaM (Option (Array Expr)) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then elems (e.getArg! 2) (acc.push (e.getArg! 1))
  else if e.isAppOfArity ``List.nil 1 then return some acc
  else return none

/-- `xs` cut before each label that is not first. -/
def cut (xs : Array Expr) : MetaM (Array (Array Expr)) := do
  let mut out := #[]
  let mut cur := #[]
  for d in xs do
    if (← whnfR d).isAppOfArity ``Kraken.Directive.label 3 && !cur.isEmpty then
      out := out.push cur
      cur := #[]
    cur := cur.push d
  unless cur.isEmpty do out := out.push cur
  return out

/-- Declare `n : Program := v`, reducible as AsmRead declares the code. -/
def declareProg (n : Name) (v : Expr) : MetaM Unit :=
  addDecl <| .defnDecl
    { name := n, levelParams := [], type := mkConst ``Kraken.X64.Program, value := v,
      hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }

elab "asm_blocks " n:ident " of " c:ident : command => liftTermElabM do
  let cn ← realizeGlobalConstNoOverloadWithInfo c
  let some ci := (← getEnv).find? cn | throwError "asm_blocks: {cn} is unknown"
  let some v := ci.value? | throwError "asm_blocks: {cn} is not a definition"
  let some xs ← elems v | throwError "asm_blocks: {cn} is not a list literal of directives"
  let blocks ← cut xs
  if blocks.isEmpty then throwError "asm_blocks: {cn} is empty"
  let dirTy := mkConst ``Kraken.X64.Directive
  let base := (← getCurrNamespace) ++ n.getId
  let mut consts : Array Expr := #[]
  for h : j in [0:blocks.size] do
    let bn := base ++ Name.mkSimple s!"b{j}"
    declareProg bn (← mkListLit dirTy blocks[j].toList)
    consts := consts.push (mkConst bn)
  let mut body := consts.back!
  for j in (List.range (consts.size - 1)).reverse do
    body ← mkAppM ``HAppend.hAppend #[consts[j]!, body]
  declareProg (base ++ `code) body
  let eqTy ← mkEq (mkConst cn) (mkConst (base ++ `code))
  let pf ← mkEqRefl (mkConst cn)
  addDecl (.thmDecl { name := base ++ `code_eq, levelParams := [], type := eqTy, value := pf })

end GooseAsm.Blocks
