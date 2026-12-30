import GooseAsm
import Lean

/-!
# The statement audit

What every `*_meets_code` theorem of GooseAsm claims, written to `statements.txt`, and checks of the
shape of each claim. `./statements.sh` runs this file (`lake env lean Statements.lean`, after `lake
build`); CI runs `./statements.sh --check`, which fails when the file differs from what the theorems
state, so that a weakened contract or an added assumption cannot go in unreviewed.

A theorem `<name>_meets_code {k : Nat} (hk : XInfixAt code k) : <C>.Meets d (label! "<f>")` means what
four things say, and the file pins each of them:

- the theorem's type: its hypotheses and its conclusion, printed in full;
- its contract `C`: every field (the defaults included) and the ghost structure of its arguments;
- the code: the program that `asm_text_nasm` read, printed, with the SHA-256 of its MANIFEST and of
  each file the MANIFEST lists, checked against the files;
- the specification: the function of hiss's translation that `res` names, with the SHA-256 of the
  translation and of the Goose source that hiss and goose-goose both read;

and the convention: X86WP's `Contract.Meets` and the System V conditions it is made of (the callee-
saved registers, the stack, the return), printed once. The rest of the semantics is pinned by the
Graken and hiss revisions and the toolchain, which the file names, so that a bump changes the file.

The checks fail the run, after the file is written: the shape of the type (one hypothesis, the
placement), the axioms, the files the code was read from, the specification's link to the same
source (and the source's own line declaring the function, which says which slices it may write), and
every field of the contract: `args` assumes one register per argument as System V passes it (two for
a slice, its pointer and its length; for a reference to an array `u32[N]&`, its pointer, and the
length `N` its type gives it) and nothing more; `pre`, `args` and `acc` read neither the result
register nor the specification, so none assumes the result, and every piece of `pre` and `acc` reads
the entry state, so neither assumes anything of the arguments alone; `pre` and `post` are exactly
the bytes of the slice and array arguments where their pointers point, and `acc` exactly access to
those bytes: read-only bytes and read access for a slice the function only reads, so a theorem
assumes of it only what its caller's slice holds and writes none of it, and read-write bytes and
write access for a slice it writes (`u8[:]`) or an array by reference (`u32[N]&`), whose bytes in
`post` are the elements hiss's function gives for it; `res` is hiss's function of the arguments in at
least the result type's bits of `rax` (for a function that can abort, a `Hiss.Res`, the value it
succeeds with; for a `void` function that writes slices or arrays, that it succeeds); and `ends`
is `False`, no outcome but the return, or, for a function that can abort, exactly the panic: hiss's
function is the abort a panic routine of the audit's list stands for, and control is at that
routine's entry, entered as System V enters a function.
-/

open Lean Meta

namespace Statements

/-! ## What the audit admits -/

/-- The theorems about hand-written routines, which have no Goose source and so no specification by
hiss: their `res` is written by hand. A theorem goes on this list only by a reviewed change here. -/
def handWritten : List Name := [``GooseAsm.Add3.add3_meets_code]

/-- The definitions that give `Contract.Meets` its meaning, printed in full: the host and the
placement of the code, what a contract is, and what meeting one asks (System V's entry and return
conditions, the callee-saved registers among them, and the stack). -/
def convention : List Name := [
  ``Kraken.X64.Host, ``X86WP.XHost, ``X86WP.XInfixAt, ``X86WP.XFrag,
  ``X86WP.Mech.Contract, ``X86WP.Mech.Contract.Meets, ``X86WP.Mech.Contract.Outcome,
  ``Kraken.X64.MachineData.noMem, ``X86WP.Mech.Kept, ``X86WP.Mech.keptC,
  ``X86WP.Mech.StackOK, ``X86WP.Mech.StackAt, ``X86WP.RdOK, ``X86WP.WrOK,
  ``Kraken.X64.SysV.Call, ``Kraken.X64.SysV.Ret, ``Kraken.X64.SysV.SavedRegs,
  ``Kraken.X64.Stack.EntryAligned, ``Kraken.X64.Stack.RetCell, ``Kraken.Stack.Reserve,
  ``Kraken.Stack.Owned,
  -- the memory: the separation logic `pre`, `post` and `R` are stated in, and how it meets Kraken's
  -- memory (`Satisfies`, `KMatches`); the read-only bytes a slice argument's `pre` names, and the
  -- read-write bytes of a slice the function writes, with the `∃∗` and the `⌜⌝` of its `post`
  ``X86WP.Heap.SepProp, ``X86WP.Heap.SepProp.Satisfies, ``X86WP.Heap.Heap, ``X86WP.Heap.Heap.KMatches,
  ``X86WP.Heap.HeapCell.byte, ``X86WP.Heap.SepProp.emp, ``X86WP.Heap.Heap.empty,
  ``X86WP.Heap.SepProp.sepConj, ``X86WP.Heap.Heap.Disjoint, ``X86WP.Heap.Heap.CellDisjoint,
  ``X86WP.Heap.Heap.union, ``X86WP.Heap.SepProp.anyHeap, ``X86WP.Heap.pointsToBytesRO,
  ``X86WP.Heap.pointsTo8RO, ``X86WP.Heap.Heap.singletonRO, ``X86WP.Heap.pointsToBytes,
  ``X86WP.Heap.pointsTo8, ``X86WP.Heap.Heap.singleton, ``X86WP.Heap.SepProp.sepExists,
  ``X86WP.Heap.SepProp.pure]

/-- Definitions of the convention by structural recursion, whose bodies are their recursors': printed
by their equations instead. -/
def byEquations : List Name := [``X86WP.Heap.pointsToBytesRO, ``X86WP.Heap.pointsToBytes]

/-- System V's integer argument registers, in order. -/
def argRegs : List Name := [``Kraken.X64.Reg64s.rdi, ``Kraken.X64.Reg64s.rsi, ``Kraken.X64.Reg64s.rdx,
  ``Kraken.X64.Reg64s.rcx, ``Kraken.X64.Reg64s.r8, ``Kraken.X64.Reg64s.r9]

/-- The registers an assumption (`pre`, `args`, `acc`) may read of the entry state: the argument
registers and `rsp`. Not `rax`, which holds the result, nor the flags. -/
def entryRegs : List Name := argRegs ++ [``Kraken.X64.Reg64s.rsp]

/-- A theorem's stack reservation `d` is below this. From `2 ^ 64` up every contract is met
(`Contract.Meets.of_large`), and just below that no entry state admits the reservation either. -/
def maxReserve : Nat := 2 ^ 32

/-- Lean's standard axioms, the only ones a theorem may rest on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A routine of the C runtime that goose-goose's assembly calls where the C fails, and that never
returns: what a contract's `ends` may name, for the abort of hiss's that it stands for. -/
structure PanicRoutine where
  /-- The routine's symbol, which the code calls (outside the files read). -/
  label : String
  /-- The abort of hiss's `Res` that the routine stands for. -/
  abort : Name
  /-- What it is, for the file. -/
  what : String

/-- **The panic routines an `ends` may name**, each for one abort. A routine goes on this list only by
a reviewed change here. Each takes no argument (its message is inside it), so the panic outcome names
no argument register; a routine that took arguments would add their equations to the outcome's form
(`panicEnds`) in the same change. -/
def panicRoutines : List PanicRoutine := [
  { label := "gg_asm_division_by_zero", abort := ``Hiss.Abort.divByZero,
    what := "void gg_asm_division_by_zero(void) { gg_fail(\"division by zero\"); }, which goose-goose's C \
      defines beside its runtime: the call its gg_udiv and gg_umod make on a zero divisor, the message \
      \"goose runtime error: division by zero\" on stderr, exit status 1; it takes no argument" },
  { label := "gg_asm_index_out_of_bounds", abort := ``Hiss.Abort.outOfBounds,
    what := "void gg_asm_index_out_of_bounds(void) { gg_fail(\"array index out of bounds\"); }, which \
      goose-goose's C defines beside its runtime: the call its gg_index makes on an index that is not below \
      the length (compared as unsigned, so a negative index too), the message \"goose runtime error: array \
      index out of bounds\" on stderr, exit status 1; it takes no argument" }]

/-! ## Printing -/

/-- The printer's options, fixed: full names, the types of binders, no proofs, field notation only for
structure projections, and a fixed width. -/
def ppOptions : Options :=
  Options.empty
    |>.setBool `pp.fullNames true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.proofs false
    |>.setBool `pp.fieldNotation.generalized false
    |>.setBool `pp.deepTerms true
    |>.set `pp.maxSteps (100000000 : Nat)
    |>.set `format.width (100 : Nat)

/-- `e` printed with the audit's options, its lines after the first indented by `ind` spaces. -/
def pp (e : Expr) (ind : Nat) : MetaM String := do
  let f ← withOptions (fun _ => ppOptions) (ppExpr e)
  return (Format.nest ind f).pretty 100

/-! ## Reading terms -/

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The source file of a module of this package. -/
def moduleFile (m : Name) : String :=
  String.intercalate "/" (m.components.map (·.toString)) ++ ".lean"

def strLit? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- A numeral of type `Nat`: a raw literal or `OfNat.ofNat Nat n _`. -/
def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    match e.getAppFn, e.getAppArgs with
    | .const ``OfNat.ofNat _, #[.const ``Nat [], .lit (.natVal n), _] => some n
    | _, _ => none

/-- The elements of a list as `asm_text_nasm` declares it: a literal, or segments joined by `++`. -/
partial def listElems (env : Environment) (e : Expr) : Option (List Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``List.nil _, #[_] => some []
  | .const ``List.cons _, #[_, h, t] => (h :: ·) <$> listElems env t
  | .const ``List.append _, #[_, a, b] => (· ++ ·) <$> listElems env a <*> listElems env b
  | .const n _, #[] => (env.find? n).bind (·.value?) |>.bind (listElems env)
  | _, _ => none

def pair? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Prod.mk _, #[_, _, a, b] => some (a, b)
  | _, _ => none

/-- The conjuncts of a proposition. -/
partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

/-- `e` with GooseAsm's own definitions unfolded (not hiss's translations, not structure projections),
and the reducible definitions of the libraries the contracts are written with (Kraken's and X86WP's
abbreviations): what the checks below read, so that no helper hides a field's content from them. -/
partial def expand (env : Environment) (e : Expr) (fuel : Nat := 64) : Expr :=
  let value? (n : Name) (ls : List Level) : Option Expr := do
    let .defnInfo d ← env.find? n | none
    guard (env.getProjectionFnInfo? n).isNone
    let m ← moduleOf env n
    guard !((`GooseAsm.Spec).isPrefixOf m)
    guard ((`GooseAsm).isPrefixOf m ||
      (![`Init, `Std, `Lean].contains m.getRoot && getReducibilityStatusCore env n == .reducible))
    return d.value.instantiateLevelParams d.levelParams ls
  let e' := e.replace fun sub =>
    match sub.getAppFn with
    | .const n ls => (value? n ls).map (·.beta sub.getAppArgs)
    | _ => none
  if e' == e || fuel == 0 then e else expand env e' (fuel - 1)

/-- How `e` reads the state `t`: the registers it reads as `Reg64s.<r> (MachineData.regs t)`, and
whether it reads `t` in any other way (the whole register file, the flags, `t` passed to a function). -/
partial def reads (t : Expr) : Expr → List Name × Bool
  | .app (.const r []) (.app (.const ``Kraken.X64.MachineData.regs []) a) =>
    if a == t then ([r], false) else reads t a
  | .app f a => join (reads t f) (reads t a)
  | .lam _ ty b _ | .forallE _ ty b _ => join (reads t ty) (reads t b)
  | .letE _ ty v b _ => join (reads t ty) (join (reads t v) (reads t b))
  | .mdata _ b | .proj _ _ b => reads t b
  | e => ([], e == t)
where
  join (a b : List Name × Bool) : List Name × Bool := (a.1 ++ b.1, a.2 || b.2)

/-! ## Goose's types, as hiss translates them -/

def leanType? : String → Option Name
  | "u8" => some ``UInt8 | "u16" => some ``UInt16 | "u32" => some ``UInt32 | "u64" => some ``UInt64
  | "i8" => some ``Int8 | "i16" => some ``Int16 | "i32" => some ``Int32 | "i64" => some ``Int64
  | "bool" => some ``Bool
  | _ => none

/-- hiss's translation of a slice of `u8`, `const u8[:]` or `u8[:]`: its elements, `Array UInt8`. -/
def u8Slice : Expr := mkApp (mkConst ``Array [Level.zero]) (mkConst ``UInt8)

/-- hiss's translation of an array of `u32`, `u32[N]`: its elements, `Array UInt32` (hiss's type
drops the length `N`). -/
def u32Array : Expr := mkApp (mkConst ``Array [Level.zero]) (mkConst ``UInt32)

/-- What a parameter is, as goose-goose's header and the Goose source's line declare it (`findSpec`),
and so how System V passes it and what memory it names. -/
inductive Param where
  /-- A value of one of hiss's fixed-width types, in one register. -/
  | value
  /-- A slice of `u8` (`[:]1` in the header), its pointer and its length in two registers, as goose's
  C passes its `gg_slice { void *data; int64_t len; }`: `u8[:]` in the source, which the function may
  write (`writes`), or `const u8[:]`. -/
  | slice (writes : Bool)
  /-- A reference to an array of `n` `u32`s, `u32[n]&` in the source and `&<4n>` in the header, as
  goose's C passes it: a pointer to the `4 * n` bytes of its elements, in one register; a `&`
  reference, which the function may write. Its length is its type's, in no register. -/
  | words (n : Nat)
  deriving BEq, Inhabited

/-- A parameter the function may write: a `u8[:]` slice or an array by reference. -/
def Param.writes : Param → Bool
  | .slice w => w
  | .words _ => true
  | .value => false

/-- The Lean type, as hiss translates it, of a parameter of kind `k` whose header type is `h`: one of
hiss's fixed-width types, a slice of `u8` (`Array UInt8`; the header's `[:]1` does not tell `u8` from
`i8` or `bool`, nor a slice the function may write from one it may not, so the Goose source's own
line says which, `sourceParams`), or an array of `u32` (`Array UInt32`; the header's `&64` gives
only the bytes, the source's `u32[16]&` the elements). A slice of wider elements, or an array of
another type, is not a shape the audit knows yet. -/
def paramType? (h : String) : Param → Option Expr
  | .value => (leanType? h).map (mkConst ·)
  | .slice _ => some u8Slice
  | .words _ => some u32Array

/-- The type of what hiss's `void` function gives for the slices and arrays it writes, in order: the
one's elements, or the right-nested tuple of them all (`A × B` for two). -/
def writtenType : List Expr → Option Expr
  | [] => none
  | [a] => some a
  | a :: rest => (writtenType rest).map fun r => mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a r

/-- Component `m` of `v`, a value of the `writtenType` of `n` written parameters: `v` itself for one,
else the `m`-th of the right-nested tuple (`v.1`, `v.2` for two). -/
def writtenPart (v : Expr) : Nat → Nat → MetaM Expr
  | 1, _ => pure v
  | _ + 1, 0 => mkAppM ``Prod.fst #[v]
  | n + 1, m + 1 => do writtenPart (← mkAppM ``Prod.snd #[v]) n m
  | 0, _ => pure v

/-- `u32[N]&`, as the Goose source writes a reference to an array of `N` `u32`s: `N`. -/
def wordsRef? (ty : String) : Option Nat := do
  guard (ty.startsWith "u32[" && ty.endsWith "]&")
  let n := ((ty.drop 4).dropEnd 2).toString
  guard (!n.isEmpty && n.all Char.isDigit)
  n.toNat?

/-- `&B`, as goose-goose's header writes a reference to `B` bytes: `B`. -/
def refBytes? (h : String) : Option Nat := do
  guard (h.startsWith "&")
  let b := (h.drop 1).toString
  guard (!b.isEmpty && b.all Char.isDigit)
  b.toNat?

/-- The width of a fixed-width type, a `bool` taking the byte C passes it in. -/
def typeWidth? : Name → Option Nat
  | ``UInt8 | ``Int8 | ``Bool => some 8
  | ``UInt16 | ``Int16 => some 16
  | ``UInt32 | ``Int32 => some 32
  | ``UInt64 | ``Int64 => some 64
  | _ => none

def signed : Name → Bool
  | ``Int8 | ``Int16 | ``Int32 | ``Int64 => true
  | _ => false

/-- The arguments and result of a function type with no dependency. -/
partial def arrows : Expr → List Expr × Expr
  | .forallE _ a b _ => if b.hasLooseBVars then ([], .forallE `_ a b .default)
    else let (as, r) := arrows b; (a :: as, r)
  | e => ([], e)

/-- `"qr_step"` as hiss's module names it, `QrStep` (`text/regen.sh` names it the same way). -/
def camel (stem : String) : String := String.join ((stem.splitOn "_").map String.capitalize)

/-- goose-goose's first line of an emitted file, `; goose-goose: f(u32, u32) -> u32, line 2, ...`:
the function's name, its argument types, its result type (`void` for none) and the line of the Goose
source that declares it. -/
def parseHeader (line : String) : Option (String × List String × String × Nat) := do
  let tag := "; goose-goose: "
  guard (line.startsWith tag)
  let rest := (line.drop tag.length).toString
  let [fname, rest] := rest.splitOn "(" | none
  let [params, rest] := rest.splitOn ") -> " | none
  let ret :: more := rest.splitOn ", " | none
  let lineNo ← more.findSome? fun f =>
    if f.startsWith "line " then (f.drop 5).toString.toNat? else none
  let ps := if params.isEmpty then [] else params.splitOn ", "
  return (fname, ps, ret, lineNo)

/-- The parameter types the Goose source writes on the line that declares `fname`, which must be
exactly `fn fname(p: T, ...)` and the rest of the declaration after the `)`: each `T` as written
(`const u8[:]`, `u8[:]`, `u32[16]&`, `u32`, ...). A declaration of another form, or over several
lines, is not read, and the audit fails on it: this is the one line of Goose the audit reads, to tell
a slice the function may write (`u8[:]`) from one it may not (`const u8[:]`), which goose-goose's
header writes alike (`[:]1`), and to give an array by reference its elements (`u32[16]&`), where the
header gives its bytes (`&64`). -/
def sourceParams (line fname : String) : Option (List String) := do
  let pre := s!"fn {fname}("
  guard (line.startsWith pre)
  let [params, _] := (line.drop pre.length).toString.splitOn ")" | none
  let ps := if params.isEmpty then [] else params.splitOn ", "
  ps.mapM fun p => do
    let [n, ty] := p.splitOn ": " | none
    guard (!n.isEmpty && n.all fun c => c.isAlphanum || c == '_')
    return ty

/-! ## Files -/

def sha256File (path : System.FilePath) : IO String := do
  return AsmRead.Sha256.hex (← IO.FS.readBinFile path)

def firstLine (path : System.FilePath) : IO String := do
  return ((← IO.FS.readFile path).splitOn "\n").head!

/-- The files named `name` under `dir`, as paths from this directory. -/
partial def findFiles (dir : System.FilePath) (name : String) : IO (Array System.FilePath) := do
  let mut out := #[]
  for ent in ← dir.readDir do
    let p := dir / ent.fileName
    if ← p.isDir then out := out ++ (← findFiles p name)
    else if ent.fileName == name then out := out.push p
  return out.qsort (·.toString < ·.toString)

/-- The modules of `dir`'s `.lean` files, under `pre`. -/
partial def diskModules (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  for ent in ← dir.readDir do
    let p := dir / ent.fileName
    if ← p.isDir then out := out ++ (← diskModules p (pre.str ent.fileName))
    else if ent.fileName.endsWith ".lean" then out := out.push (pre.str (ent.fileName.dropEnd 5).toString)
  return out.qsort (·.toString < ·.toString)

/-! ## Finding the theorems -/

def isMeetsCode : Name → Bool
  | .str _ s => s.endsWith "_meets_code"
  | _ => false

/-- Every `*_meets_code` theorem of GooseAsm's modules, by name; and errors for any module under
`GooseAsm/` that `GooseAsm.lean` does not import (its theorems would escape the audit), any
`*_meets_code` that is not a theorem, and any theorem that concludes `Contract.Meets` under another
name. -/
def discover : MetaM (Array Name × Array String) := do
  let env ← getEnv
  let mut errs := #[]
  for m in ← diskModules "GooseAsm" `GooseAsm do
    unless env.header.moduleNames.contains m do
      errs := errs.push s!"{moduleFile m} is not imported by GooseAsm.lean: its theorems would escape the audit"
  let mut thms := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless (`GooseAsm).isPrefixOf env.header.moduleNames[i] do continue
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      let isThm := ci matches .thmInfo _
      if isMeetsCode c then
        if isThm then thms := thms.push c
        else errs := errs.push s!"{c}: named *_meets_code but not a theorem"
      else if isThm && ci.type.getForallBody.getAppFn.isConstOf ``X86WP.Mech.Contract.Meets then
        errs := errs.push s!"{c}: concludes Contract.Meets but is not named *_meets_code, so the audit would not see it"
  if thms.isEmpty then errs := errs.push "no *_meets_code theorem in GooseAsm"
  return (thms.qsort (·.toString < ·.toString), errs)

/-! ## The checks -/

/-- What the shape of a theorem's type names. -/
structure Shape where
  code : Name
  contract : Name
  /-- Whether the contract takes the host (`[XHost]`), as one whose `acc` names `WrOK` would. -/
  contractTakesHost : Bool
  ghost : Name
  reserve : Option Nat
  label : Option String
  /-- The codes placed beside the theorem's own: its callees', each the code of another theorem. -/
  callees : Array Name := #[]

/-- **The shape**: `∀ [XHost] {k : Nat}, XInfixAt code k → Contract.Meets C d (label! "<f>")`, with one
hypothesis, the placement, and nothing else: `code` and `C` constants of the theorem's module, `C`'s
ghost a structure of that module, `d` a numeral below `maxReserve`, and the entry a label of the
host's program. A theorem about code that calls proved code places that code too, one more `Nat`
and placement for each callee: `∀ [XHost] {k k' : Nat}, XInfixAt code k → XInfixAt Callee.code k' →
...`, each a constant (the callees' checks are `auditTheorem`'s). Returns what the type names, and
how it departs from the shape: a theorem is read as far as it can be (past an extra hypothesis,
say), so that the file shows the change alone; it cannot be without its conclusion, the contract and
the placement. -/
def checkShape (env : Environment) (thm : Name) (ci : ConstantInfo) :
    MetaM (Except String (Shape × Array String)) :=
  forallTelescope ci.type fun xs body => do
    let mut errs := #[]
    unless ci.levelParams.isEmpty do errs := errs.push "universe parameters"
    let (ghostE, inst, c, d, entry) ← match body.getAppFn, body.getAppArgs with
      | .const ``X86WP.Mech.Contract.Meets [], #[g, i, c, d, e] => pure (g, i, c, d, e)
      | _, _ => return .error "the conclusion must be X86WP.Mech.Contract.Meets C d entry"
    let (contract, takesHost) ← match c with
      | .const n [] => pure (n, false)
      | .app (.const n []) i => if i == inst then pure (n, true) else
          return .error "the contract must be a constant, its definition, on the theorem's host"
      | _ => return .error "the contract must be a constant: its definition"
    let .const ghost [] := ghostE | return .error "the contract's ghost type must be a structure"
    -- the placements: `XInfixAt code k`, the theorem's code, then one of each callee's code
    let mut placements : Array (Name × Expr × Expr) := #[]
    for x in xs do
      let ty ← inferType x
      if let (.const ``X86WP.XInfixAt [], #[_, .const cn [], _]) := (ty.getAppFn, ty.getAppArgs) then
        placements := placements.push (cn, x, ty)
    let some (code, _, _) := placements[0]?
      | return .error "no placement (hk : X86WP.XInfixAt code k), code a constant"
    let callees := (placements.extract 1 placements.size).map (·.1)
    -- the binders: `[inst : XHost]`, a `Nat` for each placement, then the placements, each on its
    -- `Nat` in order: `{k : Nat} (hk : XInfixAt code k)`, with `{k'} (hk' : XInfixAt Callee.code k')`
    -- for each callee; nothing else
    let bi (x : Expr) : MetaM BinderInfo := return (← x.fvarId!.getDecl).binderInfo
    let n := placements.size
    let ok ← if xs.size == 1 + 2 * n then do
        let x0 := xs[0]!
        let mut ok := x0 == inst && (← inferType x0).isConstOf ``X86WP.XHost && (← bi x0) == .instImplicit
        for j in [0:n] do
          let kj := xs[1 + j]!
          let (cj, hj, tyj) := placements[j]!
          ok := ok && (← inferType kj).isConstOf ``Nat && (← bi kj) == .implicit &&
            xs[1 + n + j]! == hj && (← bi hj) == .default && tyj.getAppArgs == #[inst, .const cj [], kj]
        pure ok
      else pure false
    unless ok do
      let mut others := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        unless x == inst || placements.any (·.2.1 == x) ||
            (d.type.isConstOf ``Nat && placements.any (·.2.2.getAppArgs.back? == some x)) do
          others := others.push s!"({d.userName} : {← pp d.type 0})"
      if others.isEmpty then
        errs := errs.push "the binders must be [inst : X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code k), with a Nat and a placement more for each callee's code ({k k' : Nat} (hk : X86WP.XInfixAt code k) (hk' : X86WP.XInfixAt Callee.code k')), in this order and these kinds"
      else
        errs := errs.push s!"hypotheses beyond the placements: {" ".intercalate others.toList}; the placement (hk : X86WP.XInfixAt code k) is the only one, with one of each callee's code"
    unless inst.isFVar && xs.contains inst do errs := errs.push "the conclusion is not on the theorem's host"
    let reserve := natLit? d
    match reserve with
    | none => errs := errs.push "the stack reservation must be a numeral"
    | some r =>
      unless r < maxReserve do
        errs := errs.push s!"the stack reservation {r} is not below {maxReserve}: from 2^64 up every contract is met (Contract.Meets.of_large)"
    let label ← match entry.getAppFn, entry.getAppArgs with
      | .const ``Kraken.Labels.label! [], #[li, .lit (.strVal s)] =>
        if li == mkApp (.const ``Kraken.X64.instLabelsOfHost []) (mkApp (.const ``X86WP.XHost.toHost []) inst) then
          pure (some s)
        else
          errs := errs.push "the entry must be a label of the host's program (Kraken.X64.instLabelsOfHost)"
          pure none
      | _, _ =>
        errs := errs.push "the entry must be (Kraken.Labels.label! \"<function>\")"
        pure none
    for (what, n) in [("code", code), ("contract", contract), ("ghost type", ghost)] do
      unless moduleOf env n == moduleOf env thm do errs := errs.push s!"the {what} {n} is not of the theorem's module"
    unless isStructure env ghost do return .error s!"the ghost type {ghost} is not a structure"
    return .ok ({ code, contract, contractTakesHost := takesHost, ghost, reserve, label, callees }, errs)

/-- The code a theorem places, as `asm_text_nasm` declared it. -/
structure Prog where
  /-- `NAME`, as the `asm_text_nasm` line names it, with the theorem's namespace. -/
  base : Name
  stem : String
  fn : Name
  manifestSha : String
  files : List (String × String)
  /-- The labels of the code, and the function labels of the file set. -/
  labels : List String
  fnLabels : List String
  /-- The functions outside the file set that its files call (`asm_text_nasm_open`'s list). -/
  outside : List String
  /-- The labels the code calls. -/
  calls : List String

def readProg (env : Environment) (code : Name) : Except String Prog := do
  let some (.defnInfo d) := env.find? code | throw s!"{code} is not a definition"
  let .const fn [] := d.value | throw s!"{code} must be the code asm_text_nasm declares, NAME.fn.<file>"
  let .str (.str base "fn") stem := fn | throw s!"{code} := {fn}: not NAME.fn.<file>, as asm_text_nasm declares"
  let some manifestSha := (env.find? (base ++ `manifestSha)).bind (·.value?) |>.bind strLit?
    | throw s!"{base}.manifestSha: not as asm_text_nasm declares it"
  let filesE := (env.find? (base ++ `files)).bind (·.value?)
  let some files := filesE.bind (listElems env) |>.bind (·.mapM fun e => do
      let (a, b) ← pair? e; return (← strLit? a, ← strLit? b))
    | throw s!"{base}.files: not as asm_text_nasm declares it"
  let fnsE := (env.find? (base ++ `fns)).bind (·.value?)
  let some fnLabels := fnsE.bind (listElems env) |>.bind (·.mapM fun e => do strLit? (← pair? e).1)
    | throw s!"{base}.fns: not as asm_text_nasm declares it"
  let some dirs := (env.find? fn).bind (·.value?) |>.bind (listElems env)
    | throw s!"{fn}: not a program as asm_text_nasm declares it"
  let labels := dirs.filterMap fun e =>
    if e.isAppOfArity ``Kraken.Directive.label 3 then strLit? e.appArg! else none
  let outside := match (env.find? (base ++ `outside)).bind (·.value?) with
    | none => some []
    | some e => (listElems env e).bind (·.mapM strLit?)
  let some outside := outside | throw s!"{base}.outside: not as asm_text_nasm_open declares it"
  let calls := dirs.filterMap fun e =>
    (e.find? (·.isAppOfArity ``Kraken.X64.Operation.call 2)).bind fun c =>
      (c.find? fun x => (strLit? x).isSome).bind strLit?
  return { base, stem, fn, manifestSha, files, labels, fnLabels, outside, calls }

/-- The MANIFEST the code was read from: the one under `text/` whose SHA-256 is the one the
`asm_text_nasm` line pins; and each file it lists, which must have the SHA-256 it gives. -/
def checkFiles (p : Prog) : IO (Except String System.FilePath) := do
  let mut hits := #[]
  for m in ← findFiles "text" "MANIFEST" do
    if (← sha256File m) == p.manifestSha then hits := hits.push m
  let #[manifest] := hits
    | return .error s!"{hits.size} MANIFESTs under text/ have the SHA-256 {p.manifestSha} that {p.base}'s asm_text_nasm line pins, not one"
  let dir := manifest.parent.getD "."
  for (f, sha) in p.files do
    let path := dir / f
    unless ← path.pathExists do return .error s!"{path}: listed in {manifest}, missing"
    let have_ ← sha256File path
    unless have_ == sha do return .error s!"{path}: SHA-256 {have_}, {manifest} says {sha}"
  return .ok manifest

/-- hiss's translation of the Goose source a routine was compiled from. -/
structure Spec where
  fn : Name
  module : Name
  file : String
  fileSha : String
  header : String
  source : String
  sourceSha : String
  /-- The result's type and width, returned in `rax`; `none` for a `void` function, which writes a
  slice or an array. -/
  rax? : Option (Name × Nat)
  /-- The type of what hiss's function gives (under `Hiss.Res` if it can abort): the result's, or, for
  a `void` function that writes a slice or an array, its elements after the call (`Array UInt8`,
  `Array UInt32`). -/
  value : Expr
  /-- The function can abort: hiss translates it to a `Hiss.Res` of its value. -/
  errs : Bool
  /-- Each parameter, in order, as the header and the Goose source declare it: a value, a slice the
  function may write (`u8[:]`) or not (`const u8[:]`), or an array by reference (`u32[N]&`). -/
  params : List Param
  /-- The source's line that declares the function, and its number. -/
  decl : String
  declLine : Nat

/-- The Goose source of the code read from `dir`: `dir/<dir's name>.goose`, from which goose-goose
emitted each file of `dir`, named after its function. -/
def sourceOf (dir : System.FilePath) : System.FilePath :=
  dir / s!"{(dir.fileName.getD "")}.goose"

/-- **The specification** of the code read from `dir/<stem>.asm`: goose-goose compiled `dir`'s Goose
source (`sourceOf dir`) to files named after their functions, `<stem>.asm` the one whose first line
names the function `<stem>`, its signature and the source's line that declares it, and hiss
translated the same source to `GooseAsm/Spec/<Dir>.lean`, whose first line says so. The function of
that name in that module, with that signature (a `Hiss.Res` of the result type for a function that
can abort), is the specification; the module imports Hiss alone. The source's line gives the
parameters' types as written (`sourceParams`): each must be the header's, but for a slice of `u8`,
the header's `[:]1`, which is `const u8[:]`, a slice the function may only read, or `u8[:]`, one it
may write; and for a reference to an array of `u32`, the header's `&<B>`, which is `u32[N]&` with `4 *
N = B`, an array the function may write. A `void` function that writes slices or arrays is translated by
hiss to a `Hiss.Res` of their elements after the call, `Array UInt8` or `Array UInt32`, or for several
the tuple of them in order (`Array UInt32 × Array UInt32` for two; hiss returns each slice or reference
a function may write, after its result if it has one): the one such shape the audit knows. A function
that writes and returns a value is not a shape the audit knows yet, nor is a `void` function that writes
none. -/
def findSpec (env : Environment) (dir : System.FilePath) (stem : String) : IO (Except String Spec) := do
  let source := (sourceOf dir).toString
  let asm := dir / s!"{stem}.asm"
  let some (fname, params, ret, lineNo) := parseHeader (← firstLine asm)
    | return .error s!"{asm}: the first line is not goose-goose's '; goose-goose: f(...) -> t, line N, ...'"
  unless fname == stem do
    return .error s!"{asm} holds {fname}, by its first line: each file is named after its function"
  let srcLine := ((← IO.FS.readFile source).splitOn "\n")[lineNo - 1]?.getD ""
  let some srcTys := sourceParams srcLine fname
    | return .error s!"{source}:{lineNo}, where {asm}'s first line says {fname} is declared: not `fn {fname}(p: T, ...)` on one line"
  unless srcTys.length == params.length do
    return .error s!"{source}:{lineNo} declares {srcTys.length} parameters of {fname}, {asm}'s first line {params.length}"
  let mut kinds : List Param := []
  for (h, w) in params.zip srcTys do
    if h == "[:]1" then
      if w == "u8[:]" then kinds := kinds ++ [.slice true]
      else if w == "const u8[:]" then kinds := kinds ++ [.slice false]
      else return .error s!"{source}:{lineNo}: a parameter of type {w} where {asm}'s first line has a slice of 1-byte elements: the audit knows u8[:] and const u8[:]"
    else if let some b := refBytes? h then
      let some n := wordsRef? w
        | return .error s!"{source}:{lineNo}: a parameter of type {w} where {asm}'s first line has a reference to {b} bytes: the audit knows u32[N]&"
      unless 4 * n == b do
        return .error s!"{source}:{lineNo}: a parameter of type {w}, {4 * n} bytes, where {asm}'s first line has a reference to {b}"
      kinds := kinds ++ [.words n]
    else
      unless h == w do
        return .error s!"{source}:{lineNo}: a parameter of type {w} where {asm}'s first line has {h}"
      kinds := kinds ++ [.value]
  let module := (`GooseAsm.Spec).str (camel (dir.fileName.getD ""))
  let file := moduleFile module
  unless env.header.moduleNames.contains module do
    return .error s!"{module}: hiss's translation of {source} is not imported"
  let header ← firstLine file
  unless header.startsWith "-- Generated by hiss " && header.endsWith s!" from {source}. Do not edit." do
    return .error s!"{file}: the first line is not hiss's '-- Generated by hiss <version> from {source}. Do not edit.'"
  let some idx := env.getModuleIdx? module | return .error s!"{module}: not imported"
  for imp in env.header.moduleData[idx.toNat]!.imports do
    unless imp.module == `Init || imp.module == `Hiss do
      return .error s!"{module} imports {imp.module}: hiss's translations import Hiss alone"
  let fn := module.str fname
  let some (.defnInfo d) := env.find? fn | return .error s!"{fn}: not in hiss's translation {module}"
  unless moduleOf env fn == some module do return .error s!"{fn}: not defined in {module}"
  let some ps := (params.zip kinds).mapM (fun (h, k) => paramType? h k)
    | return .error s!"{asm}: a type hiss's types do not name: {params}"
  let (as, res) := arrows d.type
  unless as.length == ps.length && (as.zip ps).all (fun (a, p) => a == p) do
    return .error s!"{fn}'s parameters are not ({", ".intercalate params}), as goose-goose's header gives them"
  let written := (kinds.zip ps).filter (·.1.writes)
  let fileSha ← sha256File file
  let sourceSha ← sha256File source
  if ret == "void" then
    let some value := writtenType (written.map (·.2))
      | return .error s!"{asm}: a void function that writes no slice or array: not a shape the audit knows"
    unless res.isAppOfArity ``Hiss.Res 1 && res.appArg! == value do
      return .error s!"{fn}'s type does not end in Hiss.Res of the elements of the {written.length} slices or arrays it writes, in order (a tuple for several), as hiss translates a void function that writes them"
    return .ok { fn, module, file, fileSha, header, source, sourceSha, rax? := none, value,
                 errs := true, params := kinds, decl := srcLine, declLine := lineNo }
  unless written.isEmpty do
    return .error s!"{asm}: a function that writes a slice or an array and returns {ret}: not a shape the audit knows yet"
  let some r := leanType? ret | return .error s!"{asm}: a type hiss's types do not name: {ret}"
  let errs := res.isAppOfArity ``Hiss.Res 1 && res.appArg!.isConstOf r
  unless res.isConstOf r || errs do
    return .error s!"{fn}'s type is not {fname}({", ".intercalate params}) -> {ret}, as goose-goose's header gives it, nor -> Hiss.Res {r}"
  let some resultWidth := typeWidth? r | return .error s!"{fn}: no width for the result type {r}"
  return .ok { fn, module, file, fileSha, header, source, sourceSha, rax? := some (r, resultWidth),
               value := mkConst r, errs, params := kinds, decl := srcLine, declLine := lineNo }

/-- `UInt64.toBitVec (Reg64s.<r> (MachineData.regs t))`, a register read as a bit vector. -/
def regBits (r : Name) (t : Expr) : Expr :=
  mkApp (.const ``UInt64.toBitVec []) (mkApp (.const r []) (mkApp (.const ``Kraken.X64.MachineData.regs []) t))

/-- The low `w` bits of a 64-bit vector. -/
def low (w : Nat) (v : Expr) : MetaM Expr :=
  if w == 64 then pure v else mkAppM ``BitVec.setWidth #[mkNatLit w, v]

/-- The contract's fields, from its definition: a `Contract.mk` of the ghost type and six fields, under
the theorem's host `host` if the contract takes one. -/
def contractFields (env : Environment) (s : Shape) (host : Expr) : MetaM (Array Expr) := do
  let some (.defnInfo d) := env.find? s.contract | throwError "{s.contract} is not a definition"
  let v := if s.contractTakesHost then d.value.beta #[host] else d.value
  unless v.isAppOfArity ``X86WP.Mech.Contract.mk 7 do
    throwError "{s.contract} is not a structure instance of its six fields (Contract.mk), so its fields cannot be read off"
  return v.getAppArgs[1:].toArray

/-- **The assumptions**: `pre`, `args` and `acc` read the entry state only through the argument
registers and `rsp`, and never name the specification. So none restates the result as an assumption:
neither the result register's value nor the specification's can be assumed. -/
def checkAssumption (env : Environment) (what : String) (field : Expr) (ghost : Name)
    (spec? : Option Name) : MetaM (Option String) := do
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t (.const ``Kraken.X64.MachineData []) fun t => do
    let body := expand env (field.beta #[x, t])
    let (regs, other) := reads t body
    if other then
      return some s!"{what} reads the entry state other than through the argument registers and rsp"
    for r in regs do
      unless entryRegs.contains r do
        return some s!"{what} reads {r} of the entry state: only the argument registers and rsp may be assumed"
    if let some f := spec? then
      if (body.find? (·.isConstOf f)).isSome then
        return some s!"{what} names the specification {f}: it would assume the result"
    return none

/-- The `∗`-pieces of a separation assertion. -/
partial def sepPieces (e : Expr) : List Expr :=
  if e.isAppOfArity ``X86WP.Heap.SepProp.sepConj 2 then sepPieces e.appFn!.appArg! ++ sepPieces e.appArg!
  else [e]

/-- **No precondition on the arguments alone**: every conjunct of `acc`, and every `∗`-piece of `pre`,
reads the entry state, or is `True` (`emp`). A piece about the ghost alone (`x.a ≠ 0`, `⌜x.a ≠ 0⌝`)
would narrow the inputs the theorem covers, an inferred precondition kept out of `args`; an access
fact or a points-to is stated through the registers (`RdOK t.regs.rdi.toBitVec n`). -/
def checkGhostOnly (env : Environment) (what : String) (field : Expr) (ghost : Name) (sep : Bool) :
    MetaM (Option String) := do
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t (.const ``Kraken.X64.MachineData []) fun t => do
    let body := expand env (field.beta #[x, t])
    let (pieces, unit) := if sep then (sepPieces body, ``X86WP.Heap.SepProp.emp) else (conjuncts body, ``True)
    for c in pieces do
      unless c.isConstOf unit || c.containsFVar t.fvarId! do
        return some s!"{what}: `{← pp c 0}` reads no entry state: a precondition on the arguments alone"
    return none

/-- How System V passes a field of the ghost structure, an argument of the function: a value in one
register (`reg`); a slice in two, its pointer (`ptr? = some _`) and then its length (`reg`); an array
by reference in one, its pointer (`ptr?`, and `reg` the same). -/
structure Passed where
  field : Name
  ty : Expr
  kind : Param
  reg : Name
  ptr? : Option Name := none

/-- The argument registers of the ghost's fields, in order: one for a value, two for a slice, one for
an array by reference, each field's kind the Goose source's (`kinds?`, from the specification), or
for a routine with none, a slice for an `Array UInt8` and a value otherwise. goose-goose passes a slice
as goose's C does, a `gg_slice { void *data; int64_t len; }` by value, a 16-byte struct of two
INTEGER words, which System V gives two registers, the pointer then the length; and a reference to an
array as a pointer to its elements. -/
def passing (env : Environment) (ghost : Name) (kinds? : Option (List Param)) :
    Except String (Array Passed) := do
  let mut out := #[]
  let mut regs := argRegs
  let fields := getStructureFields env ghost
  for h : j in [0:fields.size] do
    let f := fields[j]
    let proj := ghost ++ f
    let some (.defnInfo pd) := env.find? proj | throw s!"{proj}: not a projection"
    let ty := (arrows pd.type).2
    let kind := match kinds? with
      | some ks => ks[j]?.getD .value
      | none => if ty == u8Slice then .slice false else .value
    match kind with
    | .slice _ =>
      let p :: l :: rest := regs | throw "more arguments than argument registers"
      out := out.push { field := f, ty, kind, reg := l, ptr? := some p }
      regs := rest
    | .words _ =>
      let p :: rest := regs | throw "more arguments than argument registers"
      out := out.push { field := f, ty, kind, reg := p, ptr? := some p }
      regs := rest
    | .value =>
      let r :: rest := regs | throw "more arguments than argument registers"
      out := out.push { field := f, ty, kind, reg := r }
      regs := rest
  return out

/-- **The arguments**: `args` is one equation per field of the ghost structure, in order, between the
field and the bits of its System V register that the field's type is passed in: the whole register
for a 64-bit value, the low half for a 32-bit one, and the low half extended as the type is (zero- or
sign-extended) for an 8- or 16-bit one, the narrow-args convention. For a slice of `u8`, the length
register read as goose's `int64_t` length is the number of elements, `(regBits len t).toInt =
↑x.f.size`, which also says the length is not negative and below `2 ^ 63`; its pointer register is
described by `pre` and `acc` (`checkMemory`). For an array by reference, `u32[N]&`, the number of
elements is `N`, the length its type gives it, `x.f.size = N`: a call passes no length, and Goose's
type admits no other (hiss's `Array UInt32` would); its pointer register is `pre`'s and `acc`'s.
Nothing more is assumed. -/
def checkArgs (env : Environment) (field : Expr) (ghost : Name) (kinds? : Option (List Param)) :
    MetaM (Option String) := do
  let ps ← match passing env ghost kinds? with
    | .ok ps => pure ps
    | .error e => return some s!"args: {e}"
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t (.const ``Kraken.X64.MachineData []) fun t => do
    let cs := conjuncts (expand env (field.beta #[x, t]))
    unless cs.length == ps.size do
      return some s!"args has {cs.length} conjuncts for {ps.size} ghost fields: one equation per argument, nothing else"
    for (p, c) in ps.toList.zip cs do
      let f := p.field
      let ty := p.ty
      let r := p.reg
      let xf := mkApp (.const (ghost ++ f) []) x
      let reg := regBits r t
      let expected? : Option (Nat × MetaM Expr) :=
        if p.ptr?.isSome then none
        else if ty.isAppOfArity ``BitVec 1 && natLit? ty.appArg! == some 64 then some (64, pure xf)
        else match ty with
          | .const n [] =>
            match typeWidth? n with
            | some 64 => if n == ``Bool then none else some (64, mkAppM (n ++ `toBitVec) #[xf])
            | some 32 => some (32, mkAppM (n ++ `toBitVec) #[xf])
            | some _ =>
              if n == ``Bool then none
              else some (32, do
                let v ← mkAppM (n ++ `toBitVec) #[xf]
                mkAppM (if signed n then ``BitVec.signExtend else ``BitVec.setWidth) #[mkNatLit 32, v])
            | none => none
          | _ => none
      let eq ← match p.kind with
        | .slice _ =>
          -- a slice: its length register, as goose's `int64_t`, is the number of elements
          let size ← mkAppM ``Array.size #[xf]
          mkEq (← mkAppM ``BitVec.toInt #[reg]) (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, size])
        | .words n =>
          -- an array by reference: the number of elements its type gives it
          mkEq (← mkAppM ``Array.size #[xf]) (mkNatLit n)
        | .value =>
          match expected? with
          | some (w, rhs) => mkEq (← low w reg) (← rhs)
          | none => return some s!"args: no System V passing known for {f} : {ty}"
      unless ← withReducible (isDefEq c eq) do
        let why := match p.kind with
          | .words n => s!"the length {n} its type u32[{n}] gives it"
          | _ => s!"its register {r}, as its type {ty} is passed"
        return some s!"args: the equation for {f} is not `{← pp eq 0}` ({why})"
    return none

/-- **The memory**: `pre` and `post` are exactly, in order, the bytes of each slice or array argument
where its pointer register points, the same pieces in both, and `acc` exactly access to them, all at
the entry state's registers. A slice the function may only read (`const u8[:]` in the Goose source) is
read-only bytes, `pointsToBytesRO (regBits ptr t) (Slice.bytes x.f)`, in both, with read access,
`RdOK (regBits ptr t) x.f.size`: the theorem assumes of it only what its caller's slice holds, gives
the same bytes back and writes none of them (a read-only cell has no store rule). A slice the
function writes (`u8[:]`) is read-write bytes, `pointsToBytes (regBits ptr t) (Slice.bytes x.f)`, in
`pre`, with write access, `WrOK (regBits ptr t) x.f.size`; and in `post`, the elements hiss's
function gives for it, `∃∗ v, ⌜spec <the ghost's fields> = Except.ok v⌝ ∗ pointsToBytes (regBits ptr
t) (Slice.bytes v)`: where the call returns, the slice holds what hiss's function succeeds with (of a
function that writes several, its part of hiss's tuple, `v.1`, `v.2`, a piece of its own each). An
array of `N` `u32`s by reference (`u32[N]&`), which the function may write, is the same with its
elements' little-endian bytes, `Words.bytes`, and write access to its `4 * N` bytes, `WrOK (regBits
ptr t) (4 * N)`, a numeral. A read-write cell is exclusive, read-only cells are not
(`CellDisjoint`), so a written slice's or array's bytes in `pre` are apart from every other
argument's and from the caller's frame: the contract covers the calls where they overlap no other
argument, which hiss's translation (each a value) needs. With no slice or array argument, `pre` and
`post` are `emp` and `acc` is `True`. `emp` pieces and `True` conjuncts are units, and ignored. -/
def checkMemory (env : Environment) (fields : Array Expr) (ghost : Name) (host : Expr)
    (spec? : Option Spec) : MetaM (Option String) := do
  let ps ← match passing env ghost (spec?.map (·.params)) with
    | .ok ps => pure ps
    | .error e => return some s!"memory: {e}"
  let md := Expr.const ``Kraken.X64.MachineData []
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t md fun t => withLocalDeclD `s md fun s => do
    let mut pres : Array Expr := #[]
    let mut posts : Array Expr := #[]
    let mut access : Array Expr := #[]
    for h : j in [0:ps.size] do
      let p := ps[j]
      if let some ptr := p.ptr? then
        let xf := mkApp (.const (ghost ++ p.field) []) x
        -- the elements as bytes: a `u8` slice's, or an array of `u32`s' little-endian words
        let enc := match p.kind with
          | .words _ => mkConst ``GooseAsm.Words.bytes
          | _ => mkConst ``GooseAsm.Slice.bytes
        let bytes := expand env (mkApp enc xf)
        if p.kind.writes then
          -- a slice or an array the function writes: read-write bytes, and in `post` what hiss's
          -- function gives
          let some sp := spec? | return some "memory: a slice or an array the function writes, and no specification for its bytes after the call"
          let fs := (getStructureFields env ghost).map fun f => mkApp (.const (ghost ++ f) []) x
          let app := mkAppN (.const sp.fn []) fs
          pres := pres.push (← mkAppM ``X86WP.Heap.pointsToBytes #[regBits ptr t, bytes])
          -- which of the written ones it is, in order: its part of hiss's value
          let nw := sp.params.countP (·.writes)
          let m := ((sp.params.take j).countP (·.writes))
          let after ← withLocalDeclD `v sp.value fun v => do
            let ok ← mkAppOptM ``Except.ok #[mkConst ``Hiss.Abort, sp.value, v]
            let piece ← mkAppM ``X86WP.Heap.SepProp.sepConj #[← mkAppM ``X86WP.Heap.SepProp.pure #[← mkEq app ok],
              ← mkAppM ``X86WP.Heap.pointsToBytes #[regBits ptr t, mkApp enc (← writtenPart v nw m)]]
            mkAppOptM ``X86WP.Heap.SepProp.sepExists #[sp.value, ← mkLambdaFVars #[v] piece]
          posts := posts.push (expand env after)
          -- write access to its bytes: a slice's size, or an array's `4 * N`, as a numeral
          let n ← match p.kind with
            | .words n => pure (mkNatLit (4 * n))
            | _ => mkAppM ``Array.size #[xf]
          access := access.push (mkAppN (mkConst ``X86WP.WrOK) #[host, regBits ptr t, n])
        else
          let piece ← mkAppM ``X86WP.Heap.pointsToBytesRO #[regBits ptr t, bytes]
          pres := pres.push piece
          posts := posts.push piece
          access := access.push (mkAppN (mkConst ``X86WP.RdOK) #[host, regBits ptr t, ← mkAppM ``Array.size #[xf]])
    let exactly (what : String) (got want : List Expr) (unit : String) : MetaM (Option String) := do
      let wantS ← want.mapM (pp · 0)
      let shown := if want.isEmpty then unit else " ∗ ".intercalate wantS
      unless got.length == want.length do
        return some s!"{what} is not exactly `{shown}`: {got.length} pieces for {want.length}"
      for (g, w) in got.zip want do
        unless ← withReducible (isDefEq g w) do
          return some s!"{what}: `{← pp g 0}` is not `{← pp w 0}`: {what} is exactly `{shown}`, the slices' and arrays' bytes where their pointers point, read-only for a slice the function only reads, read-write for one it writes and for an array by reference"
      return none
    let sepOf (e : Expr) := (sepPieces (expand env e)).filter (!·.isConstOf ``X86WP.Heap.SepProp.emp)
    if let some e ← exactly "pre" (sepOf (fields[0]!.beta #[x, t])) pres.toList "emp" then return some e
    if let some e ← exactly "post" (sepOf (fields[2]!.beta #[x, t, s])) posts.toList "emp" then return some e
    let acc := (conjuncts (expand env (fields[5]!.beta #[x, t]))).filter (!·.isConstOf ``True)
    let accWant ← access.toList.mapM (pp · 0)
    unless acc.length == access.size do
      return some s!"acc is not exactly `{if accWant.isEmpty then "True" else " ∧ ".intercalate accWant}`: {acc.length} conjuncts for {access.size}"
    for (g, w) in acc.zip access.toList do
      unless ← withReducible (isDefEq g w) do
        return some s!"acc: `{← pp g 0}` is not `{← pp w 0}`: acc is exactly access to the slices' and arrays' bytes, read access to a slice the function only reads, write access to one it writes and to an array by reference"
    return none

/-- The equation `eqn` of a result: the low `w` bits of `rax` at the return `s` on its left, `w`
from 8 to 64, and on its right, which reads no machine state, `value`'s bits (a `Bool` as the byte
C passes), as many as `w` or zero- or sign-extended to `w`, `w` at least their width; `value? =
none` for a hand-written routine, whose right side is any value of the ghost. -/
def checkRaxEq (eqn t s : Expr) (value? : Option (Expr × Name × Nat)) : MetaM (Option String) := do
  unless eqn.isAppOfArity ``Eq 3 do return some "the result is not an equation"
  let args := eqn.getAppArgs
  let ty ← whnfR args[0]!
  let some w := (if ty.isAppOfArity ``BitVec 1 then natLit? ty.appArg! else none)
    | return some "the result is not an equation of bit vectors of a numeral width"
  unless 8 ≤ w && w ≤ 64 do return some s!"the result compares {w} bits of rax"
  let (lhs, rhs) := (args[1]!, args[2]!)
  unless ← withReducible (isDefEq lhs (← low w (regBits ``Kraken.X64.Reg64s.rax s))) do
    return some s!"the result's left side is not the low {w} bits of rax at the return"
  if rhs.containsFVar s.fvarId! || rhs.containsFVar t.fvarId! then
    return some "the result's right side reads a machine state"
  let some (value, result, n) := value? | return none
  if w < n then return some s!"the result promises {w} bits of a {n}-bit value"
  let bits ← if result == ``Bool then mkAppM ``UInt8.toBitVec #[← mkAppM ``Bool.toUInt8 #[value]]
    else mkAppM (result ++ `toBitVec) #[value]
  let candidates ← if w == n then pure #[bits] else
    pure #[← mkAppM ``BitVec.setWidth #[mkNatLit w, bits], ← mkAppM ``BitVec.signExtend #[mkNatLit w, bits]]
  for c in candidates do
    if ← withReducible (isDefEq rhs c) then return none
  return some s!"the result's right side is not `{← pp bits 0}` as {w} bits"

/-- **The result**: `res` says that the low `w` bits of `rax` are the specification applied to the
ghost's fields in order, `w` at least the width of the result type, extended (zero or sign) above it.
For a specification that can abort, a `Hiss.Res`, `res` is `∃ v, spec fields = .ok v ∧` that
equation of `v`: the return happens where hiss's function succeeds, and holds what it succeeds with.
For a `void` function, which writes a slice or an array, `res` is exactly `∃ v, spec fields = .ok v`:
the return happens where hiss's function succeeds, and nothing is said of `rax` (what it succeeds with
is the slice's or the array's elements, which `post` states, `checkMemory`). For a hand-written routine, the low bits of
`rax` are a value of the ghost alone. -/
def checkRes (env : Environment) (field : Expr) (ghost : Name) (spec? : Option Spec) :
    MetaM (Option String) := do
  let fields := getStructureFields env ghost
  let md := Expr.const ``Kraken.X64.MachineData []
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t md fun t => withLocalDeclD `s md fun s => do
    let body := expand env (field.beta #[x, t, s])
    let some sp := spec? | return (← checkRaxEq body t s none).map (s!"res: {·}")
    let app := mkAppN (.const sp.fn []) (fields.map fun f => mkApp (.const (ghost ++ f) []) x)
    let some (result, width) := sp.rax? | do
      -- a `void` function that writes a slice or an array: the success alone
      let shape := s!"∃ v : {← pp sp.value 0}, {sp.fn} <the ghost's fields> = Except.ok v"
      unless body.isAppOfArity ``Exists 2 do
        return some s!"res is not `{shape}`, for {sp.fn}, a void function that writes a slice or an array"
      let .lam n ty b _ := body.appArg! | return some s!"res is not `{shape}`"
      unless ty == sp.value do return some s!"res: its value is of {← pp ty 0}, not {← pp sp.value 0}"
      withLocalDeclD n ty fun v => do
        let cs := conjuncts (b.instantiate1 v)
        let [c0] := cs
          | return some s!"res has {cs.length} conjuncts under its ∃, not one: `{shape}` (a void function returns nothing in rax)"
        let ok ← mkAppOptM ``Except.ok #[mkConst ``Hiss.Abort, ty, v]
        unless ← withReducible (isDefEq c0 (← mkEq app ok)) do
          return some s!"res: `{← pp c0 0}` is not `{← pp (← mkEq app ok) 0}`: the specification {sp.fn} of the ghost's fields, in order, succeeding"
        return none
    unless sp.errs do
      if (body.find? (·.isConstOf sp.fn)).isNone then
        return some s!"res does not name the specification {sp.fn}: a value written by hand in its place is not hiss's translation"
      return (← checkRaxEq body t s (some (app, result, width))).map
        (s!"res, of the specification {sp.fn} of the ghost's fields, in order: {·}")
    let shape := s!"∃ v : {result}, {sp.fn} <the ghost's fields> = Except.ok v ∧ <the low bits of rax> = <v>"
    unless body.isAppOfArity ``Exists 2 do
      return some s!"res is not `{shape}`, for {sp.fn}, a Hiss.Res"
    let .lam n ty b _ := body.appArg! | return some s!"res is not `{shape}`"
    unless ty.isConstOf result do return some s!"res: its value is of {← pp ty 0}, not {result}"
    withLocalDeclD n ty fun v => do
      let cs := conjuncts (b.instantiate1 v)
      let [c0, c1] := cs | return some s!"res has {cs.length} conjuncts under its ∃, not two: `{shape}`"
      let ok ← mkAppOptM ``Except.ok #[mkConst ``Hiss.Abort, ty, v]
      unless ← withReducible (isDefEq c0 (← mkEq app ok)) do
        return some s!"res: `{← pp c0 0}` is not `{← pp (← mkEq app ok) 0}`: the specification {sp.fn} of the ghost's fields, in order, succeeding with the value"
      return (← checkRaxEq c1 t s (some (v, result, width))).map (s!"res: {·}")

/-- The panic outcome at the routine `r`, of the specification `sp` applied to the ghost's fields
(`app`): its four conjuncts, `sp.fn <fields> = Except.error r.abort` (hiss's function aborts, as the
routine stands for), `pc = label! r.label` (control at the routine's entry), and `EntryAligned s` and
`s.df = false` (entered as System V enters a function: by a call from a stack aligned to 16, the
direction flag clear). The routine takes no argument, so no argument register is named. -/
def panicEnds (sp : Spec) (app : Expr) (r : PanicRoutine) (host pc s : Expr) :
    MetaM (Array (Expr × String)) := do
  let err ← mkAppOptM ``Except.error #[mkConst ``Hiss.Abort, sp.value, mkConst r.abort]
  let lbl := mkApp2 (.const ``Kraken.Labels.label! [])
    (mkApp (.const ``Kraken.X64.instLabelsOfHost []) (mkApp (.const ``X86WP.XHost.toHost []) host))
    (mkStrLit r.label)
  return #[(← mkEq app err, "hiss's function, of the ghost's fields in order, is the routine's abort"),
    (← mkEq pc lbl, "control at the routine's entry"),
    (mkApp (.const ``Kraken.X64.Stack.EntryAligned []) s, "the stack as a call from an aligned one leaves it"),
    (← mkEq (mkApp (.const ``Kraken.X64.MachineData.df []) s) (.const ``Bool.false []), "the direction flag clear")]

/-- **No other way out but the panic**: `ends` is `False`, or, for a specification that can abort (a
`Hiss.Res`), exactly the panic outcome at a routine of `panicRoutines` (`panicEnds`) that a file of
the code's set calls (`outside`, the names `asm_text_nasm_open` admits). An `ends` outcome is a stop
that need not return, nor restore the callee-saved registers, so a contract with any other is a
weaker claim: it fails. -/
def checkEnds (env : Environment) (field : Expr) (ghost : Name) (spec? : Option Spec)
    (outside : List String) (host : Expr) : MetaM (Option String) := do
  let md := Expr.const ``Kraken.X64.MachineData []
  let fields := getStructureFields env ghost
  withLocalDeclD `x (.const ghost []) fun x => withLocalDeclD `t md fun t =>
    withLocalDeclD `pc (.const ``Int64 []) fun pc => withLocalDeclD `s md fun s => do
      let body := expand env (field.beta #[x, t, pc, s])
      if ← withReducible (isDefEq body (.const ``False [])) then return none
      let fail := "ends is not False, nor the panic outcome: an ends outcome need not return or restore the callee-saved registers"
      let some sp := spec? | return some s!"{fail} (a routine with no specification has no panic outcome)"
      unless sp.errs do return some s!"{fail} ({sp.fn} cannot abort: it is not a Hiss.Res)"
      let cs := conjuncts body
      let [_, c1, _, _] := cs
        | return some s!"{fail}: {cs.length} conjuncts, not the four of `{sp.fn} <the ghost's fields> = Except.error <abort> ∧ pc = label! \"<routine>\" ∧ EntryAligned s ∧ s.df = false`"
      let app := mkAppN (.const sp.fn []) (fields.map fun f => mkApp (.const (ghost ++ f) []) x)
      let mut found : Option PanicRoutine := none
      for r in panicRoutines do
        let es ← panicEnds sp app r host pc s
        if ← withReducible (isDefEq c1 es[1]!.1) then found := some r
      let some r := found
        | return some s!"{fail}: `{← pp c1 0}` is not control at a panic routine of the audit's list ({", ".intercalate (panicRoutines.map (·.label))})"
      unless outside.contains r.label do
        return some s!"ends names {r.label}, which no file of the code's set calls (asm_text_nasm_open's outside list)"
      for (c, e, what) in cs.zip (← panicEnds sp app r host pc s).toList do
        unless ← withReducible (isDefEq c e) do
          return some s!"ends: `{← pp c 0}` is not `{← pp e 0}`, {what}: the panic outcome at {r.label} is exactly that"
      return none

/-! ## Writing the file -/

/-- A definition, structure or class, printed in full, indented by `ind` spaces. -/
def printConst (env : Environment) (n : Name) (ind : Nat := 0) : MetaM (Array String) := do
  let some ci := env.find? n | throwError "{n}: unknown"
  let pre := "".pushn ' ' ind
  if isStructure env n then
    let kind := if isClass env n then "class" else "structure"
    let some (.inductInfo ii) := env.find? n | throwError "{n}: not an inductive"
    -- the parameters as binders, then each field's type under them, and its default if it has one
    return ← forallBoundedTelescope ii.type (some ii.numParams) fun ps sort => do
      let mut binders := ""
      for p in ps do
        let d ← p.fvarId!.getDecl
        binders := binders ++ s!" ({d.userName} : {← pp d.type (ind + 4)})"
      let mut out := #[s!"{pre}{kind} {n}{binders} : {← pp sort (ind + 4)}"]
      for f in getStructureFields env n do
        -- the projection: a theorem for a field that is a proof
        let some pd := env.find? (n ++ f) | throwError "{n ++ f}: not a projection"
        let ty ← instantiateForall pd.type ps
        let ty ← forallBoundedTelescope ty (some 1) fun _ b => pp b (ind + 6)
        let mut dflt := ""
        if let some dn := getDefaultFnForField? env n f then
          if let some v := (env.find? dn).bind (·.value?) then
            let v := v.beta ps
            -- Lean wraps a field's default in `id`
            let v := if v.isAppOfArity ``id 2 then v.appArg! else v
            dflt := s!" :=\n{pre}      {← pp v (ind + 6)}"
        out := out.push s!"{pre}  {f} : {ty}{dflt}"
      return out
  match ci with
  | .defnInfo d => return #[s!"{pre}def {n} : {← pp d.type (ind + 4)} :=", s!"{pre}  {← pp d.value (ind + 2)}"]
  | _ => return #[s!"{pre}{n} : {← pp ci.type (ind + 4)}"]

/-- A definition by structural recursion, printed by its type and its equations (`byEquations`). -/
def printEqns (n : Name) : MetaM (Array String) := do
  let some ci := (← getEnv).find? n | throwError "{n}: unknown"
  let some eqs ← getEqnsFor? n | throwError "{n}: no equations"
  let mut out := #[s!"def {n} : {← pp ci.type 4}, by its equations:"]
  for e in eqs do
    out := out.push s!"  {← pp (← inferType (← mkConstWithLevelParams e)) 4}"
  return out

def depLines : IO (Array String) := do
  let tc := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let pkgs ← IO.ofExcept (j.getObjValAs? (Array Json) "packages")
  let mut out := #[s!"toolchain: {tc}"]
  let mut ls := #[]
  for p in pkgs do
    let name ← IO.ofExcept (p.getObjValAs? String "name")
    let url ← IO.ofExcept (p.getObjValAs? String "url")
    let rev ← IO.ofExcept (p.getObjValAs? String "rev")
    let sub := match p.getObjValAs? String "subDir" with | .ok d => s!" ({d})" | .error _ => ""
    ls := ls.push s!"{name}: {url} @ {rev}{sub}"
  return out ++ ls.qsort (· < ·)

/-- The definitions of GooseAsm that the type of `thm` depends on, other than `known` (and hiss's
translations, pinned by their SHA-256), printed in full: a helper of a contract, or a predicate
that stands where `Contract.Meets` should, is in the file with its body. The constants of `stop`
(the code, printed as its program) are not followed. -/
def alsoOfGooseAsm (env : Environment) (thm : Name) (known stop : List Name) : MetaM (Array String) := do
  let some ci := env.find? thm | return #[]
  let mut seen : NameSet := {}
  let mut todo := ci.type.getUsedConstants.toList
  let mut extra := #[]
  while true do
    let some n := todo.head? | break
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some m := moduleOf env n | continue
    unless (`GooseAsm).isPrefixOf m && !((`GooseAsm.Spec).isPrefixOf m) do continue
    unless known.contains n do extra := extra.push n
    if stop.contains n then continue
    if let some c := env.find? n then
      todo := todo ++ c.type.getUsedConstants.toList ++ ((c.value?.map (·.getUsedConstants.toList)).getD [])
  if extra.isEmpty then return #[]
  let mut out := #["  also of GooseAsm:"]
  for n in extra.qsort (·.toString < ·.toString) do
    out := out ++ (← printConst env n 4)
  return out

/-- Everything about one theorem: its lines in the file, and what failed. A part that cannot be
read is left out, with its error, and the others are still written. -/
def auditTheorem (codes : Std.HashMap Name (Name × Option String)) (thm : Name) :
    MetaM (Array String × Array String) :=
  -- the theorem's host, for a contract that takes it
  withLocalDecl `inst .instImplicit (.const ``X86WP.XHost []) fun host => do
  let env ← getEnv
  let some ci := env.find? thm | throwError "{thm}: unknown"
  let m := (moduleOf env thm).getD .anonymous
  let mut out := #[s!"== theorem {thm}", "", s!"  module: {m} ({moduleFile m})", "  type:",
    s!"    {← pp ci.type 4}"]
  let mut errs : Array String := #[]
  for a in (← collectAxioms thm).qsort (·.toString < ·.toString) do
    unless standardAxioms.contains a do errs := errs.push s!"rests on the axiom {a}, not one of Lean's standard ones"
  let (s, shapeErrs) ← match ← checkShape env thm ci with
    | .ok r => pure r
    | .error e => return (out ++ (← alsoOfGooseAsm env thm [thm] []), errs.push s!"shape: {e}")
  errs := errs ++ shapeErrs.map (s!"shape: {·}")
  -- the code, and the MANIFEST it was read from
  let mut prog? : Option Prog := none
  let mut dir? : Option System.FilePath := none
  match readProg env s.code with
  | .error e => errs := errs.push s!"code: {e}"
  | .ok p =>
    prog? := some p
    let mut from_ := "a MANIFEST not found"
    match ← checkFiles p with
    | .error e => errs := errs.push s!"code: {e}"
    | .ok manifest =>
      dir? := some (manifest.parent.getD ".")
      from_ := manifest.toString
    let some (.defnInfo pd) := env.find? p.fn | throwError "{p.fn}: not a definition"
    let reader := if p.outside.isEmpty then "asm_text_nasm" else "asm_text_nasm_open"
    out := out.push s!"  code: {s.code} := {p.fn}, read by {reader} from {from_}, sha256 {p.manifestSha}"
    for (f, sha) in p.files do out := out.push s!"    {sha}  {f}"
    unless p.outside.isEmpty do
      out := out.push s!"    called outside the files: {", ".intercalate p.outside}"
    out := out.push s!"    {← pp pd.value 4}"
    if let some l := s.label then
      unless p.labels.contains l && p.fnLabels.contains l do
        errs := errs.push s!"the entry label {l} is not a function label of {s.code}"
  let show_ {α} [ToString α] (o : Option α) : String := (o.map toString).getD "(not a literal)"
  out := out.push s!"  entry: label {show_ s.label}, stack reservation {show_ s.reserve}"
  -- the callees: each placed code another theorem's, of the code's own reading, whose entry it calls
  for c in s.callees do
    match codes[c]? with
    | none =>
      errs := errs.push s!"shape: the placement of {c}, the code of no *_meets_code theorem: beside its own code, a theorem places only a proved callee's"
    | some (t, l?) =>
      let l := l?.getD "(none)"
      out := out.push s!"  callee: {t}, entry {l}: its code {c} placed beside the code, which calls it"
      if t == thm then errs := errs.push s!"shape: {c}, the theorem's own code, placed twice"
      if let some p := prog? then
        match readProg env c with
        | .error e => errs := errs.push s!"callee {t}: {e}"
        | .ok cp =>
          unless cp.base == p.base do
            errs := errs.push s!"callee {t}: its code is read by {cp.base}, not by the code's reading {p.base}: a callee's code is of the code's own file set"
        unless (l?.map p.calls.contains).getD false do
          errs := errs.push s!"callee {t}: the code does not call its entry {l}"
  unless s.callees.toList.eraseDups.length == s.callees.size do
    errs := errs.push "shape: a callee's code placed twice"
  -- the contract
  let some cci := env.find? s.contract | throwError "{s.contract}: unknown"
  out := out.push s!"  contract: {s.contract} : {← pp cci.type 4}"
  out := out.push s!"    ghost: structure {s.ghost}"
  for f in getStructureFields env s.ghost do
    let some (.defnInfo fd) := env.find? (s.ghost ++ f) | throwError "{s.ghost ++ f}: not a projection"
    out := out.push s!"      {f} : {← pp (arrows fd.type).2 8}"
  let fields? ← try some <$> contractFields env s host
    catch e => errs := errs.push s!"contract: {← e.toMessageData.toString}"; pure none
  if let some fields := fields? then
    for (name, v) in #["pre", "args", "post", "res", "ends", "acc"].zip fields do
      out := out.push s!"    {name} :=\n      {← pp v 6}"
  -- the specification
  let isHand := handWritten.contains thm
  let mut spec? : Option Spec := none
  if let (some p, some dir) := (prog?, dir?) then
    let hasSource ← (sourceOf dir).pathExists
    if isHand then
      if hasSource then
        errs := errs.push s!"on the audit's list of hand-written routines, but {sourceOf dir} is its Goose source"
      out := out.push s!"  spec: none, a hand-written routine: no Goose source {sourceOf dir} for {dir}/{p.stem}.asm, so res is written by hand (on the audit's list of hand-written routines)"
    else if !hasSource then
      errs := errs.push s!"no Goose source {sourceOf dir}, and not on the audit's list of hand-written routines"
    else match ← findSpec env dir p.stem with
      | .error e => errs := errs.push s!"spec: {e}"
      | .ok sp =>
        let some (.defnInfo sd) := env.find? sp.fn | throwError "{sp.fn}: unknown"
        out := out ++ #[
          s!"  spec: {sp.fn}, from {sp.module} ({sp.file}), sha256 {sp.fileSha}",
          s!"    {sp.header}",
          s!"    source: {sp.source}, sha256 {sp.sourceSha}",
          s!"    declared at line {sp.declLine}: {sp.decl}",
          s!"    def {sp.fn} : {← pp sd.type 6} :=", s!"      {← pp sd.value 6}"]
        -- the ghost's fields are the specification's parameters, in order: res and ends apply it to them
        let ps := (arrows sd.type).1
        let fs ← (getStructureFields env s.ghost).mapM fun f => do
          let some (.defnInfo fd) := env.find? (s.ghost ++ f) | throwError "{s.ghost ++ f}: not a projection"
          pure (arrows fd.type).2
        if fs.size == ps.length && (fs.toList.zip ps).all (fun (a, b) => a == b) then
          spec? := some sp
        else
          errs := errs.push s!"spec: the ghost's fields are not {sp.fn}'s parameters, in order: res and ends could not apply it to them"
  -- the checks of the fields
  if let some fields := fields? then
    let specFn := spec?.map (·.fn)
    let checks : Array (MetaM (Option String)) := #[
      checkAssumption env "pre" fields[0]! s.ghost specFn,
      checkAssumption env "args" fields[1]! s.ghost specFn,
      checkAssumption env "acc" fields[5]! s.ghost specFn,
      checkGhostOnly env "pre" fields[0]! s.ghost true,
      checkGhostOnly env "acc" fields[5]! s.ghost false,
      checkArgs env fields[1]! s.ghost (spec?.map (·.params)),
      checkMemory env fields s.ghost host spec?,
      checkEnds env fields[4]! s.ghost spec? ((prog?.map (·.outside)).getD []) host]
    for c in checks do
      if let some e ← c then errs := errs.push e
    if isHand || spec?.isSome then
      if let some e ← checkRes env fields[3]! s.ghost spec? then errs := errs.push e
    else if !isHand then
      errs := errs.push "res is not checked: no specification of the ghost's fields"
  -- the rest of GooseAsm that the statement depends on, if anything
  let code := (prog?.map (·.fn)).toList ++ s.callees.toList
  let known : List Name := [thm, s.code, s.contract, s.ghost, (getStructureCtor env s.ghost).name] ++
    code ++ (getStructureFields env s.ghost).toList.map (s.ghost ++ ·)
  out := out ++ (← alsoOfGooseAsm env thm known code)
  return (out, errs)

def main : MetaM Unit := do
  let env ← getEnv
  let (thms, discoverErrs) ← discover
  let mut out := #[
    "# What goose-lean's assembly theorems claim, as Lean elaborates them: every *_meets_code",
    "# theorem of GooseAsm with its type, its contract, its code and its specification, and the",
    "# convention they are stated in. Written by ./statements.sh (Statements.lean) after lake build;",
    "# CI fails when it differs from the theorems. A change here is a change of what is proved:",
    "# review it, and commit it with the change that made it.",
    ""]
  out := out ++ (← depLines)
  out := out ++ #["", s!"theorems: {thms.size}"] ++ thms.map (s!"  {·}")
  out := out ++ #["", "== The convention: X86WP's Contract.Meets and the System V conditions it is made of", ""]
  for n in convention do
    out := out ++ (← if byEquations.contains n then printEqns n else printConst env n) ++ #[""]
  out := out ++ #["== The panic routines an ends may name, each for the abort of hiss's it stands for", ""]
  for r in panicRoutines do
    out := out ++ #[s!"{r.label}: {r.abort}", s!"  {r.what}", ""]
  out := out ++ (← printConst env ``Hiss.Res) ++ #[""]
  -- each theorem's code and entry, for the callees' placements
  let mut codes : Std.HashMap Name (Name × Option String) := {}
  for thm in thms do
    let some ci := env.find? thm | continue
    if let .ok (sh, _) ← checkShape env thm ci then
      if moduleOf env sh.code == moduleOf env thm then codes := codes.insert sh.code (thm, sh.label)
  let mut errs := discoverErrs
  for thm in thms do
    -- an error that stops the reading of one theorem is that theorem's failure, and the file is written
    let (lines, es) ← try auditTheorem codes thm catch e => do
      pure (#[s!"== theorem {thm}", "", "  (its reading stopped: see the checks)"],
        #[s!"the audit could not read it: {← e.toMessageData.toString}"])
    out := out ++ lines ++ #[""]
    errs := errs ++ es.map (s!"{thm}: {·}")
  out := out.push "== Checks"
  if errs.isEmpty then out := out.push "all passed"
  else out := out ++ errs.map (s!"FAILED: {·}")
  let path := (← IO.getEnv "STATEMENTS_OUT").getD "statements.txt"
  IO.FS.writeFile path (String.intercalate "\n" out.toList ++ "\n")
  unless errs.isEmpty do
    throwError "statement audit: {errs.size} check(s) failed:\n{String.intercalate "\n" errs.toList}"

end Statements

run_meta Statements.main
