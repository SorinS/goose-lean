import Goose.BCE.Parse

/-!
# bcecheck: check a goose bounds-check certificate

```
lake build bcecheck
.lake/build/bin/bcecheck cert.txt [-v]
```

Reads the file `goose --bce-cert` wrote and runs `Check.ok` on every record.
It reports, per kind, how many removals it accepted (their derivation is
valid: `Check.sound`), rejected, and found unexplained (the compiler
recorded no derivation), and which premises the accepted ones rest on: the
ones λG discharges itself (`0 ≤ len`) and, by class, the ones it takes
from the compiler. λG also discharges an integer type's range
(`ax:intrange`, `ax:idx0`) and an index type's bound (`ax:idxb`) given the
variable's type, but a certificate does not carry types and `bcecheck`
checks with an empty context, so here those count as premises. With `-v` it lists every record. Exit code 1 if any
record is rejected or unreadable.
-/

open Goose.BCE

def bump (m : List (String × Nat)) (k : String) (n : Nat := 1) : List (String × Nat) :=
  if m.any (·.1 == k) then m.map fun (k', c) => if k' == k then (k', c + n) else (k', c)
  else m ++ [(k, n)]

def main (args : List String) : IO UInt32 := do
  let verbose := args.contains "-v"
  let files := args.filter (· ≠ "-v")
  let some path := files.head? | do
    IO.eprintln "usage: bcecheck cert.txt [-v]"
    return 2
  let text ← IO.FS.readFile path
  let f := parseCert text
  let mut accepted : List (String × Nat) := []
  let mut rejected : List (String × Nat) := []
  let mut unexplained : List (String × Nat) := []
  let mut premises : List (String × Nat) := []
  let mut selfok := 0
  let mut contra := 0
  let mut bad := 0
  for r in f.records do
    match r.check, r.problem with
    | some c, none =>
      if c.ok then
        accepted := bump accepted r.kind
        if c.paths.any (fun | .contra _ => true | _ => false) then
          contra := contra + 1
        for e in c.paths.flatMap Path.edges do
          if e.selfOK [] then selfok := selfok + 1
          else premises := bump premises e.why.cls
        if verbose then IO.println s!"accepted {r.kind} {r.loc} {r.fn}"
      else
        rejected := bump rejected r.kind
        bad := bad + 1
        IO.println s!"REJECTED {r.kind} {r.loc} {r.fn} (record {r.id})"
    | _, some p =>
      if p.startsWith "unexplained" then
        unexplained := bump unexplained r.kind
        if verbose then IO.println s!"unexplained {r.kind} {r.loc} {r.fn}: {p}"
      else
        rejected := bump rejected r.kind
        bad := bad + 1
        IO.println s!"UNREADABLE {r.kind} {r.loc} (record {r.id}): {p}"
    | none, none =>
      bad := bad + 1
      IO.println s!"UNREADABLE {r.kind} {r.loc} (record {r.id})"
  for e in f.errors do
    bad := bad + 1
    IO.println s!"UNREADABLE {e}"
  for w in f.warnings do IO.println s!"warning: {w}"
  let total (m : List (String × Nat)) := m.foldl (fun a p => a + p.2) 0
  let fmt (m : List (String × Nat)) :=
    if m.isEmpty then "0" else
      s!"{total m} (" ++ ", ".intercalate (m.map fun (k, n) => s!"{k} {n}") ++ ")"
  IO.println s!"{path}: {f.records.length} records"
  IO.println s!"  accepted:    {fmt accepted}"
  IO.println s!"  rejected:    {fmt rejected}"
  IO.println s!"  unexplained: {fmt unexplained}"
  IO.println s!"  accepted as unreachable (contradictory premises): {contra}"
  IO.println s!"  edges discharged in λG (0 ≤ len): {selfok}"
  IO.println s!"  premises from the compiler: {fmt premises}"
  return if bad > 0 then 1 else 0
