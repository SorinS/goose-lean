import Goose.BCE.Cert

/-!
# Reading a certificate file

The compiler's `--bce-cert FILE` writes one record per removed check
(docs/bce-certificates.md):

```
C <n> <kind> <file>:<line> <fn>   kind: index, cast, bound, slice, pop
T <base> <off>                    the obligation's terms, in the kind's order
P                                 a chain, one path per query, in the kind's order
Q                                 or a contradiction: a cycle of negative weight
E <l> <r> <w> <why>               an edge l ≤ r + w of the current path
U <reason>                        the compiler recorded no path
W <text>                          a warning about the run as a whole
# <text>                          a comment
```

A base is `0`, `v:<name>` (a variable), `l:<name>` (a length) or `t:<id>`
(a one-shot base, read as a variable). The parser only builds `Check`
values; whether one is accepted is `Check.ok`, whose soundness
(`Check.sound`) is proved in `Goose.BCE.Cert`. Nothing here is trusted
beyond reading the file as the compiler wrote it.
-/

namespace Goose.BCE

def parseBase (s : String) : Option Base :=
  if s == "0" then some .zero
  else if s.startsWith "l:" then some (.len (s.drop 2).toString)
  else if s.startsWith "v:" then some (.var (s.drop 2).toString)
  else if s.startsWith "t:" then some (.var s)
  else none

def parseWhy (s : String) : Why :=
  if s == "ax:len0" then .len0
  else if s == "ax:idx0" then .idx0
  else if s == "ax:idxb" then .idxb
  else if s == "ax:intrange" then .intrange
  else .src s

def parseKind : String → Option Kind
  | "index" => some .index
  | "cast" => some .cast
  | "bound" => some .bound
  | "slice" => some .slice
  | "pop" => some .pop
  | _ => none

/-- A record as read: where the check is, and its certificate or why there
is none. -/
structure Record where
  id : String
  kind : String
  loc : String
  fn : String
  check : Option Check
  /-- Set by a `U` line, or by a line the parser could not read. -/
  problem : Option String
  deriving Repr

/-- The state of a record being read: its terms and paths so far, newest
first. -/
structure Partial where
  id : String
  kind : String
  loc : String
  fn : String
  terms : List Term := []
  /-- Newest first, each path's edges newest first, and whether it is a
  contradiction. -/
  paths : List (Bool × List Edge) := []
  problem : Option String := none

def Partial.finish (p : Partial) : Record :=
  let check := match parseKind p.kind with
    | some k => some ⟨k, p.terms.reverse, (p.paths.map fun (q, es) =>
        if q then Path.contra es.reverse else Path.chain es.reverse).reverse⟩
    | none => none
  let problem := match p.problem, check with
    | some e, _ => some e
    | none, none => some s!"unknown kind {p.kind}"
    | none, some _ => none
  ⟨p.id, p.kind, p.loc, p.fn, check, problem⟩

structure File where
  records : List Record := []
  warnings : List String := []
  errors : List String := []

def words (s : String) : List String :=
  (s.splitOn " ").filter (· ≠ "")

/-- Read a certificate: records in file order. -/
def parseCert (text : String) : File := Id.run do
  let mut out : File := {}
  let mut cur : Option Partial := none
  let mut lineNo := 0
  for raw in text.splitOn "\n" do
    lineNo := lineNo + 1
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" || line.startsWith "bce-cert" then continue
    match words line with
    | "C" :: id :: kind :: loc :: rest =>
      if let some p := cur then out := { out with records := p.finish :: out.records }
      cur := some { id, kind, loc, fn := " ".intercalate rest }
    | "W" :: rest => out := { out with warnings := " ".intercalate rest :: out.warnings }
    | ws =>
      match cur with
      | none => out := { out with errors := s!"line {lineNo}: outside a record" :: out.errors }
      | some p =>
        let p' : Partial := match ws with
          | ["T", b, off] =>
            match parseBase b, off.toInt? with
            | some b, some off => { p with terms := ⟨b, off⟩ :: p.terms }
            | _, _ => { p with problem := some s!"line {lineNo}: bad term" }
          | ["P"] => { p with paths := (false, []) :: p.paths }
          | ["Q"] => { p with paths := (true, []) :: p.paths }
          | ["E", l, r, w, why] =>
            match parseBase l, parseBase r, w.toInt?, p.paths with
            | some l, some r, some w, (q, path) :: paths =>
              { p with paths := (q, ⟨l, r, w, parseWhy why⟩ :: path) :: paths }
            | _, _, _, _ => { p with problem := some s!"line {lineNo}: bad edge" }
          | "U" :: reason => { p with problem := some s!"unexplained: {" ".intercalate reason}" }
          | _ => { p with problem := some s!"line {lineNo}: unreadable" }
        cur := some p'
  if let some p := cur then out := { out with records := p.finish :: out.records }
  return { out with records := out.records.reverse, warnings := out.warnings.reverse,
                    errors := out.errors.reverse }

/-- The class of a premise, for the report: the fact's source kind (`for`,
`cond`, `check`, …) or the axiom's name (`ax:lenmax`, …). -/
def Why.cls : Why → String
  | .len0 => "ax:len0"
  | .idx0 => "ax:idx0"
  | .idxb => "ax:idxb"
  | .intrange => "ax:intrange"
  | .src s => ((s.splitOn "@").headD s)

end Goose.BCE
