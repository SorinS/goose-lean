import Goose.Core.Syntax
import Goose.Core.Semantics
import Goose.Core.Typing
import Goose.Core.Soundness
import Goose.Core.Erasure
import Goose.Examples
import Goose.FixedWidth
import Goose.BCE.Cert
import Goose.BCE.Parse
import Goose.BCE.Examples
import Goose.Noalias.Model
import Goose.Noalias.Restrict
import Goose.Noalias.Examples

/-!
# goose-lean

The Lean 4 development for Goose's refinement types: the core calculus λG,
its type soundness and erasure theorems, worked examples, and the checker
for the compiler's bounds-check certificates. See README.md.
-/
