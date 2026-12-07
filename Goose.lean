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
import Goose.Ref.Syntax
import Goose.Ref.Semantics
import Goose.Ref.Typing
import Goose.Ref.Rename
import Goose.Ref.State
import Goose.Ref.Preserve
import Goose.Ref.Write
import Goose.Ref.Call
import Goose.Ref.Soundness
import Goose.Ref.Erasure
import Goose.Ref.Noalias
import Goose.Ref.Cert
import Goose.Ref.Examples

/-!
# goose-lean

The Lean 4 development for Goose's refinement types: the core calculus λG,
its type soundness and erasure theorems, worked examples, and the checker
for the compiler's bounds-check certificates. See README.md.
-/
