import X86WP.Loop.Tactic
import Lean

/-!
# `xgen`: a `wpS` goal's computed registers as variables

X86WP's `xstep` normalises the whole goal after every step, so a straight run of many instructions
over the same registers (ChaCha20's double round: a hundred 32-bit `add`, `xor` and `rol` over sixteen
words) makes every step slower than the last, as the registers' terms grow. `xstep n` steps `n`
directives (a label counts as one); between two runs,

```
xgen p
```

replaces the value of every register of the goal's state that the code computed (a `BitVec.setWidth`
application: X86WP writes a 32-bit result zero-extended) by a fresh variable `p_<reg>`, everywhere in
the goal, with its equation `hp_<reg> : <value> = p_<reg>` as a hypothesis (`MVarId.generalize`). The
next run then steps over small terms, and the equations say what each variable is, from which a proof
derives a smaller fact (the variable's low half as hiss's word) and clears them. Registers the code has
not written (still a projection of the entry state) and `rsp` are left as they are.
-/

open Lean Elab Tactic Meta

namespace GooseAsm.Gen

/-- The registers of Kraken's `Reg64s`, in the order of its fields. -/
def regNames : Array String :=
  #["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15"]

elab "xgen " p:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86WP.wpS do throwError "xgen: not a wpS goal"
  let st ← whnfR ty.getAppArgs[ty.getAppNumArgs - 2]!
  unless st.isAppOfArity ``Kraken.X64.MachineData.mk 5 do throwError "xgen: the state is not a record"
  let regs ← whnfR st.getAppArgs[0]!
  let fields := regs.getAppArgs
  unless fields.size == 16 do throwError "xgen: the registers are not a record of 16 ({fields.size})"
  let mut gas : Array GeneralizeArg := #[]
  for j in [0:16] do
    let f ← whnfR fields[j]!
    let some e := (if f.isAppOfArity ``UInt64.ofBitVec 1 then some f.appArg! else none) | continue
    unless e.isAppOf ``BitVec.setWidth do continue
    let n := p.getId.toString ++ "_" ++ regNames[j]!
    gas := gas.push { expr := e, xName? := some (Name.mkSimple n), hName? := some (Name.mkSimple ("h" ++ n)) }
  if gas.isEmpty then return
  let (_, g') ← g.generalize gas
  replaceMainGoal [g']

end GooseAsm.Gen
