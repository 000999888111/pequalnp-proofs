import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67328
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[6,7]⟩,⟨.or,[12,10]⟩,⟨.or,[6,10]⟩,⟨.or,[14,9]⟩,⟨.or,[12,11]⟩,⟨.or,[7,8]⟩,⟨.or,[17,10]⟩,⟨.or,[18,11]⟩,⟨.or,[8,9]⟩,⟨.or,[20,10]⟩,⟨.or,[21,11]⟩,⟨.or,[13,20]⟩,⟨.and,[0,16]⟩,⟨.and,[1,15]⟩,⟨.and,[2,23]⟩,⟨.and,[3,13]⟩,⟨.and,[4,22]⟩,⟨.and,[5,19]⟩,⟨.or,[24,25]⟩,⟨.or,[30,26]⟩,⟨.or,[31,27]⟩,⟨.or,[32,28]⟩,⟨.or,[33,29]⟩], 34⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_67328

theorem PEqualNP.Outside.L_meta_67328 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58993800803 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_67328.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_67328.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_67328.isOK]
