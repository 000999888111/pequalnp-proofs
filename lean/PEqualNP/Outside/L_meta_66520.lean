import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66520
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[11,6]⟩,⟨.or,[6,7]⟩,⟨.or,[13,8]⟩,⟨.or,[13,9]⟩,⟨.or,[7,8]⟩,⟨.or,[16,9]⟩,⟨.or,[12,8]⟩,⟨.or,[18,10]⟩,⟨.or,[14,9]⟩,⟨.or,[20,11]⟩,⟨.and,[0,12]⟩,⟨.and,[1,15]⟩,⟨.and,[2,21]⟩,⟨.and,[3,14]⟩,⟨.and,[4,17]⟩,⟨.and,[5,19]⟩,⟨.or,[22,23]⟩,⟨.or,[28,24]⟩,⟨.or,[29,25]⟩,⟨.or,[30,26]⟩,⟨.or,[31,27]⟩], 32⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_66520

theorem PEqualNP.Outside.L_meta_66520 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57145225953 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_66520.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_66520.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_66520.isOK]
