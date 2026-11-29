import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62016
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[5,3]⟩,⟨.or,[5,0]⟩,⟨.or,[14,4]⟩,⟨.or,[14,1]⟩,⟨.or,[16,2]⟩,⟨.or,[12,2]⟩,⟨.or,[18,5]⟩,⟨.or,[18,1]⟩,⟨.or,[20,4]⟩,⟨.and,[6,13]⟩,⟨.and,[7,12]⟩,⟨.and,[8,15]⟩,⟨.and,[9,21]⟩,⟨.and,[10,17]⟩,⟨.and,[11,19]⟩,⟨.or,[22,23]⟩,⟨.or,[28,24]⟩,⟨.or,[29,25]⟩,⟨.or,[30,26]⟩,⟨.or,[31,27]⟩], 32⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_62016

theorem PEqualNP.Outside.L_meta_62016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57121146430 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62016.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_62016.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_62016.isOK]
