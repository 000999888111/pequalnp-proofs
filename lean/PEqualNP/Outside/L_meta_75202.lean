import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75202
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[5,7]⟩,⟨.or,[6,10]⟩,⟨.or,[11,8]⟩,⟨.or,[5,6]⟩,⟨.or,[13,9]⟩,⟨.or,[0,1]⟩,⟨.and,[15,10]⟩,⟨.and,[2,12]⟩,⟨.and,[3,14]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩,⟨.or,[20,4]⟩], 21⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | .not => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_75202

theorem PEqualNP.Outside.L_meta_75202 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_75202.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_75202.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_75202.isOK]
