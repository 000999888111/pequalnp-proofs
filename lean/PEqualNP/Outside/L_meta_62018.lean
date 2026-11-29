import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62018
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[6,11]⟩,⟨.or,[8,11]⟩,⟨.or,[9,12]⟩,⟨.or,[6,7]⟩,⟨.or,[8,10]⟩,⟨.or,[16,14]⟩,⟨.or,[15,16]⟩,⟨.and,[0,17]⟩,⟨.and,[1,8]⟩,⟨.and,[2,18]⟩,⟨.or,[3,5]⟩,⟨.and,[22,13]⟩,⟨.and,[4,12]⟩,⟨.or,[19,20]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩,⟨.or,[27,24]⟩], 28⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_62018

theorem PEqualNP.Outside.L_meta_62018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39217885501 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62018.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_62018.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_62018.isOK]
