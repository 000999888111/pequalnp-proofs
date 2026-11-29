import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64982
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[5,9]⟩,⟨.or,[6,7]⟩,⟨.or,[5,11]⟩,⟨.or,[12,8]⟩,⟨.and,[0,11]⟩,⟨.or,[1,2]⟩,⟨.or,[15,3]⟩,⟨.and,[16,13]⟩,⟨.and,[4,10]⟩,⟨.or,[14,17]⟩,⟨.or,[19,18]⟩], 20⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_64982

theorem PEqualNP.Outside.L_meta_64982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333158 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_64982.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_64982.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_64982.isOK]
