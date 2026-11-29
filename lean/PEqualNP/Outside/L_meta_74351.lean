import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74351
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[5,6]⟩,⟨.or,[10,7]⟩,⟨.or,[5,7]⟩,⟨.and,[0,10]⟩,⟨.and,[1,12]⟩,⟨.or,[2,3]⟩,⟨.and,[15,11]⟩,⟨.or,[13,14]⟩,⟨.or,[17,16]⟩,⟨.or,[18,4]⟩], 19⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_74351

theorem PEqualNP.Outside.L_meta_74351 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74351.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_74351.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_74351.isOK]
