import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68826
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[0,2]⟩,⟨.or,[1,3]⟩,⟨.or,[13,4]⟩,⟨.or,[3,5]⟩,⟨.or,[0,15]⟩,⟨.or,[2,15]⟩,⟨.and,[6,12]⟩,⟨.and,[7,14]⟩,⟨.or,[8,11]⟩,⟨.and,[20,17]⟩,⟨.and,[9,16]⟩,⟨.or,[18,19]⟩,⟨.or,[23,21]⟩,⟨.or,[24,22]⟩,⟨.or,[25,10]⟩], 26⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68826

theorem PEqualNP.Outside.L_meta_68826 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64742970521 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68826.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68826.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68826.isOK]
