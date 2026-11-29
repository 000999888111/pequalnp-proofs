import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68380
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[8,9]⟩,⟨.or,[9,10]⟩,⟨.or,[7,8]⟩,⟨.or,[10,11]⟩,⟨.or,[14,15]⟩,⟨.or,[9,16]⟩,⟨.or,[12,15]⟩,⟨.and,[0,16]⟩,⟨.and,[1,17]⟩,⟨.and,[2,18]⟩,⟨.and,[3,13]⟩,⟨.or,[4,5]⟩,⟨.and,[23,12]⟩,⟨.or,[19,20]⟩,⟨.or,[25,21]⟩,⟨.or,[26,22]⟩,⟨.or,[27,24]⟩], 28⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68380

theorem PEqualNP.Outside.L_meta_68380 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13092769718 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68380.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68380.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68380.isOK]
