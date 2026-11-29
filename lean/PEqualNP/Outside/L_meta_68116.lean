import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68116
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[3,4]⟩,⟨.or,[0,4]⟩,⟨.or,[13,5]⟩,⟨.or,[1,4]⟩,⟨.or,[2,15]⟩,⟨.or,[15,5]⟩,⟨.or,[6,11]⟩,⟨.and,[18,12]⟩,⟨.and,[7,14]⟩,⟨.and,[8,16]⟩,⟨.and,[9,17]⟩,⟨.and,[10,2]⟩,⟨.or,[19,20]⟩,⟨.or,[24,21]⟩,⟨.or,[25,22]⟩,⟨.or,[26,23]⟩], 27⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68116

theorem PEqualNP.Outside.L_meta_68116 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11534680834 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68116.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68116.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68116.isOK]
