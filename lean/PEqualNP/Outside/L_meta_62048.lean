import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62048
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[8,11]⟩,⟨.or,[9,10]⟩,⟨.or,[8,13]⟩,⟨.or,[6,10]⟩,⟨.or,[7,15]⟩,⟨.or,[15,11]⟩,⟨.and,[0,13]⟩,⟨.and,[1,17]⟩,⟨.and,[2,14]⟩,⟨.and,[3,12]⟩,⟨.and,[4,16]⟩,⟨.and,[5,9]⟩,⟨.or,[18,19]⟩,⟨.or,[24,20]⟩,⟨.or,[25,21]⟩,⟨.or,[26,22]⟩,⟨.or,[27,23]⟩], 28⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_62048

theorem PEqualNP.Outside.L_meta_62048 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8918256728 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62048.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_62048.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_62048.isOK]
