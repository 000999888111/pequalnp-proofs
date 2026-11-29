import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65032
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[5,9]⟩,⟨.or,[7,8]⟩,⟨.or,[5,6]⟩,⟨.or,[12,7]⟩,⟨.or,[12,8]⟩,⟨.and,[0,13]⟩,⟨.and,[1,14]⟩,⟨.and,[2,11]⟩,⟨.or,[3,4]⟩,⟨.and,[18,10]⟩,⟨.or,[15,16]⟩,⟨.or,[20,17]⟩,⟨.or,[21,19]⟩], 22⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_65032

theorem PEqualNP.Outside.L_meta_65032 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18395495 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_65032.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_65032.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_65032.isOK]
