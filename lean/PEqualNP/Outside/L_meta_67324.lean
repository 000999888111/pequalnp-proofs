import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67324
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[6,8]⟩,⟨.or,[12,9]⟩,⟨.or,[13,10]⟩,⟨.or,[6,11]⟩,⟨.or,[9,15]⟩,⟨.or,[10,15]⟩,⟨.and,[0,16]⟩,⟨.and,[1,7]⟩,⟨.and,[2,8]⟩,⟨.and,[3,14]⟩,⟨.and,[4,17]⟩,⟨.or,[18,19]⟩,⟨.or,[23,20]⟩,⟨.or,[24,21]⟩,⟨.or,[25,22]⟩], 26⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_67324

theorem PEqualNP.Outside.L_meta_67324 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_67324.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_67324.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_67324.isOK]
