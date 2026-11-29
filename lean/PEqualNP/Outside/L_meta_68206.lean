import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68206
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.or,[0,12]⟩,⟨.or,[12,5]⟩,⟨.or,[12,3]⟩,⟨.or,[15,4]⟩,⟨.and,[7,14]⟩,⟨.and,[8,4]⟩,⟨.and,[9,2]⟩,⟨.and,[10,16]⟩,⟨.and,[11,13]⟩,⟨.or,[6,17]⟩,⟨.or,[22,18]⟩,⟨.or,[23,19]⟩,⟨.or,[24,20]⟩,⟨.or,[25,21]⟩], 26⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68206

theorem PEqualNP.Outside.L_meta_68206 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3578248417 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68206.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68206.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68206.isOK]
