import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68620
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[11,9]⟩,⟨.or,[7,8]⟩,⟨.or,[13,9]⟩,⟨.or,[12,8]⟩,⟨.or,[6,8]⟩,⟨.or,[16,9]⟩,⟨.or,[17,10]⟩,⟨.or,[12,7]⟩,⟨.or,[19,10]⟩,⟨.or,[16,7]⟩,⟨.or,[21,10]⟩,⟨.or,[22,11]⟩,⟨.and,[0,12]⟩,⟨.and,[1,18]⟩,⟨.and,[2,14]⟩,⟨.and,[3,20]⟩,⟨.and,[4,23]⟩,⟨.and,[5,15]⟩,⟨.or,[24,25]⟩,⟨.or,[30,26]⟩,⟨.or,[31,27]⟩,⟨.or,[32,28]⟩,⟨.or,[33,29]⟩], 34⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68620

theorem PEqualNP.Outside.L_meta_68620 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182650728 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68620.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68620.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68620.isOK]
