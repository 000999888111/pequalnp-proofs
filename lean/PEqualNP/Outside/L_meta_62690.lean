import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_62690

def witness : Circuit where
  gates :=
    [⟨.or, [2, 3]⟩,
     ⟨.or, [6, 7]⟩,
     ⟨.or, [1, 10]⟩,
     ⟨.and, [12, 11]⟩,
     ⟨.and, [10, 5]⟩,
     ⟨.or, [5, 8]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.or, [17, 16]⟩]
  output := 18

end PEqualNP.Outside.L_meta_62690

theorem PEqualNP.Outside.L_meta_62690 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673920 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62690.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62690.witness]
  · intro j hj
    change j < 9 at hj
    interval_cases j <;> norm_num [PEqualNP.MetaComplexity.NestedCover.gateAt, PEqualNP.Outside.L_meta_62690.witness]
  · decide
