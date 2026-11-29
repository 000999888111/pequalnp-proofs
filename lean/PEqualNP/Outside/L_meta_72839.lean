import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72839

open PEqualNP.CircuitLowerBounds

private def witness : Circuit where
  gates := [
    ⟨.or, [5, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [24, 21]⟩]
  output := 25

end PEqualNP.Outside.L_meta_72839

theorem PEqualNP.Outside.L_meta_72839 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607782 (5 * i.val + j.val)) C) := by
  refine ⟨L_meta_72839.witness, ?_, ?_, by decide, ?_⟩
  · simp [MetaComplexity.Monotone2, L_meta_72839.witness]
  · intro j hj
    have checked : ∀ k : Fin 16, ∀ i ∈
        (MetaComplexity.NestedCover.gateAt L_meta_72839.witness k.val).inputs,
        i < 10 + k.val := by decide
    exact checked ⟨j, hj⟩
  · decide
