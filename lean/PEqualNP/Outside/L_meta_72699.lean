import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72699 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560300 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[
      ⟨.or,  [0, 1]⟩,
      ⟨.or,  [10, 2]⟩,
      ⟨.or,  [7, 8]⟩,
      ⟨.and, [11, 12]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.or,  [3, 4]⟩,
      ⟨.or,  [5, 6]⟩,
      ⟨.or,  [17, 9]⟩,
      ⟨.and, [16, 18]⟩,
      ⟨.or,  [13, 14]⟩,
      ⟨.or,  [15, 19]⟩,
      ⟨.or,  [20, 21]⟩
    ], 22⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    change j < 13 at hj
    interval_cases j
    · change i ∈ [0, 1] at hi
      simp at hi
      omega
    · change i ∈ [10, 2] at hi
      simp at hi
      omega
    · change i ∈ [7, 8] at hi
      simp at hi
      omega
    · change i ∈ [11, 12] at hi
      simp at hi
      omega
    · change i ∈ [1, 5] at hi
      simp at hi
      omega
    · change i ∈ [2, 6] at hi
      simp at hi
      omega
    · change i ∈ [3, 4] at hi
      simp at hi
      omega
    · change i ∈ [5, 6] at hi
      simp at hi
      omega
    · change i ∈ [17, 9] at hi
      simp at hi
      omega
    · change i ∈ [16, 18] at hi
      simp at hi
      omega
    · change i ∈ [13, 14] at hi
      simp at hi
      omega
    · change i ∈ [15, 19] at hi
      simp at hi
      omega
    · change i ∈ [20, 21] at hi
      simp at hi
      omega
  · decide
  · decide
