import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18197735 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega
  · decide
  · decide +kernel
