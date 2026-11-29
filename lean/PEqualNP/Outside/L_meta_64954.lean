import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64954 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332966 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [2, 19]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [15, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega
  · decide
  · decide +kernel
