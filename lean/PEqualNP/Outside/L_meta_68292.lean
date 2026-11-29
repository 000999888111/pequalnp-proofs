import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68292 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23425510349 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 21]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [24, 28]⟩, ⟨.and, [19, 25]⟩, ⟨.or, [3, 27]⟩, ⟨.and, [29, 31]⟩, ⟨.or, [30, 32]⟩, ⟨.or, [13, 33]⟩], 34⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega
  · decide
  · decide +kernel
