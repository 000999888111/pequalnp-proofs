import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66912 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21922616500 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [9, 22]⟩, ⟨.and, [8, 19]⟩, ⟨.and, [21, 24]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [25, 27]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [23, 29]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega
  · decide
  · decide +kernel
