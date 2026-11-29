import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66296 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25124435001 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [18, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.or, [26, 7]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [19, 21]⟩, ⟨.and, [23, 27]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [31, 30]⟩], 32⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
