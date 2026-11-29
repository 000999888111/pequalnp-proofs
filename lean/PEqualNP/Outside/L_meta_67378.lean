import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67378 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [19, 6]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [22, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [24, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
