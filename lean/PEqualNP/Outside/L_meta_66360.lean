import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66360 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42858658677 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 11]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [22, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [24, 16]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
