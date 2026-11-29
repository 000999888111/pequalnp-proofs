import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41803714667 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [22, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [24, 14]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [31, 29]⟩, ⟨.or, [32, 30]⟩], 33⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
