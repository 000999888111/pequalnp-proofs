import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66400 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62927110445 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [20, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [23, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [25, 12]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
