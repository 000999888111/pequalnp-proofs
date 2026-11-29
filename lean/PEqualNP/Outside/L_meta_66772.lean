import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66772 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67970077234 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [26, 25]⟩], 27⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
