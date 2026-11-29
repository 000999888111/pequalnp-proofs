import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62002 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31859715976 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [1, 19]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [20, 18]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [26, 25]⟩], 27⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
