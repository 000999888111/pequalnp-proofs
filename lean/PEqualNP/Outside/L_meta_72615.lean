import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72615 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495842 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
