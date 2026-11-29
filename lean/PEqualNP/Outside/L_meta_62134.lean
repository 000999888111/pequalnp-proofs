import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62134 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7929467303 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [26, 25]⟩], 27⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
