import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68152 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 849754102 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [9, 20]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [10, 22]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [15, 24]⟩, ⟨.and, [25, 19]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 29]⟩], 30⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
