import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61864 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4328481 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 12]⟩,
    ⟨.and, [10, 7]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
