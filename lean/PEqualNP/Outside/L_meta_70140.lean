import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70140 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790114 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2,3]⟩, ⟨.not, [10]⟩, ⟨.or, [10,1]⟩, ⟨.or, [10,4]⟩,
      ⟨.and, [11,6]⟩, ⟨.and, [12,5]⟩, ⟨.and, [13,8]⟩, ⟨.and, [1,7]⟩,
      ⟨.or, [14,15]⟩, ⟨.or, [16,17]⟩, ⟨.or, [18,19]⟩], 20⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, C]
