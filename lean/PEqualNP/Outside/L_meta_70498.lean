import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70498 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩,
      ⟨.or, [2,3]⟩, ⟨.not, [13]⟩, ⟨.and, [14,7]⟩,
      ⟨.or, [0,1]⟩, ⟨.not, [16]⟩, ⟨.and, [17,8]⟩,
      ⟨.or, [12,15]⟩, ⟨.or, [19,18]⟩], 20⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, C]
