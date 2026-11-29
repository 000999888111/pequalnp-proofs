import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64944 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332899 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [0, 11]⟩,
      ⟨.and, [6, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [4, 9]⟩,
      ⟨.or, [5, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, C]
  · intro j hj i hi
    change j < 11 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C] at hi ⊢ <;> omega
  · decide +kernel
  · dsimp [C]
    decide +kernel
