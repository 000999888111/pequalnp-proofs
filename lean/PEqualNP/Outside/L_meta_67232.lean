import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_67232 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64200970722 (6 * i.val + j.val)) C) := by

  let C : Circuit :=
    ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [14, 11]⟩,
      ⟨.or, [15, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [17, 10]⟩,
      ⟨.and, [0, 17]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 15]⟩,
      ⟨.and, [4, 19]⟩, ⟨.and, [5, 16]⟩,
      ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩,
      ⟨.or, [29, 25]⟩], 30⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [Monotone2, C]
  · intro j hj
    change j < 19 at hj
    interval_cases j <;> decide
  · decide
  · decide
