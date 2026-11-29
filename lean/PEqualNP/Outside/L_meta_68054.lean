import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68054 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58297551372 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [21, 2]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have key : ∀ j < 16, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt ⟨[⟨.or, [3, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [21, 2]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩ j).inputs, i < 12 + j := by
      decide
    exact key j hj i hi
