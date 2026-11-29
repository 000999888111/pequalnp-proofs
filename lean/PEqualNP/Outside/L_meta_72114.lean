import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72114

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_72114

open PEqualNP.Outside.L_meta_72114

theorem PEqualNP.Outside.L_meta_72114 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609964 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 13 at hj
    interval_cases j <;> decide
