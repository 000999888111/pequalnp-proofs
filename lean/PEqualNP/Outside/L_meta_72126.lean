import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72126

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_72126

open PEqualNP.Outside.L_meta_72126

theorem PEqualNP.Outside.L_meta_72126 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612007 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide
