import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76045

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 10]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 17]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 19]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.and, [12, 23]⟩,
    ⟨.and, [15, 22]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [20, 26]⟩,
    ⟨.or, [16, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_76045

open PEqualNP.Outside.L_meta_76045

theorem PEqualNP.Outside.L_meta_76045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19030517271 (6 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 17 at hj
    interval_cases j <;> decide
