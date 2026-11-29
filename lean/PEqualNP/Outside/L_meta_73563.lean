import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73563

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_73563

open PEqualNP.Outside.L_meta_73563

theorem PEqualNP.Outside.L_meta_73563 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620328 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide
