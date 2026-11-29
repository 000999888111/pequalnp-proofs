import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65634

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_65634

open PEqualNP.Outside.L_meta_65634

theorem PEqualNP.Outside.L_meta_65634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361511 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide
