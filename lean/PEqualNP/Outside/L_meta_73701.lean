import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73701

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_73701

open PEqualNP.Outside.L_meta_73701

theorem PEqualNP.Outside.L_meta_73701 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935211 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 14 at hj
    interval_cases j <;> decide
