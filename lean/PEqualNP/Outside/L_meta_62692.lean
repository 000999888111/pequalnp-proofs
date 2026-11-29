import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62692

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_62692

open PEqualNP.Outside.L_meta_62692

theorem PEqualNP.Outside.L_meta_62692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673921 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 10 at hj
    interval_cases j <;> decide
