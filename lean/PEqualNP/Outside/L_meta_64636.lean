import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64636

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64636

open PEqualNP.Outside.L_meta_64636 in
theorem PEqualNP.Outside.L_meta_64636 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299073 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have small : j < 11 := hj
    interval_cases j <;> decide
