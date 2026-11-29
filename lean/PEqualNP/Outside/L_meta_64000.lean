import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64000

theorem PEqualNP.Outside.L_meta_64000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17271841 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64000.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_64000.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
