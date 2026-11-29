import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65738

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [⟨.or, [6, 7]⟩,
       ⟨.and, [0, 10]⟩,
       ⟨.or, [1, 2]⟩,
       ⟨.or, [12, 3]⟩,
       ⟨.or, [7, 8]⟩,
       ⟨.and, [13, 14]⟩,
       ⟨.or, [6, 9]⟩,
       ⟨.and, [4, 16]⟩,
       ⟨.or, [11, 15]⟩,
       ⟨.or, [18, 17]⟩,
       ⟨.or, [5, 19]⟩]
    output := 20 }

end PEqualNP.Outside.L_meta_65738

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_65738 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362663 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65738.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_65738.witness]
  · decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
