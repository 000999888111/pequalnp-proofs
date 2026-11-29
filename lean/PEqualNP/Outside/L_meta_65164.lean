import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65164

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [⟨.or, [6, 7]⟩,
       ⟨.and, [0, 10]⟩,
       ⟨.or, [6, 8]⟩,
       ⟨.and, [1, 12]⟩,
       ⟨.or, [2, 3]⟩,
       ⟨.or, [14, 4]⟩,
       ⟨.and, [15, 9]⟩,
       ⟨.or, [11, 13]⟩,
       ⟨.or, [17, 16]⟩,
       ⟨.or, [5, 18]⟩]
    output := 19 }

end PEqualNP.Outside.L_meta_65164

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_65164 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400615 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65164.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_65164.witness]
  · decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
