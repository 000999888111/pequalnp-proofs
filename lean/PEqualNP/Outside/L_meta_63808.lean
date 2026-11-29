import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63808

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [⟨.or, [2, 3]⟩,
       ⟨.or, [10, 4]⟩,
       ⟨.or, [0, 11]⟩,
       ⟨.or, [1, 11]⟩,
       ⟨.and, [12, 7]⟩,
       ⟨.and, [13, 8]⟩,
       ⟨.or, [5, 6]⟩,
       ⟨.or, [14, 15]⟩,
       ⟨.or, [16, 17]⟩]
    output := 18 }

end PEqualNP.Outside.L_meta_63808

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_63808 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235879 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_63808.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_63808.witness]
  · decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
