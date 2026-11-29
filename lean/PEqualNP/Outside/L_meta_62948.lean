import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62948

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [14, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_62948

open PEqualNP.Outside.L_meta_62948

theorem PEqualNP.Outside.L_meta_62948 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765793 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
