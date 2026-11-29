import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69819

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
     ⟨.or, [1, 10]⟩,
     ⟨.or, [0, 11]⟩,
     ⟨.or, [2, 10]⟩,
     ⟨.and, [5, 12]⟩,
     ⟨.and, [6, 11]⟩,
     ⟨.and, [7, 13]⟩,
     ⟨.or, [14, 15]⟩,
     ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_69819

theorem PEqualNP.Outside.L_meta_69819 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573601 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_69819.witness, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.Outside.L_meta_69819.witness, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
