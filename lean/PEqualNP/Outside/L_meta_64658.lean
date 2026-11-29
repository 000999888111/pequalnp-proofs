import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64658

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The first two rows share the OR of columns zero and one.
-- The third and fourth rows have the same column set.
private def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64658

theorem PEqualNP.Outside.L_meta_64658 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299239 (5 * i.val + j.val)) C := by
  -- Finite-check pattern adapted from L_meta_63124.lean at 28e2b085f02444a473da8aa403e90e003c73d0ad.
  refine ⟨PEqualNP.Outside.L_meta_64658.circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_64658.circuit]
  · decide +kernel
  · decide +kernel
  · decide +kernel
