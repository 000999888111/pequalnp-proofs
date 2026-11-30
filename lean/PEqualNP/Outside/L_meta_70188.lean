import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70188_aux

open PEqualNP.CircuitLowerBounds

/-- Fourteen gates for table `11770019` on the one-row-one-column inputs. -/
def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [4, 18]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩
  ], 23⟩

end PEqualNP.Outside.L_meta_70188_aux

open PEqualNP.Outside.L_meta_70188_aux PEqualNP.MetaComplexity PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_70188 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 11770019 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold Represents.Represents
    decide +kernel
