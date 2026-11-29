import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70401_aux

open PEqualNP.CircuitLowerBounds

/-- Twelve gates for table `15996003` on the one-row-one-column inputs. -/
def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [16, 8]⟩,
    ⟨.and, [4, 17]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [19, 20]⟩
  ], 21⟩

end PEqualNP.Outside.L_meta_70401_aux

open PEqualNP.Outside.L_meta_70401_aux PEqualNP.MetaComplexity PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_70401 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 15996003 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold Represents.Represents
    decide +kernel
