import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69872_aux

open PEqualNP.CircuitLowerBounds

/-- Ten gates for table `8621121` on the one-row-one-column inputs. -/
def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 18]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_69872_aux

open PEqualNP.Outside.L_meta_69872_aux PEqualNP.MetaComplexity PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_69872 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 8621121 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold Represents.Represents
    decide +kernel
