import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70091_aux

open PEqualNP.CircuitLowerBounds

/-- Ten gates for table `9740513` on the one-row-one-column inputs. -/
def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [18, 17]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_70091_aux

open PEqualNP.Outside.L_meta_70091_aux PEqualNP.MetaComplexity PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_70091 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 9740513 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold Represents.Represents
    decide +kernel
