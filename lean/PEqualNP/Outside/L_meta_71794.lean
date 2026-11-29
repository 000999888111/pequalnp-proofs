import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71794

open PEqualNP.CircuitLowerBounds

-- The row 3 or 4 gate serves column 4 and, after negation, columns 2 and 3.
-- Column 1 uses rows 2 and 4, and column 0 is accepted on every row.
private def circuit : Circuit where
  gates := [
    ⟨.or, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 18]⟩]
  output := 19

private theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  have checked : ∀ j : Fin 10,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt circuit j.val).inputs,
        i < 10 + j.val := by decide +kernel
  intro j hj
  exact checked ⟨j, hj⟩

end PEqualNP.Outside.L_meta_71794

theorem PEqualNP.Outside.L_meta_71794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495789 (5 * i.val + j.val)) C := by
  open PEqualNP.Outside.L_meta_71794 in
  refine ⟨circuit, ?_, readsBack, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
