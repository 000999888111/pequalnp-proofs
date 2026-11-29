import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70083

open PEqualNP.CircuitLowerBounds

-- The three terms use rows 0 through 2 with columns 1 and 2,
-- rows 2 through 4 with column 0, and rows 3 and 4 with column 3.
private def circuit : Circuit where
  gates := [
    ⟨.or, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 5]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [18, 17]⟩]
  output := 19

private theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  have checked : ∀ j : Fin 10,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt circuit j.val).inputs,
        i < 10 + j.val := by decide +kernel
  intro j hj
  exact checked ⟨j, hj⟩

end PEqualNP.Outside.L_meta_70083

theorem PEqualNP.Outside.L_meta_70083 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739462 (5 * i.val + j.val)) C := by
  open PEqualNP.Outside.L_meta_70083 in
  refine ⟨circuit, ?_, readsBack, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
