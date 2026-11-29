import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72290

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [24]⟩
    ],
    output := 25 }

end PEqualNP.Outside.L_meta_72290

theorem PEqualNP.Outside.L_meta_72290 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 16 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658510 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72290.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_72290.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
