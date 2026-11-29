import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72088

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩
    ],
    output := 25 }

end PEqualNP.Outside.L_meta_72088

theorem PEqualNP.Outside.L_meta_72088 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 16 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609892 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72088.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_72088.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
