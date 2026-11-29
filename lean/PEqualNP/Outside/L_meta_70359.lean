import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70359

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 20]⟩
    ],
    output := 21 }

end PEqualNP.Outside.L_meta_70359

theorem PEqualNP.Outside.L_meta_70359 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895650 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_70359.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_70359.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
