import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70334

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩
    ],
    output := 18 }

end PEqualNP.Outside.L_meta_70334

theorem PEqualNP.Outside.L_meta_70334 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15795233 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_70334.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_70334.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
