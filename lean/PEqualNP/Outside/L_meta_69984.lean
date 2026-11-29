import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69984

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩
    ],
    output := 19 }

end PEqualNP.Outside.L_meta_69984

theorem PEqualNP.Outside.L_meta_69984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670722 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_69984.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_69984.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
