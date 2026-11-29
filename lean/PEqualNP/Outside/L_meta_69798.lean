import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69798

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩
    ],
    output := 20 }

end PEqualNP.Outside.L_meta_69798

theorem PEqualNP.Outside.L_meta_69798 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507042 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_69798.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_69798.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
