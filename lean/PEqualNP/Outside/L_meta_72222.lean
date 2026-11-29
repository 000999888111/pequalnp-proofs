import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72222

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩
    ],
    output := 24 }

end PEqualNP.Outside.L_meta_72222

theorem PEqualNP.Outside.L_meta_72222 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658246 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72222.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_72222.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
