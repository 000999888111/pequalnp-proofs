import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71734

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 22]⟩
    ],
    output := 23 }

end PEqualNP.Outside.L_meta_71734

theorem PEqualNP.Outside.L_meta_71734 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 14 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495458 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_71734.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_71734.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
