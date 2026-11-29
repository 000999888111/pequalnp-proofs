import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69889

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 17]⟩
    ],
    output := 18 }

end PEqualNP.Outside.L_meta_69889

theorem PEqualNP.Outside.L_meta_69889 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625251 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_69889.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_69889.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
