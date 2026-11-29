import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65070

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 22]⟩
    ],
    output := 23 }

end PEqualNP.Outside.L_meta_65070

theorem PEqualNP.Outside.L_meta_65070 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 14 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397543 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_65070.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_65070.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
