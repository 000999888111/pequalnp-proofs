import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65140

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 19]⟩
    ],
    output := 20 }

end PEqualNP.Outside.L_meta_65140

theorem PEqualNP.Outside.L_meta_65140 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398694 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_65140.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_65140.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
