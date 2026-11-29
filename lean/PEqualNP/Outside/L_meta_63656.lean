import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63656

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 20]⟩
    ],
    output := 21 }

end PEqualNP.Outside.L_meta_63656

theorem PEqualNP.Outside.L_meta_63656 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133348 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_63656.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_63656.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
