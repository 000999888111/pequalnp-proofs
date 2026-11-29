import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62886

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩
    ],
    output := 22 }

end PEqualNP.Outside.L_meta_62886

theorem PEqualNP.Outside.L_meta_62886 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788003 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62886.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_62886.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
