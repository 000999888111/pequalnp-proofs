import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67904

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 32]⟩
    ],
    output := 33 }

end PEqualNP.Outside.L_meta_67904

theorem PEqualNP.Outside.L_meta_67904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 22 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38547847391 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_67904.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_67904.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
