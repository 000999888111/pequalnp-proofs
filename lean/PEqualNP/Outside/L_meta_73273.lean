import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73273

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩
    ],
    output := 26 }

end PEqualNP.Outside.L_meta_73273

theorem PEqualNP.Outside.L_meta_73273 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 17 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776737 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_73273.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_73273.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
