import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66412

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [26, 29]⟩
    ],
    output := 30 }

end PEqualNP.Outside.L_meta_66412

theorem PEqualNP.Outside.L_meta_66412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 19 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59042822153 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_66412.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_66412.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
