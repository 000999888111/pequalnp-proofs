import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73527

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩
    ],
    output := 23 }

end PEqualNP.Outside.L_meta_73527

theorem PEqualNP.Outside.L_meta_73527 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 14 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620260 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_73527.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_73527.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
