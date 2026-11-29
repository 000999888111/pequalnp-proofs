import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65282

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 22]⟩
    ],
    output := 23 }

end PEqualNP.Outside.L_meta_65282

theorem PEqualNP.Outside.L_meta_65282 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 14 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447015 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_65282.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_65282.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
