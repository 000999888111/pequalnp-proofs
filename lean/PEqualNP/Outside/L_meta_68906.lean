import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68906

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 30]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [26, 31]⟩
    ],
    output := 32 }

end PEqualNP.Outside.L_meta_68906

theorem PEqualNP.Outside.L_meta_68906 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 21 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10668567954 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68906.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_68906.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
