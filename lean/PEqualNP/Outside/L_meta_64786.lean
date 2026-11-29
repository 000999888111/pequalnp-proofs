import PEqualNP.Defs

/-! The layout of this file follows the merged file PEqualNP.Outside.L_meta_61612 (credit to its
author). Wires 0 to 4 are the rows, wires 5 to 9 the columns. The circuit covers columns 1 and 2
on rows 0, 1, 3; columns 0 and 3 on rows 2, 3; column 0 on row 1; columns 0 and 4 on row 4. -/

namespace PEqualNP.Outside.L_meta_64786

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [18, 4]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [17, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326758 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64786

theorem PEqualNP.Outside.L_meta_64786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326758 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64786.witness, PEqualNP.Outside.L_meta_64786.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64786.witness_represents⟩
