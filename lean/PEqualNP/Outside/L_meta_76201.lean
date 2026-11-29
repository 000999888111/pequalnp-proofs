import PEqualNP.Defs

-- The layout of this file follows the merged file PEqualNP.Outside.L_meta_61612 (credit to its
-- author). Wires 0 to 5 are the rows, wires 6 to 11 the columns. The circuit is an OR of six
-- rectangles: rows 2, 5 by columns 0, 1, 4; rows 0 to 4 by column 5; rows 4, 5 by columns 2, 4;
-- rows 2, 4 by column 3; row 3 by columns 0, 4; row 0 by column 1.

namespace PEqualNP.Outside.L_meta_76201

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 11]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [15, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩, ⟨GateOp.or, [30, 26]⟩],
    31⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25715783714 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_76201

theorem PEqualNP.Outside.L_meta_76201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25715783714 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76201.witness, PEqualNP.Outside.L_meta_76201.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_76201.witness_represents⟩
