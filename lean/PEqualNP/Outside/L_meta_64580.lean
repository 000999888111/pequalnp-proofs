import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64580

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294979 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64580

theorem PEqualNP.Outside.L_meta_64580 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294979 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64580.witness, PEqualNP.Outside.L_meta_64580.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64580.witness_represents⟩
