import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64300

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162885 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64300

theorem PEqualNP.Outside.L_meta_64300 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162885 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64300.witness, PEqualNP.Outside.L_meta_64300.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64300.witness_represents⟩
