import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64480

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288771 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64480

theorem PEqualNP.Outside.L_meta_64480 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288771 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64480.witness, PEqualNP.Outside.L_meta_64480.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64480.witness_represents⟩
