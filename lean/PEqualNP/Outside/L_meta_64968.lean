import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64968

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [6, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [19, 15]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333123 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64968

theorem PEqualNP.Outside.L_meta_64968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333123 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64968.witness, PEqualNP.Outside.L_meta_64968.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64968.witness_represents⟩
