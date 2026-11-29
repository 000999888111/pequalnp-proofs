import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63986

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17183079 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63986

theorem PEqualNP.Outside.L_meta_63986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17183079 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63986.witness, PEqualNP.Outside.L_meta_63986.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63986.witness_represents⟩
