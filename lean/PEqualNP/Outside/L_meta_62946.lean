import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62946

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [18, 15]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765792 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62946

theorem PEqualNP.Outside.L_meta_62946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765792 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62946.witness, PEqualNP.Outside.L_meta_62946.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62946.witness_represents⟩
