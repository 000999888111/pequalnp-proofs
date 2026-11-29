import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64120

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [14, 0]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.and, [18, 16]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317351 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64120

theorem PEqualNP.Outside.L_meta_64120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317351 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64120.witness, PEqualNP.Outside.L_meta_64120.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64120.witness_represents⟩
