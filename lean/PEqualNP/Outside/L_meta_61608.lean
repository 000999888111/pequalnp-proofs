import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61608

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [5, 14]⟩], 15⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3245089 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61608

theorem PEqualNP.Outside.L_meta_61608 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3245089 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61608.witness, PEqualNP.Outside.L_meta_61608.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61608.witness_represents⟩
