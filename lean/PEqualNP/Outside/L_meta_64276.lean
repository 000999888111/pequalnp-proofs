import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160867 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64276

theorem PEqualNP.Outside.L_meta_64276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64276.witness, PEqualNP.Outside.L_meta_64276.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64276.witness_represents⟩
