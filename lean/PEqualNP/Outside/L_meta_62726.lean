import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62726

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706593 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62726

theorem PEqualNP.Outside.L_meta_62726 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706593 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62726.witness, PEqualNP.Outside.L_meta_62726.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_62726.witness_represents⟩
