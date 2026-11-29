import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62904

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788071 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62904

theorem PEqualNP.Outside.L_meta_62904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788071 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62904.witness, PEqualNP.Outside.L_meta_62904.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_62904.witness_represents⟩
