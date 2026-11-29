import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62606

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669730 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62606

theorem PEqualNP.Outside.L_meta_62606 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669730 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62606.witness, PEqualNP.Outside.L_meta_62606.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_62606.witness_represents⟩
