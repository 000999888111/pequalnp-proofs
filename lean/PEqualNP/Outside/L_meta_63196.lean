import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63196

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950692 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63196

theorem PEqualNP.Outside.L_meta_63196 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950692 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63196.witness, PEqualNP.Outside.L_meta_63196.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_63196.witness_represents⟩
