import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63032

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [11, 16]⟩,
    ⟨GateOp.or, [13, 17]⟩], 18⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770976 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63032

theorem PEqualNP.Outside.L_meta_63032 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770976 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63032.witness, PEqualNP.Outside.L_meta_63032.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_63032.witness_represents⟩
