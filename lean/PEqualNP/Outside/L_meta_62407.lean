import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62407

open PEqualNP.CircuitLowerBounds

-- The columns 0 and 2 share the row mask for rows 2 and 3.
def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [6, 13]⟩,
    ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩], 20⟩

-- Gate membership check adapted from L_meta_61572.lean at
-- c5c040d3976556f40869dba872bbf3df2cb12161.
lemma witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62407

theorem PEqualNP.Outside.L_meta_62407 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8623202 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62407.witness,
    PEqualNP.Outside.L_meta_62407.witness_gates, ?_, by decide, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
