import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71044

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [7, 22]⟩, ⟨GateOp.and, [4, 23]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [26, 19]⟩, ⟨GateOp.or, [27, 21]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_71044

theorem PEqualNP.Outside.L_meta_71044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71044.witness,
   PEqualNP.Outside.L_meta_71044.witness_gates,
   PEqualNP.Outside.L_meta_71044.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_71044.witness_rep⟩
