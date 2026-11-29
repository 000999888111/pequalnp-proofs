import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76038

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [20, 8]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 22]⟩, ⟨GateOp.and, [23, 9]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.and, [25, 11]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [27, 21]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76038

theorem PEqualNP.Outside.L_meta_76038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76038.witness,
   PEqualNP.Outside.L_meta_76038.witness_gates,
   PEqualNP.Outside.L_meta_76038.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_76038.witness_rep⟩
