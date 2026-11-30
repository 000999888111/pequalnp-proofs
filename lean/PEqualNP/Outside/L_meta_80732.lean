import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80732

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [17, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [20, 8]⟩, ⟨GateOp.and, [19, 9]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 23]⟩, ⟨GateOp.and, [24, 10]⟩, ⟨GateOp.or, [4, 20]⟩, ⟨GateOp.and, [26, 11]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [28, 21]⟩, ⟨GateOp.or, [29, 22]⟩, ⟨GateOp.or, [30, 25]⟩, ⟨GateOp.or, [31, 27]⟩], 32⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21257772020 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80732

theorem PEqualNP.Outside.L_meta_80732 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21257772020 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80732.witness,
   PEqualNP.Outside.L_meta_80732.witness_gates,
   PEqualNP.Outside.L_meta_80732.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_80732.witness_rep⟩
