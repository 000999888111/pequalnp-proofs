import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80892

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [7, 21]⟩, ⟨GateOp.or, [6, 22]⟩, ⟨GateOp.and, [3, 23]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.and, [4, 25]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.and, [5, 27]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [29, 20]⟩, ⟨GateOp.or, [30, 24]⟩, ⟨GateOp.or, [31, 26]⟩, ⟨GateOp.or, [32, 28]⟩], 33⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31888205431 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80892

theorem PEqualNP.Outside.L_meta_80892 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31888205431 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80892.witness,
   PEqualNP.Outside.L_meta_80892.witness_gates,
   PEqualNP.Outside.L_meta_80892.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_80892.witness_rep⟩
