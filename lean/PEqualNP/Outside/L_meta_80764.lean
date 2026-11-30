import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80764

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [16, 21]⟩, ⟨GateOp.and, [3, 22]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [4, 24]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.and, [5, 26]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [28, 20]⟩, ⟨GateOp.or, [29, 23]⟩, ⟨GateOp.or, [30, 25]⟩, ⟨GateOp.or, [31, 27]⟩], 32⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23116368923 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80764

theorem PEqualNP.Outside.L_meta_80764 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23116368923 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80764.witness,
   PEqualNP.Outside.L_meta_80764.witness_gates,
   PEqualNP.Outside.L_meta_80764.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_80764.witness_rep⟩
