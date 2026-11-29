import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76105

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [5, 24]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [26, 21]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76105

theorem PEqualNP.Outside.L_meta_76105 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76105.witness,
   PEqualNP.Outside.L_meta_76105.witness_gates,
   PEqualNP.Outside.L_meta_76105.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_76105.witness_rep⟩
