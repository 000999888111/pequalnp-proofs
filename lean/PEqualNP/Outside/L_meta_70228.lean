import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70228

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_gates : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70228

theorem PEqualNP.Outside.L_meta_70228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70228.witness,
   PEqualNP.Outside.L_meta_70228.witness_gates,
   PEqualNP.Outside.L_meta_70228.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_70228.witness_rep⟩
