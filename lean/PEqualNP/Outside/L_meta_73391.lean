import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73391

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [19, 5]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624617 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73391

theorem PEqualNP.Outside.L_meta_73391 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624617 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73391.witness, PEqualNP.Outside.L_meta_73391.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73391.witness_represents⟩
