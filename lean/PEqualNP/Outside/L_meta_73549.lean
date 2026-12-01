import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73549

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 5]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73549

theorem PEqualNP.Outside.L_meta_73549 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73549.witness, PEqualNP.Outside.L_meta_73549.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73549.witness_represents⟩
