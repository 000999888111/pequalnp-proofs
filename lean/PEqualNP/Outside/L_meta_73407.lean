import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73407

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689991 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73407

theorem PEqualNP.Outside.L_meta_73407 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689991 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73407.witness, PEqualNP.Outside.L_meta_73407.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73407.witness_represents⟩
