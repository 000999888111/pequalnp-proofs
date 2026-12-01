import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73299

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [17, 12]⟩], 18⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624227 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73299

theorem PEqualNP.Outside.L_meta_73299 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624227 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73299.witness, PEqualNP.Outside.L_meta_73299.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73299.witness_represents⟩
