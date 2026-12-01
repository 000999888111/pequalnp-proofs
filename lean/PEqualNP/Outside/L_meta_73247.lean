import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73247

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73247

theorem PEqualNP.Outside.L_meta_73247 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73247.witness, PEqualNP.Outside.L_meta_73247.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73247.witness_represents⟩
