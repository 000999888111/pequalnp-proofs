import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73699

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73699

theorem PEqualNP.Outside.L_meta_73699 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73699.witness, PEqualNP.Outside.L_meta_73699.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73699.witness_represents⟩
