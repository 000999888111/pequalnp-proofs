import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73767

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976299 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73767

theorem PEqualNP.Outside.L_meta_73767 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976299 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73767.witness, PEqualNP.Outside.L_meta_73767.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73767.witness_represents⟩
