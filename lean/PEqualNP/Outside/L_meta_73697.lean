import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73697

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935145 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73697

theorem PEqualNP.Outside.L_meta_73697 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935145 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73697.witness, PEqualNP.Outside.L_meta_73697.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73697.witness_represents⟩
