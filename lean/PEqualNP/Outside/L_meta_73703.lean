import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73703

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935275 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73703

theorem PEqualNP.Outside.L_meta_73703 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935275 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73703.witness, PEqualNP.Outside.L_meta_73703.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73703.witness_represents⟩
