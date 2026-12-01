import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73335

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624422 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73335

theorem PEqualNP.Outside.L_meta_73335 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624422 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73335.witness, PEqualNP.Outside.L_meta_73335.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73335.witness_represents⟩
