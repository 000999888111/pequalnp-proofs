import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73451

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [18, 5]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690145 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73451

theorem PEqualNP.Outside.L_meta_73451 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690145 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73451.witness, PEqualNP.Outside.L_meta_73451.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73451.witness_represents⟩
