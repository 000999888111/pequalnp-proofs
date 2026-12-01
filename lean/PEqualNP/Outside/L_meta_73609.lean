import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73609

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24792559 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73609

theorem PEqualNP.Outside.L_meta_73609 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24792559 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73609.witness, PEqualNP.Outside.L_meta_73609.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73609.witness_represents⟩
