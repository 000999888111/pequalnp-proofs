import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75017

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805985 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75017

theorem PEqualNP.Outside.L_meta_75017 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805985 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75017.witness, PEqualNP.Outside.L_meta_75017.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_75017.witness_represents⟩
