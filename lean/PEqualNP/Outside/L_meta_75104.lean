import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75104

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008867 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75104

theorem PEqualNP.Outside.L_meta_75104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75104.witness, PEqualNP.Outside.L_meta_75104.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_75104.witness_represents⟩
