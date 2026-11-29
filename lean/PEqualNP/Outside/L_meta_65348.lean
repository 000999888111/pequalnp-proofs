import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65348

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [1, 18]⟩, ⟨GateOp.and, [19, 16]⟩, ⟨GateOp.or, [20, 17]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449283 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65348

theorem PEqualNP.Outside.L_meta_65348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449283 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65348.witness, PEqualNP.Outside.L_meta_65348.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65348.witness_represents⟩
