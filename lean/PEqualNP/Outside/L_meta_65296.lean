import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65296

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [20, 13]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [8, 9]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447203 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65296

theorem PEqualNP.Outside.L_meta_65296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65296.witness, PEqualNP.Outside.L_meta_65296.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65296.witness_represents⟩
