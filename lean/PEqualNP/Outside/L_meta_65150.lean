import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65150

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399687 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65150

theorem PEqualNP.Outside.L_meta_65150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399687 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65150.witness, PEqualNP.Outside.L_meta_65150.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65150.witness_represents⟩
