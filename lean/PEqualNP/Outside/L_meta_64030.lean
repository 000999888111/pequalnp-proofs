import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64030

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [17, 9]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280227 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64030

theorem PEqualNP.Outside.L_meta_64030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280227 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64030.witness, PEqualNP.Outside.L_meta_64030.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64030.witness_represents⟩
