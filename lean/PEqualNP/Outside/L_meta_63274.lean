import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63274

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [15, 3]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999328 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63274

theorem PEqualNP.Outside.L_meta_63274 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999328 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63274.witness, PEqualNP.Outside.L_meta_63274.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63274.witness_represents⟩
