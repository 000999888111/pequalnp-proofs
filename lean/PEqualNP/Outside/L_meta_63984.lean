import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63984

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 14]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17181927 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63984

theorem PEqualNP.Outside.L_meta_63984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17181927 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63984.witness, PEqualNP.Outside.L_meta_63984.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63984.witness_represents⟩
