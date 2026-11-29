import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62884

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.and, [9, 9]⟩, ⟨GateOp.or, [16, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62884

theorem PEqualNP.Outside.L_meta_62884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62884.witness, PEqualNP.Outside.L_meta_62884.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62884.witness_represents⟩
