import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64076

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312993 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64076

theorem PEqualNP.Outside.L_meta_64076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312993 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64076.witness, PEqualNP.Outside.L_meta_64076.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64076.witness_represents⟩
