import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63866

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078369 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63866

theorem PEqualNP.Outside.L_meta_63866 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078369 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63866.witness, PEqualNP.Outside.L_meta_63866.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63866.witness_represents⟩
