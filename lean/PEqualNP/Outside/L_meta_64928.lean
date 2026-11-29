import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64928

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.and, [14, 0]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332803 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64928

theorem PEqualNP.Outside.L_meta_64928 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332803 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64928.witness, PEqualNP.Outside.L_meta_64928.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64928.witness_represents⟩
