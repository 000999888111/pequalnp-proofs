import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64720

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323651 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64720

theorem PEqualNP.Outside.L_meta_64720 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323651 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64720.witness, PEqualNP.Outside.L_meta_64720.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64720.witness_represents⟩
