import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64088

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.and, [17, 2]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17315175 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64088

theorem PEqualNP.Outside.L_meta_64088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17315175 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64088.witness, PEqualNP.Outside.L_meta_64088.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64088.witness_represents⟩
