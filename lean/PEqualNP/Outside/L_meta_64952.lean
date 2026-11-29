import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [20, 14]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64952

theorem PEqualNP.Outside.L_meta_64952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64952.witness, PEqualNP.Outside.L_meta_64952.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64952.witness_represents⟩
