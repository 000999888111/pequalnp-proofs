import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64936

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332867 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64936

theorem PEqualNP.Outside.L_meta_64936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64936.witness, PEqualNP.Outside.L_meta_64936.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64936.witness_represents⟩
