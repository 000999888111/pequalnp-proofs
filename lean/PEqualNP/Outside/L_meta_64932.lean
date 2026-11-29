import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64932

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [18, 6]⟩, ⟨GateOp.and, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332865 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64932

theorem PEqualNP.Outside.L_meta_64932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332865 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64932.witness, PEqualNP.Outside.L_meta_64932.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64932.witness_represents⟩
