import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64286

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161889 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64286

theorem PEqualNP.Outside.L_meta_64286 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161889 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64286.witness, PEqualNP.Outside.L_meta_64286.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64286.witness_represents⟩
