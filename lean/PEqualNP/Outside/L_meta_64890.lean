import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64890

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [19, 12]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331911 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64890

theorem PEqualNP.Outside.L_meta_64890 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331911 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64890.witness, PEqualNP.Outside.L_meta_64890.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64890.witness_represents⟩
