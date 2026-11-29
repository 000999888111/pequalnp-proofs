import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63236

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [16, 20]⟩,
    ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987621 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63236

theorem PEqualNP.Outside.L_meta_63236 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987621 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63236.witness, PEqualNP.Outside.L_meta_63236.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_63236.witness_represents⟩
