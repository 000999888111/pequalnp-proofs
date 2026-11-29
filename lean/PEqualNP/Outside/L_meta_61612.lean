import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61612

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [13, 15]⟩], 16⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246113 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61612

theorem PEqualNP.Outside.L_meta_61612 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246113 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61612.witness, PEqualNP.Outside.L_meta_61612.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61612.witness_represents⟩
