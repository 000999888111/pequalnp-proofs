import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62686

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [17, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673859 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62686

theorem PEqualNP.Outside.L_meta_62686 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673859 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62686.witness, PEqualNP.Outside.L_meta_62686.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62686.witness_represents⟩
