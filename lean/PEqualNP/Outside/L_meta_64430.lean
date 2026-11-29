import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64430

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [19, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229543 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64430

theorem PEqualNP.Outside.L_meta_64430 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229543 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64430.witness, PEqualNP.Outside.L_meta_64430.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64430.witness_represents⟩
