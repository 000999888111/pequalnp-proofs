import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63200

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [14, 20]⟩,
    ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [18, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63200

theorem PEqualNP.Outside.L_meta_63200 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63200.witness, PEqualNP.Outside.L_meta_63200.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_63200.witness_represents⟩
