import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66044

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [8, 20]⟩,
    ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [11, 22]⟩, ⟨GateOp.or, [21, 24]⟩,
    ⟨GateOp.and, [23, 25]⟩], 26⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428165 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_66044

theorem PEqualNP.Outside.L_meta_66044 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428165 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66044.witness, PEqualNP.Outside.L_meta_66044.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_66044.witness_represents⟩
