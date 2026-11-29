import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62982

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.and, [20, 16]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768897 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62982

theorem PEqualNP.Outside.L_meta_62982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768897 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62982.witness, PEqualNP.Outside.L_meta_62982.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62982.witness_represents⟩
