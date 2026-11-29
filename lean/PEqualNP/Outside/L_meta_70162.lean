import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70162

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767907 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70162

theorem PEqualNP.Outside.L_meta_70162 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767907 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70162.witness, PEqualNP.Outside.L_meta_70162.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_70162.witness_represents⟩
