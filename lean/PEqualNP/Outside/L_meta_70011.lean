import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70011

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [13, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673760 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70011

theorem PEqualNP.Outside.L_meta_70011 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673760 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70011.witness, PEqualNP.Outside.L_meta_70011.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_70011.witness_represents⟩
