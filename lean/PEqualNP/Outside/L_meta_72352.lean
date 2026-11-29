import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72352

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [14, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662625 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72352

theorem PEqualNP.Outside.L_meta_72352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662625 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72352.witness, PEqualNP.Outside.L_meta_72352.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_72352.witness_represents⟩
