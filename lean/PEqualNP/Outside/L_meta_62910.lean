import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62910

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789091 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62910

theorem PEqualNP.Outside.L_meta_62910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789091 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62910.witness, PEqualNP.Outside.L_meta_62910.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62910.witness_represents⟩
