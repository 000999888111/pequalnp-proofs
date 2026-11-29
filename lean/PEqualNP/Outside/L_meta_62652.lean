import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62652

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62652

theorem PEqualNP.Outside.L_meta_62652 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62652.witness, PEqualNP.Outside.L_meta_62652.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62652.witness_represents⟩
