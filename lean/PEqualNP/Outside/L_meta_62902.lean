import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62902

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788069 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62902

theorem PEqualNP.Outside.L_meta_62902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788069 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62902.witness, PEqualNP.Outside.L_meta_62902.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62902.witness_represents⟩
