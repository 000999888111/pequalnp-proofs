import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74909

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.or, [14, 24]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080999 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74909

theorem PEqualNP.Outside.L_meta_74909 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080999 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74909.witness, PEqualNP.Outside.L_meta_74909.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_74909.witness_represents⟩
