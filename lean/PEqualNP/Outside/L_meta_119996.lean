import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119996

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [13, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_119996

open PEqualNP.Outside.L_meta_119996 in
theorem PEqualNP.Outside.L_meta_119996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160868 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
