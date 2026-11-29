import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72481

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [14, 19]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72481

theorem PEqualNP.Outside.L_meta_72481 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430317 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72481.C0, PEqualNP.Outside.L_meta_72481.ok0, by decide, by decide, by decide +kernel⟩
