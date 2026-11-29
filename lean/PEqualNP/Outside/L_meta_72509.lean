import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72509

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72509

theorem PEqualNP.Outside.L_meta_72509 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494725 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72509.C0, PEqualNP.Outside.L_meta_72509.ok0, by decide, by decide, by decide +kernel⟩
