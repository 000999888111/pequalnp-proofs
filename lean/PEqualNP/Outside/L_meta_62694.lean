import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62694

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62694

theorem PEqualNP.Outside.L_meta_62694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673922 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62694.C0, PEqualNP.Outside.L_meta_62694.ok0, by decide, by decide, by decide +kernel⟩
