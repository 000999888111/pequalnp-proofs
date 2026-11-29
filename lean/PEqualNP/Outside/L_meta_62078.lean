import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62078

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [19, 11]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [13, 21]⟩, ⟨GateOp.or, [20, 5]⟩, ⟨GateOp.and, [18, 23]⟩, ⟨GateOp.or, [22, 24]⟩], 25⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62078

theorem PEqualNP.Outside.L_meta_62078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11364074888 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62078.C0, PEqualNP.Outside.L_meta_62078.ok0, by decide, by decide, by decide +kernel⟩
