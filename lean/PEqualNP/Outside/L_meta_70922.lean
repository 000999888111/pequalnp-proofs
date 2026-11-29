import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70922

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.and, [12, 20]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [7, 19]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.or, [23, 6]⟩, ⟨GateOp.or, [26, 25]⟩, ⟨GateOp.or, [21, 27]⟩], 28⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70922

theorem PEqualNP.Outside.L_meta_70922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10595184847 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70922.C0, PEqualNP.Outside.L_meta_70922.ok0, by decide, by decide, by decide +kernel⟩
