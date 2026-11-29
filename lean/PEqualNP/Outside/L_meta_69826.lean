import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69826

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.not, [16]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69826

theorem PEqualNP.Outside.L_meta_69826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7575715 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69826.c1, PEqualNP.Outside.L_meta_69826.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
