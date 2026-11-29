import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74830

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [5, 16]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_74830

theorem PEqualNP.Outside.L_meta_74830 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74830.c1, PEqualNP.Outside.L_meta_74830.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
