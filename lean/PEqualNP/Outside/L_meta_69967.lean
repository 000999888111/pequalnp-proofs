import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69967

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [14, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69967

theorem PEqualNP.Outside.L_meta_69967 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9667616 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69967.c1, PEqualNP.Outside.L_meta_69967.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
