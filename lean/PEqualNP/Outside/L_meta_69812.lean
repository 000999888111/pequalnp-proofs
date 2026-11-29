import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69812

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [5, 14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69812

theorem PEqualNP.Outside.L_meta_69812 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572513 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69812.c1, PEqualNP.Outside.L_meta_69812.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
