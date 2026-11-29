import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69835

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.not, [14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69835

theorem PEqualNP.Outside.L_meta_69835 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576739 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69835.c1, PEqualNP.Outside.L_meta_69835.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
