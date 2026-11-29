import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70022

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [16, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70022

theorem PEqualNP.Outside.L_meta_70022 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673891 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70022.c1, PEqualNP.Outside.L_meta_70022.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
