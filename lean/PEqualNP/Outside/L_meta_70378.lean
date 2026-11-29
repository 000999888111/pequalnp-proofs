import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70378

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.not, [17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70378

theorem PEqualNP.Outside.L_meta_70378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15963232 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70378.c1, PEqualNP.Outside.L_meta_70378.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
