import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70410

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [15, 16]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70410

theorem PEqualNP.Outside.L_meta_70410 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998179 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70410.c1, PEqualNP.Outside.L_meta_70410.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
