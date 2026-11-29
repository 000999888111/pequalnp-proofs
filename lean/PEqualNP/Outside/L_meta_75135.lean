import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75135

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [16, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_75135

theorem PEqualNP.Outside.L_meta_75135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072291 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75135.c1, PEqualNP.Outside.L_meta_75135.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
