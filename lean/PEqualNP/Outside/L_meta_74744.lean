import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74744

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [15, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_74744

theorem PEqualNP.Outside.L_meta_74744 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983721 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74744.c1, PEqualNP.Outside.L_meta_74744.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
