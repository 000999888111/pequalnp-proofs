import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62862

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [16, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62862

theorem PEqualNP.Outside.L_meta_62862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787872 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62862.c1, PEqualNP.Outside.L_meta_62862.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
