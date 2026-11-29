import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62894

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [13, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62894

theorem PEqualNP.Outside.L_meta_62894 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788064 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62894.c1, PEqualNP.Outside.L_meta_62894.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
