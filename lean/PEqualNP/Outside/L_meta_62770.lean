import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62770

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62770

theorem PEqualNP.Outside.L_meta_62770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9738403 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62770.C0, PEqualNP.Outside.L_meta_62770.ok0, by decide, by decide, by decide +kernel⟩
