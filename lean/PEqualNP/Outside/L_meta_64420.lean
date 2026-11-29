import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64420

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_64420

theorem PEqualNP.Outside.L_meta_64420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229474 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64420.C0, PEqualNP.Outside.L_meta_64420.ok0, by decide, by decide, by decide +kernel⟩
