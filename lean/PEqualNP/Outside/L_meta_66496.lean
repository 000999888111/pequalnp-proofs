import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66496

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [20, 22]⟩, ⟨GateOp.or, [24, 17]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [26, 0]⟩, ⟨GateOp.and, [23, 28]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [25, 29]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66496

theorem PEqualNP.Outside.L_meta_66496 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_66496.C0, PEqualNP.Outside.L_meta_66496.ok0, by decide, by decide, by decide +kernel⟩
