import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70956

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [18, 21]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [23, 8]⟩, ⟨GateOp.and, [25, 4]⟩, ⟨GateOp.and, [24, 20]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [26, 23]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 30]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70956

theorem PEqualNP.Outside.L_meta_70956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70956.C0, PEqualNP.Outside.L_meta_70956.ok0, by decide, by decide, by decide +kernel⟩
