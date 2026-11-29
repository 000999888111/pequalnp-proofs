import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79936

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [18, 4]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.and, [18, 13]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.or, [24, 23]⟩, ⟨GateOp.and, [26, 19]⟩, ⟨GateOp.and, [9, 19]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [30, 25]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79936

theorem PEqualNP.Outside.L_meta_79936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26070513456 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79936.C0, PEqualNP.Outside.L_meta_79936.ok0, by decide, by decide, by decide +kernel⟩
