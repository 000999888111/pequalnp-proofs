import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70902

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [0, 21]⟩, ⟨GateOp.or, [19, 9]⟩, ⟨GateOp.or, [25, 23]⟩, ⟨GateOp.or, [22, 4]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [24, 27]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70902

theorem PEqualNP.Outside.L_meta_70902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12547953642 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70902.C0, PEqualNP.Outside.L_meta_70902.ok0, by decide, by decide, by decide +kernel⟩
