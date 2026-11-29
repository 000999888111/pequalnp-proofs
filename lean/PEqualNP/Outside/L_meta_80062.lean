import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80062

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [20, 9]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.and, [25, 7]⟩, ⟨GateOp.and, [26, 21]⟩, ⟨GateOp.and, [24, 22]⟩, ⟨GateOp.or, [30, 28]⟩, ⟨GateOp.or, [31, 29]⟩, ⟨GateOp.or, [20, 32]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_80062

theorem PEqualNP.Outside.L_meta_80062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40404383342 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80062.C0, PEqualNP.Outside.L_meta_80062.ok0, by decide, by decide, by decide +kernel⟩
