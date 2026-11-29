import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79912

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [2, 21]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [24, 26]⟩, ⟨GateOp.or, [22, 9]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.and, [29, 30]⟩, ⟨GateOp.and, [27, 23]⟩, ⟨GateOp.or, [32, 31]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79912

theorem PEqualNP.Outside.L_meta_79912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3770531413 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79912.C0, PEqualNP.Outside.L_meta_79912.ok0, by decide, by decide, by decide +kernel⟩
