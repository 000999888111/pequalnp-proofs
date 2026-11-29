import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70912

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [2, 20]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.and, [15, 2]⟩, ⟨GateOp.and, [17, 22]⟩, ⟨GateOp.and, [5, 24]⟩, ⟨GateOp.or, [18, 24]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [28, 23]⟩, ⟨GateOp.or, [26, 30]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70912

theorem PEqualNP.Outside.L_meta_70912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9562382057 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70912.C0, PEqualNP.Outside.L_meta_70912.ok0, by decide, by decide, by decide +kernel⟩
