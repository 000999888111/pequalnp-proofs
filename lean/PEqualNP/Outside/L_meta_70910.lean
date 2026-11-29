import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70910

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [0, 20]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [23, 10]⟩, ⟨GateOp.or, [20, 11]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.and, [21, 13]⟩, ⟨GateOp.and, [27, 24]⟩, ⟨GateOp.or, [27, 26]⟩, ⟨GateOp.and, [22, 16]⟩, ⟨GateOp.or, [31, 29]⟩, ⟨GateOp.or, [32, 28]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70910

theorem PEqualNP.Outside.L_meta_70910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62934128226 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70910.C0, PEqualNP.Outside.L_meta_70910.ok0, by decide, by decide, by decide +kernel⟩
