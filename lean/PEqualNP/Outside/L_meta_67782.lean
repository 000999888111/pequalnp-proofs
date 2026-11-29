import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67782

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67782

theorem PEqualNP.Outside.L_meta_67782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35442992650 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67782.C0, PEqualNP.Outside.L_meta_67782.ok0, by decide, by decide, by decide +kernel⟩
