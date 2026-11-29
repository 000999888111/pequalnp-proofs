import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72511

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [16, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72511

theorem PEqualNP.Outside.L_meta_72511 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494727 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72511.C0, PEqualNP.Outside.L_meta_72511.ok0, by decide, by decide, by decide +kernel⟩
