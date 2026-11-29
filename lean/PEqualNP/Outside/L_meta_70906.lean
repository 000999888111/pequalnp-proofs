import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70906

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70906

theorem PEqualNP.Outside.L_meta_70906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68455517328 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70906.C0, PEqualNP.Outside.L_meta_70906.ok0, by decide, by decide, by decide +kernel⟩
