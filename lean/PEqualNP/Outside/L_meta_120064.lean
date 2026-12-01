import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120064

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [11, 14]⟩], 15⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_120064

theorem PEqualNP.Outside.L_meta_120064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332705 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120064.C0, PEqualNP.Outside.L_meta_120064.ok0, by decide, by decide, by decide +kernel⟩
