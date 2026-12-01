import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120192

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [12, 15]⟩], 16⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_120192

theorem PEqualNP.Outside.L_meta_120192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362657 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120192.C0, PEqualNP.Outside.L_meta_120192.ok0, by decide, by decide, by decide +kernel⟩
