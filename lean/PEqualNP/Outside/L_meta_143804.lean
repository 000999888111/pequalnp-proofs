import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143804

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [8, 2]⟩], 9⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143804

theorem PEqualNP.Outside.L_meta_143804 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719139901569272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_143804.C0, PEqualNP.Outside.L_meta_143804.ok0, by decide, by decide +kernel⟩
