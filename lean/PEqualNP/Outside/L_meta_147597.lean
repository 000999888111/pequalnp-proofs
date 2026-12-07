import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147597

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.not, [6, 6]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [10, 6]⟩], 11⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147597

theorem PEqualNP.Outside.L_meta_147597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280788640770216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_147597.C0, PEqualNP.Outside.L_meta_147597.ok0, by decide, by decide +kernel⟩
