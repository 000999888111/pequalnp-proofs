import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168488

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 4]⟩, ⟨GateOp.not, [3, 3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.not, [9, 9]⟩, ⟨GateOp.or, [10, 2]⟩], 11⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168488

theorem PEqualNP.Outside.L_meta_168488 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361646978780427760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168488.C0, PEqualNP.Outside.L_meta_168488.ok0, by decide, by decide +kernel⟩
