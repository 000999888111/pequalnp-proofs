import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16474_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 11]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16474_aux

theorem PEqualNP.Outside.L_lib_16474 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511099037536726799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16474_aux.C0, PEqualNP.Outside.L_lib_16474_aux.fan, by decide, by decide +kernel⟩
