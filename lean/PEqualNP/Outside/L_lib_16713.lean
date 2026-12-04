import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16713_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [14, 1]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 12]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16713_aux

theorem PEqualNP.Outside.L_lib_16713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16448522723745657843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16713_aux.C0, PEqualNP.Outside.L_lib_16713_aux.fan, by decide, by decide +kernel⟩
