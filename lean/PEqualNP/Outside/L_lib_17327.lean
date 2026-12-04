import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17327_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17327_aux

theorem PEqualNP.Outside.L_lib_17327 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376093494350752428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_17327_aux.C0, PEqualNP.Outside.L_lib_17327_aux.fan, by decide, by decide +kernel⟩
