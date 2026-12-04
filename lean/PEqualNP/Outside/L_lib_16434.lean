import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16434_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16434_aux

theorem PEqualNP.Outside.L_lib_16434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4073515245276843212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16434_aux.C0, PEqualNP.Outside.L_lib_16434_aux.fan, by decide, by decide +kernel⟩
