import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17037_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17037_aux

theorem PEqualNP.Outside.L_lib_17037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416503650537197132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_17037_aux.C0, PEqualNP.Outside.L_lib_17037_aux.fan, by decide, by decide +kernel⟩
