import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16893_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16893_aux

theorem PEqualNP.Outside.L_lib_16893 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910640484429267712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16893_aux.C0, PEqualNP.Outside.L_lib_16893_aux.fan, by decide, by decide +kernel⟩
