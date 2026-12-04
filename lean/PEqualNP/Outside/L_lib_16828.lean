import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16828_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 7]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16828_aux

theorem PEqualNP.Outside.L_lib_16828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76560094389530126 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16828_aux.C0, PEqualNP.Outside.L_lib_16828_aux.fan, by decide, by decide +kernel⟩
