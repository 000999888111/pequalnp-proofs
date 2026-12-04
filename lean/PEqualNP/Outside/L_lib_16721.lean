import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16721_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 12]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16721_aux

theorem PEqualNP.Outside.L_lib_16721 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9155657844443294208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨PEqualNP.Outside.L_lib_16721_aux.C0, PEqualNP.Outside.L_lib_16721_aux.fan, by decide, by decide +kernel⟩
