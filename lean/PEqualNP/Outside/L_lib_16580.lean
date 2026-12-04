import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16580_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16580_aux

theorem PEqualNP.Outside.L_lib_16580 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18411214203739293125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨PEqualNP.Outside.L_lib_16580_aux.C0, PEqualNP.Outside.L_lib_16580_aux.fan, by decide, by decide +kernel⟩
