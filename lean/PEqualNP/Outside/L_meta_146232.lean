import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146232_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146232_aux

theorem PEqualNP.Outside.L_meta_146232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14848031584469044750 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146232_aux.C0, PEqualNP.Outside.L_meta_146232_aux.fan, by decide, by decide +kernel⟩
