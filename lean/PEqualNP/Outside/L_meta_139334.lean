import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139334_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩], 6⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl <;> simp

end PEqualNP.Outside.L_meta_139334_aux

theorem PEqualNP.Outside.L_meta_139334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567555522560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_139334_aux.C0, PEqualNP.Outside.L_meta_139334_aux.fan, by decide, by decide +kernel⟩
