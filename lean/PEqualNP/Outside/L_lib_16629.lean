import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16629_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16629_aux

theorem PEqualNP.Outside.L_lib_16629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085279188757228748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_16629_aux.C0, PEqualNP.Outside.L_lib_16629_aux.fan, by decide, by decide +kernel⟩
