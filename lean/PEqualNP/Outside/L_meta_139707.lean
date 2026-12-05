import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 6]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139707_aux

theorem PEqualNP.Outside.L_meta_139707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442858917939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139707_aux.witness, PEqualNP.Outside.L_meta_139707_aux.basis, by decide, ?_⟩
  decide +kernel
