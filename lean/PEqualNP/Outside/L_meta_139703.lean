import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139703_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139703_aux

theorem PEqualNP.Outside.L_meta_139703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229781834440708112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139703_aux.witness, PEqualNP.Outside.L_meta_139703_aux.basis, by decide, ?_⟩
  decide +kernel
