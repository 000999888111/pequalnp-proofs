import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139643_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139643_aux

theorem PEqualNP.Outside.L_meta_139643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762114489437320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139643_aux.witness, PEqualNP.Outside.L_meta_139643_aux.basis, by decide, ?_⟩
  decide +kernel
