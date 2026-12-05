import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139660_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139660_aux

theorem PEqualNP.Outside.L_meta_139660 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803126611904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139660_aux.witness, PEqualNP.Outside.L_meta_139660_aux.basis, by decide, ?_⟩
  decide +kernel
