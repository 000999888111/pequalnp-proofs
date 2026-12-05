import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139648_aux

theorem PEqualNP.Outside.L_meta_139648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280755426356452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_139648_aux.witness, PEqualNP.Outside.L_meta_139648_aux.basis, by decide, ?_⟩
  decide +kernel
