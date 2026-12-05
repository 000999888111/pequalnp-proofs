import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139712_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139712_aux

theorem PEqualNP.Outside.L_meta_139712 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462892752437111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139712_aux.witness, PEqualNP.Outside.L_meta_139712_aux.basis, by decide, ?_⟩
  decide +kernel
