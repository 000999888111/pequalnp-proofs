import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53659

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_53659

theorem PEqualNP.Outside.L_meta_53659 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1949311 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨PEqualNP.Outside.L_meta_53659.circuit, PEqualNP.Outside.L_meta_53659.monotone, by decide, ?_⟩
  decide +kernel
