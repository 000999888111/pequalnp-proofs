import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54380

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.or, [3, 18]⟩,
    ⟨.and, [12, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_54380

theorem PEqualNP.Outside.L_meta_54380 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (321455 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨PEqualNP.Outside.L_meta_54380.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_54380.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
