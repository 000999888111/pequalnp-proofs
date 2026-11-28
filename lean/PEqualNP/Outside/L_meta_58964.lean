import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58964_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [13, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58964_aux

theorem PEqualNP.Outside.L_meta_58964 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376762 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58964_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58964_aux.circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
