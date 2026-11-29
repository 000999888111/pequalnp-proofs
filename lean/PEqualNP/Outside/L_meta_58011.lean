import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_58011_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58011_aux

theorem PEqualNP.Outside.L_meta_58011 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198192 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58011_aux.witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58011_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
