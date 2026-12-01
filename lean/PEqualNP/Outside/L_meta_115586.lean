import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115586

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩,
              ⟨.and, [7, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [13, 1]⟩],
    output := 12 }

end PEqualNP.Outside.L_meta_115586

theorem PEqualNP.Outside.L_meta_115586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1))) := by
  refine ⟨PEqualNP.Outside.L_meta_115586.witness, ?_, by decide, ?_, 12, 14, by decide, by decide⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_115586.witness] at hg
    rcases hg with h|h|h|h|h|h|h|h|h <;> subst h <;> simp
  · intro k g hk a ha
    match k, hk with
    | 0, hk | 1, hk | 2, hk | 3, hk | 4, hk | 5, hk | 6, hk | 7, hk | 8, hk =>
      simp [PEqualNP.Outside.L_meta_115586.witness] at hk; subst hk; simp at ha; omega
