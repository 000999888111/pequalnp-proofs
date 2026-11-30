import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_98355_aux

def W : Circuit :=
  { gates := [⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [6, 8]⟩], output := 9 }

end PEqualNP.Outside.L_meta_98355_aux

theorem PEqualNP.Outside.L_meta_98355 : let F : List Bool → Bool := fun l => (List.range 2).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 5 ∧ (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 5 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 5 → w ≠ 0) ∧ (5 ≤ w → ∀ g ∈ C.gates[w - 5]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) := by
  refine ⟨PEqualNP.Outside.L_meta_98355_aux.W, 6, ?_, by decide, ?_, by decide, ⟨{1, 3, 4, 5, 6}, by simp, ?_⟩, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_98355_aux.W] at hg
    rcases hg with h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h | h | h | h <;> subst h <;>
      simp [PEqualNP.Outside.L_meta_98355_aux.W]
  · decide +kernel
