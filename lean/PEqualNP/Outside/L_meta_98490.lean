import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98490

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [4, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 9]⟩,
    ⟨.and, [6, 4]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [10, 13]⟩], 14⟩

lemma monotone_circuit : Monotone2 circuit := by
  simp [circuit, Monotone2]

lemma cone :
    ∃ S : Set ℕ, 10 ∈ S ∧ ∀ w ∈ S, (w < 7 → w ≠ 0) ∧
      (7 ≤ w → ∀ g ∈ circuit.gates[w - 7]?, ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  let S : Set ℕ := {w | 0 < w ∧ w ≤ 10}
  refine ⟨S, by decide, ?_⟩
  intro w hw
  change 0 < w ∧ w ≤ 10 at hw
  obtain ⟨positive, upper⟩ := hw
  refine ⟨fun _ => by omega, ?_⟩
  intro lower g gate i input before
  interval_cases w <;> simp [circuit] at gate
  all_goals subst g
  all_goals simp at input
  all_goals rcases input with rfl | rfl <;> decide

end PEqualNP.Outside.L_meta_98490

open PEqualNP.Outside.L_meta_98490 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_98490 : (let F : List Bool → Bool := fun l => (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 7 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 7 → w ≠ 0) ∧ (7 ≤ w → ∀ g ∈ C.gates[w - 7]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 7 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false))) := by
  refine ⟨circuit, 10, monotone_circuit, by decide, ?_, by decide, cone, ?_⟩
  · decide +kernel
  · decide +kernel
