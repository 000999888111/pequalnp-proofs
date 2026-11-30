import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_99031

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩], 16⟩

theorem witnessFit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem witnessReads : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hk a ha
  have hlt : k < 11 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp [witness]; omega)] at hk
    cases hk
  interval_cases k <;> simp [witness] at hk <;> subst hk <;> simp at ha <;> omega

theorem witnessA : ∀ x : Fin 6 → Bool, (witness.wires (List.ofFn x)).getD 16 false = (14316557663 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem witnessB : ∀ x : Fin 6 → Bool, (witness.wires (List.ofFn x)).getD 12 false = (18446725298975845024 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99031

open PEqualNP.Outside.L_meta_99031 in
theorem PEqualNP.Outside.L_meta_99031 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (14316557663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446725298975845024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  exact ⟨witness, witnessFit, by decide, witnessReads, 16, 12, by decide, by decide, witnessA, witnessB⟩
