import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99005

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [11, 8]⟩], 0⟩

theorem wellFormed : ∀ k < wit.gates.length, ∀ g ∈ wit.gates[k]?, ∀ a ∈ g.inputs, a < 5 + k := by
  decide

set_option maxRecDepth 100000 in
theorem firstOk : ∀ x : Fin 5 → Bool, (wit.wires (List.ofFn x)).getD 12 false = (5578591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem secondOk : ∀ x : Fin 5 → Bool, (wit.wires (List.ofFn x)).getD 13 false = (3903381664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99005

open PEqualNP.Outside.L_meta_99005 in
theorem PEqualNP.Outside.L_meta_99005 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (5578591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (3903381664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨wit, ?_, ?_, ?_, 12, 13, ?_, ?_, firstOk, secondOk⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, wit]
  · decide
  · intro k g hk a ha
    have hlt : k < wit.gates.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
      cases hk
    exact wellFormed k hlt g (by simp [hk]) a ha
  · decide
  · decide
