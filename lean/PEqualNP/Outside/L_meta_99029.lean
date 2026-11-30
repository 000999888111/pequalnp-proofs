import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99029

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩
    ],
    output := 16 }

theorem fits : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro gate membership
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem backFin : ∀ k < 12, ∀ g ∈ ckt.gates[k]?, ∀ a ∈ g.inputs, a < 6 + k := by
  decide

theorem back : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), ckt.gates[k]? = some g →
    ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hk
  by_cases h : k < 12
  · exact backFin k h g (Option.mem_def.mpr hk)
  · have hlen : ckt.gates.length = 12 := by decide
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk

end PEqualNP.Outside.L_meta_99029

theorem PEqualNP.Outside.L_meta_99029 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1410703567425295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18373275776104198384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99029.ckt, PEqualNP.Outside.L_meta_99029.fits, by decide, PEqualNP.Outside.L_meta_99029.back, 16, 17, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
