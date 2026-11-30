import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99041

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩
    ],
    output := 17 }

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

end PEqualNP.Outside.L_meta_99041

theorem PEqualNP.Outside.L_meta_99041 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1229798391539638111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16924774655198273696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99041.ckt, PEqualNP.Outside.L_meta_99041.fits, by decide, PEqualNP.Outside.L_meta_99041.back, 17, 13, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
