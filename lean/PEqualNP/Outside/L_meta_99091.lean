import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99091_aux

open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [3, 7]⟩,
  ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [2, 5]⟩,
  ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [12, 15]⟩,
  ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [17]⟩], 0⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C]

theorem order : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g h a ha
  have hk : k < 13 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [C] using this
  interval_cases k <;> simp [C] at h <;> subst h <;> simp at ha <;> omega

theorem t1 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 18 false =
    (217038231767823359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

theorem t2 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 11 false =
    (17053140164408822784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_99091_aux

open PEqualNP.Outside.L_meta_99091_aux in
theorem PEqualNP.Outside.L_meta_99091 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (217038231767823359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17053140164408822784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨C, fan, by decide, order, 18, 11, by decide, by decide, t1, t2⟩
