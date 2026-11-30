import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_99159_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def circuit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩], 16⟩
theorem earlier : ∀ (k : Nat) (g : Gate), circuit.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hk a ha
  have hlen : k < circuit.gates.length := by
    exact (List.getElem?_eq_some_iff.mp hk).1
  change k < 11 at hlen
  interval_cases k <;> simp [circuit] at hk <;> subst g <;> simp_all <;> omega
end PEqualNP.Outside.L_meta_99159_aux
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_99159 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (361700933752534847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18085025547770972352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99159_aux.circuit, ?_, ?_, PEqualNP.Outside.L_meta_99159_aux.earlier, 16, 12, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_99159_aux.circuit, PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel
