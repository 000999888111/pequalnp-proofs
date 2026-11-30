import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99011_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def net : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

lemma orderedFin : ∀ t : Fin net.gates.length, ∀ a ∈ (net.gates[t.val]'t.isLt).inputs, a < 6 + t.val := by decide +kernel

lemma ordered (k : ℕ) (g : Gate) (h : net.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 6 + k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact orderedFin ⟨k,hk⟩

end PEqualNP.Outside.L_meta_99011_aux

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_99011 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (73016475679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446743983513206752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99011_aux.net, ?_, by decide, PEqualNP.Outside.L_meta_99011_aux.ordered, 12, 15, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_99011_aux.net, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
