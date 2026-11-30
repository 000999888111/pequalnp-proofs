import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99057

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [13]⟩], 15⟩

private theorem readsEarlier :
    ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  have finiteCheck : ∀ j : Fin witness.gates.length,
      ∀ a ∈ (witness.gates[j.val]'j.isLt).inputs, a < 6 + j.val := by decide +kernel
  intro k g atIndex
  have inRange : k < witness.gates.length := by
    by_contra! tooLarge
    simp [List.getElem?_eq_none tooLarge] at atIndex
  rw [List.getElem?_eq_getElem inRange] at atIndex
  have same := Option.some.inj atIndex
  rw [← same]
  exact finiteCheck ⟨k, inRange⟩

end PEqualNP.Outside.L_meta_99057

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_99057 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (364515656907824927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18082173235061899456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  open PEqualNP.Outside.L_meta_99057 in
  exact ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, readsEarlier,
    15, 14, by decide, by decide, by decide +kernel, by decide +kernel⟩
