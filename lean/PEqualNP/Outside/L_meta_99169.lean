import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99169 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (219044323135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17940345065363792064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [13, 2]⟩, ⟨.not, [15]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, by decide, ?_, 17, 19, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 14, ∀ g ∈ ([⟨.and, [5, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [13, 2]⟩, ⟨.not, [15]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [18, 16]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
