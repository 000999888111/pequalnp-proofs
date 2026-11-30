import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99049 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (14411518036098879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18432332555405017280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [13]⟩], 14⟩, ?_, by decide, ?_, 15, 14, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 10, ∀ g ∈ ([⟨.and, [4, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [13]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
