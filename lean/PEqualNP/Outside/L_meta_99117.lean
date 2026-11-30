import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99117 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (93823562634591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446650250146916512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [14]⟩], 15⟩, ?_, by decide, ?_, 16, 15, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 11, ∀ g ∈ ([⟨.or, [0, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [14]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
