import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99143 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4845784253153087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18441889459003637952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [18]⟩], 17⟩, ?_, by decide, ?_, 19, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 14, ∀ g ∈ ([⟨.and, [0, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
