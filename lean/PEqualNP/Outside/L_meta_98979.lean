import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98979 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (133144010591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18369882202248638088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩], 20⟩, ?_, by decide, ?_, 19, 20, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 15, ∀ g ∈ ([⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
