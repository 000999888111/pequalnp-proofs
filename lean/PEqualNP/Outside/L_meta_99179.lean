import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99179 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18825700913983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446723048985382080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [15]⟩], 16⟩, ?_, by decide, ?_, 17, 16, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 12, ∀ g ∈ ([⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [15]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
