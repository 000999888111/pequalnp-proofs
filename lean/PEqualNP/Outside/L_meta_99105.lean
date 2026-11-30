import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99105 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (217020520468578303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18229723553232584704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [15]⟩], 16⟩, ?_, by decide, ?_, 17, 16, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 12, ∀ g ∈ ([⟨.or, [3, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [15]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
