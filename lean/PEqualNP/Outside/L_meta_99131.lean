import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99131 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4881105778988895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18419907883922663584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [16]⟩, ⟨.and, [9, 17]⟩], 19⟩, ?_, by decide, ?_, 18, 19, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 14, ∀ g ∈ ([⟨.or, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [16]⟩, ⟨.and, [9, 17]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
