import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98991 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (2269567368076148735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403883421986472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [19, 16]⟩, ⟨.not, [18]⟩], 20⟩, ?_, by decide, ?_, 21, 20, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 16, ∀ g ∈ ([⟨.or, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [19, 16]⟩, ⟨.not, [18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
