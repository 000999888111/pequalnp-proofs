import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99163 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (8795264953302847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18437948808689139904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 2]⟩, ⟨.not, [16]⟩, ⟨.and, [16, 17]⟩], 19⟩, ?_, by decide, ?_, 18, 19, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 14, ∀ g ∈ ([⟨.and, [4, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 2]⟩, ⟨.not, [16]⟩, ⟨.and, [16, 17]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
