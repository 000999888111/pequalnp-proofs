import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99167 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (73540788063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446743999095021728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩], 13⟩, ?_, by decide, ?_, 17, 13, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 12, ∀ g ∈ ([⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
