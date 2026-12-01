import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_086 : (∀ b : Bool, (∃ y1 y2 y3 : Bool, ∀ y0 : Bool, (y0 || y2) = true ∧ xor (y0 && y1) (y2 && y3) = b) ∧ (∃ y0 y2 y3 : Bool, ∀ y1 : Bool, (y0 || y2) = true ∧ xor (y0 && y1) (y2 && y3) = b) ∧ (∃ y0 y1 y3 : Bool, ∀ y2 : Bool, (y0 || y2) = true ∧ xor (y0 && y1) (y2 && y3) = b) ∧ (∃ y0 y1 y2 : Bool, ∀ y3 : Bool, (y0 || y2) = true ∧ xor (y0 && y1) (y2 && y3) = b)) := by
  intro b
  refine ⟨⟨false, true, b, ?_⟩, ⟨false, true, b, ?_⟩,
    ⟨true, b, false, ?_⟩, ⟨true, b, false, ?_⟩⟩ <;> cases b <;> decide
