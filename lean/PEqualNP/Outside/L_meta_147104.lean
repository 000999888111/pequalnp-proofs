import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147104 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208441215674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (18085043208441215674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
