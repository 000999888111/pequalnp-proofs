import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557417643119689535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.or, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (4557417643119689535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
