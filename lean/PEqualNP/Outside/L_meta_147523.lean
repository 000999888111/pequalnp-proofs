import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147523 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776462675312725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (71776462675312725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
