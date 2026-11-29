import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18059_2
    (hTier1 :
      ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.val < (4 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x2 →
        have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) →
        (58 : ℕ) ≤ x2.size)
    (hTier2 :
      ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        (4 : ℕ) ≤ x1.val → x1.val < (9 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x2 →
        have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) →
        (53 : ℕ) ≤ x2.size)
    (hTier3 :
      ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        (9 : ℕ) ≤ x1.val →
        PEqualNP.MetaComplexity.Monotone2 x2 →
        have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) →
        (49 : ℕ) ≤ x2.size) :
    ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x2 →     have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) → (if ↑x1 < (4 : ℕ) then (58 : ℕ) else if ↑x1 < (9 : ℕ) then (53 : ℕ) else (49 : ℕ)) ≤ x2.size := by
  intro x1 x2 hMono x4 hEval
  by_cases h4 : x1.val < (4 : ℕ)
  · simp only [h4, ↓reduceIte]
    exact hTier1 x1 x2 h4 hMono hEval
  · by_cases h9 : x1.val < (9 : ℕ)
    · simp only [h4, h9, ↓reduceIte]
      exact hTier2 x1 x2 (Nat.le_of_not_lt h4) h9 hMono hEval
    · simp only [h4, h9, ↓reduceIte]
      exact hTier3 x1 x2 (Nat.le_of_not_lt h9) hMono hEval

