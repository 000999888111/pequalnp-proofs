import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18059_3
    (hTier58 :
      ∀ (i : Fin (4 : ℕ)) (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 C →
        have m : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ)].getD ↑i (0 : ℕ);
        (∀ (x : Fin (42 : ℕ) → Bool),
          (∀ (k : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| m).testBit ↑k = Bool.true → x k = Bool.false) →
          (C.eval (List.ofFn x) = Bool.true ↔
            ∃ (a b : Fin (42 : ℕ)),
              (↑a < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑b ∧ (↑b + (21 : ℕ) - ↑a) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
              x a = Bool.true ∧ x b = Bool.true)) →
        (58 : ℕ) ≤ C.size)
    (hTier53 :
      ∀ (i : Fin (5 : ℕ)) (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 C →
        have m : ℕ := [(429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ)].getD ↑i (0 : ℕ);
        (∀ (x : Fin (42 : ℕ) → Bool),
          (∀ (k : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| m).testBit ↑k = Bool.true → x k = Bool.false) →
          (C.eval (List.ofFn x) = Bool.true ↔
            ∃ (a b : Fin (42 : ℕ)),
              (↑a < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑b ∧ (↑b + (21 : ℕ) - ↑a) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
              x a = Bool.true ∧ x b = Bool.true)) →
        (53 : ℕ) ≤ C.size)
    (hTier49 :
      ∀ (i : Fin (5 : ℕ)) (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 C →
        have m : ℕ := [(1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑i (0 : ℕ);
        (∀ (x : Fin (42 : ℕ) → Bool),
          (∀ (k : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| m).testBit ↑k = Bool.true → x k = Bool.false) →
          (C.eval (List.ofFn x) = Bool.true ↔
            ∃ (a b : Fin (42 : ℕ)),
              (↑a < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑b ∧ (↑b + (21 : ℕ) - ↑a) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
              x a = Bool.true ∧ x b = Bool.true)) →
        (49 : ℕ) ≤ C.size) :
    ∀ (x1 : Fin (14 : ℕ)) (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x2 →     have x4 : ℕ := [(693637218693 : ℕ), (214750724172 : ℕ), (43100670213 : ℕ), (2201724715076 : ℕ), (429513539622 : ℕ), (10838245382 : ℕ), (214756769811 : ℕ), (412337856832 : ℕ), (154640061441 : ℕ), (1718003696225 : ℕ), (1387274437386 : ℕ), (3436007392450 : ℕ), (3436108316976 : ℕ), (1168315262978 : ℕ)].getD ↑x1 (0 : ℕ);     (∀ (x5 : Fin (42 : ℕ) → Bool), (∀ (x6 : Fin (42 : ℕ)), ((148193411399 : ℕ) ||| x4).testBit ↑x6 = Bool.true → x5 x6 = Bool.false) → (x2.eval (List.ofFn x5) = Bool.true ↔ (fun (x7 : Fin (42 : ℕ) → Bool) => ∃ (x8 : Fin (42 : ℕ)) (x9 : Fin (42 : ℕ)), (↑x8 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x9 ∧ (↑x9 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x7 x8 = Bool.true ∧ x7 x9 = Bool.true) x5)) → (if ↑x1 < (4 : ℕ) then (58 : ℕ) else if ↑x1 < (9 : ℕ) then (53 : ℕ) else (49 : ℕ)) ≤ x2.size := by
  intro x1 C hM mask hFun
  fin_cases x1
  · exact hTier58 ⟨0, by omega⟩ C hM hFun
  · exact hTier58 ⟨1, by omega⟩ C hM hFun
  · exact hTier58 ⟨2, by omega⟩ C hM hFun
  · exact hTier58 ⟨3, by omega⟩ C hM hFun
  · exact hTier53 ⟨0, by omega⟩ C hM hFun
  · exact hTier53 ⟨1, by omega⟩ C hM hFun
  · exact hTier53 ⟨2, by omega⟩ C hM hFun
  · exact hTier53 ⟨3, by omega⟩ C hM hFun
  · exact hTier53 ⟨4, by omega⟩ C hM hFun
  · exact hTier49 ⟨0, by omega⟩ C hM hFun
  · exact hTier49 ⟨1, by omega⟩ C hM hFun
  · exact hTier49 ⟨2, by omega⟩ C hM hFun
  · exact hTier49 ⟨3, by omega⟩ C hM hFun
  · exact hTier49 ⟨4, by omega⟩ C hM hFun
