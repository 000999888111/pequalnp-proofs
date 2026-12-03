import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7557 : ∀ (u w : Fin 5 → ZMod 3),
  Finset.univ.prod (fun i : Fin 5 =>
    u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) = 0 := by
  intro u w
  by_contra h
  have he := (Finset.prod_ne_zero_iff.mp h)
  have hn (i : Fin 5) : u i ≠ 0 := by
    intro hi
    exact he i (Finset.mem_univ i) (by simp [hi])
  let t (i : Fin 5) := if w i = 0 then u i else w i
  have step : ∀ a b c d : ZMod 3, b ≠ 0 →
      a * (c - d) * (a - d) * (c - b) ≠ 0 →
      (if d = 0 then b else d) = -(if c = 0 then a else c) := by decide
  have hs (i : Fin 5) : t (i + 1) = -t i :=
    step (u i) (u (i + 1)) (w i) (w (i + 1)) (hn _) (he i (Finset.mem_univ i))
  have h1 : t 1 = -t 0 := hs 0
  have h2 : t 2 = -t 1 := hs 1
  have h3 : t 3 = -t 2 := hs 2
  have h4 : t 4 = -t 3 := hs 3
  have h0 : t 0 = -t 4 := hs 4
  rw [h4, h3, h2, h1, neg_neg, neg_neg] at h0
  have hz : ∀ a : ZMod 3, a = -a → a = 0 := by decide
  have ht := hz _ h0
  unfold t at ht
  split at ht
  · exact hn 0 ht
  · contradiction
