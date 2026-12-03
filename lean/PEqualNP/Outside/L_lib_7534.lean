import Mathlib

theorem PEqualNP.Outside.L_lib_7534 :
∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (colour : Fin n → Fin 3) (r : ℤ),
  (∀ v, v ∉ N v) →
  (∀ v w, w ∈ N v ↔ v ∈ N w) →
  (∀ v w, w ∈ N v → colour w ≠ colour v) →
  let x : Fin n → ℤ := fun v => if colour v = 0 then (2 : ℤ) else (-1 : ℤ);
  let y : Fin n → ℤ := fun v =>
    if colour v = 0 then (0 : ℤ) else if colour v = 1 then (1 : ℤ) else (-1 : ℤ);
  let bh : (Fin n → ℤ) → Fin n → ℤ := fun f v =>
    (r ^ 2 - 1 + ((N v).card : ℤ)) * f v - r * (N v).sum f;
  let quad : ℤ := (Finset.univ : Finset (Fin n)).sum
    (fun v => x v * bh x v + 3 * (y v * bh y v));
  let degSum : ℤ := (Finset.univ : Finset (Fin n)).sum (fun v => ((N v).card : ℤ));
  quad = 4 * (r ^ 2 - 1) * (n : ℤ) + 2 * (r + 2) * degSum ∧
    (r = -2 → quad = 12 * (n : ℤ)) ∧
    (r < -2 → 2 * (r ^ 2 - 1) * (n : ℤ) < (-(r + 2)) * degSum → quad < 0) := by
  intro n N colour r _ _ hcolour x y bh quad degSum
  have hnorm (v : Fin n) : x v * x v + 3 * (y v * y v) = 4 := by
    dsimp [x, y]
    generalize colour v = c
    fin_cases c <;> decide
  have hedge (v w : Fin n) (hw : w ∈ N v) :
      x v * x w + 3 * (y v * y w) = -2 := by
    have h := hcolour v w hw
    dsimp [x, y]
    generalize colour v = a at h ⊢
    generalize colour w = b at h ⊢
    fin_cases a <;> fin_cases b <;> (first | contradiction | decide)
  have hcross (v : Fin n) :
      x v * (N v).sum x + (3 * y v) * (N v).sum y = -2 * ((N v).card : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = (N v).sum (fun _ => (-2 : ℤ)) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [mul_assoc]
        exact hedge v w hw
      _ = _ := by simp [mul_comm]
  have hvertex (v : Fin n) :
      x v * bh x v + 3 * (y v * bh y v) =
        4 * (r ^ 2 - 1) + (2 * (r + 2)) * ((N v).card : ℤ) := by
    calc
      _ = (r ^ 2 - 1 + ((N v).card : ℤ)) * (x v * x v + 3 * (y v * y v)) -
          r * (x v * (N v).sum x + (3 * y v) * (N v).sum y) := by
        dsimp only [bh]
        ring
      _ = _ := by rw [hnorm, hcross]; ring
  have hquad : quad = 4 * (r ^ 2 - 1) * (n : ℤ) + 2 * (r + 2) * degSum := by
    calc
      quad = (Finset.univ : Finset (Fin n)).sum (fun v =>
          4 * (r ^ 2 - 1) + (2 * (r + 2)) * ((N v).card : ℤ)) :=
        Finset.sum_congr rfl (fun v _ => hvertex v)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [degSum]
        ring
  refine ⟨hquad, ?_, ?_⟩
  · intro hr
    rw [hquad, hr]
    norm_num
  · intro _ h
    rw [hquad]
    calc
      _ = 2 * (2 * (r ^ 2 - 1) * (n : ℤ) - (-(r + 2)) * degSum) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (by decide) (sub_neg.mpr h)
