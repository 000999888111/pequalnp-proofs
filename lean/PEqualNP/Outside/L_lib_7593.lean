import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7593 :
∀ {K : Type} [Field K] (n m a b : ℕ)
  (T : Matrix (Fin n) (Fin m) K)
  (Text : Matrix (Fin n × Fin a) (Fin m × Fin b) K),
  (∀ (i : Fin n) (j : Fin m),
    T i j = Finset.univ.sum (fun u : Fin a => Finset.univ.sum (fun v : Fin b => Text (i, u) (j, v)))) →
  Matrix.rank T ≤ Matrix.rank Text := by
  intro K _ n m a b T Text hT
  let P : Matrix (Fin n) (Fin n × Fin a) K := Matrix.of fun i p => if p.1 = i then 1 else 0
  let Q : Matrix (Fin m × Fin b) (Fin m) K := Matrix.of fun q j => if q.1 = j then 1 else 0
  have hfac : T = P * Text * Q := by
    ext i j
    rw [hT i j, Matrix.mul_apply]
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ j' : Fin m, ∀ v : Fin b,
        (Finset.univ.sum fun i' : Fin n => Finset.univ.sum fun u : Fin a =>
          (if i' = i then (1 : K) else 0) * Text (i', u) (j', v)) =
        Finset.univ.sum fun u : Fin a => Text (i, u) (j', v) := by
      intro j' v
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [h1]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      exact Finset.sum_comm
    · intro j' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left (P * Text) Q) (Matrix.rank_mul_le_right P Text)
