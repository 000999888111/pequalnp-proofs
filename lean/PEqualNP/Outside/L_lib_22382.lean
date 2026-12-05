import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_22382 : (∀ (n : ℕ) (a : Fin n → Fin 3 → ℤ) (z : Fin n → Fin 3) (B : ℤ),
  (∀ (v : Fin n) (c : Fin 3), 0 ≤ a v c) →
  (∀ v : Fin n, a v (z v) = 0) →
  (8 : ℤ) ≤ (Finset.univ : Finset (Fin n)).sum (fun v => a v 0 + a v 1 + a v 2) →
  (∀ (x : Fin n → Fin 3 → ℚ),
    (∀ (v : Fin n) (c : Fin 3), 0 ≤ x v c) →
    (∀ v : Fin n, x v 0 + x v 1 + x v 2 = 1) →
    (∀ (u v : Fin n) (c : Fin 3), x u c + x v c ≤ 1) →
    (∀ (k : ℕ) (cyc : Fin (2 * k + 1) → Fin n) (c : Fin 3),
      2 ≤ k →
      (Finset.univ : Finset (Fin (2 * k + 1))).sum (fun i => x (cyc i) c) ≤ (k : ℚ)) →
    (Finset.univ : Finset (Fin n)).sum (fun v =>
      (a v 0 : ℚ) * x v 0 + (a v 1 : ℚ) * x v 1 + (a v 2 : ℚ) * x v 2) < (B : ℚ) + 1) →
  (Finset.univ : Finset (Fin n)).sum (fun v =>
    ((a v 0 : ℚ) + (a v 1 : ℚ) + (a v 2 : ℚ)) * ((1 : ℚ) / 3)) ≤ (B : ℚ)) := by
  intro n a z B _ hz hS hx
  set x : Fin n → Fin 3 → ℚ := fun v c => if c = z v then (1 : ℚ) / 5 else 2 / 5 with hxdef
  have hle : ∀ v c, x v c ≤ 2 / 5 := by
    intro v c
    simp only [hxdef]
    split_ifs <;> norm_num
  have h := hx x
    (by intro v c; simp only [hxdef]; split_ifs <;> norm_num)
    (by
      intro v
      simp only [hxdef]
      generalize z v = c
      fin_cases c <;> simp <;> norm_num)
    (by intro u v c; linarith [hle u c, hle v c])
    (by
      intro k cyc c hk
      have h1 : (Finset.univ : Finset (Fin (2 * k + 1))).sum (fun i => x (cyc i) c) ≤
          (Finset.univ : Finset (Fin (2 * k + 1))).card • ((2 : ℚ) / 5) :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hle (cyc i) c)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
      push_cast at h1
      linarith)
  have hv : ∀ v, (a v 0 : ℚ) * x v 0 + (a v 1 : ℚ) * x v 1 + (a v 2 : ℚ) * x v 2 =
      2 / 5 * ((a v 0 : ℚ) + (a v 1 : ℚ) + (a v 2 : ℚ)) := by
    intro v
    have h0 := hz v
    simp only [hxdef]
    generalize z v = c at h0 ⊢
    fin_cases c <;> simp at h0 ⊢ <;> rw [h0] <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun v _ => hv v), ← Finset.mul_sum] at h
  have hsum : ((Finset.univ : Finset (Fin n)).sum (fun v => ((a v 0 : ℚ) + (a v 1 : ℚ) + (a v 2 : ℚ)))) =
      (((Finset.univ : Finset (Fin n)).sum (fun v => a v 0 + a v 1 + a v 2) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hsum] at h
  rw [← Finset.sum_mul, hsum]
  set S : ℤ := (Finset.univ : Finset (Fin n)).sum (fun v => a v 0 + a v 1 + a v 2)
  have h2 : 2 * S < 5 * B + 5 := by
    have : (2 * S : ℚ) < 5 * B + 5 := by linarith
    exact_mod_cast this
  have h3 : S ≤ 3 * B := by omega
  have h4 : (S : ℚ) ≤ 3 * B := by exact_mod_cast h3
  linarith
