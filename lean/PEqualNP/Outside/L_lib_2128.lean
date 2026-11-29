import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2128

open Finset

def insertPick {n m : ℕ} (p : Fin (m + 1)) (f : Fin n ↪ Fin m) :
    Fin (n + 1) ↪ Fin (m + 1) :=
  Fin.Embedding.cons (f.trans (finSuccAboveEquiv p).asEmbedding) (a := p) (by
    rintro ⟨i, hi⟩
    exact ((finSuccAboveEquiv p) (f i)).property hi)

theorem insertPick_zero {n m : ℕ} (p : Fin (m + 1)) (f : Fin n ↪ Fin m) :
    insertPick p f 0 = p := rfl

theorem insertPick_succ {n m : ℕ} (p : Fin (m + 1)) (f : Fin n ↪ Fin m)
    (i : Fin n) : insertPick p f i.succ = p.succAbove (f i) := rfl

noncomputable def pickEquiv (n m : ℕ) :
    Fin (m + 1) × (Fin n ↪ Fin m) ≃ (Fin (n + 1) ↪ Fin (m + 1)) :=
  Equiv.ofBijective (fun pf => insertPick pf.1 pf.2) (by
    constructor
    · rintro ⟨p, f⟩ ⟨q, g⟩ h
      have hpq : p = q := congrArg (fun e : Fin (n + 1) ↪ Fin (m + 1) => e 0) h
      subst q
      congr 1
      apply Function.Embedding.ext
      intro i
      apply Fin.succAbove_right_injective
      exact congrArg (fun e : Fin (n + 1) ↪ Fin (m + 1) => e i.succ) h
    · intro e
      let p := e 0
      let f : Fin n ↪ Fin m :=
        ((Fin.Embedding.tail e).codRestrict {j : Fin (m + 1) | j ≠ p} (fun i hi =>
          Fin.succ_ne_zero i (e.injective hi))).trans (finSuccAboveEquiv p).symm.toEmbedding
      refine ⟨(p, f), ?_⟩
      apply Function.Embedding.ext
      intro i
      change insertPick p f i = e i
      refine Fin.cases rfl (fun j => ?_) i
      rw [insertPick_succ]
      exact congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply
        ⟨e j.succ, fun h => Fin.succ_ne_zero j (e.injective h)⟩))

theorem ip41 (p : Fin 5) (f : Fin 3 ↪ Fin 4) : insertPick p f 1 = p.succAbove (f 0) := rfl
theorem ip42 (p : Fin 5) (f : Fin 3 ↪ Fin 4) : insertPick p f 2 = p.succAbove (f 1) := rfl
theorem ip43 (p : Fin 5) (f : Fin 3 ↪ Fin 4) : insertPick p f 3 = p.succAbove (f 2) := rfl
theorem ip31 (p : Fin 4) (f : Fin 2 ↪ Fin 3) : insertPick p f 1 = p.succAbove (f 0) := rfl
theorem ip32 (p : Fin 4) (f : Fin 2 ↪ Fin 3) : insertPick p f 2 = p.succAbove (f 1) := rfl
theorem ip21 (p : Fin 3) (f : Fin 1 ↪ Fin 2) : insertPick p f 1 = p.succAbove (f 0) := rfl

theorem sumPick {n m : ℕ} (g : (Fin (n + 1) ↪ Fin (m + 1)) → ℂ) :
    (∑ f, g f) = ∑ j : Fin (m + 1), ∑ f : Fin n ↪ Fin m, g (insertPick j f) := by
  rw [← (pickEquiv n m).sum_comp g, Fintype.sum_prod_type]
  rfl

noncomputable def per4 (Y : Fin 4 × Fin 5 → ℂ) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, Y (i, f i)

def e1f (Y : Fin 4 × Fin 5 → ℂ) (f : Fin 4 ↪ Fin 5) : ℂ :=
  Y (0, f 0) + Y (1, f 1) + Y (2, f 2) + Y (3, f 3)

def e2f (Y : Fin 4 × Fin 5 → ℂ) (f : Fin 4 ↪ Fin 5) : ℂ :=
  Y (0, f 0) * Y (1, f 1) + Y (0, f 0) * Y (2, f 2) + Y (0, f 0) * Y (3, f 3) +
  Y (1, f 1) * Y (2, f 2) + Y (1, f 1) * Y (3, f 3) + Y (2, f 2) * Y (3, f 3)

def e3f (Y : Fin 4 × Fin 5 → ℂ) (f : Fin 4 ↪ Fin 5) : ℂ :=
  Y (0, f 0) * Y (1, f 1) * Y (2, f 2) + Y (0, f 0) * Y (1, f 1) * Y (3, f 3) +
  Y (0, f 0) * Y (2, f 2) * Y (3, f 3) + Y (1, f 1) * Y (2, f 2) * Y (3, f 3)

theorem card_emb45 : Fintype.card (Fin 4 ↪ Fin 5) = 120 := by
  rw [Fintype.card_embedding_eq]; simp [Nat.descFactorial]

theorem E_smul (Y : Fin 4 × Fin 5 → ℂ) (t : ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + (t • Y) (i, f i))) =
      120 + t * (∑ f, e1f Y f) + t ^ 2 * (∑ f, e2f Y f) + t ^ 3 * (∑ f, e3f Y f)
        + t ^ 4 * per4 Y := by
  have h : ∀ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + (t • Y) (i, f i)) =
      1 + t * e1f Y f + t ^ 2 * e2f Y f + t ^ 3 * e3f Y f + t ^ 4 * ∏ i, Y (i, f i) := by
    intro f
    simp only [Fin.prod_univ_four, e1f, e2f, e3f, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, per4, Finset.sum_const,
    Finset.card_univ, card_emb45]
  norm_num

theorem quartic_zero (c1 c2 c3 c4 : ℂ)
    (h : ∀ t : ℂ, t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 2 * (h1 - hm1) / 3 - (h2 - hm2) / 12
  · linear_combination 2 * (h1 + hm1) / 3 - (h2 + hm2) / 24
  · linear_combination (h2 - hm2) / 12 - (h1 - hm1) / 6
  · linear_combination (h2 + hm2) / 24 - (h1 + hm1) / 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem e2_sum (Y : Fin 4 × Fin 5 → ℂ) :
    (∑ f, e2f Y f) =
      6 * ((∑ j, Y (0, j)) * (∑ j, Y (1, j)) + (∑ j, Y (0, j)) * (∑ j, Y (2, j)) +
        (∑ j, Y (0, j)) * (∑ j, Y (3, j)) + (∑ j, Y (1, j)) * (∑ j, Y (2, j)) +
        (∑ j, Y (1, j)) * (∑ j, Y (3, j)) + (∑ j, Y (2, j)) * (∑ j, Y (3, j)))
      - 3 * ∑ j, (∑ i, Y (i, j)) ^ 2 + 3 * ∑ i, ∑ j, Y (i, j) ^ 2 := by
  simp only [sumPick (n := 3) (m := 4), sumPick (n := 2) (m := 3),
    sumPick (n := 1) (m := 2), sumPick (n := 0) (m := 1)]
  simp only [Fintype.sum_unique, Fin.sum_univ_succ, Fin.sum_univ_zero, e2f,
    Fin.isValue]
  simp only [ip41, ip42, ip43, ip31, ip32, ip21, insertPick_zero]
  simp +decide [Fin.succAbove, Fin.sum_univ_succ]
  ring

theorem L_facts (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ))
    (hL : ∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120)
    (Y : Fin 4 × Fin 5 → ℂ) (hY : Y ∈ L) :
    per4 Y = 0 ∧ (∑ i, ∑ j, Y (i, j) ^ 2) = 0 := by
  have key : ∀ t : ℂ, t * (∑ f, e1f Y f) + t ^ 2 * (∑ f, e2f Y f) + t ^ 3 * (∑ f, e3f Y f)
      + t ^ 4 * per4 Y = 0 := by
    intro t
    have h := (hL (t • Y) (L.smul_mem t hY)).2.2
    rw [E_smul] at h
    linear_combination h
  obtain ⟨-, h2, -, h4⟩ := quartic_zero _ _ _ _ key
  refine ⟨h4, ?_⟩
  obtain ⟨hr, hc, -⟩ := hL Y hY
  rw [e2_sum] at h2
  simp only [hr, hc] at h2
  have : (3 : ℂ) * ∑ i, ∑ j, Y (i, j) ^ 2 = 0 := by
    simpa using h2
  simpa using this

theorem sq_add_sum (X W : Fin 4 × Fin 5 → ℂ) :
    (∑ i, ∑ j, (X + W) (i, j) ^ 2) = (∑ i, ∑ j, X (i, j) ^ 2) +
      2 * (∑ i, ∑ j, X (i, j) * W (i, j)) + (∑ i, ∑ j, W (i, j) ^ 2) := by
  simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem isotropy (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ))
    (hL : ∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120)
    (X W : Fin 4 × Fin 5 → ℂ) (hX : X ∈ L) (hW : W ∈ L) :
    (∑ i, ∑ j, X (i, j) * W (i, j)) = 0 := by
  have h1 := (L_facts L hL X hX).2
  have h2 := (L_facts L hL W hW).2
  have h3 := (L_facts L hL (X + W) (L.add_mem hX hW)).2
  rw [sq_add_sum, h1, h2] at h3
  linear_combination h3 / 2

noncomputable def a1 (X W : Fin 4 × Fin 5 → ℂ) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, W (0, f 0) * X (1, f 1) * X (2, f 2) * X (3, f 3)

noncomputable def a2 (X W : Fin 4 × Fin 5 → ℂ) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, W (0, f 0) * (W (1, f 1) * X (2, f 2) * X (3, f 3) +
    X (1, f 1) * W (2, f 2) * X (3, f 3) + X (1, f 1) * X (2, f 2) * W (3, f 3))

noncomputable def a3 (X W : Fin 4 × Fin 5 → ℂ) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, W (0, f 0) * (W (1, f 1) * W (2, f 2) * X (3, f 3) +
    W (1, f 1) * X (2, f 2) * W (3, f 3) + X (1, f 1) * W (2, f 2) * W (3, f 3))

theorem per4_lin (X W : Fin 4 × Fin 5 → ℂ) (h0 : ∀ j, X (0, j) = 0) (t : ℂ) :
    per4 (X + t • W) = t * a1 X W + t ^ 2 * a2 X W + t ^ 3 * a3 X W + t ^ 4 * per4 W := by
  have h : ∀ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (X + t • W) (i, f i) =
      t * (W (0, f 0) * X (1, f 1) * X (2, f 2) * X (3, f 3)) +
      t ^ 2 * (W (0, f 0) * (W (1, f 1) * X (2, f 2) * X (3, f 3) +
        X (1, f 1) * W (2, f 2) * X (3, f 3) + X (1, f 1) * X (2, f 2) * W (3, f 3))) +
      t ^ 3 * (W (0, f 0) * (W (1, f 1) * W (2, f 2) * X (3, f 3) +
        W (1, f 1) * X (2, f 2) * W (3, f 3) + X (1, f 1) * W (2, f 2) * W (3, f 3))) +
      t ^ 4 * ∏ i : Fin 4, W (i, f i) := by
    intro f
    simp only [Fin.prod_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
    ring
  unfold per4
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, a1, a2, a3]

theorem coeffs_zero (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ))
    (hL : ∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120)
    (X W : Fin 4 × Fin 5 → ℂ) (hX : X ∈ L) (hW : W ∈ L) (h0 : ∀ j, X (0, j) = 0) :
    a1 X W = 0 ∧ a2 X W = 0 := by
  have key : ∀ t : ℂ, t * a1 X W + t ^ 2 * a2 X W + t ^ 3 * a3 X W + t ^ 4 * per4 W = 0 := by
    intro t
    rw [← per4_lin X W h0 t]
    exact (L_facts L hL _ (L.add_mem hX (L.smul_mem t hW))).1
  obtain ⟨h1, h2, -, -⟩ := quartic_zero _ _ _ _ key
  exact ⟨h1, h2⟩

def P3 (X : Fin 4 × Fin 5 → ℂ) (a b c : Fin 5) : ℂ :=
  X (1, a) * X (2, b) * X (3, c) + X (1, a) * X (2, c) * X (3, b) +
  X (1, b) * X (2, a) * X (3, c) + X (1, b) * X (2, c) * X (3, a) +
  X (1, c) * X (2, a) * X (3, b) + X (1, c) * X (2, b) * X (3, a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem a1_col4 (X W : Fin 4 × Fin 5 → ℂ) (h4 : ∀ i, X (i, 4) = 0) :
    a1 X W = W (0, 0) * P3 X 1 2 3 + W (0, 1) * P3 X 0 2 3 + W (0, 2) * P3 X 0 1 3 +
      W (0, 3) * P3 X 0 1 2 +
      W (0, 4) * (P3 X 1 2 3 + P3 X 0 2 3 + P3 X 0 1 3 + P3 X 0 1 2) := by
  unfold a1
  simp only [sumPick (n := 3) (m := 4), sumPick (n := 2) (m := 3),
    sumPick (n := 1) (m := 2), sumPick (n := 0) (m := 1)]
  simp only [Fintype.sum_unique, Fin.sum_univ_succ, Fin.isValue]
  simp only [ip41, ip42, ip43, ip31, ip32, ip21, insertPick_zero]
  simp +decide [Fin.succAbove, h4, P3]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem a2_col4 (X W : Fin 4 × Fin 5 → ℂ) (h4 : ∀ i, X (i, 4) = 0) :
    a2 X W =
      W (0, 0) * W (1, 1) * X (2, 2) * X (3, 3) +
      W (0, 0) * X (1, 1) * W (2, 2) * X (3, 3) +
      W (0, 0) * X (1, 1) * X (2, 2) * W (3, 3) +
      W (0, 0) * X (1, 1) * X (2, 2) * W (3, 4) +
      W (0, 0) * W (1, 1) * X (2, 3) * X (3, 2) +
      W (0, 0) * X (1, 1) * W (2, 3) * X (3, 2) +
      W (0, 0) * X (1, 1) * X (2, 3) * W (3, 2) +
      W (0, 0) * X (1, 1) * X (2, 3) * W (3, 4) +
      W (0, 0) * X (1, 1) * W (2, 4) * X (3, 2) +
      W (0, 0) * X (1, 1) * W (2, 4) * X (3, 3) +
      W (0, 0) * W (1, 2) * X (2, 1) * X (3, 3) +
      W (0, 0) * X (1, 2) * W (2, 1) * X (3, 3) +
      W (0, 0) * X (1, 2) * X (2, 1) * W (3, 3) +
      W (0, 0) * X (1, 2) * X (2, 1) * W (3, 4) +
      W (0, 0) * W (1, 2) * X (2, 3) * X (3, 1) +
      W (0, 0) * X (1, 2) * W (2, 3) * X (3, 1) +
      W (0, 0) * X (1, 2) * X (2, 3) * W (3, 1) +
      W (0, 0) * X (1, 2) * X (2, 3) * W (3, 4) +
      W (0, 0) * X (1, 2) * W (2, 4) * X (3, 1) +
      W (0, 0) * X (1, 2) * W (2, 4) * X (3, 3) +
      W (0, 0) * W (1, 3) * X (2, 1) * X (3, 2) +
      W (0, 0) * X (1, 3) * W (2, 1) * X (3, 2) +
      W (0, 0) * X (1, 3) * X (2, 1) * W (3, 2) +
      W (0, 0) * X (1, 3) * X (2, 1) * W (3, 4) +
      W (0, 0) * W (1, 3) * X (2, 2) * X (3, 1) +
      W (0, 0) * X (1, 3) * W (2, 2) * X (3, 1) +
      W (0, 0) * X (1, 3) * X (2, 2) * W (3, 1) +
      W (0, 0) * X (1, 3) * X (2, 2) * W (3, 4) +
      W (0, 0) * X (1, 3) * W (2, 4) * X (3, 1) +
      W (0, 0) * X (1, 3) * W (2, 4) * X (3, 2) +
      W (0, 0) * W (1, 4) * X (2, 1) * X (3, 2) +
      W (0, 0) * W (1, 4) * X (2, 1) * X (3, 3) +
      W (0, 0) * W (1, 4) * X (2, 2) * X (3, 1) +
      W (0, 0) * W (1, 4) * X (2, 2) * X (3, 3) +
      W (0, 0) * W (1, 4) * X (2, 3) * X (3, 1) +
      W (0, 0) * W (1, 4) * X (2, 3) * X (3, 2) +
      W (0, 1) * W (1, 0) * X (2, 2) * X (3, 3) +
      W (0, 1) * X (1, 0) * W (2, 2) * X (3, 3) +
      W (0, 1) * X (1, 0) * X (2, 2) * W (3, 3) +
      W (0, 1) * X (1, 0) * X (2, 2) * W (3, 4) +
      W (0, 1) * W (1, 0) * X (2, 3) * X (3, 2) +
      W (0, 1) * X (1, 0) * W (2, 3) * X (3, 2) +
      W (0, 1) * X (1, 0) * X (2, 3) * W (3, 2) +
      W (0, 1) * X (1, 0) * X (2, 3) * W (3, 4) +
      W (0, 1) * X (1, 0) * W (2, 4) * X (3, 2) +
      W (0, 1) * X (1, 0) * W (2, 4) * X (3, 3) +
      W (0, 1) * W (1, 2) * X (2, 0) * X (3, 3) +
      W (0, 1) * X (1, 2) * W (2, 0) * X (3, 3) +
      W (0, 1) * X (1, 2) * X (2, 0) * W (3, 3) +
      W (0, 1) * X (1, 2) * X (2, 0) * W (3, 4) +
      W (0, 1) * W (1, 2) * X (2, 3) * X (3, 0) +
      W (0, 1) * X (1, 2) * W (2, 3) * X (3, 0) +
      W (0, 1) * X (1, 2) * X (2, 3) * W (3, 0) +
      W (0, 1) * X (1, 2) * X (2, 3) * W (3, 4) +
      W (0, 1) * X (1, 2) * W (2, 4) * X (3, 0) +
      W (0, 1) * X (1, 2) * W (2, 4) * X (3, 3) +
      W (0, 1) * W (1, 3) * X (2, 0) * X (3, 2) +
      W (0, 1) * X (1, 3) * W (2, 0) * X (3, 2) +
      W (0, 1) * X (1, 3) * X (2, 0) * W (3, 2) +
      W (0, 1) * X (1, 3) * X (2, 0) * W (3, 4) +
      W (0, 1) * W (1, 3) * X (2, 2) * X (3, 0) +
      W (0, 1) * X (1, 3) * W (2, 2) * X (3, 0) +
      W (0, 1) * X (1, 3) * X (2, 2) * W (3, 0) +
      W (0, 1) * X (1, 3) * X (2, 2) * W (3, 4) +
      W (0, 1) * X (1, 3) * W (2, 4) * X (3, 0) +
      W (0, 1) * X (1, 3) * W (2, 4) * X (3, 2) +
      W (0, 1) * W (1, 4) * X (2, 0) * X (3, 2) +
      W (0, 1) * W (1, 4) * X (2, 0) * X (3, 3) +
      W (0, 1) * W (1, 4) * X (2, 2) * X (3, 0) +
      W (0, 1) * W (1, 4) * X (2, 2) * X (3, 3) +
      W (0, 1) * W (1, 4) * X (2, 3) * X (3, 0) +
      W (0, 1) * W (1, 4) * X (2, 3) * X (3, 2) +
      W (0, 2) * W (1, 0) * X (2, 1) * X (3, 3) +
      W (0, 2) * X (1, 0) * W (2, 1) * X (3, 3) +
      W (0, 2) * X (1, 0) * X (2, 1) * W (3, 3) +
      W (0, 2) * X (1, 0) * X (2, 1) * W (3, 4) +
      W (0, 2) * W (1, 0) * X (2, 3) * X (3, 1) +
      W (0, 2) * X (1, 0) * W (2, 3) * X (3, 1) +
      W (0, 2) * X (1, 0) * X (2, 3) * W (3, 1) +
      W (0, 2) * X (1, 0) * X (2, 3) * W (3, 4) +
      W (0, 2) * X (1, 0) * W (2, 4) * X (3, 1) +
      W (0, 2) * X (1, 0) * W (2, 4) * X (3, 3) +
      W (0, 2) * W (1, 1) * X (2, 0) * X (3, 3) +
      W (0, 2) * X (1, 1) * W (2, 0) * X (3, 3) +
      W (0, 2) * X (1, 1) * X (2, 0) * W (3, 3) +
      W (0, 2) * X (1, 1) * X (2, 0) * W (3, 4) +
      W (0, 2) * W (1, 1) * X (2, 3) * X (3, 0) +
      W (0, 2) * X (1, 1) * W (2, 3) * X (3, 0) +
      W (0, 2) * X (1, 1) * X (2, 3) * W (3, 0) +
      W (0, 2) * X (1, 1) * X (2, 3) * W (3, 4) +
      W (0, 2) * X (1, 1) * W (2, 4) * X (3, 0) +
      W (0, 2) * X (1, 1) * W (2, 4) * X (3, 3) +
      W (0, 2) * W (1, 3) * X (2, 0) * X (3, 1) +
      W (0, 2) * X (1, 3) * W (2, 0) * X (3, 1) +
      W (0, 2) * X (1, 3) * X (2, 0) * W (3, 1) +
      W (0, 2) * X (1, 3) * X (2, 0) * W (3, 4) +
      W (0, 2) * W (1, 3) * X (2, 1) * X (3, 0) +
      W (0, 2) * X (1, 3) * W (2, 1) * X (3, 0) +
      W (0, 2) * X (1, 3) * X (2, 1) * W (3, 0) +
      W (0, 2) * X (1, 3) * X (2, 1) * W (3, 4) +
      W (0, 2) * X (1, 3) * W (2, 4) * X (3, 0) +
      W (0, 2) * X (1, 3) * W (2, 4) * X (3, 1) +
      W (0, 2) * W (1, 4) * X (2, 0) * X (3, 1) +
      W (0, 2) * W (1, 4) * X (2, 0) * X (3, 3) +
      W (0, 2) * W (1, 4) * X (2, 1) * X (3, 0) +
      W (0, 2) * W (1, 4) * X (2, 1) * X (3, 3) +
      W (0, 2) * W (1, 4) * X (2, 3) * X (3, 0) +
      W (0, 2) * W (1, 4) * X (2, 3) * X (3, 1) +
      W (0, 3) * W (1, 0) * X (2, 1) * X (3, 2) +
      W (0, 3) * X (1, 0) * W (2, 1) * X (3, 2) +
      W (0, 3) * X (1, 0) * X (2, 1) * W (3, 2) +
      W (0, 3) * X (1, 0) * X (2, 1) * W (3, 4) +
      W (0, 3) * W (1, 0) * X (2, 2) * X (3, 1) +
      W (0, 3) * X (1, 0) * W (2, 2) * X (3, 1) +
      W (0, 3) * X (1, 0) * X (2, 2) * W (3, 1) +
      W (0, 3) * X (1, 0) * X (2, 2) * W (3, 4) +
      W (0, 3) * X (1, 0) * W (2, 4) * X (3, 1) +
      W (0, 3) * X (1, 0) * W (2, 4) * X (3, 2) +
      W (0, 3) * W (1, 1) * X (2, 0) * X (3, 2) +
      W (0, 3) * X (1, 1) * W (2, 0) * X (3, 2) +
      W (0, 3) * X (1, 1) * X (2, 0) * W (3, 2) +
      W (0, 3) * X (1, 1) * X (2, 0) * W (3, 4) +
      W (0, 3) * W (1, 1) * X (2, 2) * X (3, 0) +
      W (0, 3) * X (1, 1) * W (2, 2) * X (3, 0) +
      W (0, 3) * X (1, 1) * X (2, 2) * W (3, 0) +
      W (0, 3) * X (1, 1) * X (2, 2) * W (3, 4) +
      W (0, 3) * X (1, 1) * W (2, 4) * X (3, 0) +
      W (0, 3) * X (1, 1) * W (2, 4) * X (3, 2) +
      W (0, 3) * W (1, 2) * X (2, 0) * X (3, 1) +
      W (0, 3) * X (1, 2) * W (2, 0) * X (3, 1) +
      W (0, 3) * X (1, 2) * X (2, 0) * W (3, 1) +
      W (0, 3) * X (1, 2) * X (2, 0) * W (3, 4) +
      W (0, 3) * W (1, 2) * X (2, 1) * X (3, 0) +
      W (0, 3) * X (1, 2) * W (2, 1) * X (3, 0) +
      W (0, 3) * X (1, 2) * X (2, 1) * W (3, 0) +
      W (0, 3) * X (1, 2) * X (2, 1) * W (3, 4) +
      W (0, 3) * X (1, 2) * W (2, 4) * X (3, 0) +
      W (0, 3) * X (1, 2) * W (2, 4) * X (3, 1) +
      W (0, 3) * W (1, 4) * X (2, 0) * X (3, 1) +
      W (0, 3) * W (1, 4) * X (2, 0) * X (3, 2) +
      W (0, 3) * W (1, 4) * X (2, 1) * X (3, 0) +
      W (0, 3) * W (1, 4) * X (2, 1) * X (3, 2) +
      W (0, 3) * W (1, 4) * X (2, 2) * X (3, 0) +
      W (0, 3) * W (1, 4) * X (2, 2) * X (3, 1) +
      W (0, 4) * W (1, 0) * X (2, 1) * X (3, 2) +
      W (0, 4) * X (1, 0) * W (2, 1) * X (3, 2) +
      W (0, 4) * X (1, 0) * X (2, 1) * W (3, 2) +
      W (0, 4) * W (1, 0) * X (2, 1) * X (3, 3) +
      W (0, 4) * X (1, 0) * W (2, 1) * X (3, 3) +
      W (0, 4) * X (1, 0) * X (2, 1) * W (3, 3) +
      W (0, 4) * W (1, 0) * X (2, 2) * X (3, 1) +
      W (0, 4) * X (1, 0) * W (2, 2) * X (3, 1) +
      W (0, 4) * X (1, 0) * X (2, 2) * W (3, 1) +
      W (0, 4) * W (1, 0) * X (2, 2) * X (3, 3) +
      W (0, 4) * X (1, 0) * W (2, 2) * X (3, 3) +
      W (0, 4) * X (1, 0) * X (2, 2) * W (3, 3) +
      W (0, 4) * W (1, 0) * X (2, 3) * X (3, 1) +
      W (0, 4) * X (1, 0) * W (2, 3) * X (3, 1) +
      W (0, 4) * X (1, 0) * X (2, 3) * W (3, 1) +
      W (0, 4) * W (1, 0) * X (2, 3) * X (3, 2) +
      W (0, 4) * X (1, 0) * W (2, 3) * X (3, 2) +
      W (0, 4) * X (1, 0) * X (2, 3) * W (3, 2) +
      W (0, 4) * W (1, 1) * X (2, 0) * X (3, 2) +
      W (0, 4) * X (1, 1) * W (2, 0) * X (3, 2) +
      W (0, 4) * X (1, 1) * X (2, 0) * W (3, 2) +
      W (0, 4) * W (1, 1) * X (2, 0) * X (3, 3) +
      W (0, 4) * X (1, 1) * W (2, 0) * X (3, 3) +
      W (0, 4) * X (1, 1) * X (2, 0) * W (3, 3) +
      W (0, 4) * W (1, 1) * X (2, 2) * X (3, 0) +
      W (0, 4) * X (1, 1) * W (2, 2) * X (3, 0) +
      W (0, 4) * X (1, 1) * X (2, 2) * W (3, 0) +
      W (0, 4) * W (1, 1) * X (2, 2) * X (3, 3) +
      W (0, 4) * X (1, 1) * W (2, 2) * X (3, 3) +
      W (0, 4) * X (1, 1) * X (2, 2) * W (3, 3) +
      W (0, 4) * W (1, 1) * X (2, 3) * X (3, 0) +
      W (0, 4) * X (1, 1) * W (2, 3) * X (3, 0) +
      W (0, 4) * X (1, 1) * X (2, 3) * W (3, 0) +
      W (0, 4) * W (1, 1) * X (2, 3) * X (3, 2) +
      W (0, 4) * X (1, 1) * W (2, 3) * X (3, 2) +
      W (0, 4) * X (1, 1) * X (2, 3) * W (3, 2) +
      W (0, 4) * W (1, 2) * X (2, 0) * X (3, 1) +
      W (0, 4) * X (1, 2) * W (2, 0) * X (3, 1) +
      W (0, 4) * X (1, 2) * X (2, 0) * W (3, 1) +
      W (0, 4) * W (1, 2) * X (2, 0) * X (3, 3) +
      W (0, 4) * X (1, 2) * W (2, 0) * X (3, 3) +
      W (0, 4) * X (1, 2) * X (2, 0) * W (3, 3) +
      W (0, 4) * W (1, 2) * X (2, 1) * X (3, 0) +
      W (0, 4) * X (1, 2) * W (2, 1) * X (3, 0) +
      W (0, 4) * X (1, 2) * X (2, 1) * W (3, 0) +
      W (0, 4) * W (1, 2) * X (2, 1) * X (3, 3) +
      W (0, 4) * X (1, 2) * W (2, 1) * X (3, 3) +
      W (0, 4) * X (1, 2) * X (2, 1) * W (3, 3) +
      W (0, 4) * W (1, 2) * X (2, 3) * X (3, 0) +
      W (0, 4) * X (1, 2) * W (2, 3) * X (3, 0) +
      W (0, 4) * X (1, 2) * X (2, 3) * W (3, 0) +
      W (0, 4) * W (1, 2) * X (2, 3) * X (3, 1) +
      W (0, 4) * X (1, 2) * W (2, 3) * X (3, 1) +
      W (0, 4) * X (1, 2) * X (2, 3) * W (3, 1) +
      W (0, 4) * W (1, 3) * X (2, 0) * X (3, 1) +
      W (0, 4) * X (1, 3) * W (2, 0) * X (3, 1) +
      W (0, 4) * X (1, 3) * X (2, 0) * W (3, 1) +
      W (0, 4) * W (1, 3) * X (2, 0) * X (3, 2) +
      W (0, 4) * X (1, 3) * W (2, 0) * X (3, 2) +
      W (0, 4) * X (1, 3) * X (2, 0) * W (3, 2) +
      W (0, 4) * W (1, 3) * X (2, 1) * X (3, 0) +
      W (0, 4) * X (1, 3) * W (2, 1) * X (3, 0) +
      W (0, 4) * X (1, 3) * X (2, 1) * W (3, 0) +
      W (0, 4) * W (1, 3) * X (2, 1) * X (3, 2) +
      W (0, 4) * X (1, 3) * W (2, 1) * X (3, 2) +
      W (0, 4) * X (1, 3) * X (2, 1) * W (3, 2) +
      W (0, 4) * W (1, 3) * X (2, 2) * X (3, 0) +
      W (0, 4) * X (1, 3) * W (2, 2) * X (3, 0) +
      W (0, 4) * X (1, 3) * X (2, 2) * W (3, 0) +
      W (0, 4) * W (1, 3) * X (2, 2) * X (3, 1) +
      W (0, 4) * X (1, 3) * W (2, 2) * X (3, 1) +
      W (0, 4) * X (1, 3) * X (2, 2) * W (3, 1) := by
  unfold a2
  simp only [sumPick (n := 3) (m := 4), sumPick (n := 2) (m := 3),
    sumPick (n := 1) (m := 2), sumPick (n := 0) (m := 1)]
  simp only [Fintype.sum_unique, Fin.sum_univ_succ, Fin.isValue]
  simp only [ip41, ip42, ip43, ip31, ip32, ip21, insertPick_zero]
  simp +decide [Fin.succAbove, h4]
  ring

def cfgE (p r ω : ℂ) (ua ub va vb : Fin 5) (i : Fin 4) (j : Fin 5) : ℂ :=
  (if j = ua then p else if j = ub then -p else 0) *
    (if i = 1 then 1 else if i = 2 then ω else if i = 3 then -(1 + ω) else 0) +
  (if j = va then r else if j = vb then -r else 0) *
    (if i = 1 then 1 else if i = 2 then -(1 + ω) else if i = 3 then ω else 0)

def cfgE1 (p r : ℂ) (ua ub va vb : Fin 5) (i : Fin 4) (j : Fin 5) : ℂ :=
  (if j = ua then p else if j = ub then -p else 0) *
    (if i = 2 then 1 else if i = 3 then -1 else 0) +
  (if j = va then r else if j = vb then -r else 0) *
    (if i = 2 then -1 else if i = 3 then 1 else 0)

def cfgX1 (p r : ℂ) (ua ub va vb : Fin 5) : Fin 4 × Fin 5 → ℂ :=
  fun ij => cfgE1 p r ua ub va vb ij.1 ij.2

theorem cfgX1_apply (p r : ℂ) (ua ub va vb : Fin 5) (i : Fin 4) (j : Fin 5) :
    cfgX1 p r ua ub va vb (i, j) = cfgE1 p r ua ub va vb i j := rfl

set_option maxHeartbeats 8000000 in
theorem cert_0123 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 0 1 2 3 i j)
    (hWa : W (0, 0) = -p ^ 3) (hWb : W (0, 1) = p ^ 3) (hWc : W (0, 2) = -r ^ 3)
    (hWd : W (0, 3) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 0 1 2 3 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 0 1 2 3) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 0 1 2 3) W) * hω - (ω ^ 2 + ω + 1) * hq

set_option maxHeartbeats 8000000 in
theorem cert_2301 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 2 3 0 1 i j)
    (hWa : W (0, 2) = -p ^ 3) (hWb : W (0, 3) = p ^ 3) (hWc : W (0, 0) = -r ^ 3)
    (hWd : W (0, 1) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 2 3 0 1 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 2 3 0 1) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 2 3 0 1) W) * hω - (ω ^ 2 + ω + 1) * hq

set_option maxHeartbeats 8000000 in
theorem cert_0213 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 0 2 1 3 i j)
    (hWa : W (0, 0) = -p ^ 3) (hWb : W (0, 2) = p ^ 3) (hWc : W (0, 1) = -r ^ 3)
    (hWd : W (0, 3) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 0 2 1 3 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 0 2 1 3) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 0 2 1 3) W) * hω - (ω ^ 2 + ω + 1) * hq

set_option maxHeartbeats 8000000 in
theorem cert_1302 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 1 3 0 2 i j)
    (hWa : W (0, 1) = -p ^ 3) (hWb : W (0, 3) = p ^ 3) (hWc : W (0, 0) = -r ^ 3)
    (hWd : W (0, 2) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 1 3 0 2 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 1 3 0 2) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 1 3 0 2) W) * hω - (ω ^ 2 + ω + 1) * hq

set_option maxHeartbeats 8000000 in
theorem cert_0312 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 0 3 1 2 i j)
    (hWa : W (0, 0) = -p ^ 3) (hWb : W (0, 3) = p ^ 3) (hWc : W (0, 1) = -r ^ 3)
    (hWd : W (0, 2) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 0 3 1 2 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 0 3 1 2) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 0 3 1 2) W) * hω - (ω ^ 2 + ω + 1) * hq

set_option maxHeartbeats 8000000 in
theorem cert_1203 (X W : Fin 4 × Fin 5 → ℂ) (p r ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hX : ∀ i j, X (i, j) = cfgE p r ω 1 2 0 3 i j)
    (hWa : W (0, 1) = -p ^ 3) (hWb : W (0, 2) = p ^ 3) (hWc : W (0, 0) = -r ^ 3)
    (hWd : W (0, 3) = r ^ 3) (hWe : W (0, 4) = 0)
    (hr : ∀ i, (∑ j, W (i, j)) = 0) (hc : ∀ j, (∑ i, W (i, j)) = 0) :
    a2 X W + 2 * p ^ 2 * r ^ 2 * (∑ i, ∑ j, X (i, j) * W (i, j)) = 8 * p ^ 4 * r ^ 4 := by
  have h4 : ∀ i, X (i, 4) = 0 := by
    intro i; rw [hX]; fin_cases i <;> simp [cfgE]
  have h4' : ∀ i, cfgX1 p r 1 2 0 3 (i, 4) = 0 := by
    intro i; rw [cfgX1_apply]; fin_cases i <;> simp [cfgE1]
  have hq := a2_col4 (cfgX1 p r 1 2 0 3) W h4'
  rw [a2_col4 X W h4]
  have w3 : ∀ j, W (3, j) = -(W (0, j) + W (1, j) + W (2, j)) := by
    intro j; have := hc j; simp only [Fin.sum_univ_four] at this; linear_combination this
  have w14 : W (1, 4) = -(W (1, 0) + W (1, 1) + W (1, 2) + W (1, 3)) := by
    have := hr 1; simp only [Fin.sum_univ_five] at this; linear_combination this
  have w24 : W (2, 4) = -(W (2, 0) + W (2, 1) + W (2, 2) + W (2, 3)) := by
    have := hr 2; simp only [Fin.sum_univ_five] at this; linear_combination this
  simp only [cfgX1_apply, cfgE1, Fin.isValue, Fin.reduceEq, if_true, if_false, w3, w14, w24,
    hWa, hWb, hWc, hWd, hWe] at hq
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, hX, cfgE, Fin.isValue, Fin.reduceEq,
    if_true, if_false, w3, w14, w24, hWa, hWb, hWc, hWd, hWe]
  linear_combination (a2 (cfgX1 p r 1 2 0 3) W) * hω - (ω ^ 2 + ω + 1) * hq

theorem axes_pair (ui uj uk ul vi vj vk vl : ℂ)
    (Ei : uj * uk * ul + vj * vk * vl = 0) (Ej : ui * uk * ul + vi * vk * vl = 0)
    (Ek : ui * uj * ul + vi * vj * vl = 0) (El : ui * uj * uk + vi * vj * vk = 0)
    (ni : ui ≠ 0 ∨ vi ≠ 0) (nj : uj ≠ 0 ∨ vj ≠ 0) (nk : uk ≠ 0 ∨ vk ≠ 0) (nl : ul ≠ 0 ∨ vl ≠ 0)
    (D : ui * vj - uj * vi ≠ 0) :
    (ui = 0 ∨ vi = 0) ∧ (uj = 0 ∨ vj = 0) ∧ (uk = 0 ∨ vk = 0) ∧ (ul = 0 ∨ vl = 0) := by
  have h1 : uk * ul * (ui * vj - uj * vi) = 0 := by linear_combination vj * Ej - vi * Ei
  have h2 : vk * vl * (ui * vj - uj * vi) = 0 := by linear_combination ui * Ei - uj * Ej
  have hkl : uk * ul = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h D
  have hkl' : vk * vl = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h D
  rcases mul_eq_zero.1 hkl with huk | hul
  · have hvk : vk ≠ 0 := by
      rcases nk with h | h
      · exact absurd huk h
      · exact h
    have hvl : vl = 0 := by
      rcases mul_eq_zero.1 hkl' with h | h
      · exact absurd h hvk
      · exact h
    have hul : ul ≠ 0 := by
      rcases nl with h | h
      · exact h
      · exact absurd hvl h
    have hvivj : vi * vj = 0 := by
      have : vi * vj * vk = 0 := by rw [huk] at El; linear_combination El
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hvk
    have huiuj : ui * uj = 0 := by
      have : ui * uj * ul = 0 := by rw [hvl] at Ek; linear_combination Ek
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hul
    refine ⟨?_, ?_, Or.inl huk, Or.inr hvl⟩
    · rcases mul_eq_zero.1 huiuj with h | h
      · exact Or.inl h
      · have hh : vj ≠ 0 := by
          rcases nj with h' | h'
          · exact absurd h h'
          · exact h'
        rcases mul_eq_zero.1 hvivj with h' | h'
        · exact Or.inr h'
        · exact absurd h' hh
    · rcases mul_eq_zero.1 huiuj with h | h
      · have hh : vi ≠ 0 := by
          rcases ni with h' | h'
          · exact absurd h h'
          · exact h'
        rcases mul_eq_zero.1 hvivj with h' | h'
        · exact absurd h' hh
        · exact Or.inr h'
      · exact Or.inl h
  · have hvl : vl ≠ 0 := by
      rcases nl with h | h
      · exact absurd hul h
      · exact h
    have hvk : vk = 0 := by
      rcases mul_eq_zero.1 hkl' with h | h
      · exact h
      · exact absurd h hvl
    have huk : uk ≠ 0 := by
      rcases nk with h | h
      · exact h
      · exact absurd hvk h
    have hvivj : vi * vj = 0 := by
      have : vi * vj * vl = 0 := by rw [hul] at Ek; linear_combination Ek
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hvl
    have huiuj : ui * uj = 0 := by
      have : ui * uj * uk = 0 := by rw [hvk] at El; linear_combination El
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h huk
    refine ⟨?_, ?_, Or.inr hvk, Or.inl hul⟩
    · rcases mul_eq_zero.1 huiuj with h | h
      · exact Or.inl h
      · have hh : vj ≠ 0 := by
          rcases nj with h' | h'
          · exact absurd h h'
          · exact h'
        rcases mul_eq_zero.1 hvivj with h' | h'
        · exact Or.inr h'
        · exact absurd h' hh
    · rcases mul_eq_zero.1 huiuj with h | h
      · have hh : vi ≠ 0 := by
          rcases ni with h' | h'
          · exact absurd h h'
          · exact h'
        rcases mul_eq_zero.1 hvivj with h' | h'
        · exact absurd h' hh
        · exact Or.inr h'
      · exact Or.inl h

theorem axes4 (u v : Fin 5 → ℂ) (hu4 : u 4 = 0) (hv4 : v 4 = 0)
    (T0 : u 1 * u 2 * u 3 + v 1 * v 2 * v 3 = 0) (T1 : u 0 * u 2 * u 3 + v 0 * v 2 * v 3 = 0)
    (T2 : u 0 * u 1 * u 3 + v 0 * v 1 * v 3 = 0) (T3 : u 0 * u 1 * u 2 + v 0 * v 1 * v 2 = 0)
    (hn : ∀ j : Fin 5, j ≠ 4 → u j ≠ 0 ∨ v j ≠ 0)
    (hD : ∃ j k : Fin 5, u j * v k - u k * v j ≠ 0) :
    ∀ j : Fin 5, u j = 0 ∨ v j = 0 := by
  obtain ⟨j, k, hD⟩ := hD
  fin_cases j <;> fin_cases k
  · exact absurd (by ring) hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)
      (by linear_combination T0) (by linear_combination T1) (by linear_combination T2)
      (by linear_combination T3) (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 0) (u 2) (u 1) (u 3) (v 0) (v 2) (v 1) (v 3)
      (by linear_combination T0) (by linear_combination T2) (by linear_combination T1)
      (by linear_combination T3) (hn 0 (by decide)) (hn 2 (by decide)) (hn 1 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r1
    · exact r3
    · exact r2
    · exact r4
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 0) (u 3) (u 1) (u 2) (v 0) (v 3) (v 1) (v 2)
      (by linear_combination T0) (by linear_combination T3) (by linear_combination T1)
      (by linear_combination T2) (hn 0 (by decide)) (hn 3 (by decide)) (hn 1 (by decide))
      (hn 2 (by decide)) hD
    intro m
    fin_cases m
    · exact r1
    · exact r3
    · exact r4
    · exact r2
    · exact Or.inl hu4
  · simp [hu4, hv4] at hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 1) (u 0) (u 2) (u 3) (v 1) (v 0) (v 2) (v 3)
      (by linear_combination T1) (by linear_combination T0) (by linear_combination T2)
      (by linear_combination T3) (hn 1 (by decide)) (hn 0 (by decide)) (hn 2 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r2
    · exact r1
    · exact r3
    · exact r4
    · exact Or.inl hu4
  · exact absurd (by ring) hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 1) (u 2) (u 0) (u 3) (v 1) (v 2) (v 0) (v 3)
      (by linear_combination T1) (by linear_combination T2) (by linear_combination T0)
      (by linear_combination T3) (hn 1 (by decide)) (hn 2 (by decide)) (hn 0 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r1
    · exact r2
    · exact r4
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 1) (u 3) (u 0) (u 2) (v 1) (v 3) (v 0) (v 2)
      (by linear_combination T1) (by linear_combination T3) (by linear_combination T0)
      (by linear_combination T2) (hn 1 (by decide)) (hn 3 (by decide)) (hn 0 (by decide))
      (hn 2 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r1
    · exact r4
    · exact r2
    · exact Or.inl hu4
  · simp [hu4, hv4] at hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 2) (u 0) (u 1) (u 3) (v 2) (v 0) (v 1) (v 3)
      (by linear_combination T2) (by linear_combination T0) (by linear_combination T1)
      (by linear_combination T3) (hn 2 (by decide)) (hn 0 (by decide)) (hn 1 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r2
    · exact r3
    · exact r1
    · exact r4
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 2) (u 1) (u 0) (u 3) (v 2) (v 1) (v 0) (v 3)
      (by linear_combination T2) (by linear_combination T1) (by linear_combination T0)
      (by linear_combination T3) (hn 2 (by decide)) (hn 1 (by decide)) (hn 0 (by decide))
      (hn 3 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r2
    · exact r1
    · exact r4
    · exact Or.inl hu4
  · exact absurd (by ring) hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 2) (u 3) (u 0) (u 1) (v 2) (v 3) (v 0) (v 1)
      (by linear_combination T2) (by linear_combination T3) (by linear_combination T0)
      (by linear_combination T1) (hn 2 (by decide)) (hn 3 (by decide)) (hn 0 (by decide))
      (hn 1 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r4
    · exact r1
    · exact r2
    · exact Or.inl hu4
  · simp [hu4, hv4] at hD
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 3) (u 0) (u 1) (u 2) (v 3) (v 0) (v 1) (v 2)
      (by linear_combination T3) (by linear_combination T0) (by linear_combination T1)
      (by linear_combination T2) (hn 3 (by decide)) (hn 0 (by decide)) (hn 1 (by decide))
      (hn 2 (by decide)) hD
    intro m
    fin_cases m
    · exact r2
    · exact r3
    · exact r4
    · exact r1
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 3) (u 1) (u 0) (u 2) (v 3) (v 1) (v 0) (v 2)
      (by linear_combination T3) (by linear_combination T1) (by linear_combination T0)
      (by linear_combination T2) (hn 3 (by decide)) (hn 1 (by decide)) (hn 0 (by decide))
      (hn 2 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r2
    · exact r4
    · exact r1
    · exact Or.inl hu4
  · obtain ⟨r1, r2, r3, r4⟩ := axes_pair (u 3) (u 2) (u 0) (u 1) (v 3) (v 2) (v 0) (v 1)
      (by linear_combination T3) (by linear_combination T2) (by linear_combination T0)
      (by linear_combination T1) (hn 3 (by decide)) (hn 2 (by decide)) (hn 0 (by decide))
      (hn 1 (by decide)) hD
    intro m
    fin_cases m
    · exact r3
    · exact r4
    · exact r2
    · exact r1
    · exact Or.inl hu4
  · exact absurd (by ring) hD
  · simp [hu4, hv4] at hD
  · simp [hu4, hv4] at hD
  · simp [hu4, hv4] at hD
  · simp [hu4, hv4] at hD
  · simp [hu4, hv4] at hD
  · exact absurd (by ring) hD

theorem omega_exists : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num : 0 < 2)
  exact ⟨(-1 + s) / 2, by linear_combination hs / 4⟩

theorem P3_uv (X : Fin 4 × Fin 5 → ℂ) (u v : Fin 5 → ℂ) (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0)
    (hrep : ∀ j, X (1, j) = (u j + v j) / 3 ∧ X (2, j) = (ω * u j + (-1 - ω) * v j) / 3 ∧
      X (3, j) = ((-1 - ω) * u j + ω * v j) / 3) (a b c : Fin 5) :
    P3 X a b c = 2 / 9 * (u a * u b * u c + v a * v b * v c) := by
  obtain ⟨h1a, h2a, h3a⟩ := hrep a
  obtain ⟨h1b, h2b, h3b⟩ := hrep b
  obtain ⟨h1c, h2c, h3c⟩ := hrep c
  simp only [P3]
  rw [h1a, h2a, h3a, h1b, h2b, h3b, h1c, h2c, h3c]
  linear_combination ((-2/9)*u a*u b*u c + (2/27)*u a*u b*v c + (2/27)*u a*u c*v b + (2/27)*u a*v b*v c + (2/27)*u b*u c*v a + (2/27)*u b*v a*v c + (2/27)*u c*v a*v b + (-2/9)*v a*v b*v c) * hω

set_option maxHeartbeats 8000000 in
theorem core (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)) (X : Fin 4 × Fin 5 → ℂ) (hX : X ∈ L)
    (h0 : ∀ j, X (0, j) = 0) (h4 : ∀ i, X (i, 4) = 0)
    (hnz : ∀ j : Fin 5, j ≠ 4 → ∃ i, X (i, j) ≠ 0)
    (hrank : ∃ i h : Fin 4, ∃ j k : Fin 5, X (i,j) * X (h,k) ≠ X (i,k) * X (h,j))
    (hL : ∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120)
    (hcon : ∀ z : Fin 5 → ℂ, (∑ j, z j) = 0 → ∃ Y ∈ L, ∀ j, Y (0, j) = z j) : False := by
  obtain ⟨hXr, hXc, -⟩ := hL X hX
  have cof : ∀ j : Fin 5, ∃ Y ∈ L,
      ∀ k, Y (0, k) = (if k = j then (1 : ℂ) else 0) - (if k = 4 then (1 : ℂ) else 0) := by
    intro j
    apply hcon
    simp [Finset.sum_sub_distrib]
  obtain ⟨Y0, hY0, hz0⟩ := cof 0
  have e00 : Y0 (0, 0) = 1 := by rw [hz0]; simp
  have e01 : Y0 (0, 1) = 0 := by rw [hz0]; simp
  have e02 : Y0 (0, 2) = 0 := by rw [hz0]; simp
  have e03 : Y0 (0, 3) = 0 := by rw [hz0]; simp
  have e04 : Y0 (0, 4) = -1 := by rw [hz0]; simp
  have c0 := (coeffs_zero L hL X Y0 hX hY0 h0).1
  rw [a1_col4 X Y0 h4, e00, e01, e02, e03, e04] at c0
  obtain ⟨Y1, hY1, hz1⟩ := cof 1
  have e10 : Y1 (0, 0) = 0 := by rw [hz1]; simp
  have e11 : Y1 (0, 1) = 1 := by rw [hz1]; simp
  have e12 : Y1 (0, 2) = 0 := by rw [hz1]; simp
  have e13 : Y1 (0, 3) = 0 := by rw [hz1]; simp
  have e14 : Y1 (0, 4) = -1 := by rw [hz1]; simp
  have c1 := (coeffs_zero L hL X Y1 hX hY1 h0).1
  rw [a1_col4 X Y1 h4, e10, e11, e12, e13, e14] at c1
  obtain ⟨Y2, hY2, hz2⟩ := cof 2
  have e20 : Y2 (0, 0) = 0 := by rw [hz2]; simp
  have e21 : Y2 (0, 1) = 0 := by rw [hz2]; simp
  have e22 : Y2 (0, 2) = 1 := by rw [hz2]; simp
  have e23 : Y2 (0, 3) = 0 := by rw [hz2]; simp
  have e24 : Y2 (0, 4) = -1 := by rw [hz2]; simp
  have c2 := (coeffs_zero L hL X Y2 hX hY2 h0).1
  rw [a1_col4 X Y2 h4, e20, e21, e22, e23, e24] at c2
  obtain ⟨Y3, hY3, hz3⟩ := cof 3
  have e30 : Y3 (0, 0) = 0 := by rw [hz3]; simp
  have e31 : Y3 (0, 1) = 0 := by rw [hz3]; simp
  have e32 : Y3 (0, 2) = 0 := by rw [hz3]; simp
  have e33 : Y3 (0, 3) = 1 := by rw [hz3]; simp
  have e34 : Y3 (0, 4) = -1 := by rw [hz3]; simp
  have c3 := (coeffs_zero L hL X Y3 hX hY3 h0).1
  rw [a1_col4 X Y3 h4, e30, e31, e32, e33, e34] at c3
  have P123 : P3 X 1 2 3 = 0 := by linear_combination (2 * c0 - c1 - c2 - c3) / 3
  have P023 : P3 X 0 2 3 = 0 := by linear_combination (2 * c1 - c0 - c2 - c3) / 3
  have P013 : P3 X 0 1 3 = 0 := by linear_combination (2 * c2 - c0 - c1 - c3) / 3
  have P012 : P3 X 0 1 2 = 0 := by linear_combination (2 * c3 - c0 - c1 - c2) / 3
  obtain ⟨ω, hω⟩ := omega_exists
  obtain ⟨u, hu⟩ : ∃ u : Fin 5 → ℂ, ∀ j, u j = X (1, j) + (-1 - ω) * X (2, j) + ω * X (3, j) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℂ, ∀ j, v j = X (1, j) + ω * X (2, j) + (-1 - ω) * X (3, j) :=
    ⟨_, fun j => rfl⟩
  have hcs : ∀ j, X (1, j) + X (2, j) + X (3, j) = 0 := by
    intro j
    have := hXc j
    simp only [Fin.sum_univ_four, h0] at this
    linear_combination this
  have hrep : ∀ j, X (1, j) = (u j + v j) / 3 ∧ X (2, j) = (ω * u j + (-1 - ω) * v j) / 3 ∧
      X (3, j) = ((-1 - ω) * u j + ω * v j) / 3 := by
    intro j
    rw [hu j, hv j]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 3) * hcs j
    · linear_combination (1 / 3) * hcs j + ((2 / 3) * X (2, j) - (2 / 3) * X (3, j)) * hω
    · linear_combination (1 / 3) * hcs j + (-(2 / 3) * X (2, j) + (2 / 3) * X (3, j)) * hω
  have hrep' : ∀ i j, X (i, j) = ![0, 1 / 3, ω / 3, (-1 - ω) / 3] i * u j +
      ![0, 1 / 3, (-1 - ω) / 3, ω / 3] i * v j := by
    intro i j
    fin_cases i
    · simp [h0]
    · (simp [(hrep j).1]) <;> ring
    · (simp [(hrep j).2.1]) <;> ring
    · (simp [(hrep j).2.2]) <;> ring
  have hu4 : u 4 = 0 := by rw [hu, h4, h4, h4]; ring
  have hv4 : v 4 = 0 := by rw [hv, h4, h4, h4]; ring
  have T0 : u 1 * u 2 * u 3 + v 1 * v 2 * v 3 = 0 := by
    have := P3_uv X u v ω hω hrep 1 2 3
    rw [P123] at this
    linear_combination -(9 / 2) * this
  have T1 : u 0 * u 2 * u 3 + v 0 * v 2 * v 3 = 0 := by
    have := P3_uv X u v ω hω hrep 0 2 3
    rw [P023] at this
    linear_combination -(9 / 2) * this
  have T2 : u 0 * u 1 * u 3 + v 0 * v 1 * v 3 = 0 := by
    have := P3_uv X u v ω hω hrep 0 1 3
    rw [P013] at this
    linear_combination -(9 / 2) * this
  have T3 : u 0 * u 1 * u 2 + v 0 * v 1 * v 2 = 0 := by
    have := P3_uv X u v ω hω hrep 0 1 2
    rw [P012] at this
    linear_combination -(9 / 2) * this
  have cu : u 0 + u 1 + u 2 + u 3 + u 4 = 0 := by
    have r1 := hXr 1
    have r2 := hXr 2
    have r3 := hXr 3
    simp only [Fin.sum_univ_five] at r1 r2 r3
    simp only [hu]
    linear_combination r1 + (-1 - ω) * r2 + ω * r3
  have cv : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
    have r1 := hXr 1
    have r2 := hXr 2
    have r3 := hXr 3
    simp only [Fin.sum_univ_five] at r1 r2 r3
    simp only [hv]
    linear_combination r1 + ω * r2 + (-1 - ω) * r3
  have hn : ∀ j : Fin 5, j ≠ 4 → u j ≠ 0 ∨ v j ≠ 0 := by
    intro j hj
    by_contra hc
    push_neg at hc
    obtain ⟨i, hi⟩ := hnz j hj
    apply hi
    rw [hrep' i j, hc.1, hc.2]
    ring
  have hD : ∃ j k : Fin 5, u j * v k - u k * v j ≠ 0 := by
    obtain ⟨i, h, j, k, hm⟩ := hrank
    refine ⟨j, k, fun hD => hm ?_⟩
    rw [hrep' i j, hrep' h k, hrep' i k, hrep' h j]
    linear_combination (![0, 1 / 3, ω / 3, (-1 - ω) / 3] i * ![0, 1 / 3, (-1 - ω) / 3, ω / 3] h -
      ![0, 1 / 3, ω / 3, (-1 - ω) / 3] h * ![0, 1 / 3, (-1 - ω) / 3, ω / 3] i) * hD
  have ax := axes4 u v hu4 hv4 T0 T1 T2 T3 hn hD
  rcases ax 0 with e0 | e0
  · rcases ax 1 with e1 | e1
    · rcases ax 2 with e2 | e2
      · rcases ax 3 with e3 | e3
        · obtain ⟨j, k, hD'⟩ := hD
          fin_cases j <;> fin_cases k <;> simp [e0, e1, e2, e3, hu4] at hD'
        · have hz : u 3 = 0 := by rw [e0, e1, e2, hu4] at cu; linear_combination cu
          rcases hn 3 (by decide) with h | h
          · exact h hz
          · exact h e3
      · rcases ax 3 with e3 | e3
        · have hz : u 2 = 0 := by rw [e0, e1, e3, hu4] at cu; linear_combination cu
          rcases hn 2 (by decide) with h | h
          · exact h hz
          · exact h e2
        · have hua : u 2 ≠ 0 := (hn 2 (by decide)).resolve_right (fun h => h e2)
          have hvc : v 0 ≠ 0 := (hn 0 (by decide)).resolve_left (fun h => h e0)
          have hub : u 3 = -u 2 := by rw [e0, e1, hu4] at cu; linear_combination cu
          have hvd : v 1 = -v 0 := by rw [e2, e3, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 2 / 3) (v 0 / 3) ω 2 3 0 1 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e2, e3, e0, e1, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 2 then -(u 2 / 3) ^ 3 else if j = 3 then (u 2 / 3) ^ 3
            else if j = 0 then -(v 0 / 3) ^ 3 else if j = 1 then (v 0 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_2301 X Y (u 2 / 3) (v 0 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 2 / 3 * (v 0 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
    · rcases ax 2 with e2 | e2
      · rcases ax 3 with e3 | e3
        · have hz : u 1 = 0 := by rw [e0, e2, e3, hu4] at cu; linear_combination cu
          rcases hn 1 (by decide) with h | h
          · exact h hz
          · exact h e1
        · have hua : u 1 ≠ 0 := (hn 1 (by decide)).resolve_right (fun h => h e1)
          have hvc : v 0 ≠ 0 := (hn 0 (by decide)).resolve_left (fun h => h e0)
          have hub : u 3 = -u 1 := by rw [e0, e2, hu4] at cu; linear_combination cu
          have hvd : v 2 = -v 0 := by rw [e1, e3, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 1 / 3) (v 0 / 3) ω 1 3 0 2 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e1, e3, e0, e2, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 1 then -(u 1 / 3) ^ 3 else if j = 3 then (u 1 / 3) ^ 3
            else if j = 0 then -(v 0 / 3) ^ 3 else if j = 2 then (v 0 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_1302 X Y (u 1 / 3) (v 0 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 1 / 3 * (v 0 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
      · rcases ax 3 with e3 | e3
        · have hua : u 1 ≠ 0 := (hn 1 (by decide)).resolve_right (fun h => h e1)
          have hvc : v 0 ≠ 0 := (hn 0 (by decide)).resolve_left (fun h => h e0)
          have hub : u 2 = -u 1 := by rw [e0, e3, hu4] at cu; linear_combination cu
          have hvd : v 3 = -v 0 := by rw [e1, e2, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 1 / 3) (v 0 / 3) ω 1 2 0 3 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e1, e2, e0, e3, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 1 then -(u 1 / 3) ^ 3 else if j = 2 then (u 1 / 3) ^ 3
            else if j = 0 then -(v 0 / 3) ^ 3 else if j = 3 then (v 0 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_1203 X Y (u 1 / 3) (v 0 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 1 / 3 * (v 0 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
        · have hz : v 0 = 0 := by rw [e1, e2, e3, hv4] at cv; linear_combination cv
          rcases hn 0 (by decide) with h | h
          · exact h e0
          · exact h hz
  · rcases ax 1 with e1 | e1
    · rcases ax 2 with e2 | e2
      · rcases ax 3 with e3 | e3
        · have hz : u 0 = 0 := by rw [e1, e2, e3, hu4] at cu; linear_combination cu
          rcases hn 0 (by decide) with h | h
          · exact h hz
          · exact h e0
        · have hua : u 0 ≠ 0 := (hn 0 (by decide)).resolve_right (fun h => h e0)
          have hvc : v 1 ≠ 0 := (hn 1 (by decide)).resolve_left (fun h => h e1)
          have hub : u 3 = -u 0 := by rw [e1, e2, hu4] at cu; linear_combination cu
          have hvd : v 2 = -v 1 := by rw [e0, e3, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 0 / 3) (v 1 / 3) ω 0 3 1 2 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e0, e3, e1, e2, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 0 then -(u 0 / 3) ^ 3 else if j = 3 then (u 0 / 3) ^ 3
            else if j = 1 then -(v 1 / 3) ^ 3 else if j = 2 then (v 1 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_0312 X Y (u 0 / 3) (v 1 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 0 / 3 * (v 1 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
      · rcases ax 3 with e3 | e3
        · have hua : u 0 ≠ 0 := (hn 0 (by decide)).resolve_right (fun h => h e0)
          have hvc : v 1 ≠ 0 := (hn 1 (by decide)).resolve_left (fun h => h e1)
          have hub : u 2 = -u 0 := by rw [e1, e3, hu4] at cu; linear_combination cu
          have hvd : v 3 = -v 1 := by rw [e0, e2, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 0 / 3) (v 1 / 3) ω 0 2 1 3 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e0, e2, e1, e3, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 0 then -(u 0 / 3) ^ 3 else if j = 2 then (u 0 / 3) ^ 3
            else if j = 1 then -(v 1 / 3) ^ 3 else if j = 3 then (v 1 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_0213 X Y (u 0 / 3) (v 1 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 0 / 3 * (v 1 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
        · have hz : v 1 = 0 := by rw [e0, e2, e3, hv4] at cv; linear_combination cv
          rcases hn 1 (by decide) with h | h
          · exact h e1
          · exact h hz
    · rcases ax 2 with e2 | e2
      · rcases ax 3 with e3 | e3
        · have hua : u 0 ≠ 0 := (hn 0 (by decide)).resolve_right (fun h => h e0)
          have hvc : v 2 ≠ 0 := (hn 2 (by decide)).resolve_left (fun h => h e2)
          have hub : u 1 = -u 0 := by rw [e2, e3, hu4] at cu; linear_combination cu
          have hvd : v 3 = -v 2 := by rw [e0, e1, hv4] at cv; linear_combination cv
          have hX' : ∀ i j, X (i, j) = cfgE (u 0 / 3) (v 2 / 3) ω 0 1 2 3 i j := by
            intro i j
            rw [hrep' i j]
            fin_cases i <;> fin_cases j <;> simp [cfgE, e0, e1, e2, e3, hu4, hv4, hub, hvd] <;> ring
          obtain ⟨Y, hY, hYz⟩ := hcon (fun j => if j = 0 then -(u 0 / 3) ^ 3 else if j = 1 then (u 0 / 3) ^ 3
            else if j = 2 then -(v 2 / 3) ^ 3 else if j = 3 then (v 2 / 3) ^ 3 else 0)
            (by simp [Fin.sum_univ_five] <;> ring)
          have hcert := cert_0123 X Y (u 0 / 3) (v 2 / 3) ω hω hX' (by rw [hYz]; simp)
            (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp) (by rw [hYz]; simp)
            (hL Y hY).1 (hL Y hY).2.1
          rw [(coeffs_zero L hL X Y hX hY h0).2, isotropy L hL X Y hX hY] at hcert
          have h8 : (u 0 / 3 * (v 2 / 3)) ^ 4 = 0 := by linear_combination -hcert / 8
          have hpr := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h8
          rcases mul_eq_zero.1 hpr with h | h
          · exact hua (by linear_combination 3 * h)
          · exact hvc (by linear_combination 3 * h)
        · have hz : v 2 = 0 := by rw [e0, e1, e3, hv4] at cv; linear_combination cv
          rcases hn 2 (by decide) with h | h
          · exact h e2
          · exact h hz
      · rcases ax 3 with e3 | e3
        · have hz : v 3 = 0 := by rw [e0, e1, e2, hv4] at cv; linear_combination cv
          rcases hn 3 (by decide) with h | h
          · exact h e3
          · exact h hz
        · obtain ⟨j, k, hD'⟩ := hD
          fin_cases j <;> fin_cases k <;> simp [e0, e1, e2, e3, hv4] at hD'

def colPerm (σ : Equiv.Perm (Fin 5)) :
    (Fin 4 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 5 → ℂ) where
  toFun Y := fun ij => Y (ij.1, σ ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem colPerm_apply (σ : Equiv.Perm (Fin 5)) (Y : Fin 4 × Fin 5 → ℂ) (i : Fin 4) (j : Fin 5) :
    colPerm σ Y (i, j) = Y (i, σ j) := rfl

theorem E_perm (σ : Equiv.Perm (Fin 5)) (Y : Fin 4 × Fin 5 → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i, σ (f i)))) =
      ∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i, f i)) :=
  Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ (fun f => rfl)

end PEqualNP.Outside.L_lib_2128

theorem PEqualNP.Outside.L_lib_2128 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)) (X : Fin 4 × Fin 5 → ℂ),
  X ∈ L → (∀ j, X (0,j) = 0) →
  ((Finset.univ : Finset (Fin 5)).filter (fun j => ∃ i, X (i,j) ≠ 0)).card = 4 →
  (∃ i h : Fin 4, ∃ j k : Fin 5, X (i,j) * X (h,k) ≠ X (i,k) * X (h,j)) →
  (∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120) →
  ∃ z : Fin 5 → ℂ, (∑ j, z j) = 0 ∧ ¬ ∃ Y ∈ L, ∀ j, Y (0,j) = z j) := by
  intro L X hX h0 hcard hrank hL
  by_contra hcon
  push_neg at hcon
  have hcard' : ((Finset.univ : Finset (Fin 5)).filter (fun j => ∃ i, X (i,j) ≠ 0)).card = 4 := by
    convert hcard
  clear hcard
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 5, ∀ i, X (i, j0) = 0 := by
    by_contra hne
    push_neg at hne
    rw [Finset.filter_true_of_mem (fun j _ => hne j)] at hcard'
    simp at hcard'
  have hnz0 : ∀ j, j ≠ j0 → ∃ i, X (i, j) ≠ 0 := by
    intro j hj
    by_contra hne
    have hsub : (Finset.univ : Finset (Fin 5)).filter (fun j => ∃ i, X (i,j) ≠ 0) ⊆
        (Finset.univ.erase j).erase j0 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ _⟩
      · rintro rfl
        obtain ⟨i, hi⟩ := hk.2
        exact hi (hj0 i)
      · rintro rfl
        exact hne hk.2
    have h3 : ((Finset.univ.erase j).erase j0).card = 3 := by
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hj]),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 5), σ = Equiv.swap j0 4 := ⟨_, rfl⟩
  have hσ4 : σ 4 = j0 := by rw [hσ, Equiv.swap_apply_right]
  have hσσ : ∀ x, σ (σ x) = x := by intro x; rw [hσ, Equiv.swap_apply_self]
  have hσj0 : ∀ j, σ j = j0 → j = 4 := by
    intro j h
    calc j = σ (σ j) := (hσσ j).symm
      _ = σ (σ 4) := by rw [h, hσ4]
      _ = 4 := hσσ 4
  have hX' : PEqualNP.Outside.L_lib_2128.colPerm σ X ∈
      L.map (PEqualNP.Outside.L_lib_2128.colPerm σ) := Submodule.mem_map_of_mem hX
  have h0' : ∀ j, PEqualNP.Outside.L_lib_2128.colPerm σ X (0, j) = 0 := by
    intro j
    rw [PEqualNP.Outside.L_lib_2128.colPerm_apply]
    exact h0 _
  have h4' : ∀ i, PEqualNP.Outside.L_lib_2128.colPerm σ X (i, 4) = 0 := by
    intro i
    rw [PEqualNP.Outside.L_lib_2128.colPerm_apply, hσ4]
    exact hj0 i
  have hnz' : ∀ j : Fin 5, j ≠ 4 → ∃ i, PEqualNP.Outside.L_lib_2128.colPerm σ X (i, j) ≠ 0 := by
    intro j hj
    obtain ⟨i, hi⟩ := hnz0 (σ j) (fun h => hj (hσj0 j h))
    exact ⟨i, by rw [PEqualNP.Outside.L_lib_2128.colPerm_apply]; exact hi⟩
  have hrank' : ∃ i h : Fin 4, ∃ j k : Fin 5,
      PEqualNP.Outside.L_lib_2128.colPerm σ X (i,j) * PEqualNP.Outside.L_lib_2128.colPerm σ X (h,k) ≠
        PEqualNP.Outside.L_lib_2128.colPerm σ X (i,k) * PEqualNP.Outside.L_lib_2128.colPerm σ X (h,j) := by
    obtain ⟨i, h, j, k, hm⟩ := hrank
    refine ⟨i, h, σ j, σ k, ?_⟩
    simp only [PEqualNP.Outside.L_lib_2128.colPerm_apply, hσσ]
    exact hm
  have hL' : ∀ Y ∈ L.map (PEqualNP.Outside.L_lib_2128.colPerm σ),
      (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120 := by
    intro Y hY
    obtain ⟨Y0, hY0, rfl⟩ := Submodule.mem_map.1 hY
    obtain ⟨r, c, e⟩ := hL Y0 hY0
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [PEqualNP.Outside.L_lib_2128.colPerm_apply]
      rw [Equiv.sum_comp σ (fun j => Y0 (i, j))]
      exact r i
    · intro j
      simp only [PEqualNP.Outside.L_lib_2128.colPerm_apply]
      exact c (σ j)
    · simp only [PEqualNP.Outside.L_lib_2128.colPerm_apply]
      rw [PEqualNP.Outside.L_lib_2128.E_perm]
      exact e
  have hcon' : ∀ z : Fin 5 → ℂ, (∑ j, z j) = 0 →
      ∃ Y ∈ L.map (PEqualNP.Outside.L_lib_2128.colPerm σ), ∀ j, Y (0, j) = z j := by
    intro z hz
    obtain ⟨Y0, hY0, hY0z⟩ := hcon (fun j => z (σ.symm j)) (by rw [Equiv.sum_comp σ.symm z]; exact hz)
    refine ⟨PEqualNP.Outside.L_lib_2128.colPerm σ Y0, Submodule.mem_map_of_mem hY0, fun j => ?_⟩
    rw [PEqualNP.Outside.L_lib_2128.colPerm_apply, hY0z, Equiv.symm_apply_apply]
  exact PEqualNP.Outside.L_lib_2128.core _ _ hX' h0' h4' hnz' hrank' hL' hcon'
