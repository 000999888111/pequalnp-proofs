import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18548 : (∀ (p n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  let u1p : ZMod 3 → ZMod p := fun a => if a = 0 then 2 else -1;
  let u2p : ZMod 3 → ZMod p := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  (∀ (a b : ZMod p) (v : Fin n),
    (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => a * u1p (c w) + b * u2p (c w)) +
      (k : ZMod p) * (a * u1p (c v) + b * u2p (c v)) = 0) ∧
  ((∀ z : ZMod p, (2 : ZMod p) * z = 0 → z = 0) →
    ∀ a b : ZMod p, (∀ x : ZMod 3, a * u1p x + b * u2p x = 0) → a = 0 ∧ b = 0) ∧
  ((2 : ZMod p) ≠ 0 →
    ∀ (a1 b1 a2 b2 detInv : ZMod p), detInv * (a1 * b2 - a2 * b1) = 1 →
    ∀ x y : ZMod 3,
      (a1 * u1p x + b1 * u2p x = a1 * u1p y + b1 * u2p y ∧
       a2 * u1p x + b2 * u2p x = a2 * u1p y + b2 * u2p y) ↔ x = y)) := by
  intro p n k adj c u1p u2p hprop hk
  have e1 : (1 : ZMod 3) ≠ 0 := by decide
  have e2 : (2 : ZMod 3) ≠ 0 := by decide
  have e21 : (2 : ZMod 3) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro a b v
    let F : ZMod 3 → ZMod p := fun x => a * u1p x + b * u2p x
    have hsum3 : ∑ j : ZMod 3, F j = 0 := by
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [F, u1p, u2p, e1, e2, e21, if_true, if_false, ↓reduceIte]
      ring
    have hcard : ∀ j : ZMod 3, ((Finset.univ.filter (fun w : Fin n => adj v w = true)).filter (fun w => c w = j)).card = if j = c v then 0 else k := by
      intro j
      split_ifs with hj
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hcw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hprop v w hw (hcw.trans hj).symm
      · rw [Finset.filter_filter]; exact hk v j hj
    have hinner : ∀ j : ZMod 3, ∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj v w = true)).filter (fun w => c w = j), F (c i) = (((if j = c v then 0 else k : ℕ)) : ZMod p) * F j := by
      intro j
      rw [Finset.sum_congr rfl (g := fun _ => F j) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul, hcard j]
    have hfib := Finset.sum_fiberwise (Finset.univ.filter (fun w : Fin n => adj v w = true)) c (fun w => F (c w))
    show ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj v w = true), F (c w) + (k : ZMod p) * F (c v) = 0
    rw [← hfib]
    simp only [hinner]
    have hsplit : ∀ j : ZMod 3, (((if j = c v then 0 else k : ℕ)) : ZMod p) * F j = (k : ZMod p) * F j - (if c v = j then (k : ZMod p) * F j else 0) := by
      intro j
      by_cases hj : j = c v
      · subst hj; simp
      · rw [if_neg hj, if_neg (Ne.symm hj)]; ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hsum3]
    ring
  · intro h2 a b hab
    have h0 := hab 0
    have h1 := hab 1
    simp only [u1p, u2p, e1, if_true, if_false, ↓reduceIte] at h0 h1
    have ha : a = 0 := h2 a (by linear_combination h0)
    exact ⟨ha, by linear_combination h1 + ha⟩
  · intro h2 a1 b1 a2 b2 dI hdet x y
    constructor
    · rintro ⟨h1, h1'⟩
      have hX : u1p x - u1p y = 0 := by
        linear_combination (dI * b2) * h1 - (dI * b1) * h1' - (u1p x - u1p y) * hdet
      have hY : u2p x - u2p y = 0 := by
        linear_combination (dI * a1) * h1' - (dI * a2) * h1 - (u2p x - u2p y) * hdet
      clear h1 h1' hX
      revert hY
      have h3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      have e12 : (1 : ZMod 3) ≠ 2 := by decide
      rcases h3 x with rfl | rfl | rfl <;> rcases h3 y with rfl | rfl | rfl <;>
        simp only [u2p, e1, e2, e21, e12, ↓reduceIte, ite_true, ite_false] <;> intro hY <;>
        first
        | rfl
        | trivial
        | exact absurd (by linear_combination 2 * hY) h2
        | exact absurd (by linear_combination (-2) * hY) h2
        | exact absurd (by linear_combination hY) h2
        | exact absurd (by linear_combination (-1) * hY) h2
    · rintro rfl
      exact ⟨rfl, rfl⟩
