import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18536 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c g : Fin n → ZMod 3),
  (∀ u v : Fin n, volt v u = -volt u v) →
  (∀ u v : Fin n, adj u v = true → c v + volt u v ≠ c u) →
  (∀ (u : Fin n) (a : ZMod 3), a ≠ c u →
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = a)).card = k) →
  let cp : Fin n → ZMod 3 := fun u => c u + g u;
  let vp : Fin n → Fin n → ZMod 3 := fun u v => volt u v + g u - g v;
  (∀ u v : Fin n, vp v u = -vp u v) ∧
  (∀ u v : Fin n, adj u v = true → cp v + vp u v ≠ cp u) ∧
  (∀ (u : Fin n) (a : ZMod 3), a ≠ cp u →
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ cp w + vp u w = a)).card = k) ∧
  (∀ u : Fin n,
    (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u1 (c w + volt u w)) + (k : ℤ) * u1 (c u) = 0 ∧
    (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u2 (c w + volt u w)) + (k : ℤ) * u2 (c u) = 0) ∧
  (∀ u v : Fin n, adj u v = true →
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u1 (c w + volt u w)) =
      -(k : ℤ) * u1 (c u) - u1 (c v + volt u v) ∧
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u2 (c w + volt u w)) =
      -(k : ℤ) * u2 (c u) - u2 (c v + volt u v))) := by
  intro u1 u2 n k adj volt c g hvolt hprop hk cp vp
  have e1 : (1 : ZMod 3) ≠ 0 := by decide
  have e2 : (2 : ZMod 3) ≠ 0 := by decide
  have e21 : (2 : ZMod 3) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have s1 : ∑ j : ZMod 3, u1 j = 0 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [u1, e1, e2, e21, ↓reduceIte]
    norm_num
  have s2 : ∑ j : ZMod 3, u2 j = 0 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [u2, e1, e2, e21, ↓reduceIte]
    norm_num
  have key : ∀ F : ZMod 3 → ℤ, ∑ j, F j = 0 → ∀ u : Fin n,
      (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => F (c w + volt u w)) + (k : ℤ) * F (c u) = 0 := by
    intro F hF u
    have hcard : ∀ j : ZMod 3, ((Finset.univ.filter (fun w : Fin n => adj u w = true)).filter (fun w => c w + volt u w = j)).card = if j = c u then 0 else k := by
      intro j
      split_ifs with hj
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hcw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hprop u w hw (hcw.trans hj)
      · rw [Finset.filter_filter]; exact hk u j hj
    have hinner : ∀ j : ZMod 3, ∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj u w = true)).filter (fun w => c w + volt u w = j), F (c i + volt u i) = (((if j = c u then 0 else k : ℕ)) : ℤ) * F j := by
      intro j
      rw [Finset.sum_congr rfl (g := fun _ => F j) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul, hcard j]
    have hfib := Finset.sum_fiberwise (Finset.univ.filter (fun w : Fin n => adj u w = true)) (fun w => c w + volt u w) (fun w => F (c w + volt u w))
    beta_reduce at hfib
    rw [← hfib]
    simp only [hinner]
    have hsplit : ∀ j : ZMod 3, (((if j = c u then 0 else k : ℕ)) : ℤ) * F j = (k : ℤ) * F j - (if c u = j then (k : ℤ) * F j else 0) := by
      intro j
      by_cases hj : j = c u
      · subst hj; simp
      · rw [if_neg hj, if_neg (Ne.symm hj)]; ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hF]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [vp]
    rw [hvolt u v]
    ring
  · intro u v h heq
    apply hprop u v h
    simp only [cp, vp] at heq
    linear_combination heq
  · intro u a ha
    have hf : Finset.univ.filter (fun w : Fin n => adj u w = true ∧ cp w + vp u w = a) = Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = a - g u) := by
      apply Finset.filter_congr
      intro w _
      simp only [cp, vp]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩
    rw [hf]
    exact hk u (a - g u) (by intro h; apply ha; simp only [cp]; linear_combination h)
  · intro u
    exact ⟨key u1 s1 u, key u2 s2 u⟩
  · intro u v huv
    have herase : Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v) = (Finset.univ.filter (fun w : Fin n => adj u w = true)).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hv : v ∈ Finset.univ.filter (fun w : Fin n => adj u w = true) := by simp [huv]
    rw [herase, Finset.sum_erase_eq_sub hv, Finset.sum_erase_eq_sub hv]
    have k1 := key u1 s1 u
    have k2 := key u2 s2 u
    constructor <;> linarith
