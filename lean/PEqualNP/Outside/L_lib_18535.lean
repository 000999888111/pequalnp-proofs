import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18535 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  let Sc1 : Fin n → Fin n → ℤ := fun x y =>
    (Finset.univ.filter (fun z : Fin n => adj x z = true ∧ z ≠ y)).sum (fun z => u1 (c z));
  let Sc2 : Fin n → Fin n → ℤ := fun x y =>
    (Finset.univ.filter (fun z : Fin n => adj x z = true ∧ z ≠ y)).sum (fun z => u2 (c z));
  ∀ u v : Fin n, adj u v = true →
    let Qc1 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => u1 (c w) * u1 (c w) - 3 * u2 (c w) * u2 (c w));
    let Qc2 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => 2 * u1 (c w) * u2 (c w));
    let C1 : ℤ := Sc1 u v * Sc1 u v - 3 * Sc2 u v * Sc2 u v - Qc1;
    let C2 : ℤ := 2 * Sc1 u v * Sc2 u v - Qc2;
    let T21 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => u1 (c w) * Sc1 w u - 3 * u2 (c w) * Sc2 w u);
    let T22 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => -u1 (c w) * Sc2 w u - u2 (c w) * Sc1 w u);
    T21 = 2 * ((k : ℤ) * (k : ℤ) + (k : ℤ) - 1) * u1 (c u) + 2 * ((k : ℤ) - 1) * u1 (c v) ∧
    T22 = 2 * ((k : ℤ) * (k : ℤ) + (k : ℤ) - 1) * u2 (c u) + 2 * ((k : ℤ) - 1) * u2 (c v) ∧
    C1 + 2 * T21 = 2 * (3 * (k : ℤ) - 2) * ((k : ℤ) + 1) * u1 (c u) ∧
    -C2 + 2 * T22 = 2 * (3 * (k : ℤ) - 2) * ((k : ℤ) + 1) * u2 (c u)) := by
  intro u1 u2 n k adj c hsymm hprop hk Sc1 Sc2 u v huv Qc1 Qc2 C1 C2 T21 T22
  have e1 : (1 : ZMod 3) ≠ 0 := by decide
  have e2 : (2 : ZMod 3) ≠ 0 := by decide
  have e21 : (2 : ZMod 3) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have sum3 : ∀ F : ZMod 3 → ℤ, ∑ j, F j = F 0 + F 1 + F 2 := by
    intro F
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have key2 : ∀ (F : ZMod 3 → ℤ) (v : Fin n),
      (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => F (c w)) = (k : ℤ) * (∑ j, F j - F (c v)) := by
    intro F v
    have hcard : ∀ j : ZMod 3, ((Finset.univ.filter (fun w : Fin n => adj v w = true)).filter (fun w => c w = j)).card = if j = c v then 0 else k := by
      intro j
      split_ifs with hj
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hcw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hprop v w hw (hcw.trans hj).symm
      · rw [Finset.filter_filter]; exact hk v j hj
    have hinner : ∀ j : ZMod 3, ∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj v w = true)).filter (fun w => c w = j), F (c i) = (((if j = c v then 0 else k : ℕ)) : ℤ) * F j := by
      intro j
      rw [Finset.sum_congr rfl (g := fun _ => F j) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul, hcard j]
    have hfib := Finset.sum_fiberwise (Finset.univ.filter (fun w : Fin n => adj v w = true)) c (fun w => F (c w))
    rw [← hfib]
    simp only [hinner]
    have hsp : ∀ j : ZMod 3, (((if j = c v then 0 else k : ℕ)) : ℤ) * F j = (k : ℤ) * F j - (if c v = j then (k : ℤ) * F j else 0) := by
      intro j
      by_cases hj : j = c v
      · subst hj; simp
      · rw [if_neg hj, if_neg (Ne.symm hj)]; ring
    simp only [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  have pairsum : ∀ (s : Finset (Fin n)) (f g : Fin n → ℤ),
      ∑ p ∈ s.offDiag, f p.1 * g p.2 = (∑ a ∈ s, f a) * (∑ b ∈ s, g b) - ∑ a ∈ s, f a * g a := by
    intro s f g
    have hdiag : ∑ p ∈ s.diag, f p.1 * g p.2 = ∑ a ∈ s, f a * g a := by
      apply Finset.sum_nbij' (fun p => p.1) (fun a => (a, a))
      · intro p hp; exact (Finset.mem_diag.mp hp).1
      · intro a ha; exact Finset.mem_diag.mpr ⟨ha, rfl⟩
      · intro p hp; exact Prod.ext rfl (Finset.mem_diag.mp hp).2
      · intro a _; rfl
      · intro p hp; rw [← (Finset.mem_diag.mp hp).2]
    have hsplit : ∑ p ∈ s ×ˢ s, f p.1 * g p.2 = ∑ p ∈ s.diag, f p.1 * g p.2 + ∑ p ∈ s.offDiag, f p.1 * g p.2 := by
      rw [← Finset.sum_union (Finset.disjoint_diag_offDiag s), Finset.diag_union_offDiag]
    have hprod : ∑ p ∈ s ×ˢ s, f p.1 * g p.2 = (∑ a ∈ s, f a) * (∑ b ∈ s, g b) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    linarith
  have s1 : ∑ j : ZMod 3, u1 j = 0 := by
    rw [sum3]; simp only [u1, e1, e2, e21, ↓reduceIte]; norm_num
  have s2 : ∑ j : ZMod 3, u2 j = 0 := by
    rw [sum3]; simp only [u2, e1, e2, e21, ↓reduceIte]; norm_num
  have hSc : ∀ (F : ZMod 3 → ℤ) (x y : Fin n), adj x y = true →
      (Finset.univ.filter (fun z : Fin n => adj x z = true ∧ z ≠ y)).sum (fun z => F (c z)) = (k : ℤ) * (∑ j, F j - F (c x)) - F (c y) := by
    intro F x y hxy
    have herase : Finset.univ.filter (fun z : Fin n => adj x z = true ∧ z ≠ y) = (Finset.univ.filter (fun z : Fin n => adj x z = true)).erase y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hy : y ∈ Finset.univ.filter (fun z : Fin n => adj x z = true) := by simp [hxy]
    rw [herase, Finset.sum_erase_eq_sub hy, key2 F x]
  have hSc1 : ∀ w, adj u w = true → Sc1 w u = -(k : ℤ) * u1 (c w) - u1 (c u) := by
    intro w hw
    have hwu : adj w u = true := by rw [hsymm]; exact hw
    show (Finset.univ.filter (fun z : Fin n => adj w z = true ∧ z ≠ u)).sum (fun z => u1 (c z)) = _
    rw [hSc u1 w u hwu, s1]; ring
  have hSc2 : ∀ w, adj u w = true → Sc2 w u = -(k : ℤ) * u2 (c w) - u2 (c u) := by
    intro w hw
    have hwu : adj w u = true := by rw [hsymm]; exact hw
    show (Finset.univ.filter (fun z : Fin n => adj w z = true ∧ z ≠ u)).sum (fun z => u2 (c z)) = _
    rw [hSc u2 w u hwu, s2]; ring
  have hT21 : T21 = (k : ℤ) * (∑ j, (u1 j * (-(k : ℤ) * u1 j - u1 (c u)) - 3 * u2 j * (-(k : ℤ) * u2 j - u2 (c u)))
      - (u1 (c u) * (-(k : ℤ) * u1 (c u) - u1 (c u)) - 3 * u2 (c u) * (-(k : ℤ) * u2 (c u) - u2 (c u))))
      - (u1 (c v) * (-(k : ℤ) * u1 (c v) - u1 (c u)) - 3 * u2 (c v) * (-(k : ℤ) * u2 (c v) - u2 (c u))) := by
    have h := hSc (fun a => u1 a * (-(k : ℤ) * u1 a - u1 (c u)) - 3 * u2 a * (-(k : ℤ) * u2 a - u2 (c u))) u v huv
    beta_reduce at h
    rw [← h]
    show (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u1 (c w) * Sc1 w u - 3 * u2 (c w) * Sc2 w u) = _
    apply Finset.sum_congr rfl
    intro w hw
    rw [hSc1 w (Finset.mem_filter.mp hw).2.1, hSc2 w (Finset.mem_filter.mp hw).2.1]
  have hT22 : T22 = (k : ℤ) * (∑ j, (-u1 j * (-(k : ℤ) * u2 j - u2 (c u)) - u2 j * (-(k : ℤ) * u1 j - u1 (c u)))
      - (-u1 (c u) * (-(k : ℤ) * u2 (c u) - u2 (c u)) - u2 (c u) * (-(k : ℤ) * u1 (c u) - u1 (c u))))
      - (-u1 (c v) * (-(k : ℤ) * u2 (c v) - u2 (c u)) - u2 (c v) * (-(k : ℤ) * u1 (c v) - u1 (c u))) := by
    have h := hSc (fun a => -u1 a * (-(k : ℤ) * u2 a - u2 (c u)) - u2 a * (-(k : ℤ) * u1 a - u1 (c u))) u v huv
    beta_reduce at h
    rw [← h]
    show (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => -u1 (c w) * Sc2 w u - u2 (c w) * Sc1 w u) = _
    apply Finset.sum_congr rfl
    intro w hw
    rw [hSc1 w (Finset.mem_filter.mp hw).2.1, hSc2 w (Finset.mem_filter.mp hw).2.1]
  have hSuv1 : Sc1 u v = (k : ℤ) * (∑ j, u1 j - u1 (c u)) - u1 (c v) := hSc u1 u v huv
  have hSuv2 : Sc2 u v = (k : ℤ) * (∑ j, u2 j - u2 (c u)) - u2 (c v) := hSc u2 u v huv
  have hQ1 : Qc1 = (k : ℤ) * (∑ j, (u1 j * u1 j - 3 * u2 j * u2 j) - (u1 (c u) * u1 (c u) - 3 * u2 (c u) * u2 (c u)))
      - (u1 (c v) * u1 (c v) - 3 * u2 (c v) * u2 (c v)) := hSc (fun a => u1 a * u1 a - 3 * u2 a * u2 a) u v huv
  have hQ2 : Qc2 = (k : ℤ) * (∑ j, 2 * u1 j * u2 j - 2 * u1 (c u) * u2 (c u)) - 2 * u1 (c v) * u2 (c v) :=
    hSc (fun a => 2 * u1 a * u2 a) u v huv
  have hne := hprop u v huv
  simp only [C1, C2]
  rw [hT21, hT22, hSuv1, hSuv2, hQ1, hQ2]
  simp only [sum3]
  rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (c u) with h | h | h <;>
    rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (c v) with h' | h' | h' <;>
    first
    | exact absurd (h.trans h'.symm) hne
    | (rw [h, h']; simp only [u1, u2, e1, e2, e21, ↓reduceIte]; refine ⟨by ring, by ring, by ring, by ring⟩)
