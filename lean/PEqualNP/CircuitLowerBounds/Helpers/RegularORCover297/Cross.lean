import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ArithB
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Trade
import Mathlib.Data.Finset.Prod

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma div_lt_of_mul {a b c : ℕ} (hb : 0 < b) (h : a < b * c) : a / b < c := by
  exact (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using h)

def Du (t u : ℕ) : ℕ := if u < rVal t then 5 * dVal t else 5 * dVal t - 1

def posU (t u : ℕ) : ℕ :=
  if u ≤ rVal t then u * (5 * dVal t)
  else rVal t * (5 * dVal t) + (u - rVal t) * (5 * dVal t - 1)

lemma posU_succ (t u : ℕ) : posU t (u + 1) = posU t u + Du t u := by
  dsimp [posU, Du]
  by_cases h1 : u < rVal t
  · have h2 : u + 1 ≤ rVal t := by omega
    have h3 : u ≤ rVal t := by omega
    simp only [h1, h2, h3, ↓reduceIte]; ring
  · have h2 : ¬ (u + 1 ≤ rVal t) := by omega
    by_cases heq : u = rVal t
    · subst heq; simp only [lt_irrefl, le_refl, h2, ↓reduceIte, Nat.add_sub_cancel_left, one_mul]
    · have h3 : ¬ (u ≤ rVal t) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have : u + 1 - rVal t = (u - rVal t) + 1 := by omega
      rw [this]; ring

lemma posU_mono (t : ℕ) {a b : ℕ} (hab : a ≤ b) : posU t a ≤ posU t b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [posU_succ]; omega

lemma posU_M {t : ℕ} (ht : 1 ≤ t) : posU t (MVal t) = 10 * dCEVal t := by
  have hr := r_lt_M ht
  have hnot : ¬ (MVal t ≤ rVal t) := by omega
  simp only [posU, hnot, ↓reduceIte]
  exact (total_cross_eq ht).symm

def stepOf (t u s delta : ℕ) : ℕ :=
  10 * (delta - 1) + (s + 10 - posU t u % 10) % 10

def crossAdj (t i s j u : ℕ) : Bool :=
  if i = j then false
  else decide (stepOf t u s ((j + dVal t - i) % dVal t) < Du t u)

lemma crossAdj_iff (t i s j u : ℕ) :
    crossAdj t i s j u = true ↔ i ≠ j ∧ stepOf t u s ((j + dVal t - i) % dVal t) < Du t u := by
  unfold crossAdj
  by_cases h : i = j
  · simp [h]
  · simp [h]

lemma mod_pos_of_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    1 ≤ (b + m - a) % m := by
  by_cases hle : a ≤ b
  · rw [show b + m - a = (b - a) + m by omega, add_mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma cross_deg_E {t : ℕ} (ht : 1 ≤ t) {j u : ℕ} (hj : j < dVal t) (hu : u < MVal t) :
    ((Finset.range (dVal t) ×ˢ Finset.range 10).filter
      (fun p => crossAdj t p.1 p.2 j u = true)).card = Du t u := by
  have hd := d_ge_three ht
  have hDu_le : Du t u ≤ 10 * (dVal t - 1) := by dsimp [Du]; split_ifs <;> omega
  rw [← Finset.card_range (Du t u)]
  refine Finset.card_bij
    (fun p _ => stepOf t u p.2 ((j + dVal t - p.1) % dVal t))
    ?_ ?_ ?_
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr ((crossAdj_iff t p.1 p.2 j u).mp hmem).2
  · intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp hp1
    have h2 := Finset.mem_filter.mp hp2
    have hi1 : p1.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
    have hs1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
    have hi2 : p2.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h2.1).1
    have hs2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp h2.1).2
    have hne1 : p1.1 ≠ j := ((crossAdj_iff t p1.1 p1.2 j u).mp h1.2).1
    have hne2 : p2.1 ≠ j := ((crossAdj_iff t p2.1 p2.2 j u).mp h2.2).1
    have hd1 : 1 ≤ (j + dVal t - p1.1) % dVal t := mod_pos_of_ne hi1 hj hne1
    have hd2 : 1 ≤ (j + dVal t - p2.1) % dVal t := mod_pos_of_ne hi2 hj hne2
    dsimp [stepOf] at heq
    have hr1 : (p1.2 + 10 - posU t u % 10) % 10 < 10 := Nat.mod_lt _ (by omega)
    have hr2 : (p2.2 + 10 - posU t u % 10) % 10 < 10 := Nat.mod_lt _ (by omega)
    have hdel : (j + dVal t - p1.1) % dVal t = (j + dVal t - p2.1) % dVal t := by omega
    have hrem : (p1.2 + 10 - posU t u % 10) % 10 = (p2.2 + 10 - posU t u % 10) % 10 := by omega
    have c1 := mod_sub_self_cancel hj hi1
    have c2 := mod_sub_self_cancel hj hi2
    rw [hdel] at c1
    have s1 := mod_add_sub_cancel (Nat.mod_lt (posU t u) (by omega)) hs1
    have s2 := mod_add_sub_cancel (Nat.mod_lt (posU t u) (by omega)) hs2
    rw [hrem] at s1
    exact Prod.ext (by omega) (by omega)
  · intro step hstep
    have hst : step < Du t u := Finset.mem_range.mp hstep
    let delta : ℕ := 1 + step / 10
    have hdel_lt : delta < dVal t := by dsimp [delta]; omega
    let i : ℕ := (j + dVal t - delta) % dVal t
    let s : ℕ := (posU t u + step) % 10
    have hi_lt : i < dVal t := Nat.mod_lt _ (by omega)
    have hs_lt : s < 10 := Nat.mod_lt _ (by omega)
    have hdel_rec : (j + dVal t - i) % dVal t = delta := mod_sub_self_cancel hj hdel_lt
    have hne : i ≠ j := by
      intro h; rw [h, show j + dVal t - j = dVal t by omega, Nat.mod_self] at hdel_rec
      dsimp [delta] at hdel_rec; omega
    have hstep_rec : stepOf t u s delta = step := by
      dsimp [stepOf, s, delta]
      have hmod10 : (posU t u + step) % 10 = (posU t u % 10 + step % 10) % 10 := Nat.add_mod _ _ _
      rw [hmod10, mod_sub_add_cancel (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      omega
    refine ⟨(i, s), ?_, by rw [hdel_rec, hstep_rec]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hs_lt⟩, ?_⟩
    rw [crossAdj_iff, hdel_rec, hstep_rec]
    exact ⟨hne, hst⟩

lemma cross_deg_C {t : ℕ} (ht : 1 ≤ t) {i s : ℕ} (hi : i < dVal t) (hs : s < 10) :
    ((Finset.range (dVal t) ×ˢ Finset.range (MVal t)).filter
      (fun p => crossAdj t i s p.1 p.2 = true)).card = dCEVal t := by
  have hd := d_ge_three ht
  have hr := r_lt_M ht
  have hposM := posU_M ht
  rw [← Finset.card_range (dCEVal t)]
  have hmod_s : ∀ u delta, (posU t u + stepOf t u s delta) % 10 = s := by
    intro u delta
    dsimp [stepOf]
    have h1 : (posU t u + (10 * (delta - 1) + (s + 10 - posU t u % 10) % 10)) % 10 =
        (posU t u % 10 + (s + 10 - posU t u % 10) % 10) % 10 := by
      have ar (x y z : ℕ) : (x + (10*y+z)) % 10 = (x%10+z)%10 := by omega
      exact ar _ _ _
    rw [h1, mod_add_sub_cancel (Nat.mod_lt _ (by omega)) hs]
  refine Finset.card_bij
    (fun p _ => (posU t p.2 + stepOf t p.2 s ((p.1 + dVal t - i) % dVal t)) / 10)
    ?_ ?_ ?_
  · intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hu : p.2 < MVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
    have hlt := ((crossAdj_iff t i s p.1 p.2).mp h1.2).2
    have hle : posU t (p.2 + 1) ≤ posU t (MVal t) := posU_mono t (by omega)
    rw [posU_succ, hposM] at hle
    exact Finset.mem_range.mpr (by omega)
  · intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp hp1
    have h2 := Finset.mem_filter.mp hp2
    have hj1 : p1.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
    have hj2 : p2.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h2.1).1
    obtain ⟨hne1, hlt1⟩ := (crossAdj_iff t i s p1.1 p1.2).mp h1.2
    obtain ⟨hne2, hlt2⟩ := (crossAdj_iff t i s p2.1 p2.2).mp h2.2
    have hm1 := hmod_s p1.2 ((p1.1 + dVal t - i) % dVal t)
    have hm2 := hmod_s p2.2 ((p2.1 + dVal t - i) % dVal t)
    have hk_eq : posU t p1.2 + stepOf t p1.2 s ((p1.1 + dVal t - i) % dVal t) =
        posU t p2.2 + stepOf t p2.2 s ((p2.1 + dVal t - i) % dVal t) := by omega
    have hu_eq : p1.2 = p2.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := posU_mono t (show p1.2 + 1 ≤ p2.2 by omega); rw [posU_succ] at this; omega
      · have := posU_mono t (show p2.2 + 1 ≤ p1.2 by omega); rw [posU_succ] at this; omega
    rw [hu_eq] at hk_eq
    have hst_eq : stepOf t p2.2 s ((p1.1 + dVal t - i) % dVal t) =
        stepOf t p2.2 s ((p2.1 + dVal t - i) % dVal t) := by omega
    have hd1 : 1 ≤ (p1.1 + dVal t - i) % dVal t := mod_pos_of_ne hi hj1 hne1
    have hd2 : 1 ≤ (p2.1 + dVal t - i) % dVal t := mod_pos_of_ne hi hj2 hne2
    dsimp [stepOf] at hst_eq
    have hdel : (p1.1 + dVal t - i) % dVal t = (p2.1 + dVal t - i) % dVal t := by omega
    have c1 := mod_add_sub_cancel hi hj1
    have c2 := mod_add_sub_cancel hi hj2
    rw [hdel] at c1
    exact Prod.ext (by omega) hu_eq
  · intro idx hidx
    have hidx_lt : idx < dCEVal t := Finset.mem_range.mp hidx
    let k : ℕ := 10 * idx + s
    have hk_lt : k < posU t (MVal t) := by rw [hposM]; omega
    have first (N : ℕ) (hk : k < posU t N) :
        ∃ u < N, posU t u ≤ k ∧ k < posU t u + Du t u := by
      induction N with
      | zero => simp [posU] at hk
      | succ n ih =>
        by_cases h : k < posU t n
        · obtain ⟨u,hu,hlo,hhi⟩ := ih h
          exact ⟨u, Nat.lt_succ_of_lt hu, hlo, hhi⟩
        · exact ⟨n,Nat.lt_succ_self n, Nat.le_of_not_gt h, (posU_succ t n) ▸ hk⟩
    obtain ⟨uval,hu_lt,hk_in⟩ := first _ hk_lt
    let step : ℕ := k - posU t uval
    have hstep_lt : step < Du t uval := by omega
    have hDu_le : Du t uval ≤ 10 * (dVal t - 1) := by dsimp [Du]; split_ifs <;> omega
    let delta : ℕ := 1 + step / 10
    have hdel_lt : delta < dVal t := by dsimp [delta]; omega
    let j : ℕ := (i + delta) % dVal t
    have hj_lt : j < dVal t := Nat.mod_lt _ (by omega)
    have hdel_rec : (j + dVal t - i) % dVal t = delta := mod_sub_add_cancel hi hdel_lt
    have hne : i ≠ j := by
      intro h; rw [← h, show i + dVal t - i = dVal t by omega, Nat.mod_self] at hdel_rec
      dsimp [delta] at hdel_rec; omega
    have hs_eq : (posU t uval + step) % 10 = s := by
      have : posU t uval + step = 10 * idx + s := by dsimp [step, k]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hstep_rec : stepOf t uval s delta = step := by
      dsimp [stepOf, delta]
      have hm : (posU t uval % 10 + step % 10) % 10 = s := by rw [← Nat.add_mod, hs_eq]
      rw [← hm, mod_sub_add_cancel (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      omega
    refine ⟨(j, uval), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt, Finset.mem_range.mpr hu_lt⟩, ?_⟩
      rw [crossAdj_iff, hdel_rec, hstep_rec]
      exact ⟨hne, hstep_lt⟩
    · rw [hdel_rec, hstep_rec, show posU t uval + step = 10 * idx + s by dsimp [step, k]; omega]
      omega

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
