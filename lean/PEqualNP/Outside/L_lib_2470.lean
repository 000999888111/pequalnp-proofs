import PEqualNP.Defs
import Mathlib.Analysis.MeanInequalities

namespace PEqualNP.Outside.L_lib_2470_aux

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

lemma nat_am_gm {α : Type*} (s : Finset α) (f : α → ℕ) :
    s.card ^ s.card * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i) ^ s.card := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hne : (s.card : ℝ) ≠ 0 := hpos.ne'
    have hw : ∀ i ∈ s, (0 : ℝ) ≤ (1 : ℝ) / (s.card : ℝ) := fun _ _ => by positivity
    have hwsum : ∑ _i ∈ s, ((1 : ℝ) / (s.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hne]
    have hz : ∀ i ∈ s, (0 : ℝ) ≤ (f i : ℝ) := fun _ _ => Nat.cast_nonneg _
    have ham := Real.geom_mean_le_arith_mean_weighted s
      (fun _ => (1 : ℝ) / (s.card : ℝ)) (fun i => (f i : ℝ)) hw hwsum hz
    have hlhs_nonneg : 0 ≤ ∏ i ∈ s, (f i : ℝ) ^ ((1 : ℝ) / (s.card : ℝ)) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow := pow_le_pow_left₀ hlhs_nonneg ham s.card
    have hlhs_eq : (∏ i ∈ s, (f i : ℝ) ^ ((1 : ℝ) / (s.card : ℝ))) ^ s.card =
        ∏ i ∈ s, (f i : ℝ) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hne,
        Real.rpow_one]
    have hrhs_eq : (∑ i ∈ s, (1 : ℝ) / (s.card : ℝ) * (f i : ℝ)) ^ s.card =
        (∑ i ∈ s, (f i : ℝ)) ^ s.card / (s.card : ℝ) ^ s.card := by
      rw [← Finset.mul_sum, one_div_mul_eq_div, div_pow]
    rw [hlhs_eq, hrhs_eq, le_div_iff₀ (pow_pos hpos s.card)] at hpow
    have hcast : ((s.card ^ s.card * ∏ i ∈ s, f i : ℕ) : ℝ) ≤
        (((∑ i ∈ s, f i) ^ s.card : ℕ) : ℝ) := by
      push_cast
      linarith [hpow]
    exact_mod_cast hcast

def zeroBool {n : ℕ} : Fin n → Bool := fun _ => false

def singleBool {n : ℕ} (i : Fin n) : Fin n → Bool := fun k => decide (k = i)

def pairBool {n : ℕ} (i j : Fin n) : Fin n → Bool := fun k => decide (k = i ∨ k = j)

def HasKH {n : ℕ} (S : Finset (Fin n)) (ev : (Fin n → Bool) → Bool) (d : Fin n → ℕ) : Prop :=
  ∃ (w : Finset (Fin n) → ℕ),
    0 < ∑ I : Finset (Fin n), w I ∧
    (∀ I : Finset (Fin n), 0 < w I →
      I ⊆ S ∧
      (∀ i ∈ I, ev (singleBool i) = false) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ev (pairBool i j) = false)) ∧
    (∀ i ∈ S, ev (singleBool i) = false →
      ∑ I : Finset (Fin n), w I ≤
        2 ^ (d i) * ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w I)

lemma hasKH_mono_d {n : ℕ} {S : Finset (Fin n)} {ev : (Fin n → Bool) → Bool} {d1 d2 : Fin n → ℕ}
    (h : HasKH S ev d1) (hle : ∀ i ∈ S, d1 i ≤ d2 i) : HasKH S ev d2 := by
  rcases h with ⟨w, hW, hsupp, hmarg⟩
  refine ⟨w, hW, hsupp, fun i hi hev => ?_⟩
  exact (hmarg i hi hev).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (hle i hi)))

lemma hasKH_const {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    HasKH S (fun _ => b) (fun _ => 0) := by
  cases b
  · refine ⟨fun I => if I = S then 1 else 0, ?_, ?_, ?_⟩
    · simp
    · intro I hI
      have hIS : I = S := by
        by_contra hne
        simp [hne] at hI
      subst hIS
      exact ⟨Finset.Subset.rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · intro i hi _
      have h1 : ∑ I : Finset (Fin n), (if I = S then 1 else 0) = 1 := by simp
      have h2 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I),
          (if I = S then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp [hi]
      rw [h1, h2]
      simp
  · refine ⟨fun I => if I = ∅ then 1 else 0, ?_, ?_, ?_⟩
    · simp
    · intro I hI
      have hI0 : I = ∅ := by
        by_contra hne
        simp [hne] at hI
      subst hI0
      exact ⟨Finset.empty_subset S, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    · intro _ _ h; exact Bool.noConfusion h

lemma hasKH_var {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    HasKH S (fun x => x k) (fun i => if i = k then 1 else 0) := by
  refine ⟨fun I => if I = S.erase k then 1 else 0, ?_, ?_, ?_⟩
  · simp
  · intro I hI
    have hIe : I = S.erase k := by
      by_contra hne
      simp [hne] at hI
    subst hIe
    refine ⟨Finset.erase_subset k S, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [singleBool, hne.symm]
    · intro i hi j hj _
      have hni : i ≠ k := (Finset.mem_erase.mp hi).1
      have hnj : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [pairBool, hni.symm, hnj.symm]
  · intro i hi hsf
    have hne : i ≠ k := by
      intro h; subst h; simp [singleBool] at hsf
    have hmem : i ∈ S.erase k := Finset.mem_erase.mpr ⟨hne, hi⟩
    have h1 : ∑ I : Finset (Fin n), (if I = S.erase k then 1 else 0) = 1 := by simp
    have h2 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I),
        (if I = S.erase k then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      simp [hmem]
    rw [h1, h2]
    simp [hne]

lemma hasKH_or {n : ℕ} {S : Finset (Fin n)} {e1 e2 : (Fin n → Bool) → Bool} {d1 d2 : Fin n → ℕ}
    (h1 : HasKH S e1 d1) (h2 : HasKH S e2 d2) :
    HasKH S (fun x => e1 x || e2 x) (fun i => d1 i + d2 i) := by
  rcases h1 with ⟨w1, hW1, hsupp1, hmarg1⟩
  rcases h2 with ⟨w2, hW2, hsupp2, hmarg2⟩
  let P : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ ×ˢ Finset.univ
  let w : Finset (Fin n) → ℕ := fun I =>
    ∑ p ∈ P.filter (fun p => p.1 ∩ p.2 = I), w1 p.1 * w2 p.2
  have hW_eq : ∑ I : Finset (Fin n), w I =
      (∑ I1 : Finset (Fin n), w1 I1) * (∑ I2 : Finset (Fin n), w2 I2) := by
    have hfib : ∑ I : Finset (Fin n), w I = ∑ p ∈ P, w1 p.1 * w2 p.2 := by
      simpa [w] using Finset.sum_fiberwise_of_maps_to
        (s := P) (t := (Finset.univ : Finset (Finset (Fin n))))
        (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∩ p.2)
        (f := fun p => w1 p.1 * w2 p.2) (fun _ _ => Finset.mem_univ _)
    rw [hfib, Finset.sum_product, Finset.sum_mul_sum]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hW_eq]; exact Nat.mul_pos hW1 hW2
  · intro I hI
    have hex : ∃ p ∈ P.filter (fun p => p.1 ∩ p.2 = I), 0 < w1 p.1 * w2 p.2 := by
      by_contra hall
      push Not at hall
      have hz : w I = 0 := Finset.sum_eq_zero (fun p hp => Nat.eq_zero_of_le_zero (hall p hp))
      omega
    rcases hex with ⟨⟨I1, I2⟩, hp, hpos⟩
    have heq : I1 ∩ I2 = I := (Finset.mem_filter.mp hp).2
    have hp1 : 0 < w1 I1 := Nat.pos_of_mul_pos_right hpos
    have hp2 : 0 < w2 I2 := Nat.pos_of_mul_pos_left hpos
    obtain ⟨hS1, hs1, hpr1⟩ := hsupp1 I1 hp1
    obtain ⟨hS2, hs2, hpr2⟩ := hsupp2 I2 hp2
    rw [← heq]
    refine ⟨Finset.inter_subset_left.trans hS1, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
      simp [hs1 i hi1, hs2 i hi2]
    · intro i hi j hj hne
      rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
      rcases Finset.mem_inter.mp hj with ⟨hj1, hj2⟩
      simp [hpr1 i hi1 j hj1 hne, hpr2 i hi2 j hj2 hne]
  · intro i hi hor
    have he1 : e1 (singleBool i) = false := by
      cases h : e1 (singleBool i)
      · rfl
      · simp [h] at hor
    have he2 : e2 (singleBool i) = false := by
      cases h : e2 (singleBool i)
      · rfl
      · simp [h] at hor
    let P_i := P.filter (fun p => i ∈ p.1 ∩ p.2)
    have hMi_eq : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w I =
        (∑ I1 ∈ Finset.univ.filter (fun I1 : Finset (Fin n) => i ∈ I1), w1 I1) *
        (∑ I2 ∈ Finset.univ.filter (fun I2 : Finset (Fin n) => i ∈ I2), w2 I2) := by
      have hfib : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I),
          ∑ p ∈ P_i.filter (fun p => p.1 ∩ p.2 = I), w1 p.1 * w2 p.2 =
          ∑ p ∈ P_i, w1 p.1 * w2 p.2 :=
        Finset.sum_fiberwise_of_maps_to
          (s := P_i) (t := Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I))
          (g := fun p => p.1 ∩ p.2) (f := fun p => w1 p.1 * w2 p.2)
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      have hcongr : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w I =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I),
            ∑ p ∈ P_i.filter (fun p => p.1 ∩ p.2 = I), w1 p.1 * w2 p.2 := by
        refine Finset.sum_congr rfl (fun I hI => ?_)
        have hiI : i ∈ I := (Finset.mem_filter.mp hI).2
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [P_i, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hpeq⟩; exact ⟨⟨hp, hpeq.symm ▸ hiI⟩, hpeq⟩
        · rintro ⟨⟨hp, _⟩, hpeq⟩; exact ⟨hp, hpeq⟩
      have hPi_prod : P_i =
          (Finset.univ.filter (fun I1 : Finset (Fin n) => i ∈ I1)) ×ˢ
          (Finset.univ.filter (fun I2 : Finset (Fin n) => i ∈ I2)) := by
        ext ⟨I1, I2⟩
        simp [P_i, P, Finset.mem_inter]
      rw [hcongr, hfib, hPi_prod, Finset.sum_product, Finset.sum_mul_sum]
    rw [hW_eq, hMi_eq, pow_add]
    have hm1 := hmarg1 i hi he1
    have hm2 := hmarg2 i hi he2
    calc
      (∑ I1, w1 I1) * (∑ I2, w2 I2)
          ≤ (2 ^ d1 i * ∑ I1 ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w1 I1) *
            (2 ^ d2 i * ∑ I2 ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w2 I2) :=
        Nat.mul_le_mul hm1 hm2
      _ = 2 ^ d1 i * 2 ^ d2 i *
            ((∑ I1 ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w1 I1) *
             (∑ I2 ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w2 I2)) := by ring

lemma hasKH_and {n : ℕ} {S : Finset (Fin n)} {e1 e2 : (Fin n → Bool) → Bool} {d1 d2 : Fin n → ℕ}
    (h1 : HasKH S e1 d1) (h2 : HasKH S e2 d2)
    (hm1 : ∀ i ∈ S, e1 (singleBool i) = false → e1 zeroBool = false)
    (hm2 : ∀ i ∈ S, e2 (singleBool i) = false → e2 zeroBool = false)
    (hs1 : ∀ i ∈ S, e1 zeroBool = false → e1 (singleBool i) = true → 1 ≤ d1 i)
    (hs2 : ∀ i ∈ S, e2 zeroBool = false → e2 (singleBool i) = true → 1 ≤ d2 i) :
    HasKH S (fun x => e1 x && e2 x) (fun i => d1 i + d2 i) := by
  by_cases hz1 : ∃ i ∈ S, e1 (singleBool i) = false
  · by_cases hz2 : ∃ i ∈ S, e2 (singleBool i) = false
    · rcases hz1 with ⟨i1, hi1, he1_0⟩
      rcases hz2 with ⟨i2, hi2, he2_0⟩
      have h01 : e1 zeroBool = false := hm1 i1 hi1 he1_0
      have h02 : e2 zeroBool = false := hm2 i2 hi2 he2_0
      rcases h1 with ⟨w1, hW1, hsupp1, hmarg1⟩
      rcases h2 with ⟨w2, hW2, hsupp2, hmarg2⟩
      let W1 := ∑ I : Finset (Fin n), w1 I
      let W2 := ∑ I : Finset (Fin n), w2 I
      let w : Finset (Fin n) → ℕ := fun I => W2 * w1 I + W1 * w2 I
      have hW_eq : ∑ I : Finset (Fin n), w I = 2 * (W1 * W2) := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
        show W2 * W1 + W1 * W2 = 2 * (W1 * W2)
        ring
      refine ⟨w, ?_, ?_, ?_⟩
      · rw [hW_eq]; exact Nat.mul_pos (by omega) (Nat.mul_pos hW1 hW2)
      · intro I hI
        have hor : 0 < w1 I ∨ 0 < w2 I := by
          by_contra hboth
          push Not at hboth
          have h1z : w1 I = 0 := Nat.eq_zero_of_le_zero hboth.1
          have h2z : w2 I = 0 := Nat.eq_zero_of_le_zero hboth.2
          simp [w, h1z, h2z] at hI
        rcases hor with hp1 | hp2
        · obtain ⟨hS1, hsf1, hpr1⟩ := hsupp1 I hp1
          exact ⟨hS1, fun i hi => by simp [hsf1 i hi], fun i hi j hj hne => by simp [hpr1 i hi j hj hne]⟩
        · obtain ⟨hS2, hsf2, hpr2⟩ := hsupp2 I hp2
          exact ⟨hS2, fun i hi => by simp [hsf2 i hi], fun i hi j hj hne => by simp [hpr2 i hi j hj hne]⟩
      · intro i hi hand
        let M1 := ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w1 I
        let M2 := ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w2 I
        have hM_eq : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w I =
            W2 * M1 + W1 * M2 := by
          simp only [w, M1, M2, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hW_eq, hM_eq, pow_add]
        cases h1i : e1 (singleBool i) <;> cases h2i : e2 (singleBool i)
        · have hle1 : W1 ≤ 2 ^ d1 i * M1 := hmarg1 i hi h1i
          have hle2 : W2 ≤ 2 ^ d2 i * M2 := hmarg2 i hi h2i
          have hp1 : 1 ≤ 2 ^ d1 i := Nat.one_le_pow _ _ (by omega)
          have hp2 : 1 ≤ 2 ^ d2 i := Nat.one_le_pow _ _ (by omega)
          have hA : W1 * W2 ≤ 2 ^ d1 i * 2 ^ d2 i * (W2 * M1) := by
            calc
              W1 * W2 ≤ (2 ^ d1 i * M1) * W2 := Nat.mul_le_mul_right W2 hle1
              _ = 2 ^ d1 i * 1 * (W2 * M1) := by ring
              _ ≤ 2 ^ d1 i * 2 ^ d2 i * (W2 * M1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp2)
          have hB : W1 * W2 ≤ 2 ^ d1 i * 2 ^ d2 i * (W1 * M2) := by
            calc
              W1 * W2 ≤ W1 * (2 ^ d2 i * M2) := Nat.mul_le_mul_left W1 hle2
              _ = 1 * 2 ^ d2 i * (W1 * M2) := by ring
              _ ≤ 2 ^ d1 i * 2 ^ d2 i * (W1 * M2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp1)
          linarith
        · have hle1 : W1 ≤ 2 ^ d1 i * M1 := hmarg1 i hi h1i
          have hd2 : 1 ≤ d2 i := hs2 i hi h02 h2i
          have hp2 : 2 ≤ 2 ^ d2 i := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) hd2
            simpa using this
          calc
            2 * (W1 * W2) ≤ 2 ^ d2 i * ((2 ^ d1 i * M1) * W2) :=
              Nat.mul_le_mul hp2 (Nat.mul_le_mul_right W2 hle1)
            _ = 2 ^ d1 i * 2 ^ d2 i * (W2 * M1) := by ring
            _ ≤ 2 ^ d1 i * 2 ^ d2 i * (W2 * M1 + W1 * M2) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        · have hle2 : W2 ≤ 2 ^ d2 i * M2 := hmarg2 i hi h2i
          have hd1 : 1 ≤ d1 i := hs1 i hi h01 h1i
          have hp1 : 2 ≤ 2 ^ d1 i := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) hd1
            simpa using this
          calc
            2 * (W1 * W2) ≤ 2 ^ d1 i * (W1 * (2 ^ d2 i * M2)) :=
              Nat.mul_le_mul hp1 (Nat.mul_le_mul_left W1 hle2)
            _ = 2 ^ d1 i * 2 ^ d2 i * (W1 * M2) := by ring
            _ ≤ 2 ^ d1 i * 2 ^ d2 i * (W2 * M1 + W1 * M2) :=
              Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        · simp [h1i, h2i] at hand
    · push Not at hz2
      rcases h1 with ⟨w1, hW1, hsupp1, hmarg1⟩
      refine ⟨w1, hW1, ?_, ?_⟩
      · intro I hI
        obtain ⟨hS1, hsf1, hpr1⟩ := hsupp1 I hI
        exact ⟨hS1, fun i hi => by simp [hsf1 i hi], fun i hi j hj hne => by simp [hpr1 i hi j hj hne]⟩
      · intro i hi hand
        have h2t : e2 (singleBool i) = true := Bool.eq_true_of_not_eq_false (hz2 i hi)
        have h1f : e1 (singleBool i) = false := by simpa [h2t] using hand
        exact (hmarg1 i hi h1f).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
  · push Not at hz1
    rcases h2 with ⟨w2, hW2, hsupp2, hmarg2⟩
    refine ⟨w2, hW2, ?_, ?_⟩
    · intro I hI
      obtain ⟨hS2, hsf2, hpr2⟩ := hsupp2 I hI
      exact ⟨hS2, fun i hi => by simp [hsf2 i hi], fun i hi j hj hne => by simp [hpr2 i hi j hj hne]⟩
    · intro i hi hand
      have h1t : e1 (singleBool i) = true := Bool.eq_true_of_not_eq_false (hz1 i hi)
      have h2f : e2 (singleBool i) = false := by simpa [h1t] using hand
      exact (hmarg2 i hi h2f).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))

lemma hasKH_list_any {n : ℕ} (S : Finset (Fin n)) (ev : ℕ → (Fin n → Bool) → Bool)
    (d : ℕ → Fin n → ℕ) (L : List ℕ) (hL : ∀ r ∈ L, HasKH S (ev r) (d r)) :
    HasKH S (fun x => L.any (fun r => ev r x)) (fun i => (L.map (fun r => d r i)).sum) := by
  induction L with
  | nil =>
    simpa using hasKH_const S false
  | cons r rest ih =>
    have hr : HasKH S (ev r) (d r) := hL r (List.mem_cons_self ..)
    have hrest := ih (fun a ha => hL a (List.mem_cons_of_mem r ha))
    simpa [List.any_cons, List.map_cons, List.sum_cons] using hasKH_or hr hrest

lemma foldl_wires_len (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      List.length_append, List.length_singleton, ih]
    omega

lemma getD_append_singleton (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  by_cases h : i = V.length
  · subst h; simp
  · rw [ite_eq_right h]
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact List.getD_append _ _ _ _ hlt
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma foldl_wires_getD_prefix (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) x).getD w false =
      x.getD w false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, getD_append_singleton, foldl_wires_len]
    have hne : w ≠ x.length + gs.length := by omega
    rw [ite_eq_right hne, ih]

lemma wires_getD_input (C : Circuit) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false :=
  foldl_wires_getD_prefix C.gates x w hw

lemma foldl_wires_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) x).getD (x.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        (gs.take j |>.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun k => v.getD k false)]) x).getD i false) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, getD_append_singleton, foldl_wires_len]
    by_cases hjeq : j = gs.length
    · subst hjeq
      rw [ite_eq_left rfl]
      have hget : (gs ++ [g])[gs.length] = g := by simp
      have htake : (gs ++ [g]).take gs.length = gs := by simp
      rw [hget, htake]
    · have hjlt : j < gs.length := by simp at hj; omega
      have hne : x.length + j ≠ x.length + gs.length := by omega
      rw [ite_eq_right hne, ih hjlt]
      have hget : (gs ++ [g])[j] = gs[j] := List.getElem_append_left hjlt
      have htake : (gs ++ [g]).take j = gs.take j := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hjlt)]
      simp only [hget, htake]

lemma foldl_wires_take_getD (gs : List Gate) (x : List Bool) (j u : ℕ)
    (hj : j ≤ gs.length) (hu : u < x.length + j) :
    (gs.take j |>.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun k => v.getD k false)]) x).getD u false =
      (gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun k => v.getD k false)]) x).getD u false := by
  have hsplit : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hlen : (gs.take j |>.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun k => v.getD k false)]) x).length =
      x.length + j := by
    rw [foldl_wires_len, List.length_take, Nat.min_eq_left hj]
  exact (foldl_wires_getD_prefix (gs.drop j) _ u (by omega)).symm

lemma wires_getD_gate {m : ℕ} (C : Circuit) (hRB : ReadsBack m C) (x : List Bool) (hx : x.length = m)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (m + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun u => (C.wires x).getD u false) := by
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  rw [hgate]
  unfold Circuit.wires
  rw [← hx, foldl_wires_getD_gate C.gates x j hj]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hult : u < m + j := hRB j hj u (by rwa [hgate])
  exact foldl_wires_take_getD C.gates x j u (Nat.le_of_lt hj) (by omega)

def evalSub (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ)
    (x : Fin n → Bool) : ℕ → Bool
  | w =>
    if hw1 : w < n then
      if (⟨w, hw1⟩ : Fin n) ∈ S then x ⟨w, hw1⟩ else false
    else if hw2 : w < n + n then
      if (⟨w - n, by omega⟩ : Fin n) ∈ S then x ⟨w - n, by omega⟩ else false
    else
      let j := w - (n + n)
      if j ∈ forks then decide (j ∈ F0)
      else
        let g := gateAt C j
        match g.inputs with
        | [u, v] =>
          if hu : u < w then
            if hv : v < w then
              match g.op with
              | GateOp.and => evalSub n C forks S F0 x u && evalSub n C forks S F0 x v
              | _ => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v
            else false
          else false
        | _ => false
termination_by w => w

def occSub (n : ℕ) (C : Circuit) (forks : Finset ℕ) (k : ℕ) : ℕ → ℕ
  | w =>
    if w < n + n then
      if w = k then 1 else 0
    else
      let j := w - (n + n)
      if j ∈ forks then 0
      else
        let g := gateAt C j
        match g.inputs with
        | [u, v] =>
          if u < w then
            if v < w then
              occSub n C forks k u + occSub n C forks k v
            else 0
          else 0
        | _ => 0
termination_by w => w

def evalRoot (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ)
    (x : Fin n → Bool) (r : ℕ) : Bool :=
  if r < n + n then
    evalSub n C forks S F0 x r
  else
    let j := r - (n + n)
    let g := gateAt C j
    match g.inputs with
    | [u, v] =>
      match g.op with
      | GateOp.and => evalSub n C forks S F0 x u && evalSub n C forks S F0 x v
      | _ => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v
    | _ => false

def occRoot (n : ℕ) (C : Circuit) (forks : Finset ℕ) (k r : ℕ) : ℕ :=
  if r < n + n then
    occSub n C forks k r
  else
    let j := r - (n + n)
    let g := gateAt C j
    match g.inputs with
    | [u, v] => occSub n C forks k u + occSub n C forks k v
    | _ => 0

lemma gate_inputs_pair {n : ℕ} {C : Circuit} (hAO : IsAO2 (n + n) C) (j : ℕ) (hj : j < C.gates.length) :
    ∃ u v : ℕ, (gateAt C j).inputs = [u, v] ∧ u < n + n + j ∧ v < n + n + j := by
  have hgate : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [hgate]
    exact hAO.2.2 C.gates[j] (List.getElem_mem hj)
  rcases h : (gateAt C j).inputs with _ | ⟨u, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp [h] at hlen
  refine ⟨u, v, rfl, ?_, ?_⟩
  · exact hAO.2.1 j hj u (by simp [h])
  · exact hAO.2.1 j hj v (by simp [h])

lemma evalSub_mono (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, evalSub n C forks S F0 x w = true → evalSub n C forks S F0 y w = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    unfold evalSub
    by_cases hw1 : w < n
    · simp only [hw1, ↓reduceDIte]
      split_ifs
      · exact hxy ⟨w, hw1⟩
      · intro h; exact False.elim h
    · simp only [hw1, ↓reduceDIte]
      by_cases hw2 : w < n + n
      · simp only [hw2, ↓reduceDIte]
        split_ifs
        · exact hxy ⟨w - n, by omega⟩
        · intro h; exact False.elim h
      · simp only [hw2, ↓reduceDIte]
        by_cases hfk : w - (n + n) ∈ forks
        · simp only [hfk, ↓reduceIte]; exact id
        · simp only [hfk, ↓reduceIte]
          cases (gateAt C (w - (n + n))).inputs with
          | nil => intro h; exact Bool.noConfusion h
          | cons u rest =>
            cases rest with
            | nil => intro h; exact Bool.noConfusion h
            | cons v rest2 =>
              cases rest2 with
              | nil =>
                by_cases hu : u < w
                · by_cases hv : v < w
                  · simp only [hu, hv, ↓reduceDIte]
                    cases (gateAt C (w - (n + n))).op <;> simp only [Bool.and_eq_true, Bool.or_eq_true]
                    · rintro ⟨h1, h2⟩; exact ⟨ih u hu h1, ih v hv h2⟩
                    · rintro (h1 | h2); exact Or.inl (ih u hu h1); exact Or.inr (ih v hv h2)
                    · rintro (h1 | h2); exact Or.inl (ih u hu h1); exact Or.inr (ih v hv h2)
                    · rintro (h1 | h2); exact Or.inl (ih u hu h1); exact Or.inr (ih v hv h2)
                    · rintro (h1 | h2); exact Or.inl (ih u hu h1); exact Or.inr (ih v hv h2)
                  · simp only [hu, hv, ↓reduceDIte]; intro h; exact Bool.noConfusion h
                · simp only [hu, ↓reduceDIte]; intro h; exact Bool.noConfusion h
              | cons _ _ => intro h; exact Bool.noConfusion h

lemma evalSub_eq_zeroBool_of_occ_zero (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n))
    (F0 : Finset ℕ) (i : Fin n) :
    ∀ w : ℕ, occSub n C forks i.val w = 0 → occSub n C forks (n + i.val) w = 0 →
      evalSub n C forks S F0 (singleBool i) w = evalSub n C forks S F0 zeroBool w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro ho1 ho2
    unfold evalSub
    unfold occSub at ho1 ho2
    by_cases hw1 : w < n
    · have hw2 : w < n + n := by omega
      simp only [hw2, ↓reduceIte] at ho1
      have hne : w ≠ i.val := by
        intro heq; subst heq; simp at ho1
      have hneFin : (⟨w, hw1⟩ : Fin n) ≠ i := fun h => hne (congrArg Fin.val h)
      simp only [hw1, ↓reduceDIte]
      split_ifs <;> simp [singleBool, zeroBool, hneFin]
    · by_cases hw2 : w < n + n
      · simp only [hw2, ↓reduceIte] at ho2
        have hne : w ≠ n + i.val := by
          intro heq; subst heq; simp at ho2
        have hneFin : (⟨w - n, by omega⟩ : Fin n) ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp only [hw1, hw2, ↓reduceDIte]
        split_ifs <;> simp [singleBool, zeroBool, hneFin]
      · simp only [hw1, hw2, ↓reduceDIte, ↓reduceIte] at ho1 ho2 ⊢
        by_cases hfk : w - (n + n) ∈ forks
        · simp [hfk]
        · simp only [hfk, ↓reduceIte] at ho1 ho2 ⊢
          cases hgin : (gateAt C (w - (n + n))).inputs with
          | nil => rfl
          | cons u rest =>
            cases rest with
            | nil => rfl
            | cons v rest2 =>
              cases rest2 with
              | nil =>
                by_cases hu : u < w
                · by_cases hv : v < w
                  · simp only [hgin, hu, hv, ↓reduceIte, ↓reduceDIte] at ho1 ho2 ⊢
                    have hu1 : occSub n C forks i.val u = 0 := by omega
                    have hv1 : occSub n C forks i.val v = 0 := by omega
                    have hu2 : occSub n C forks (n + i.val) u = 0 := by omega
                    have hv2 : occSub n C forks (n + i.val) v = 0 := by omega
                    rw [ih u hu hu1 hu2, ih v hv hv1 hv2]
                  · simp [hu, hv]
                · simp [hu]
              | cons _ _ => rfl

lemma evalSub_sens (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ)
    (w : ℕ) (i : Fin n) (h0 : evalSub n C forks S F0 zeroBool w = false)
    (h1 : evalSub n C forks S F0 (singleBool i) w = true) :
    1 ≤ occSub n C forks i.val w + occSub n C forks (n + i.val) w := by
  by_contra hlt
  have hz : occSub n C forks i.val w + occSub n C forks (n + i.val) w = 0 := by omega
  have heq := evalSub_eq_zeroBool_of_occ_zero n C forks S F0 i w (by omega) (by omega)
  rw [h0, h1] at heq
  exact Bool.noConfusion heq

lemma hasKH_evalSub (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ) :
    ∀ w : ℕ, HasKH S (fun x => evalSub n C forks S F0 x w)
      (fun i => occSub n C forks i.val w + occSub n C forks (n + i.val) w) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hw1 : w < n
    · have hw2 : w < n + n := by omega
      have hev : (fun x => evalSub n C forks S F0 x w) =
          if (⟨w, hw1⟩ : Fin n) ∈ S then (fun x => x ⟨w, hw1⟩) else (fun _ => false) := by
        funext x
        conv_lhs => unfold evalSub
        simp only [hw1, ↓reduceDIte]
        split_ifs <;> rfl
      rw [hev]
      by_cases hmem : (⟨w, hw1⟩ : Fin n) ∈ S
      · simp only [hmem, ↓reduceIte]
        apply hasKH_mono_d (hasKH_var S ⟨w, hw1⟩)
        intro i _
        unfold occSub
        simp only [hw2, ↓reduceIte]
        by_cases heq : i = ⟨w, hw1⟩
        · subst heq; simp
        · have hne : w ≠ i.val := fun h => heq (Fin.ext h.symm)
          simp [heq, hne]
      · simp only [hmem, ↓reduceIte]
        exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
    · by_cases hw2 : w < n + n
      · have hev : (fun x => evalSub n C forks S F0 x w) =
            if (⟨w - n, by omega⟩ : Fin n) ∈ S then (fun x => x ⟨w - n, by omega⟩) else (fun _ => false) := by
          funext x
          conv_lhs => unfold evalSub
          simp only [hw1, hw2, ↓reduceDIte]
          split_ifs <;> rfl
        rw [hev]
        by_cases hmem : (⟨w - n, by omega⟩ : Fin n) ∈ S
        · simp only [hmem, ↓reduceIte]
          apply hasKH_mono_d (hasKH_var S ⟨w - n, by omega⟩)
          intro i _
          unfold occSub
          simp only [hw2, ↓reduceIte]
          by_cases heq : i = ⟨w - n, by omega⟩
          · have hweq : w = n + i.val := by
              have hv := congrArg Fin.val heq
              simp at hv; omega
            rw [ite_eq_left heq, ite_eq_left hweq]
            omega
          · simp [heq]
        · simp only [hmem, ↓reduceIte]
          exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
      · by_cases hfk : w - (n + n) ∈ forks
        · have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => decide (w - (n + n) ∈ F0)) := by
            funext x; conv_lhs => unfold evalSub; simp only [hw1, hw2, hfk, ↓reduceDIte, ↓reduceIte]
          rw [hev]
          exact hasKH_mono_d (hasKH_const S _) (fun _ _ => Nat.zero_le _)
        · cases hgin : (gateAt C (w - (n + n))).inputs with
          | nil =>
            have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => false) := by
              funext x; conv_lhs => unfold evalSub; simp only [hw1, hw2, hfk, hgin, ↓reduceDIte, ↓reduceIte]
            rw [hev]
            exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
          | cons u rest =>
            cases rest with
            | nil =>
              have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => false) := by
                funext x; conv_lhs => unfold evalSub; simp only [hw1, hw2, hfk, hgin, ↓reduceDIte, ↓reduceIte]
              rw [hev]
              exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
            | cons v rest2 =>
              cases rest2 with
              | nil =>
                by_cases hu : u < w
                · by_cases hv : v < w
                  · have hocc : ∀ i : Fin n,
                        occSub n C forks i.val w + occSub n C forks (n + i.val) w =
                        (occSub n C forks i.val u + occSub n C forks (n + i.val) u) +
                        (occSub n C forks i.val v + occSub n C forks (n + i.val) v) := by
                      intro i
                      conv_lhs => unfold occSub
                      simp only [hw2, hfk, hgin, hu, hv, ↓reduceIte]
                      omega
                    have hih_u := ih u hu
                    have hih_v := ih v hv
                    cases hop : (gateAt C (w - (n + n))).op
                    · have hev : (fun x => evalSub n C forks S F0 x w) =
                          (fun x => evalSub n C forks S F0 x u && evalSub n C forks S F0 x v) := by
                        funext x; conv_lhs => unfold evalSub
                        simp only [hw1, hw2, hfk, hgin, hu, hv, hop, ↓reduceDIte, ↓reduceIte]
                      rw [hev]
                      refine hasKH_mono_d (hasKH_and hih_u hih_v ?_ ?_ ?_ ?_) (fun i _ => by rw [hocc i])
                      · intro i _ hf
                        cases hz : evalSub n C forks S F0 zeroBool u
                        · rfl
                        · have := evalSub_mono n C forks S F0 zeroBool (singleBool i) (fun _ h => Bool.noConfusion h) u hz
                          rw [hf] at this; exact Bool.noConfusion this
                      · intro i _ hf
                        cases hz : evalSub n C forks S F0 zeroBool v
                        · rfl
                        · have := evalSub_mono n C forks S F0 zeroBool (singleBool i) (fun _ h => Bool.noConfusion h) v hz
                          rw [hf] at this; exact Bool.noConfusion this
                      · intro i _ h0 h1; exact evalSub_sens n C forks S F0 u i h0 h1
                      · intro i _ h0 h1; exact evalSub_sens n C forks S F0 v i h0 h1
                    · have hev : (fun x => evalSub n C forks S F0 x w) =
                          (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
                        funext x; conv_lhs => unfold evalSub
                        simp only [hw1, hw2, hfk, hgin, hu, hv, hop, ↓reduceDIte, ↓reduceIte]
                      rw [hev]
                      exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
                    · have hev : (fun x => evalSub n C forks S F0 x w) =
                          (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
                        funext x; conv_lhs => unfold evalSub
                        simp only [hw1, hw2, hfk, hgin, hu, hv, hop, ↓reduceDIte, ↓reduceIte]
                      rw [hev]
                      exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
                    · have hev : (fun x => evalSub n C forks S F0 x w) =
                          (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
                        funext x; conv_lhs => unfold evalSub
                        simp only [hw1, hw2, hfk, hgin, hu, hv, hop, ↓reduceDIte, ↓reduceIte]
                      rw [hev]
                      exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
                    · have hev : (fun x => evalSub n C forks S F0 x w) =
                          (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
                        funext x; conv_lhs => unfold evalSub
                        simp only [hw1, hw2, hfk, hgin, hu, hv, hop, ↓reduceDIte, ↓reduceIte]
                      rw [hev]
                      exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
                  · have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => false) := by
                      funext x; conv_lhs => unfold evalSub
                      simp only [hw1, hw2, hfk, hgin, hu, hv, ↓reduceDIte, ↓reduceIte]
                    rw [hev]
                    exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
                · have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => false) := by
                    funext x; conv_lhs => unfold evalSub
                    simp only [hw1, hw2, hfk, hgin, hu, ↓reduceDIte, ↓reduceIte]
                  rw [hev]
                  exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
              | cons _ _ =>
                have hev : (fun x => evalSub n C forks S F0 x w) = (fun _ => false) := by
                  funext x; conv_lhs => unfold evalSub
                  simp only [hw1, hw2, hfk, hgin, ↓reduceDIte, ↓reduceIte]
                rw [hev]
                exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)

lemma hasKH_evalRoot (n : ℕ) (C : Circuit) (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ)
    (r : ℕ) :
    HasKH S (fun x => evalRoot n C forks S F0 x r)
      (fun i => occRoot n C forks i.val r + occRoot n C forks (n + i.val) r) := by
  by_cases hr : r < n + n
  · have hev : (fun x => evalRoot n C forks S F0 x r) = (fun x => evalSub n C forks S F0 x r) := by
      funext x; simp [evalRoot, hr]
    have hocc : ∀ i : Fin n, occRoot n C forks i.val r + occRoot n C forks (n + i.val) r =
        occSub n C forks i.val r + occSub n C forks (n + i.val) r := by
      intro i; simp [occRoot, hr]
    rw [hev]
    exact hasKH_mono_d (hasKH_evalSub n C forks S F0 r) (fun i _ => by rw [hocc i])
  · cases hgin : (gateAt C (r - (n + n))).inputs with
    | nil =>
      have hev : (fun x => evalRoot n C forks S F0 x r) = (fun _ => false) := by
        funext x; simp [evalRoot, hr, hgin]
      rw [hev]
      exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
    | cons u rest =>
      cases rest with
      | nil =>
        have hev : (fun x => evalRoot n C forks S F0 x r) = (fun _ => false) := by
          funext x; simp [evalRoot, hr, hgin]
        rw [hev]
        exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)
      | cons v rest2 =>
        cases rest2 with
        | nil =>
          have hocc : ∀ i : Fin n,
              occRoot n C forks i.val r + occRoot n C forks (n + i.val) r =
              (occSub n C forks i.val u + occSub n C forks (n + i.val) u) +
              (occSub n C forks i.val v + occSub n C forks (n + i.val) v) := by
            intro i; simp [occRoot, hr, hgin]; omega
          have hih_u := hasKH_evalSub n C forks S F0 u
          have hih_v := hasKH_evalSub n C forks S F0 v
          cases hop : (gateAt C (r - (n + n))).op
          · have hev : (fun x => evalRoot n C forks S F0 x r) =
                (fun x => evalSub n C forks S F0 x u && evalSub n C forks S F0 x v) := by
              funext x; simp [evalRoot, hr, hgin, hop]
            rw [hev]
            refine hasKH_mono_d (hasKH_and hih_u hih_v ?_ ?_ ?_ ?_) (fun i _ => by rw [hocc i])
            · intro i _ hf
              cases hz : evalSub n C forks S F0 zeroBool u
              · rfl
              · have := evalSub_mono n C forks S F0 zeroBool (singleBool i) (fun _ h => Bool.noConfusion h) u hz
                rw [hf] at this; exact Bool.noConfusion this
            · intro i _ hf
              cases hz : evalSub n C forks S F0 zeroBool v
              · rfl
              · have := evalSub_mono n C forks S F0 zeroBool (singleBool i) (fun _ h => Bool.noConfusion h) v hz
                rw [hf] at this; exact Bool.noConfusion this
            · intro i _ h0 h1; exact evalSub_sens n C forks S F0 u i h0 h1
            · intro i _ h0 h1; exact evalSub_sens n C forks S F0 v i h0 h1
          · have hev : (fun x => evalRoot n C forks S F0 x r) =
                (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
              funext x; simp [evalRoot, hr, hgin, hop]
            rw [hev]
            exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
          · have hev : (fun x => evalRoot n C forks S F0 x r) =
                (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
              funext x; simp [evalRoot, hr, hgin, hop]
            rw [hev]
            exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
          · have hev : (fun x => evalRoot n C forks S F0 x r) =
                (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
              funext x; simp [evalRoot, hr, hgin, hop]
            rw [hev]
            exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
          · have hev : (fun x => evalRoot n C forks S F0 x r) =
                (fun x => evalSub n C forks S F0 x u || evalSub n C forks S F0 x v) := by
              funext x; simp [evalRoot, hr, hgin, hop]
            rw [hev]
            exact hasKH_mono_d (hasKH_or hih_u hih_v) (fun i _ => by rw [hocc i])
        | cons _ _ =>
          have hev : (fun x => evalRoot n C forks S F0 x r) = (fun _ => false) := by
            funext x; simp [evalRoot, hr, hgin]
          rw [hev]
          exact hasKH_mono_d (hasKH_const S false) (fun _ _ => Nat.zero_le _)

lemma list_sum_map_eq_sum_count (M : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, x < M) (F : ℕ → ℕ) :
    (L.map F).sum = ∑ x ∈ Finset.range M, L.count x * F x := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : a < M := hL a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < M := fun x hx => hL x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.sum_cons, ih hrest]
    have hcnt : ∀ x : ℕ, (a :: rest).count x * F x =
        (if a = x then F x else 0) + rest.count x * F x := by
      intro x
      rw [List.count_cons]
      by_cases h : a = x
      · subst h; simp; ring
      · have hne : (a == x) = false := beq_false_of_ne h
        simp [h, hne]
    simp_rw [hcnt]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x ∈ Finset.range M, (if a = x then F x else 0) = F a := by
      rw [Finset.sum_ite_eq]
      simp [ha]
    rw [h1]

lemma sum_flatMap_gates (C : Circuit) (F : ℕ → ℕ) :
    ((C.gates.flatMap (fun g => g.inputs)).map F).sum =
      ∑ j ∈ Finset.range C.size, ((gateAt C j).inputs.map F).sum := by
  have h1 : ((C.gates.flatMap (fun g => g.inputs)).map F).sum =
      (C.gates.map (fun g => (g.inputs.map F).sum)).sum := by
    induction C.gates with
    | nil => simp
    | cons g gs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [h1]
  have h2 : ∀ (gs : List Gate) (f : Gate → ℕ),
      (gs.map f).sum = ∑ j ∈ Finset.range gs.length, f (gs.getD j ⟨GateOp.or, []⟩) := by
    intro gs f
    induction gs using List.reverseRecOn with
    | nil => simp
    | append_singleton gs g ih =>
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.length_append, List.length_singleton, Finset.sum_range_succ, ih]
      congr 1
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < gs.length := Finset.mem_range.mp hj
        rw [List.getD_append _ _ _ _ hjlt]
      · simp
  exact h2 C.gates (fun g => (g.inputs.map F).sum)

lemma sum_occRoot_eq_count {n : ℕ} {C : Circuit}
    (hAO : IsAO2 (n + n) C) (hout : C.output < n + n + C.size)
    (hpos : ∀ j : Fin C.size, 0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j.val))
    (k : ℕ) (hk : k < n + n) :
    let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let forks := (Finset.range C.size).filter (fun j => 2 ≤ pins.count (n + n + j))
    let roots := forks.image (fun j => n + n + j) ∪ {C.output}
    ∑ r ∈ roots, occRoot n C forks k r = pins.count k := by
  intro pins forks roots
  let F : ℕ → ℕ := occSub n C forks k
  have hpins_lt : ∀ x ∈ pins, x < n + n + C.size := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨g, hg, hgx⟩
      rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
      have hgate : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
      have hlt : x < n + n + j := hAO.2.1 j hj x (by rwa [hgate])
      show x < n + n + C.gates.length
      omega
    · rw [List.mem_singleton.mp h2]; exact hout
  have hsum_pins : (pins.map F).sum = ∑ x ∈ Finset.range (n + n + C.size), pins.count x * F x :=
    list_sum_map_eq_sum_count (n + n + C.size) pins hpins_lt F
  have hlhs : (pins.map F).sum =
      (∑ j ∈ Finset.range C.size, ((gateAt C j).inputs.map F).sum) + F C.output := by
    simp only [pins, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [sum_flatMap_gates C F]
  have hgate_nonfork : ∀ j ∈ Finset.range C.size, j ∉ forks →
      ((gateAt C j).inputs.map F).sum = F (n + n + j) := by
    intro j hj hnf
    have hjlt : j < C.gates.length := Finset.mem_range.mp hj
    obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO j hjlt
    rw [hgin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    symm
    show occSub n C forks k (n + n + j) = occSub n C forks k u + occSub n C forks k v
    conv_lhs => unfold occSub
    have hnot : ¬ (n + n + j < n + n) := by omega
    have hsub : n + n + j - (n + n) = j := by omega
    simp only [hnot, hsub, hnf, hgin, hu, hv, ↓reduceIte]
  have hgate_fork : ∀ j ∈ Finset.range C.size,
      ((gateAt C j).inputs.map F).sum = occRoot n C forks k (n + n + j) := by
    intro j hj
    have hjlt : j < C.gates.length := Finset.mem_range.mp hj
    obtain ⟨u, v, hgin, _, _⟩ := gate_inputs_pair hAO j hjlt
    have hnot : ¬ (n + n + j < n + n) := by omega
    have hsub : n + n + j - (n + n) = j := by omega
    simp [occRoot, hnot, hsub, hgin, F]
  have hrhs_split : ∑ x ∈ Finset.range (n + n + C.size), pins.count x * F x =
      pins.count k + ∑ j ∈ (Finset.range C.size).filter (fun j => j ∉ forks), F (n + n + j) := by
    rw [Finset.sum_range_add]
    have hpart1 : ∑ x ∈ Finset.range (n + n), pins.count x * F x = pins.count k := by
      have hF_lt : ∀ x ∈ Finset.range (n + n), pins.count x * F x = if x = k then pins.count k else 0 := by
        intro x hx
        have hxlt : x < n + n := Finset.mem_range.mp hx
        have hFx : F x = if x = k then 1 else 0 := by
          show occSub n C forks k x = _
          unfold occSub; simp [hxlt]
        rw [hFx]
        by_cases hxk : x = k
        · subst hxk; simp
        · simp [hxk]
      rw [Finset.sum_congr rfl hF_lt, Finset.sum_ite_eq']
      simp [hk]
    have hpart2 : ∑ j ∈ Finset.range C.size, pins.count (n + n + j) * F (n + n + j) =
        ∑ j ∈ (Finset.range C.size).filter (fun j => j ∉ forks), F (n + n + j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range C.size) (fun j => j ∈ forks)]
      have hfork_zero : ∑ j ∈ (Finset.range C.size).filter (fun j => j ∈ forks),
          pins.count (n + n + j) * F (n + n + j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hfj : j ∈ forks := (Finset.mem_filter.mp hj).2
        have hFz : F (n + n + j) = 0 := by
          show occSub n C forks k (n + n + j) = 0
          unfold occSub
          have hnot : ¬ (n + n + j < n + n) := by omega
          have hsub : n + n + j - (n + n) = j := by omega
          simp [hnot, hsub, hfj]
        simp [hFz]
      have hnf_one : ∑ j ∈ (Finset.range C.size).filter (fun j => j ∉ forks),
          pins.count (n + n + j) * F (n + n + j) =
          ∑ j ∈ (Finset.range C.size).filter (fun j => j ∉ forks), F (n + n + j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjr : j < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hnf : j ∉ forks := (Finset.mem_filter.mp hj).2
        have hgt0 : 0 < pins.count (n + n + j) := hpos ⟨j, hjr⟩
        have hlt2 : ¬ (2 ≤ pins.count (n + n + j)) := by
          intro h2; exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjr, h2⟩)
        have h1 : pins.count (n + n + j) = 1 := by omega
        rw [h1, one_mul]
      rw [hfork_zero, zero_add, hnf_one]
    rw [hpart1, hpart2]
  have hlhs_split : ∑ j ∈ Finset.range C.size, ((gateAt C j).inputs.map F).sum =
      (∑ j ∈ forks, occRoot n C forks k (n + n + j)) +
      ∑ j ∈ (Finset.range C.size).filter (fun j => j ∉ forks), F (n + n + j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range C.size) (fun j => j ∈ forks)]
    congr 1
    · have hfilt : (Finset.range C.size).filter (fun j => j ∈ forks) = forks := by
        ext j
        simp only [Finset.mem_filter, forks]
        tauto
      rw [hfilt]
      refine Finset.sum_congr rfl (fun j hj => hgate_fork j (Finset.mem_filter.mp hj).1)
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rcases Finset.mem_filter.mp hj with ⟨hjr, hnf⟩
      exact hgate_nonfork j hjr hnf
  have hcancel : (∑ j ∈ forks, occRoot n C forks k (n + n + j)) + F C.output = pins.count k := by
    have heq := hlhs.symm.trans (hsum_pins.trans hrhs_split)
    rw [hlhs_split] at heq
    omega
  have himg : ∑ r ∈ forks.image (fun j => n + n + j), occRoot n C forks k r =
      ∑ j ∈ forks, occRoot n C forks k (n + n + j) :=
    Finset.sum_image (fun a _ b _ hab => by omega)
  by_cases hmem : C.output ∈ forks.image (fun j => n + n + j)
  · have hroots : roots = forks.image (fun j => n + n + j) := by
      ext r; simp only [roots, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (h | rfl); exact h; exact hmem
      · exact Or.inl
    rcases Finset.mem_image.mp hmem with ⟨j0, hj0, hjeq⟩
    have hF0 : F C.output = 0 := by
      rw [← hjeq]
      show occSub n C forks k (n + n + j0) = 0
      unfold occSub
      have hnot : ¬ (n + n + j0 < n + n) := by omega
      have hsub : n + n + j0 - (n + n) = j0 := by omega
      simp [hnot, hsub, hj0]
    rw [hroots, himg]
    omega
  · have hroots : roots = insert C.output (forks.image (fun j => n + n + j)) := by
      ext r; simp [roots]
    have hocc_out : occRoot n C forks k C.output = F C.output := by
      by_cases hlt : C.output < n + n
      · simp [occRoot, F, hlt]
      · have hjlt : C.output - (n + n) < C.gates.length := by show C.output - (n + n) < C.size; omega
        have hnf : C.output - (n + n) ∉ forks := by
          intro hfk
          exact hmem (Finset.mem_image.mpr ⟨C.output - (n + n), hfk, by omega⟩)
        obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO (C.output - (n + n)) hjlt
        have hu' : u < C.output := by omega
        have hv' : v < C.output := by omega
        show occRoot n C forks k C.output = occSub n C forks k C.output
        conv_rhs => unfold occSub
        simp only [occRoot, hlt, hnf, hgin, hu', hv', ↓reduceIte]
    rw [hroots, Finset.sum_insert hmem, himg, hocc_out]
    omega

lemma oneEach_getD {n : ℕ} (u v : Fin n) (w : ℕ) :
    (oneEach u v).getD w false =
      if hw1 : w < n then decide (⟨w, hw1⟩ = u)
      else if hw2 : w < n + n then decide (⟨w - n, by omega⟩ = v)
      else false := by
  unfold oneEach
  by_cases hw1 : w < n
  · simp only [hw1, ↓reduceDIte]
    rw [List.getD_append _ _ _ _ (by simp [hw1]), List.getD_eq_getElem?_getD]
    simp [hw1]
  · simp only [hw1, ↓reduceDIte]
    by_cases hw2 : w < n + n
    · simp only [hw2, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have hsub : w - n < n := by omega
      simp [hsub]
    · simp only [hw2, ↓reduceDIte]
      rw [List.getD_eq_default _ _ (by simp; omega)]

lemma oneEach_length {n : ℕ} (u v : Fin n) : (oneEach u v).length = n + n := by
  simp [oneEach]

lemma evalSub_single_eq_wires {n : ℕ} {C : Circuit} (hAO : IsAO2 (n + n) C)
    (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ) (i : Fin n) (hi : i ∈ S)
    (hsig : ∀ f ∈ forks, (C.wires (oneEach i i)).getD (n + n + f) false = decide (f ∈ F0)) :
    ∀ w : ℕ, w < n + n + C.size →
      evalSub n C forks S F0 (singleBool i) w = (C.wires (oneEach i i)).getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    unfold evalSub
    by_cases hw1 : w < n
    · simp only [hw1, ↓reduceDIte]
      rw [wires_getD_input C (oneEach i i) w (by rw [oneEach_length]; omega), oneEach_getD]
      simp only [hw1, ↓reduceDIte, singleBool]
      by_cases heq : (⟨w, hw1⟩ : Fin n) = i
      · rw [heq]; simp [hi]
      · simp [heq]
    · simp only [hw1, ↓reduceDIte]
      by_cases hw2 : w < n + n
      · simp only [hw2, ↓reduceDIte]
        rw [wires_getD_input C (oneEach i i) w (by rw [oneEach_length]; omega), oneEach_getD]
        simp only [hw1, hw2, ↓reduceDIte, singleBool]
        by_cases heq : (⟨w - n, by omega⟩ : Fin n) = i
        · rw [heq]; simp [hi]
        · simp [heq]
      · simp only [hw2, ↓reduceDIte]
        set j := w - (n + n)
        have hweq : w = n + n + j := by omega
        have hjlt : j < C.gates.length := by show j < C.size; omega
        by_cases hfk : j ∈ forks
        · simp only [hfk, ↓reduceIte]
          rw [hweq, hsig j hfk]
        · simp only [hfk, ↓reduceIte]
          obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO j hjlt
          have hu' : u < w := by omega
          have hv' : v < w := by omega
          have hwire : (C.wires (oneEach i i)).getD w false =
              (gateAt C j).op.eval ((gateAt C j).inputs.map fun a => (C.wires (oneEach i i)).getD a false) := by
            rw [hweq]
            exact wires_getD_gate C hAO.2.1 (oneEach i i) (oneEach_length i i) j hjlt
          rw [hwire, hgin]
          simp only [hu', hv', ↓reduceDIte, List.map_cons, List.map_nil]
          rw [ih u hu' (by omega), ih v hv' (by omega)]
          have hop := hAO.1 (C.gates[j]) (List.getElem_mem hjlt)
          have hgate : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hjlt]
          rw [← hgate] at hop
          rcases hop with hand | hor
          · rw [hand]; simp [GateOp.eval]
          · rw [hor]; simp [GateOp.eval]

lemma evalRoot_single_eq_wires {n : ℕ} {C : Circuit} (hAO : IsAO2 (n + n) C)
    (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ) (i : Fin n) (hi : i ∈ S)
    (hsig : ∀ f ∈ forks, (C.wires (oneEach i i)).getD (n + n + f) false = decide (f ∈ F0))
    (r : ℕ) (hr : r < n + n + C.size) :
    evalRoot n C forks S F0 (singleBool i) r = (C.wires (oneEach i i)).getD r false := by
  by_cases hlt : r < n + n
  · simp only [evalRoot, hlt, ↓reduceIte]
    exact evalSub_single_eq_wires hAO forks S F0 i hi hsig r hr
  · simp only [evalRoot, hlt, ↓reduceIte]
    set j := r - (n + n)
    have hreq : r = n + n + j := by omega
    have hjlt : j < C.gates.length := by show j < C.size; omega
    obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO j hjlt
    have hwire : (C.wires (oneEach i i)).getD r false =
        (gateAt C j).op.eval ((gateAt C j).inputs.map fun a => (C.wires (oneEach i i)).getD a false) := by
      rw [hreq]
      exact wires_getD_gate C hAO.2.1 (oneEach i i) (oneEach_length i i) j hjlt
    rw [hwire, hgin]
    simp only [List.map_cons, List.map_nil]
    rw [evalSub_single_eq_wires hAO forks S F0 i hi hsig u (by omega),
      evalSub_single_eq_wires hAO forks S F0 i hi hsig v (by omega)]
    have hop := hAO.1 (C.gates[j]) (List.getElem_mem hjlt)
    have hgate : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hjlt]
    rw [← hgate] at hop
    rcases hop with hand | hor
    · rw [hand]; simp [GateOp.eval]
    · rw [hor]; simp [GateOp.eval]

lemma wires_pair_imp_evalSub {n : ℕ} {C : Circuit} (hAO : IsAO2 (n + n) C)
    (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S)
    (rstar : ℕ) (hrstar : rstar < n + n + C.size)
    (hmin : ∀ f ∈ forks, n + n + f < rstar → f ∉ F0 →
      (C.wires (oneEach i j)).getD (n + n + f) false = false) :
    ∀ w : ℕ, w < rstar →
      (C.wires (oneEach i j)).getD w false = true →
      evalSub n C forks S F0 (pairBool i j) w = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw htrue
    unfold evalSub
    by_cases hw1 : w < n
    · simp only [hw1, ↓reduceDIte]
      rw [wires_getD_input C (oneEach i j) w (by rw [oneEach_length]; omega), oneEach_getD] at htrue
      simp only [hw1, ↓reduceDIte, decide_eq_true_eq] at htrue
      rw [htrue]
      simp [hi, pairBool]
    · simp only [hw1, ↓reduceDIte]
      by_cases hw2 : w < n + n
      · simp only [hw2, ↓reduceDIte]
        rw [wires_getD_input C (oneEach i j) w (by rw [oneEach_length]; omega), oneEach_getD] at htrue
        simp only [hw1, hw2, ↓reduceDIte, decide_eq_true_eq] at htrue
        rw [htrue]
        simp [hj, pairBool]
      · simp only [hw2, ↓reduceDIte]
        set gidx := w - (n + n)
        have hweq : w = n + n + gidx := by omega
        have hglt : gidx < C.gates.length := by show gidx < C.size; omega
        by_cases hfk : gidx ∈ forks
        · simp only [hfk, ↓reduceIte, decide_eq_true_eq]
          by_contra hnotF0
          have hfalse := hmin gidx hfk (by omega) hnotF0
          rw [hweq, hfalse] at htrue
          exact Bool.noConfusion htrue
        · simp only [hfk, ↓reduceIte]
          obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO gidx hglt
          have hu' : u < w := by omega
          have hv' : v < w := by omega
          have hwire : (C.wires (oneEach i j)).getD w false =
              (gateAt C gidx).op.eval ((gateAt C gidx).inputs.map fun a => (C.wires (oneEach i j)).getD a false) := by
            rw [hweq]
            exact wires_getD_gate C hAO.2.1 (oneEach i j) (oneEach_length i j) gidx hglt
          rw [hwire, hgin] at htrue
          simp only [List.map_cons, List.map_nil] at htrue
          simp only [hgin, hu', hv', ↓reduceDIte]
          have hop := hAO.1 (C.gates[gidx]) (List.getElem_mem hglt)
          have hgate : gateAt C gidx = C.gates[gidx] := by simp [gateAt, List.getD_eq_getElem?_getD, hglt]
          rw [← hgate] at hop
          rcases hop with hand | hor
          · rw [hand] at htrue ⊢
            simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true] at htrue
            simp [ih u hu' (by omega) htrue.1, ih v hv' (by omega) htrue.2]
          · rw [hor] at htrue ⊢
            simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true] at htrue
            rcases htrue with h1 | h2
            · simp [ih u hu' (by omega) h1]
            · simp [ih v hv' (by omega) h2]

lemma wires_pair_imp_evalRoot {n : ℕ} {C : Circuit} (hAO : IsAO2 (n + n) C)
    (forks : Finset ℕ) (S : Finset (Fin n)) (F0 : Finset ℕ) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S)
    (rstar : ℕ) (hrstar : rstar < n + n + C.size)
    (hmin : ∀ f ∈ forks, n + n + f < rstar → f ∉ F0 →
      (C.wires (oneEach i j)).getD (n + n + f) false = false)
    (htrue : (C.wires (oneEach i j)).getD rstar false = true) :
    evalRoot n C forks S F0 (pairBool i j) rstar = true := by
  by_cases hlt : rstar < n + n
  · simp only [evalRoot, hlt, ↓reduceIte]
    unfold evalSub
    by_cases hw1 : rstar < n
    · simp only [hw1, ↓reduceDIte]
      rw [wires_getD_input C (oneEach i j) rstar (by rw [oneEach_length]; omega), oneEach_getD] at htrue
      simp only [hw1, ↓reduceDIte, decide_eq_true_eq] at htrue
      rw [htrue]; simp [hi, pairBool]
    · simp only [hw1, hlt, ↓reduceDIte]
      rw [wires_getD_input C (oneEach i j) rstar (by rw [oneEach_length]; omega), oneEach_getD] at htrue
      simp only [hw1, hlt, ↓reduceDIte, decide_eq_true_eq] at htrue
      rw [htrue]; simp [hj, pairBool]
  · simp only [evalRoot, hlt, ↓reduceIte]
    set gidx := rstar - (n + n)
    have hreq : rstar = n + n + gidx := by omega
    have hglt : gidx < C.gates.length := by show gidx < C.size; omega
    obtain ⟨u, v, hgin, hu, hv⟩ := gate_inputs_pair hAO gidx hglt
    have hu' : u < rstar := by omega
    have hv' : v < rstar := by omega
    have hwire : (C.wires (oneEach i j)).getD rstar false =
        (gateAt C gidx).op.eval ((gateAt C gidx).inputs.map fun a => (C.wires (oneEach i j)).getD a false) := by
      rw [hreq]
      exact wires_getD_gate C hAO.2.1 (oneEach i j) (oneEach_length i j) gidx hglt
    rw [hwire, hgin] at htrue
    simp only [List.map_cons, List.map_nil] at htrue
    rw [hgin]
    have hop := hAO.1 (C.gates[gidx]) (List.getElem_mem hglt)
    have hgate : gateAt C gidx = C.gates[gidx] := by simp [gateAt, List.getD_eq_getElem?_getD, hglt]
    rw [← hgate] at hop
    rcases hop with hand | hor
    · rw [hand] at htrue ⊢
      simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true] at htrue
      simp [wires_pair_imp_evalSub hAO forks S F0 i j hi hj rstar hrstar hmin u hu' htrue.1,
        wires_pair_imp_evalSub hAO forks S F0 i j hi hj rstar hrstar hmin v hv' htrue.2]
    · rw [hor] at htrue ⊢
      simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true] at htrue
      rcases htrue with h1 | h2
      · simp [wires_pair_imp_evalSub hAO forks S F0 i j hi hj rstar hrstar hmin u hu' h1]
      · simp [wires_pair_imp_evalSub hAO forks S F0 i j hi hj rstar hrstar hmin v hv' h2]

lemma class_card_pow_le {n : ℕ} {C : Circuit}
    (hAO : IsAO2 (n + n) C) (hout : C.output < n + n + C.size)
    (hpos : ∀ j : Fin C.size, 0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j.val))
    (hRep : Represents (fun (i j : Fin n) => decide (i ≠ j)) C)
    (F0 : Finset ℕ) :
    let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let forks := (Finset.range C.size).filter (fun j => 2 ≤ pins.count (n + n + j))
    let sig := fun (i : Fin n) => forks.filter (fun j =>
      (C.wires (oneEach i i)).getD (n + n + j) false = true)
    let S := Finset.univ.filter (fun i : Fin n => sig i = F0)
    S.card ^ S.card ≤ 2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) := by
  intro pins forks sig S
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]; simp
  · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
    rcases hSne with ⟨i0, hi0⟩
    have hsig_eq : ∀ i ∈ S, ∀ f ∈ forks,
        (C.wires (oneEach i i)).getD (n + n + f) false = decide (f ∈ F0) := by
      intro i hi f hf
      have hsi : sig i = F0 := (Finset.mem_filter.mp hi).2
      rw [← hsi]
      simp only [sig, Finset.mem_filter, hf, true_and]
      cases (C.wires (oneEach i i)).getD (n + n + f) false <;> rfl
    let roots : Finset ℕ := forks.image (fun j => n + n + j) ∪ {C.output}
    let goodRoots : Finset ℕ :=
      roots.filter (fun r => (C.wires (oneEach i0 i0)).getD r false = false)
    have hroots_lt : ∀ r ∈ roots, r < n + n + C.size := by
      intro r hr
      rcases Finset.mem_union.mp hr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        have hjlt : j < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
      · rw [Finset.mem_singleton.mp h2]; exact hout
    have hout_good : C.output ∈ goodRoots := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
      have hev := hRep i0 i0
      simpa [Circuit.eval] using hev
    have hgood_false : ∀ r ∈ goodRoots, ∀ i ∈ S,
        evalRoot n C forks S F0 (singleBool i) r = false := by
      intro r hr i hi
      have hrr : r ∈ roots := (Finset.mem_filter.mp hr).1
      have hr0 : (C.wires (oneEach i0 i0)).getD r false = false := (Finset.mem_filter.mp hr).2
      rw [evalRoot_single_eq_wires hAO forks S F0 i hi (hsig_eq i hi) r (hroots_lt r hrr)]
      rcases Finset.mem_union.mp hrr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨f, hf, rfl⟩
        rw [hsig_eq i hi f hf, ← hsig_eq i0 hi0 f hf, hr0]
      · rw [Finset.mem_singleton.mp h2]
        have hev := hRep i i
        simpa [Circuit.eval] using hev
    have hgood_pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        ∃ r ∈ goodRoots, evalRoot n C forks S F0 (pairBool i j) r = true := by
      intro i hi j hj hne
      let hit := goodRoots.filter (fun r => (C.wires (oneEach i j)).getD r false = true)
      have hhit_ne : hit.Nonempty := by
        refine ⟨C.output, Finset.mem_filter.mpr ⟨hout_good, ?_⟩⟩
        have hev := hRep i j
        simpa [Circuit.eval, hne] using hev
      let rstar := hit.min' hhit_ne
      have hrstar_mem : rstar ∈ hit := Finset.min'_mem hit hhit_ne
      have hrstar_good : rstar ∈ goodRoots := (Finset.mem_filter.mp hrstar_mem).1
      have hrstar_true : (C.wires (oneEach i j)).getD rstar false = true :=
        (Finset.mem_filter.mp hrstar_mem).2
      have hmin : ∀ f ∈ forks, n + n + f < rstar → f ∉ F0 →
          (C.wires (oneEach i j)).getD (n + n + f) false = false := by
        intro f hf hlt hnotF0
        cases hv : (C.wires (oneEach i j)).getD (n + n + f) false
        · rfl
        · exfalso
          have hf_good : n + n + f ∈ goodRoots := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, hf, rfl⟩), ?_⟩
            rw [hsig_eq i0 hi0 f hf]
            simp [hnotF0]
          have hf_hit : n + n + f ∈ hit := Finset.mem_filter.mpr ⟨hf_good, hv⟩
          have hle := Finset.min'_le hit (n + n + f) hf_hit
          omega
      refine ⟨rstar, hrstar_good, ?_⟩
      exact wires_pair_imp_evalRoot hAO forks S F0 i j hi hj rstar
        (hroots_lt rstar (Finset.mem_filter.mp hrstar_good).1) hmin hrstar_true
    let L := goodRoots.toList
    have hKH_L := hasKH_list_any S (fun r x => evalRoot n C forks S F0 x r)
      (fun r i => occRoot n C forks i.val r + occRoot n C forks (n + i.val) r) L
      (fun r _ => hasKH_evalRoot n C forks S F0 r)
    have hdeg_le : ∀ i ∈ S,
        (L.map (fun r => occRoot n C forks i.val r + occRoot n C forks (n + i.val) r)).sum ≤
        pins.count i.val + pins.count (n + i.val) := by
      intro i _
      have hsum_eq : (L.map (fun r => occRoot n C forks i.val r + occRoot n C forks (n + i.val) r)).sum =
          ∑ r ∈ goodRoots, (occRoot n C forks i.val r + occRoot n C forks (n + i.val) r) := by
        simp [L]
      rw [hsum_eq, Finset.sum_add_distrib]
      have hsub : goodRoots ⊆ roots := Finset.filter_subset _ _
      have h1 : ∑ r ∈ goodRoots, occRoot n C forks i.val r ≤ pins.count i.val := by
        calc
          ∑ r ∈ goodRoots, occRoot n C forks i.val r
              ≤ ∑ r ∈ roots, occRoot n C forks i.val r :=
            Finset.sum_le_sum_of_subset hsub
          _ = pins.count i.val := sum_occRoot_eq_count hAO hout hpos i.val (by omega)
      have h2 : ∑ r ∈ goodRoots, occRoot n C forks (n + i.val) r ≤ pins.count (n + i.val) := by
        calc
          ∑ r ∈ goodRoots, occRoot n C forks (n + i.val) r
              ≤ ∑ r ∈ roots, occRoot n C forks (n + i.val) r :=
            Finset.sum_le_sum_of_subset hsub
          _ = pins.count (n + i.val) := sum_occRoot_eq_count hAO hout hpos (n + i.val) (by omega)
      omega
    have hKH := hasKH_mono_d hKH_L hdeg_le
    rcases hKH with ⟨w, hWpos, hsupp, hmarg⟩
    let W := ∑ I : Finset (Fin n), w I
    let M : Fin n → ℕ := fun i => ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I), w I
    have hcard_le_one : ∀ I : Finset (Fin n), 0 < w I → I.card ≤ 1 := by
      intro I hI
      obtain ⟨hIS, _, hpair⟩ := hsupp I hI
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      obtain ⟨r, hr, hrt⟩ := hgood_pair a (hIS ha) b (hIS hb) hne
      have hfalse := hpair a ha b hb hne
      have htrue : L.any (fun r => evalRoot n C forks S F0 (pairBool a b) r) = true :=
        List.any_eq_true.mpr ⟨r, Finset.mem_toList.mpr hr, hrt⟩
      dsimp only at hfalse
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    have hsum_M : ∑ i ∈ S, M i ≤ W := by
      have h1 : ∑ i ∈ S, M i = ∑ I : Finset (Fin n), (I ∩ S).card * w I := by
        simp only [M, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 2
        ext i
        simp [Finset.mem_inter, and_comm]
      rw [h1]
      refine Finset.sum_le_sum (fun I _ => ?_)
      by_cases hIz : w I = 0
      · simp [hIz]
      · have hposI : 0 < w I := Nat.pos_of_ne_zero hIz
        have hcle : (I ∩ S).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hcard_le_one I hposI)
        calc
          (I ∩ S).card * w I ≤ 1 * w I := Nat.mul_le_mul_right _ hcle
          _ = w I := one_mul _
    have hW_le : ∀ i ∈ S, W ≤ 2 ^ (pins.count i.val + pins.count (n + i.val)) * M i := by
      intro i hi
      have hfalse : L.any (fun r => evalRoot n C forks S F0 (singleBool i) r) = false := by
        rw [List.any_eq_false]
        intro r hr
        rw [hgood_false r (Finset.mem_toList.mp hr) i hi]
        decide
      exact hmarg i hi hfalse
    have hprod_W : W ^ S.card ≤
        2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * ∏ i ∈ S, M i := by
      calc
        W ^ S.card = ∏ _i ∈ S, W := by rw [Finset.prod_const]
        _ ≤ ∏ i ∈ S, (2 ^ (pins.count i.val + pins.count (n + i.val)) * M i) :=
          Finset.prod_le_prod (fun i hi => hW_le i hi)
        _ = (∏ i ∈ S, 2 ^ (pins.count i.val + pins.count (n + i.val))) * ∏ i ∈ S, M i :=
          Finset.prod_mul_distrib
        _ = 2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * ∏ i ∈ S, M i := by
          rw [Finset.prod_pow_eq_pow_sum]
    have hamgm := nat_am_gm S M
    have hcomb : S.card ^ S.card * W ^ S.card ≤
        2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * W ^ S.card := by
      calc
        S.card ^ S.card * W ^ S.card
            ≤ S.card ^ S.card *
              (2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * ∏ i ∈ S, M i) :=
          Nat.mul_le_mul_left _ hprod_W
        _ = 2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) *
              (S.card ^ S.card * ∏ i ∈ S, M i) := by ring
        _ ≤ 2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * (∑ i ∈ S, M i) ^ S.card :=
          Nat.mul_le_mul_left _ hamgm
        _ ≤ 2 ^ (∑ i ∈ S, (pins.count i.val + pins.count (n + i.val))) * W ^ S.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_M _)
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos hWpos)

end PEqualNP.Outside.L_lib_2470_aux

theorem PEqualNP.Outside.L_lib_2470 : (
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let H := (Finset.univ.image sig).card
  let R := ∑ i : Fin n, ((pins C).count i.val + (pins C).count (n+i.val))
  (∏ i : Fin n, (Finset.univ.filter (fun j => sig i = sig j)).card) ≤ 2^R ∧
    n^n ≤ H^n * 2^R
) := by
  intro pins n C _ hAO hout hpos hRep forks sig H R
  let cls : Finset ℕ → Finset (Fin n) := fun F0 => Finset.univ.filter (fun j : Fin n => sig j = F0)
  have hpart_prod : ∏ i : Fin n, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card =
      ∏ F0 ∈ Finset.univ.image sig, (cls F0).card ^ (cls F0).card := by
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image sig)
      (g := sig)
      (f := fun i : Fin n => (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card)
      (fun i _ => Finset.mem_image_of_mem sig (Finset.mem_univ i))
    rw [← hfib]
    refine Finset.prod_congr rfl (fun F0 _ => ?_)
    have hcongr : ∏ i ∈ cls F0, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card =
        ∏ _i ∈ cls F0, (cls F0).card := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hsi : sig i = F0 := (Finset.mem_filter.mp hi).2
      congr 1
      ext j
      simp [cls, hsi, eq_comm]
    rw [hcongr, Finset.prod_const]
  have hpart_sum : R = ∑ F0 ∈ Finset.univ.image sig,
      ∑ i ∈ cls F0, ((pins C).count i.val + (pins C).count (n + i.val)) := by
    exact (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image sig)
      (g := sig)
      (f := fun i : Fin n => (pins C).count i.val + (pins C).count (n + i.val))
      (fun i _ => Finset.mem_image_of_mem sig (Finset.mem_univ i))).symm
  have h1 : (∏ i : Fin n, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card) ≤ 2 ^ R := by
    rw [hpart_prod, hpart_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun F0 _ => ?_)
    exact PEqualNP.Outside.L_lib_2470_aux.class_card_pow_le hAO hout hpos hRep F0
  refine ⟨h1, ?_⟩
  let P := ∏ i : Fin n, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card
  have hcls_pos : ∀ i : Fin n, 0 < (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card := by
    intro i
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hPpos : 0 < P := Finset.prod_pos (fun i _ => hcls_pos i)
  have hdvd : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card ∣ P :=
    fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let M2 : Fin n → ℕ := fun i => P / (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card
  have hM2_mul : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card * M2 i = P :=
    fun i => Nat.mul_div_cancel' (hdvd i)
  have hsum_M2 : ∑ i : Fin n, M2 i = H * P := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image sig)
      (g := sig)
      (f := M2)
      (fun i _ => Finset.mem_image_of_mem sig (Finset.mem_univ i))
    rw [← hfib]
    have hclass_sum : ∀ F0 ∈ Finset.univ.image sig, ∑ i ∈ cls F0, M2 i = P := by
      intro F0 hF0
      rcases Finset.mem_image.mp hF0 with ⟨i0, _, rfl⟩
      have hcongr : ∑ i ∈ cls (sig i0), M2 i = ∑ _i ∈ cls (sig i0), M2 i0 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hsi : sig i = sig i0 := (Finset.mem_filter.mp hi).2
        simp [M2, hsi]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
      have hset : cls (sig i0) = Finset.univ.filter (fun j : Fin n => sig i0 = sig j) := by
        ext j; simp [cls, eq_comm]
      rw [hset]
      exact hM2_mul i0
    rw [Finset.sum_congr rfl hclass_sum, Finset.sum_const, smul_eq_mul]
  have hprod_M2 : P * ∏ i : Fin n, M2 i = P ^ n := by
    calc
      P * ∏ i : Fin n, M2 i
          = (∏ i : Fin n, (Finset.univ.filter (fun j : Fin n => sig i = sig j)).card) *
              ∏ i : Fin n, M2 i := rfl
      _ = ∏ i : Fin n, ((Finset.univ.filter (fun j : Fin n => sig i = sig j)).card * M2 i) :=
        Finset.prod_mul_distrib.symm
      _ = ∏ _i : Fin n, P := Finset.prod_congr rfl (fun i _ => hM2_mul i)
      _ = P ^ n := by simp
  have ham := PEqualNP.Outside.L_lib_2470_aux.nat_am_gm (Finset.univ : Finset (Fin n)) M2
  simp only [Finset.card_univ, Fintype.card_fin] at ham
  have hnnP : n ^ n * P ^ n ≤ (H ^ n * P) * P ^ n := by
    calc
      n ^ n * P ^ n = n ^ n * (P * ∏ i : Fin n, M2 i) := by rw [hprod_M2]
      _ = P * (n ^ n * ∏ i : Fin n, M2 i) := by ring
      _ ≤ P * (∑ i : Fin n, M2 i) ^ n := Nat.mul_le_mul_left P ham
      _ = P * (H * P) ^ n := by rw [hsum_M2]
      _ = (H ^ n * P) * P ^ n := by rw [mul_pow]; ring
  have hnn : n ^ n ≤ H ^ n * P := Nat.le_of_mul_le_mul_right hnnP (Nat.pow_pos hPpos)
  exact hnn.trans (Nat.mul_le_mul_left (H ^ n) h1)
