import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2693

open Finset

private theorem avg {ι κ : Type} [DecidableEq ι] (M : Finset κ)
    (p : ι → ℝ) (hp0 : ∀ T, 0 ≤ p T) (hp1 : ∀ T, p T ≤ 1)
    (ψ : κ → ι → Bool → ℝ) (χ : ι → Bool → ℝ) (A : Finset ι) :
    ∀ c : κ → ℝ, ∃ σ : ι → Bool,
      ∑ X ∈ M, c X * ∏ T ∈ A, ψ X T (σ T) + ∑ T ∈ A, χ T (σ T) ≤
      ∑ X ∈ M, c X * ∏ T ∈ A, (p T * ψ X T true + (1 - p T) * ψ X T false)
        + ∑ T ∈ A, (p T * χ T true + (1 - p T) * χ T false) := by
  induction A using Finset.induction_on with
  | empty => intro c; exact ⟨fun _ => false, by simp⟩
  | insert T0 A' hT0 ih =>
    intro c
    obtain ⟨Eψ, hE⟩ : ∃ Eψ : κ → ℝ, ∀ X, Eψ X =
        ∏ T ∈ A', (p T * ψ X T true + (1 - p T) * ψ X T false) := ⟨_, fun _ => rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : Bool → ℝ, ∀ b, G b =
        ∑ X ∈ M, (c X * ψ X T0 b) * Eψ X + χ T0 b := ⟨_, fun _ => rfl⟩
    have hb : ∃ b, G b ≤ p T0 * G true + (1 - p T0) * G false := by
      by_cases h : G true ≤ G false
      · exact ⟨true, by nlinarith [hp0 T0, hp1 T0]⟩
      · exact ⟨false, by nlinarith [hp0 T0, hp1 T0]⟩
    obtain ⟨b, hb⟩ := hb
    obtain ⟨σ', hσ'⟩ := ih (fun X => c X * ψ X T0 b)
    refine ⟨Function.update σ' T0 b, ?_⟩
    have e1 : ∀ T ∈ A', Function.update σ' T0 b T = σ' T := fun T hT =>
      Function.update_of_ne (by rintro rfl; exact hT0 hT) _ _
    rw [Finset.sum_insert hT0, Finset.sum_insert hT0]
    simp only [Finset.prod_insert hT0, Function.update_self]
    have e2 : ∀ X, ∏ T ∈ A', ψ X T (Function.update σ' T0 b T) = ∏ T ∈ A', ψ X T (σ' T) :=
      fun X => Finset.prod_congr rfl (fun T hT => by rw [e1 T hT])
    have e3 : ∑ T ∈ A', χ T (Function.update σ' T0 b T) = ∑ T ∈ A', χ T (σ' T) :=
      Finset.sum_congr rfl (fun T hT => by rw [e1 T hT])
    simp only [e2, e3, ← hE]
    have e4 : ∑ X ∈ M, c X * ((p T0 * ψ X T0 true + (1 - p T0) * ψ X T0 false) * Eψ X)
        + (p T0 * χ T0 true + (1 - p T0) * χ T0 false)
        = p T0 * G true + (1 - p T0) * G false := by
      rw [hG, hG, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have : ∑ X ∈ M, c X * ((p T0 * ψ X T0 true + (1 - p T0) * ψ X T0 false) * Eψ X)
          = ∑ X ∈ M, p T0 * (c X * ψ X T0 true * Eψ X)
            + ∑ X ∈ M, (1 - p T0) * (c X * ψ X T0 false * Eψ X) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun X _ => by ring)
      rw [this]; ring
    have e5 : ∑ X ∈ M, c X * (ψ X T0 b * ∏ T ∈ A', ψ X T (σ' T))
        = ∑ X ∈ M, c X * ψ X T0 b * ∏ T ∈ A', ψ X T (σ' T) :=
      Finset.sum_congr rfl (fun X _ => by ring)
    have e6 : ∑ X ∈ M, c X * ψ X T0 b * ∏ T ∈ A', (p T * ψ X T true + (1 - p T) * ψ X T false)
        = ∑ X ∈ M, c X * ψ X T0 b * Eψ X :=
      Finset.sum_congr rfl (fun X _ => by rw [hE])
    rw [e6] at hσ'
    have hGb := hG b
    linarith

private theorem two_point (p x1 x2 : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : p * x1 + (1 - p) * x2 = 0)
    (h1 : p = 0 ∨ |x1| ≤ 1) (h2 : |x2| ≤ 1) :
    p * Real.exp x1 + (1 - p) * Real.exp x2 ≤ Real.exp (p * x1 ^ 2 + (1 - p) * x2 ^ 2) := by
  have a2 := Real.abs_exp_sub_one_sub_id_le h2
  have b2 : Real.exp x2 ≤ 1 + x2 + x2 ^ 2 := by have := (abs_le.1 a2).2; linarith
  have c := Real.add_one_le_exp (p * x1 ^ 2 + (1 - p) * x2 ^ 2)
  rcases h1 with h0 | h1
  · subst h0
    simp only [zero_mul, zero_add, sub_zero, one_mul] at hmean ⊢
    subst hmean
    simp
  · have a1 := Real.abs_exp_sub_one_sub_id_le h1
    have b1 : Real.exp x1 ≤ 1 + x1 + x1 ^ 2 := by have := (abs_le.1 a1).2; linarith
    nlinarith [mul_le_mul_of_nonneg_left b1 hp0, mul_le_mul_of_nonneg_left b2 (sub_nonneg.2 hp1)]

private theorem mgf (B Mm W c lam R L s : ℝ) (hB : 0 ≤ B) (hBM : B < Mm) (hBW : B ≤ W)
    (hs : s = 1 ∨ s = -1) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hL : 0 < L) (hR : 0 < R)
    (hrange : B = 0 ∨ Mm * c * L ≤ R) (hlamR : lam * R ≤ L) :
    B / Mm * Real.exp (s * lam * c * (Mm - B)) + (1 - B / Mm) * Real.exp (s * lam * c * (-B))
      ≤ Real.exp (lam ^ 2 * (W * c) * R / L) := by
  have hM : 0 < Mm := by linarith
  have hW : 0 ≤ W := by linarith
  rcases hrange with h0 | hr
  · subst h0
    simp only [zero_div, zero_mul, sub_zero, one_mul, neg_zero, mul_zero, Real.exp_zero, zero_add]
    exact Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hW hc)) hR.le) hL.le)
  · have hcm : c * Mm ≤ R / L := by rw [le_div_iff₀ hL]; linarith
    have hlcm : lam * c * Mm ≤ 1 := by
      calc lam * c * Mm = lam * (c * Mm) := by ring
        _ ≤ lam * (R / L) := mul_le_mul_of_nonneg_left hcm hlam
        _ = lam * R / L := by ring
        _ ≤ 1 := by rw [div_le_one hL]; exact hlamR
    have hlc : 0 ≤ lam * c := mul_nonneg hlam hc
    have hp0 : 0 ≤ B / Mm := div_nonneg hB hM.le
    have hp1 : B / Mm ≤ 1 := by rw [div_le_one hM]; linarith
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hx1 : |s * lam * c * (Mm - B)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, hsabs, abs_of_nonneg hlam, abs_of_nonneg hc,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ Mm - B)]
      nlinarith
    have hx2 : |s * lam * c * (-B)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, hsabs, abs_neg, abs_of_nonneg hlam, abs_of_nonneg hc,
        abs_of_nonneg hB]
      nlinarith
    have hmean : B / Mm * (s * lam * c * (Mm - B)) + (1 - B / Mm) * (s * lam * c * (-B)) = 0 := by
      field_simp; ring
    refine (two_point _ _ _ hp0 hp1 hmean (Or.inr hx1) hx2).trans (Real.exp_le_exp.2 ?_)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have q1 : (s * lam * c * (Mm - B)) ^ 2 = lam ^ 2 * c ^ 2 * (Mm - B) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hs2, one_mul]
    have q2 : (s * lam * c * (-B)) ^ 2 = lam ^ 2 * c ^ 2 * B ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hs2, one_mul, neg_sq]
    have e : B / Mm * (s * lam * c * (Mm - B)) ^ 2 + (1 - B / Mm) * (s * lam * c * (-B)) ^ 2
        = lam ^ 2 * ((c * B) * (c * (Mm - B))) := by
      rw [q1, q2]; field_simp; ring
    rw [e]
    have h3 : (c * B) * (c * (Mm - B)) ≤ (W * c) * (R / L) := by
      apply mul_le_mul _ _ (mul_nonneg hc (by linarith)) (mul_nonneg hW hc)
      · nlinarith
      · nlinarith
    calc lam ^ 2 * ((c * B) * (c * (Mm - B))) ≤ lam ^ 2 * ((W * c) * (R / L)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = lam ^ 2 * (W * c) * R / L := by ring

private def zz (m b : ℕ) : Bool → ℝ
  | true => (m : ℝ) - b
  | false => -(b : ℝ)

private def sg : Bool → ℝ
  | true => 1
  | false => -1

private def vv (w b m : ℕ) : Bool → ℕ
  | true => w - b + m
  | false => w - b

private theorem vv_cast (w b m : ℕ) (h : b ≤ w) (β : Bool) :
    ((vv w b m β : ℕ) : ℝ) = w + zz m b β := by
  cases β <;> simp only [vv, zz] <;> push_cast [Nat.cast_sub h] <;> ring

private theorem round_core {ι κ : Type} [DecidableEq ι] (A : Finset ι) (M : Finset κ)
    (w m : ι → ℕ) (c : ι → κ → ℝ) (R : κ → ℝ) (L q N : ℝ)
    (hm : ∀ T, 1 ≤ m T) (hc : ∀ T X, 0 ≤ c T X)
    (hRdef : ∀ X, R X = ∑ T ∈ A, (w T : ℝ) * c T X) (hR : ∀ X ∈ M, 0 < R X)
    (hL : 0 < L) (hq : 1 ≤ q) (hN : 0 < N)
    (hrange : ∀ T ∈ A, ∀ X ∈ M, 1 < m T → (m T : ℝ) * c T X * L ≤ R X)
    (hcount : ∑ T ∈ A, (w T : ℝ) / m T ≤ N / 2)
    (htail : 2 * (M.card : ℝ) * Real.exp (-(L / (4 * q ^ 2))) ≤ 1 / 4) :
    ∃ v : ι → ℕ, (((A.filter (fun T => 0 < v T)).card : ℝ) ≤ N) ∧
      ∀ X ∈ M, |∑ T ∈ A, (v T : ℝ) * c T X - R X| ≤ R X / q := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ℕ, ∀ T, b T = w T % m T := ⟨_, fun _ => rfl⟩
  have hbm : ∀ T, b T < m T := fun T => by rw [hb]; exact Nat.mod_lt _ (hm T)
  have hbw : ∀ T, b T ≤ w T := fun T => by rw [hb]; exact Nat.mod_le _ _
  have hmR : ∀ T, (0:ℝ) < m T := fun T => by exact_mod_cast hm T
  have hq0 : 0 < q := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, ∀ T, p T = (b T : ℝ) / m T := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : κ → ℝ, ∀ X, lam X = L / (2 * q * R X) := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ T, 0 ≤ p T := fun T => by
    rw [hp]; exact div_nonneg (Nat.cast_nonneg _) (hmR T).le
  have hp1 : ∀ T, p T ≤ 1 := fun T => by
    rw [hp, div_le_one (hmR T)]; exact_mod_cast (hbm T).le
  obtain ⟨σ, hσ⟩ := avg (M ×ˢ (univ : Finset Bool)) p hp0 hp1
    (fun j T β => Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) β))
    (fun T β => (if 0 < vv (w T) (b T) (m T) β then (1:ℝ) else 0) / N) A
    (fun _ => Real.exp (-(L / (2 * q ^ 2))))
  beta_reduce at hσ
  have hlamX : ∀ X ∈ M, 0 < lam X ∧ lam X * R X ≤ L ∧
      lam X ^ 2 * R X * R X / L = L / (4 * q ^ 2) ∧ lam X * (R X / q) = L / (2 * q ^ 2) := by
    intro X hX
    have hRX := hR X hX
    rw [hlam]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : L / (2 * q * R X) * R X = L / (2 * q) := by field_simp
      rw [this]; exact div_le_self hL.le (by linarith)
    · first | (field_simp; ring) | field_simp
    · first | (field_simp; ring) | field_simp
  have h1 : ∀ j ∈ M ×ˢ (univ : Finset Bool),
      Real.exp (-(L / (2 * q ^ 2))) * ∏ T ∈ A,
        (p T * Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) true)
        + (1 - p T) * Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) false))
      ≤ Real.exp (-(L / (4 * q ^ 2))) := by
    rintro ⟨X, s⟩ hj
    dsimp only
    have hX : X ∈ M := (Finset.mem_product.1 hj).1
    obtain ⟨l0, l1, l2, l3⟩ := hlamX X hX
    have hRX := hR X hX
    have hT : ∀ T ∈ A, p T * Real.exp (sg s * lam X * c T X * zz (m T) (b T) true)
        + (1 - p T) * Real.exp (sg s * lam X * c T X * zz (m T) (b T) false)
        ≤ Real.exp (lam X ^ 2 * ((w T : ℝ) * c T X) * R X / L) := by
      intro T hTA
      rw [hp]
      refine mgf (b T) (m T) (w T) (c T X) (lam X) (R X) L (sg s) (Nat.cast_nonneg _)
        (by exact_mod_cast hbm T) (by exact_mod_cast hbw T) (by cases s <;> simp [sg])
        (hc T X) l0.le hL hRX ?_ l1
      by_cases h : m T = 1
      · left
        have : b T = 0 := by have := hbm T; omega
        rw [this]; simp
      · right
        exact hrange T hTA X hX (by have := hm T; omega)
    have hpos : ∀ T ∈ A, 0 ≤ p T * Real.exp (sg s * lam X * c T X * zz (m T) (b T) true)
        + (1 - p T) * Real.exp (sg s * lam X * c T X * zz (m T) (b T) false) := fun T _ => by
      exact add_nonneg (mul_nonneg (hp0 T) (Real.exp_pos _).le)
        (mul_nonneg (sub_nonneg.2 (hp1 T)) (Real.exp_pos _).le)
    have h2 := Finset.prod_le_prod₀ hpos hT
    rw [← Real.exp_sum] at h2
    have e : ∑ T ∈ A, lam X ^ 2 * ((w T : ℝ) * c T X) * R X / L = L / (4 * q ^ 2) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← hRdef X]; exact l2
    rw [e] at h2
    calc Real.exp (-(L / (2 * q ^ 2))) * ∏ T ∈ A,
          (p T * Real.exp (sg s * lam X * c T X * zz (m T) (b T) true)
          + (1 - p T) * Real.exp (sg s * lam X * c T X * zz (m T) (b T) false))
        ≤ Real.exp (-(L / (2 * q ^ 2))) * Real.exp (L / (4 * q ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-(L / (4 * q ^ 2))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
  have h3 : ∀ T ∈ A, p T * ((if 0 < vv (w T) (b T) (m T) true then (1:ℝ) else 0) / N)
      + (1 - p T) * ((if 0 < vv (w T) (b T) (m T) false then (1:ℝ) else 0) / N)
      ≤ (w T : ℝ) / m T / N := by
    intro T _
    have hmT := hmR T
    have e1 : (if 0 < vv (w T) (b T) (m T) true then (1:ℝ) else 0) = 1 := by
      rw [if_pos]; show 0 < w T - b T + m T; have := hm T; omega
    rw [e1]
    by_cases hwm : w T < m T
    · have hbT : b T = w T := by rw [hb]; exact Nat.mod_eq_of_lt hwm
      have e2 : (if 0 < vv (w T) (b T) (m T) false then (1:ℝ) else 0) = 0 := by
        rw [if_neg]; show ¬ 0 < w T - b T; omega
      rw [e2, hp, hbT, zero_div, mul_zero, add_zero]
      apply le_of_eq; ring
    · have e2 : (if 0 < vv (w T) (b T) (m T) false then (1:ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hw1 : (1:ℝ) ≤ (w T : ℝ) / m T := by
        rw [le_div_iff₀ hmT, one_mul]; exact_mod_cast not_lt.1 hwm
      have h1p := sub_nonneg.2 (hp1 T)
      calc p T * (1 / N) + (1 - p T) * ((if 0 < vv (w T) (b T) (m T) false then (1:ℝ) else 0) / N)
          ≤ p T * (1 / N) + (1 - p T) * (1 / N) := by gcongr
        _ = 1 / N := by ring
        _ ≤ (w T : ℝ) / m T / N := by gcongr
  have h4 : ∑ T ∈ A, (p T * ((if 0 < vv (w T) (b T) (m T) true then (1:ℝ) else 0) / N)
      + (1 - p T) * ((if 0 < vv (w T) (b T) (m T) false then (1:ℝ) else 0) / N)) ≤ 1 / 2 := by
    calc _ ≤ ∑ T ∈ A, (w T : ℝ) / m T / N := Finset.sum_le_sum h3
      _ = (∑ T ∈ A, (w T : ℝ) / m T) / N := by rw [Finset.sum_div]
      _ ≤ (N / 2) / N := by gcongr
      _ = 1 / 2 := by field_simp
  have h5 : ∑ j ∈ M ×ˢ (univ : Finset Bool), Real.exp (-(L / (2 * q ^ 2))) * ∏ T ∈ A,
        (p T * Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) true)
        + (1 - p T) * Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) false)) ≤ 1 / 4 := by
    calc _ ≤ ∑ j ∈ M ×ˢ (univ : Finset Bool), Real.exp (-(L / (4 * q ^ 2))) :=
          Finset.sum_le_sum h1
      _ = 2 * (M.card : ℝ) * Real.exp (-(L / (4 * q ^ 2))) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_bool,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ 1 / 4 := htail
  have hχnn : ∀ T ∈ A, 0 ≤ (if 0 < vv (w T) (b T) (m T) (σ T) then (1:ℝ) else 0) / N :=
    fun T _ => by
      apply div_nonneg _ hN.le; split_ifs <;> norm_num
  have hψnn : ∀ j ∈ M ×ˢ (univ : Finset Bool), 0 ≤ Real.exp (-(L / (2 * q ^ 2))) *
      ∏ T ∈ A, Real.exp (sg j.2 * lam j.1 * c T j.1 * zz (m T) (b T) (σ T)) := fun j _ =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun T _ => (Real.exp_pos _).le))
  refine ⟨fun T => vv (w T) (b T) (m T) (σ T), ?_, ?_⟩
  · have e : ∑ T ∈ A, (if 0 < vv (w T) (b T) (m T) (σ T) then (1:ℝ) else 0) / N
        = ((A.filter (fun T => 0 < vv (w T) (b T) (m T) (σ T))).card : ℝ) / N := by
      rw [← Finset.sum_div, Finset.sum_boole]
    have h6 := Finset.sum_nonneg hψnn
    have h7 : ((A.filter (fun T => 0 < vv (w T) (b T) (m T) (σ T))).card : ℝ) / N ≤ 3 / 4 := by
      rw [← e]; linarith
    rw [div_le_iff₀ hN] at h7; linarith
  · intro X hX
    obtain ⟨l0, l1, l2, l3⟩ := hlamX X hX
    have hdev : ∑ T ∈ A, c T X * zz (m T) (b T) (σ T)
        = ∑ T ∈ A, (vv (w T) (b T) (m T) (σ T) : ℝ) * c T X - R X := by
      rw [hRdef X, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun T _ => by rw [vv_cast _ _ _ (hbw T)]; ring)
    have key : ∀ s : Bool, sg s * (∑ T ∈ A, c T X * zz (m T) (b T) (σ T)) < R X / q := by
      intro s
      have hle := Finset.single_le_sum hψnn (Finset.mk_mem_product hX (Finset.mem_univ s))
      have hχ := Finset.sum_nonneg hχnn
      dsimp only at hle
      rw [← Real.exp_sum, ← Real.exp_add] at hle
      have hlt : Real.exp (-(L / (2 * q ^ 2))
          + ∑ T ∈ A, sg s * lam X * c T X * zz (m T) (b T) (σ T)) < 1 := by linarith
      replace hlt : -(L / (2 * q ^ 2))
          + ∑ T ∈ A, sg s * lam X * c T X * zz (m T) (b T) (σ T) < 0 := by
        by_contra hcon
        have := Real.one_le_exp (not_lt.1 hcon); linarith
      have e : ∑ T ∈ A, sg s * lam X * c T X * zz (m T) (b T) (σ T)
          = lam X * (sg s * ∑ T ∈ A, c T X * zz (m T) (b T) (σ T)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun T _ => by ring)
      rw [e] at hlt
      have : lam X * (sg s * ∑ T ∈ A, c T X * zz (m T) (b T) (σ T)) < lam X * (R X / q) := by
        rw [l3]; linarith
      exact lt_of_mul_lt_mul_left this l0.le
    have k1 := key true
    have k2 := key false
    simp only [sg] at k1 k2
    rw [← hdev, abs_le]
    constructor <;> linarith

private def atom {k : ℕ} (T X : Finset (Fin k)) : ℕ := (T ∩ X).card - 1

private def Rn {k : ℕ} (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ) (X : Finset (Fin k)) : ℕ :=
  ∑ T ∈ A, w T * atom T X

private theorem atom_pair_le {k : ℕ} (T' : Finset (Fin k)) (y0 y : Fin k) :
    atom T' {y0, y} ≤ if y0 ∈ T' ∧ y ∈ T' then 1 else 0 := by
  unfold atom
  split_ifs with h
  · have h1 : (T' ∩ {y0, y}).card ≤ ({y0, y} : Finset (Fin k)).card :=
      card_le_card inter_subset_right
    have h2 := Finset.card_le_two (a := y0) (b := y)
    omega
  · rw [not_and_or] at h
    have h3 : (T' ∩ {y0, y}).card ≤ 1 := by
      rcases h with h | h
      · have : T' ∩ {y0, y} ⊆ {y} := by
          intro x hx
          rcases mem_inter.1 hx with ⟨hx1, hx2⟩
          rcases mem_insert.1 hx2 with hx3 | hx3
          · rw [hx3] at hx1; exact absurd hx1 h
          · exact hx3
        exact (card_le_card this).trans (by simp)
      · have : T' ∩ {y0, y} ⊆ {y0} := by
          intro x hx
          rcases mem_inter.1 hx with ⟨hx1, hx2⟩
          rcases mem_insert.1 hx2 with hx3 | hx3
          · exact mem_singleton.2 hx3
          · rw [mem_singleton.1 hx3] at hx1; exact absurd hx1 h
        exact (card_le_card this).trans (by simp)
    omega

private theorem sum_pairs_le {k : ℕ} (T' X Y : Finset (Fin k)) (hY : Y ⊆ X) (y0 : Fin k)
    (hy0 : y0 ∈ Y) : ∑ y ∈ Y.erase y0, atom T' {y0, y} ≤ atom T' X := by
  by_cases h0 : y0 ∈ T'
  · calc ∑ y ∈ Y.erase y0, atom T' {y0, y}
        ≤ ∑ y ∈ Y.erase y0, (if y ∈ T' then 1 else 0) := sum_le_sum (fun y _ => by
          have := atom_pair_le T' y0 y
          by_cases hy : y ∈ T'
          · rw [if_pos ⟨h0, hy⟩] at this; rw [if_pos hy]; exact this
          · rw [if_neg (fun h => hy h.2)] at this; omega)
      _ = ((Y.erase y0).filter (fun y => y ∈ T')).card := by
          rw [Finset.card_filter]
      _ ≤ ((T' ∩ X).erase y0).card := card_le_card (by
          intro y hy
          rcases mem_filter.1 hy with ⟨hy1, hy2⟩
          rcases mem_erase.1 hy1 with ⟨hy3, hy4⟩
          exact mem_erase.2 ⟨hy3, mem_inter.2 ⟨hy2, hY hy4⟩⟩)
      _ = atom T' X := card_erase_of_mem (mem_inter.2 ⟨h0, hY hy0⟩)
  · have : ∀ y ∈ Y.erase y0, atom T' {y0, y} = 0 := fun y _ => by
      have := atom_pair_le T' y0 y
      rw [if_neg (fun h => h0 h.1)] at this; omega
    rw [sum_eq_zero this]; exact Nat.zero_le _

private theorem pair_bound {k : ℕ} (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ)
    (T X : Finset (Fin k)) (D : ℕ)
    (hD : ∀ p : Finset (Fin k), p ⊆ T → p.card = 2 → D ≤ Rn A w p) :
    atom T X * D ≤ Rn A w X := by
  by_cases h : (T ∩ X).card ≤ 1
  · have : atom T X = 0 := by unfold atom; omega
    rw [this, zero_mul]; exact Nat.zero_le _
  · obtain ⟨y0, hy0⟩ : (T ∩ X).Nonempty := card_pos.1 (by omega)
    have h1 : ∀ y ∈ (T ∩ X).erase y0, D ≤ Rn A w {y0, y} := fun y hy => hD _ (by
      intro x hx
      rcases mem_insert.1 hx with hx | hx
      · rw [hx]; exact (mem_inter.1 hy0).1
      · rw [mem_singleton.1 hx]; exact (mem_inter.1 (mem_of_mem_erase hy)).1)
      (card_pair (ne_of_mem_erase hy).symm)
    calc atom T X * D = ∑ y ∈ (T ∩ X).erase y0, D := by
          rw [sum_const, card_erase_of_mem hy0, smul_eq_mul]; rfl
      _ ≤ ∑ y ∈ (T ∩ X).erase y0, Rn A w {y0, y} := sum_le_sum h1
      _ = ∑ T' ∈ A, w T' * ∑ y ∈ (T ∩ X).erase y0, atom T' {y0, y} := by
          unfold Rn; rw [sum_comm]; exact sum_congr rfl (fun _ _ => (mul_sum _ _ _).symm)
      _ ≤ Rn A w X := sum_le_sum (fun T' _ =>
          Nat.mul_le_mul_left _ (sum_pairs_le T' X _ inter_subset_right y0 hy0))

private theorem count_bound {k : ℕ} (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ)
    (pr : Finset (Fin k) → Finset (Fin k))
    (hpr : ∀ T ∈ A, pr T ⊆ T ∧ (pr T).card = 2)
    (live : Finset (Finset (Fin k))) (hlive : ∀ T ∈ A, pr T ∈ live) :
    ∑ T ∈ A, (w T : ℝ) / (Rn A w (pr T) : ℝ) ≤ live.card := by
  rw [← Finset.sum_fiberwise_of_maps_to hlive]
  have hp : ∀ p ∈ live, ∑ T ∈ A.filter (fun T => pr T = p), (w T : ℝ) / (Rn A w (pr T) : ℝ)
      ≤ 1 := by
    intro p _
    have e : ∑ T ∈ A.filter (fun T => pr T = p), (w T : ℝ) / (Rn A w (pr T) : ℝ)
        = (∑ T ∈ A.filter (fun T => pr T = p), (w T : ℝ)) / (Rn A w p : ℝ) := by
      rw [sum_div]; exact sum_congr rfl (fun T hT => by rw [(mem_filter.1 hT).2])
    rw [e]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have : ∑ T ∈ A.filter (fun T => pr T = p), w T ≤ Rn A w p := by
      unfold Rn
      calc ∑ T ∈ A.filter (fun T => pr T = p), w T
          = ∑ T ∈ A.filter (fun T => pr T = p), w T * atom T p := sum_congr rfl (fun T hT => by
              have hT' := mem_filter.1 hT
              have := hpr T hT'.1
              rw [hT'.2] at this
              unfold atom; rw [inter_eq_right.2 this.1, this.2]
              exact (Nat.mul_one _).symm)
        _ ≤ ∑ T ∈ A, w T * atom T p := sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast this
  calc _ ≤ ∑ p ∈ live, (1:ℝ) := sum_le_sum hp
    _ = live.card := by simp

private theorem choose_m (D L : ℕ) (hL : 1 ≤ L) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 < m → m * L ≤ D) ∧ D ≤ 2 * L * m := by
  have h1 := Nat.div_add_mod D L
  have h2 := Nat.mod_lt D hL
  by_cases hd : D / L ≤ 1
  · refine ⟨1, le_refl _, fun h => absurd h (by omega), ?_⟩
    have : L * (D / L) ≤ L * 1 := Nat.mul_le_mul_left _ hd
    omega
  · refine ⟨D / L, by omega, fun _ => ?_, ?_⟩
    · rw [mul_comm]; omega
    · have : L * 1 ≤ L * (D / L) := Nat.mul_le_mul_left _ (by omega)
      have e : 2 * L * (D / L) = 2 * (L * (D / L)) := by ring
      omega

private theorem tail_bound (k : ℕ) :
    2 * (2:ℝ) ^ k * Real.exp (-(3 * ((k:ℝ) + 1))) ≤ 1 / 4 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have := Real.exp_one_gt_d9
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h2 : Real.exp (-(3 * ((k:ℝ) + 1))) = Real.exp (-1) ^ (3 * (k + 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-1) ^ (3 * (k + 1)) ≤ (1 / 2 : ℝ) ^ (3 * (k + 1)) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  have h4 : (1 / 2 : ℝ) ^ (3 * (k + 1)) = (1 / 8) ^ k * (1 / 8) := by
    rw [pow_mul, pow_succ]; norm_num
  have h5 : 2 * (2:ℝ) ^ k * ((1 / 8) ^ k * (1 / 8)) = 1 / 4 * (1 / 4) ^ k := by
    have : (1 / 4 : ℝ) ^ k = 2 ^ k * (1 / 8) ^ k := by rw [← mul_pow]; norm_num
    rw [this]; ring
  have h6 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [h2]
  calc 2 * (2:ℝ) ^ k * Real.exp (-1) ^ (3 * (k + 1))
      ≤ 2 * (2:ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * (k + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 1 / 4 * (1 / 4) ^ k := by rw [h4, h5]
    _ ≤ 1 / 4 := by nlinarith

private theorem Rn_cast {k : ℕ} (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ)
    (X : Finset (Fin k)) :
    ((Rn A w X : ℕ) : ℝ) = ∑ T ∈ A, (w T : ℝ) * (atom T X : ℝ) := by
  unfold Rn; push_cast; rfl

private theorem sparse {k : ℕ} (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ)
    (hA : ∀ T ∈ A, 2 ≤ T.card ∧ 0 < w T) (live : Finset (Finset (Fin k)))
    (hlive : ∀ p : Finset (Fin k), p.card = 2 → 0 < Rn A w p → p ∈ live) (q : ℕ) (hq : 2 ≤ q) :
    ∃ v : Finset (Fin k) → ℕ,
      (A.filter (fun T => 0 < v T)).card ≤ 48 * (k + 1) * q ^ 2 * live.card ∧
      ∀ X, (q - 1) * Rn A w X ≤ q * Rn A v X ∧ q * Rn A v X ≤ (q + 1) * Rn A w X := by
  by_cases hA0 : A = ∅
  · subst hA0
    exact ⟨w, by simp, fun X => by simp [Rn]⟩
  have hex : ∀ T, ∃ p : Finset (Fin k), T ∈ A → (p ⊆ T ∧ p.card = 2 ∧
      ∀ p' : Finset (Fin k), p' ⊆ T → p'.card = 2 → Rn A w p ≤ Rn A w p') := by
    intro T
    by_cases hT : T ∈ A
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (T.powersetCard 2) (Rn A w)
        (Finset.powersetCard_nonempty.2 (hA T hT).1)
      rw [mem_powersetCard] at hp
      exact ⟨p, fun _ => ⟨hp.1, hp.2, fun p' h1 h2 => hmin p' (mem_powersetCard.2 ⟨h1, h2⟩)⟩⟩
    · exact ⟨∅, fun h => absurd h hT⟩
  choose pr hpr using hex
  have hD : ∀ T ∈ A, w T ≤ Rn A w (pr T) := by
    intro T hT
    obtain ⟨h1, h2, _⟩ := hpr T hT
    have : w T * atom T (pr T) ≤ Rn A w (pr T) :=
      Finset.single_le_sum (f := fun T' => w T' * atom T' (pr T)) (fun _ _ => Nat.zero_le _) hT
    have e : atom T (pr T) = 1 := by unfold atom; rw [inter_eq_right.2 h1, h2]
    rw [e, mul_one] at this; exact this
  have hprlive : ∀ T ∈ A, pr T ∈ live := fun T hT =>
    hlive _ (hpr T hT).2.1 (lt_of_lt_of_le (hA T hT).2 (hD T hT))
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 12 * (k + 1) * q ^ 2 := ⟨_, rfl⟩
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hL : 1 ≤ L := by rw [hLdef]; exact Nat.mul_pos (by omega) hq2
  have hexm : ∀ T, ∃ m : ℕ, 1 ≤ m ∧ (1 < m → m * L ≤ Rn A w (pr T)) ∧
      Rn A w (pr T) ≤ 2 * L * m := fun T => choose_m _ L hL
  choose m hm1 hm2 hm3 using hexm
  obtain ⟨T0, hT0⟩ := Finset.nonempty_iff_ne_empty.2 hA0
  have hlivepos : 0 < live.card := card_pos.2 ⟨_, hprlive T0 hT0⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1:ℝ) ≤ (q:ℝ) := Nat.one_le_cast.2 hq1
  have hLR : (0:ℝ) < (L:ℝ) := Nat.cast_pos.2 hL
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 48 * (k + 1) * q ^ 2 * live.card := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos (Nat.mul_pos (by omega) hq2) hlivepos
  obtain ⟨M, hM⟩ : ∃ M : Finset (Finset (Fin k)), ∀ X, X ∈ M ↔ 0 < Rn A w X :=
    ⟨univ.filter (fun X => 0 < Rn A w X), fun X => by simp⟩
  have hrange : ∀ T ∈ A, ∀ X ∈ M, 1 < m T → (m T : ℝ) * (atom T X : ℝ) * (L : ℝ)
      ≤ (Rn A w X : ℝ) := by
    intro T hT X _ hmT
    have h1 := hm2 T hmT
    have h2 := pair_bound A w T X (Rn A w (pr T)) (fun p hp1 hp2 => (hpr T hT).2.2 p hp1 hp2)
    have : m T * atom T X * L ≤ Rn A w X := by
      calc m T * atom T X * L = atom T X * (m T * L) := by ring
        _ ≤ atom T X * Rn A w (pr T) := Nat.mul_le_mul_left _ h1
        _ ≤ _ := h2
    exact_mod_cast this
  have hcount : ∑ T ∈ A, (w T : ℝ) / (m T : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : ∀ T ∈ A, (w T : ℝ) / m T ≤ 2 * L * ((w T : ℝ) / (Rn A w (pr T) : ℝ)) := by
      intro T hT
      have hDpos : (0:ℝ) < (Rn A w (pr T) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (hA T hT).2 (hD T hT)
      have hmpos : (0:ℝ) < (m T : ℝ) := by exact_mod_cast hm1 T
      have h3 : (Rn A w (pr T) : ℝ) ≤ 2 * L * m T := by exact_mod_cast hm3 T
      rw [div_le_iff₀ hmpos]
      have : 2 * (L:ℝ) * ((w T : ℝ) / (Rn A w (pr T) : ℝ)) * m T
          = (w T : ℝ) * (2 * L * m T) / (Rn A w (pr T) : ℝ) := by ring
      rw [this, le_div_iff₀ hDpos]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    calc ∑ T ∈ A, (w T : ℝ) / m T
        ≤ ∑ T ∈ A, 2 * L * ((w T : ℝ) / (Rn A w (pr T) : ℝ)) := sum_le_sum h1
      _ = 2 * L * ∑ T ∈ A, (w T : ℝ) / (Rn A w (pr T) : ℝ) := by rw [mul_sum]
      _ ≤ 2 * L * live.card := mul_le_mul_of_nonneg_left
          (count_bound A w pr (fun T hT => ⟨(hpr T hT).1, (hpr T hT).2.1⟩) live hprlive)
          (by positivity)
      _ = (N : ℝ) / 2 := by rw [hN, hLdef]; push_cast; ring
  have htail : 2 * (M.card : ℝ) * Real.exp (-((L:ℝ) / (4 * (q:ℝ) ^ 2))) ≤ 1 / 4 := by
    have e : (L:ℝ) / (4 * (q:ℝ) ^ 2) = 3 * ((k:ℝ) + 1) := by
      have : (0:ℝ) < (q:ℝ) := by linarith
      rw [hLdef]; push_cast; field_simp; ring
    rw [e]
    have hc : (M.card : ℝ) ≤ (2:ℝ) ^ k := by
      have := Finset.card_le_univ M
      rw [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    calc 2 * (M.card : ℝ) * Real.exp (-(3 * ((k:ℝ) + 1)))
        ≤ 2 * (2:ℝ) ^ k * Real.exp (-(3 * ((k:ℝ) + 1))) := by gcongr
      _ ≤ 1 / 4 := tail_bound k
  obtain ⟨v, hv1, hv2⟩ := round_core A M w m
    (fun T X => (atom T X : ℝ)) (fun X => (Rn A w X : ℝ)) (L : ℝ) (q : ℝ) (N : ℝ)
    hm1 (fun _ _ => Nat.cast_nonneg _) (fun X => Rn_cast A w X)
    (fun X hX => by exact_mod_cast (hM X).1 hX) hLR hqR (by exact_mod_cast hNpos)
    hrange hcount htail
  beta_reduce at hv2
  refine ⟨v, by rw [← hN]; exact_mod_cast hv1, fun X => ?_⟩
  by_cases hX : 0 < Rn A w X
  · have h := hv2 X ((hM X).2 hX)
    rw [← Rn_cast A v X, abs_le] at h
    have hRpos : (0:ℝ) < Rn A w X := by exact_mod_cast hX
    have hq0 : (0:ℝ) < q := by linarith
    obtain ⟨h1, h2⟩ := h
    have h3 : (Rn A w X : ℝ) / q * q = Rn A w X := by field_simp
    have h1' : (q:ℝ) * Rn A w X - Rn A w X ≤ q * Rn A v X := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hq0.le]
    have h2' : (q:ℝ) * Rn A v X ≤ (q + 1) * Rn A w X := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hq0.le]
    constructor
    · have : (((q - 1) * Rn A w X : ℕ) : ℝ) ≤ ((q * Rn A v X : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hq1]; linarith
      exact_mod_cast this
    · exact_mod_cast h2'
  · have h0 : Rn A w X = 0 := by omega
    have hv0 : Rn A v X = 0 := by
      unfold Rn at h0 ⊢
      rw [Finset.sum_eq_zero_iff] at h0
      apply Finset.sum_eq_zero
      intro T hT
      have := h0 T hT
      have hw := (hA T hT).2
      rcases Nat.mul_eq_zero.1 this with h | h
      · omega
      · rw [h, mul_zero]
    rw [h0, hv0]; simp

private theorem transport {k l r : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (hl : Fintype.card L = l) (hr : Fintype.card R = r) (g : Finset (Fin k) → ℕ)
    (p : L → (Fin k ⊕ R) → Prop) (u : L → ℕ) (w : R → ℕ) (c : ℕ)
    (H : ∀ X : Finset (Fin k),
      (∃ (A : Finset L) (B : Finset R),
        (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) ∧
          A.sum u + B.sum w + g X = c) ∧
      ∀ (A : Finset L) (B : Finset R),
        (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) →
          c ≤ A.sum u + B.sum w + g X) :
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin k),
        (∃ (A : Finset (Fin l)) (B : Finset (Fin r)),
          (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) ∧
          A.sum u + B.sum w + g X = c) ∧
          ∀ (A : Finset (Fin l)) (B : Finset (Fin r)),
            (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) →
            c ≤ A.sum u + B.sum w + g X := by
  classical
  subst hl hr
  have eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  have eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have key : ∀ (X : Finset (Fin k)) (A : Finset L) (B : Finset R),
      (∀ e ∈ (univ.filter (fun e : Fin (Fintype.card L) × (Fin k ⊕ Fin (Fintype.card R)) =>
          p (eL.symm e.1) (Sum.map id eR.symm e.2))),
        e.1 ∈ A.map eL.toEmbedding ∨
          e.2.elim (fun i => i ∈ X) (fun h => h ∈ B.map eR.toEmbedding)) ↔
      (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) := by
    intro X A B
    constructor
    · intro h a y hp
      have h1 := h (eL a, Sum.map id eR y) (by
        rcases y with i | b <;> simpa using hp)
      rcases y with i | b <;> simpa using h1
    · intro h e he
      rcases e with ⟨a', y'⟩
      simp only [mem_filter, mem_univ, true_and] at he
      have h1 := h _ _ he
      rcases y' with i | b <;> simpa using h1
  have sA : ∀ A : Finset L, (A.map eL.toEmbedding).sum (fun a => u (eL.symm a)) = A.sum u := by
    intro A
    rw [Finset.sum_map]
    simp
  have sB : ∀ B : Finset R, (B.map eR.toEmbedding).sum (fun a => w (eR.symm a)) = B.sum w := by
    intro B
    rw [Finset.sum_map]
    simp
  refine ⟨univ.filter (fun e : Fin (Fintype.card L) × (Fin k ⊕ Fin (Fintype.card R)) =>
          p (eL.symm e.1) (Sum.map id eR.symm e.2)),
    fun a => u (eL.symm a), fun b => w (eR.symm b), c, fun X => ⟨?_, ?_⟩⟩
  · obtain ⟨A, B, hleg, hc⟩ := (H X).1
    exact ⟨A.map eL.toEmbedding, B.map eR.toEmbedding, (key X A B).2 hleg, by
      rw [sA, sB]; exact hc⟩
  · intro A' B' hleg
    have hA : A' = (A'.map eL.symm.toEmbedding).map eL.toEmbedding := by ext x; simp
    have hB : B' = (B'.map eR.symm.toEmbedding).map eR.toEmbedding := by ext x; simp
    rw [hA, hB] at hleg
    have h2 := (H X).2 _ _ ((key X _ _).1 hleg)
    rw [← sA, ← sB, ← hA, ← hB] at h2
    exact h2

private theorem host_gen {k r : ℕ} {R : Type} [Fintype R] (hr : Fintype.card R = r)
    (Nb : R → Finset (Fin k)) (vw : R → ℕ) (g : Finset (Fin k) → ℕ)
    (hg : ∀ X, g X = ∑ h : R, vw h * atom (Nb h) X) :
    ∃ (E : Finset (Fin k × (Fin k ⊕ Fin r))) (u : Fin k → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin k),
        (∃ (A : Finset (Fin k)) (B : Finset (Fin r)),
          (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) ∧
          A.sum u + B.sum w + g X = c) ∧
          ∀ (A : Finset (Fin k)) (B : Finset (Fin r)),
            (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) →
            c ≤ A.sum u + B.sum w + g X := by
  classical
  apply transport (L := Fin k) (R := R) (by simp) hr g
    (fun a y => Sum.elim (fun i => a = i) (fun h => a ∈ Nb h) y)
    (fun a => ∑ h : R, if a ∈ Nb h then vw h else 0) vw (∑ h : R, vw h * (Nb h).card)
  intro X
  have e1 : ∀ A' : Finset (Fin k), (A'.sum fun a => ∑ h : R, if a ∈ Nb h then vw h else 0)
      = ∑ h : R, (A' ∩ Nb h).card * vw h := by
    intro A'
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [sum_ite_mem, sum_const, smul_eq_mul]
  have e2 : ∀ B : Finset R, B.sum vw = ∑ h : R, if h ∈ B then vw h else 0 := by
    intro B
    rw [Finset.sum_ite_mem, univ_inter]
  constructor
  · refine ⟨univ \ X, univ.filter (fun h => (Nb h ∩ X).Nonempty), ?_, ?_⟩
    · intro a y hp
      rcases y with i | h
      · have hai : a = i := hp
        by_cases hi : i ∈ X
        · exact Or.inr hi
        · exact Or.inl (mem_sdiff.2 ⟨mem_univ _, hai ▸ hi⟩)
      · have hah : a ∈ Nb h := hp
        by_cases ha : a ∈ X
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, ⟨a, mem_inter.2 ⟨hah, ha⟩⟩⟩)
        · exact Or.inl (mem_sdiff.2 ⟨mem_univ _, ha⟩)
    · rw [hg X, e1, e2, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro h _
      have hs : (univ \ X) ∩ Nb h = Nb h \ X := by
        ext a; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hc1 := Finset.card_sdiff_add_card_inter (Nb h) X
      rw [hs]
      unfold atom
      have hmem : h ∈ univ.filter (fun h : R => (Nb h ∩ X).Nonempty) ↔ (Nb h ∩ X).Nonempty := by
        simp
      by_cases hne : (Nb h ∩ X).Nonempty
      · rw [if_pos (hmem.2 hne)]
        have hpos := card_pos.2 hne
        have e : (Nb h \ X).card + 1 + ((Nb h ∩ X).card - 1) = (Nb h).card := by omega
        rw [← e]; ring
      · rw [if_neg (fun hh => hne (hmem.1 hh))]
        have h0 : (Nb h ∩ X).card = 0 := by
          rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.1 hne
        have e : (Nb h \ X).card = (Nb h).card := by omega
        rw [h0, e]; ring
  · intro A' B hleg
    rw [hg X, e1, e2, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have hZ : ∀ a, a ∉ A' → a ∈ X := fun a ha => (hleg a (Sum.inl a) rfl).resolve_left ha
    by_cases hsub : Nb h ⊆ A'
    · rw [inter_eq_right.2 hsub, mul_comm]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    · obtain ⟨a, ha, ha'⟩ := not_subset.1 hsub
      have hB : h ∈ B := (hleg a (Sum.inr h) ha).resolve_left ha'
      rw [if_pos hB]
      unfold atom
      have h1 : Nb h \ A' ⊆ Nb h ∩ X := fun x hx =>
        mem_inter.2 ⟨(mem_sdiff.1 hx).1, hZ x (mem_sdiff.1 hx).2⟩
      have h2 := card_le_card h1
      have h3 := Finset.card_sdiff_add_card_inter (Nb h) A'
      have h4 : 0 < (Nb h \ A').card := card_pos.2 ⟨a, mem_sdiff.2 ⟨ha, ha'⟩⟩
      have h5 : (Nb h ∩ A').card = (A' ∩ Nb h).card := by rw [inter_comm]
      have e : (Nb h).card ≤ (A' ∩ Nb h).card + 1 + ((Nb h ∩ X).card - 1) := by omega
      calc vw h * (Nb h).card ≤ vw h * ((A' ∩ Nb h).card + 1 + ((Nb h ∩ X).card - 1)) :=
            Nat.mul_le_mul_left _ e
        _ = _ := by ring

private theorem core (k : ℕ) [dE : DecidableEq (Fin k)] (A : Finset (Finset (Fin k)))
    (w : Finset (Fin k) → ℕ) (hA : ∀ T ∈ A, 2 ≤ T.card ∧ 0 < w T)
    (live : Finset (Finset (Fin k)))
    (hlive : ∀ p : Finset (Fin k), p.card = 2 →
      0 < ∑ T ∈ A, w T * ((T ∩ p).card - 1) → p ∈ live)
    (q : ℕ) (hq : 2 ≤ q) (cnt : (Finset (Fin k) → ℕ) → ℕ)
    (hcnt : ∀ v, cnt v = (A.filter (fun T => 0 < v T)).card) :
    ∃ v : Finset (Fin k) → ℕ, cnt v ≤ 48 * (k + 1) * q ^ 2 * live.card ∧
      (∃ (E : Finset (Fin k × (Fin k ⊕ Fin (cnt v)))) (u : Fin k → ℕ) (w' : Fin (cnt v) → ℕ)
        (c : ℕ), ∀ X : Finset (Fin k),
        (∃ (A' : Finset (Fin k)) (B : Finset (Fin (cnt v))),
          (∀ e ∈ E, e.1 ∈ A' ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) ∧
          A'.sum u + B.sum w' + (∑ T ∈ A, v T * ((T ∩ X).card - 1)) = c) ∧
          ∀ (A' : Finset (Fin k)) (B : Finset (Fin (cnt v))),
            (∀ e ∈ E, e.1 ∈ A' ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) →
            c ≤ A'.sum u + B.sum w' + (∑ T ∈ A, v T * ((T ∩ X).card - 1))) ∧
      ∀ X : Finset (Fin k),
        (q - 1) * (∑ T ∈ A, w T * ((T ∩ X).card - 1))
            ≤ q * (∑ T ∈ A, v T * ((T ∩ X).card - 1)) ∧
          q * (∑ T ∈ A, v T * ((T ∩ X).card - 1))
            ≤ (q + 1) * (∑ T ∈ A, w T * ((T ∩ X).card - 1)) := by
  obtain rfl : dE = instDecidableEqFin k := Subsingleton.elim _ _
  obtain ⟨v, hv1, hv2⟩ := sparse A w hA live hlive q hq
  refine ⟨v, by rw [hcnt]; exact hv1, ?_, hv2⟩
  exact host_gen (R := ↥(A.filter (fun T => 0 < v T)))
    (by rw [Fintype.card_coe]; exact (hcnt v).symm) (fun h => h.1) (fun h => v h.1)
    (fun X => ∑ T ∈ A, v T * atom T X) (fun X => by
      rw [Finset.sum_coe_sort (A.filter (fun T => 0 < v T)) (fun T => v T * atom T X),
        Finset.sum_filter]
      apply sum_congr rfl
      intro T _
      split_ifs with h
      · rfl
      · have : v T = 0 := by omega
        rw [this, zero_mul])

private theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α}
    {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

end PEqualNP.Outside.L_lib_2693

theorem PEqualNP.Outside.L_lib_2693 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  let atom := fun (T X : S) => (T ∩ X).card - 1
  ∀ (A : Finset S) (w : S → ℕ), (∀ T ∈ A, 2 ≤ T.card ∧ 0 < w T) →
    let R := fun X : S => ∑ T ∈ A, w T * atom T X
    let live := ((Finset.univ : S).powersetCard 2).filter (fun X => 0 < R X)
    ∀ q : ℕ, 2 ≤ q →
      ∃ v : S → ℕ,
        let r := (A.filter (fun T => 0 < v T)).card
        let Rv := fun X : S => ∑ T ∈ A, v T * atom T X
        r ≤ 48 * (k+1) * q^2 * live.card ∧ host k r Rv ∧
          ∀ X : S, (q-1) * R X ≤ q * Rv X ∧ q * Rv X ≤ (q+1) * R X) := by
  intro k
  dsimp only
  intro A w hA q hq
  exact PEqualNP.Outside.L_lib_2693.core k (dE := fun a b => Classical.propDecidable (a = b))
    A w hA _
    (by
      intro p hp hpos
      exact PEqualNP.Outside.L_lib_2693.mem_filter_g.2
        ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hp⟩, hpos⟩)
    q hq _ (fun v => by
      apply congrArg Finset.card
      ext T
      rw [PEqualNP.Outside.L_lib_2693.mem_filter_g, PEqualNP.Outside.L_lib_2693.mem_filter_g])
