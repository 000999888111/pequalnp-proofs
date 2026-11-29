import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace PEqualNP.Outside.L_lib_2537

open Finset

def trinom : ℕ → ℤ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | h + 1, t => trinom h (t - 1) + trinom h t + trinom h (t + 1)

lemma trinom_neg (h : ℕ) : ∀ t : ℤ, trinom h (-t) = trinom h t := by
  induction h with
  | zero =>
    intro t
    simp only [trinom, neg_eq_zero]
  | succ h ih =>
    intro t
    simp only [trinom]
    have h1 : -t - 1 = -(t + 1) := by ring
    have h2 : -t + 1 = -(t - 1) := by ring
    rw [h1, h2, ih (t + 1), ih t, ih (t - 1)]
    omega

lemma trinom_eq_zero_of_gt (h : ℕ) : ∀ t : ℤ, (h : ℤ) < |t| → trinom h t = 0 := by
  induction h with
  | zero =>
    intro t ht
    have hne : t ≠ 0 := by
      intro h0
      subst h0
      simp at ht
    simp [trinom, hne]
  | succ h ih =>
    intro t ht
    simp only [trinom]
    have h1 : (h : ℤ) < |t - 1| := by
      have := abs_sub_abs_le_abs_sub t 1
      simp at this
      omega
    have h2 : (h : ℤ) < |t| := by omega
    have h3 : (h : ℤ) < |t + 1| := by
      have := abs_sub_abs_le_abs_sub t (-1)
      simp at this
      omega
    rw [ih (t - 1) h1, ih t h2, ih (t + 1) h3]

lemma trinom_pos_of_le (h : ℕ) : ∀ t : ℤ, |t| ≤ (h : ℤ) → 0 < trinom h t := by
  induction h with
  | zero =>
    intro t ht
    have h0 : t = 0 := by
      rw [abs_le] at ht
      omega
    subst h0
    simp [trinom]
  | succ h ih =>
    intro t ht
    simp only [trinom]
    rw [abs_le] at ht
    by_cases hle : |t| ≤ (h : ℤ)
    · have := ih t hle
      omega
    · by_cases hpos : 0 ≤ t
      · have h1 : |t - 1| ≤ (h : ℤ) := by
          rw [abs_le]
          rw [abs_of_nonneg hpos] at hle
          omega
        have := ih (t - 1) h1
        omega
      · have h3 : |t + 1| ≤ (h : ℤ) := by
          rw [abs_le]
          rw [abs_of_neg (by omega)] at hle
          omega
        have := ih (t + 1) h3
        omega

lemma sum_trinom_Icc_eq (h : ℕ) (M : ℕ) (hM : h ≤ M) (f : ℤ → ℕ) :
    ∑ t ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), trinom h t * f t =
    ∑ t ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), trinom h t * f t := by
  symm
  apply Finset.sum_subset
  · intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    omega
  · intro t _ hnot
    simp only [Finset.mem_Icc] at hnot
    have hgt : (h : ℤ) < |t| := by
      by_cases h0 : 0 ≤ t
      · rw [abs_of_nonneg h0]
        omega
      · rw [abs_of_neg (by omega)]
        omega
    rw [trinom_eq_zero_of_gt h t hgt, zero_mul]

lemma trinom_sum (h : ℕ) :
    ∑ t ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), trinom h t = 3 ^ h := by
  induction h with
  | zero => simp [trinom]
  | succ h ih =>
    have hstep :
        ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom (h + 1) t =
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h (t - 1)) +
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h t) +
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h (t + 1)) := by
      simp only [trinom, Finset.sum_add_distrib]
    rw [hstep]
    have s2 : ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h t =
        ∑ t ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), trinom h t := by
      have := sum_trinom_Icc_eq h (h + 1) (by omega) (fun _ => 1)
      simpa using this
    have s1' : ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h (t - 1) = 3 ^ h := by
      have hb : ∑ t ∈ Finset.Icc (-((h + 2 : ℕ) : ℤ)) ((h + 2 : ℕ) : ℤ), trinom h t = 3 ^ h := by
        have := sum_trinom_Icc_eq h (h + 2) (by omega) (fun _ => 1)
        simpa [ih] using this
      rw [← hb]
      refine Finset.sum_bij_ne_zero (fun t _ _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht _
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      · intro a _ _ b _ _ hab
        omega
      · intro b hb hne
        have hle : |b| ≤ (h : ℤ) := by
          by_contra hgt
          push_neg at hgt
          exact hne (trinom_eq_zero_of_gt h b hgt)
        rw [abs_le] at hle
        refine ⟨b + 1, ?_, ?_, by ring⟩
        · simp only [Finset.mem_Icc]
          omega
        · simpa using hne
      · intro t _ _
        rfl
    have s3' : ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), trinom h (t + 1) = 3 ^ h := by
      have hb : ∑ t ∈ Finset.Icc (-((h + 2 : ℕ) : ℤ)) ((h + 2 : ℕ) : ℤ), trinom h t = 3 ^ h := by
        have := sum_trinom_Icc_eq h (h + 2) (by omega) (fun _ => 1)
        simpa [ih] using this
      rw [← hb]
      refine Finset.sum_bij_ne_zero (fun t _ _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht _
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      · intro a _ _ b _ _ hab
        omega
      · intro b hb hne
        have hle : |b| ≤ (h : ℤ) := by
          by_contra hgt
          push_neg at hgt
          exact hne (trinom_eq_zero_of_gt h b hgt)
        rw [abs_le] at hle
        refine ⟨b - 1, ?_, ?_, by ring⟩
        · simp only [Finset.mem_Icc]
          omega
        · simpa using hne
      · intro t _ _
        rfl
    rw [s1', s2, ih, s3', pow_succ]
    ring

lemma trinom_add (a b : ℕ) :
    ∀ t : ℤ, trinom (a + b) t =
      ∑ s ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), trinom a s * trinom b (t - s) := by
  induction a with
  | zero =>
    intro t
    simp [trinom]
  | succ a ih =>
    intro t
    have hstep : trinom (a + 1 + b) t =
        trinom (a + b) (t - 1) + trinom (a + b) t + trinom (a + b) (t + 1) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rfl
    rw [hstep, ih (t - 1), ih t, ih (t + 1)]
    have hshift : ∀ c : ℤ, |c| ≤ 1 →
        ∑ s ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), trinom a s * trinom b (t - c - s) =
        ∑ s ∈ Finset.Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ), trinom a (s - c) * trinom b (t - s) := by
      intro c hc
      rw [abs_le] at hc
      refine Finset.sum_bij_ne_zero (fun s _ _ => s + c) ?_ ?_ ?_ ?_
      · intro s hs _
        simp only [Finset.mem_Icc] at hs ⊢
        omega
      · intro x _ _ y _ _ hxy
        omega
      · intro s _ hne
        have ha : trinom a (s - c) ≠ 0 := by
          intro hz
          exact hne (by rw [hz, zero_mul])
        have hle : |s - c| ≤ (a : ℤ) := by
          by_contra hgt
          push_neg at hgt
          exact ha (trinom_eq_zero_of_gt a (s - c) hgt)
        rw [abs_le] at hle
        refine ⟨s - c, ?_, ?_, by ring⟩
        · simp only [Finset.mem_Icc]
          omega
        · have heq : t - c - (s - c) = t - s := by ring
          rwa [heq]
      · intro s _ _
        have h1 : s + c - c = s := by ring
        have h2 : t - (s + c) = t - c - s := by ring
        rw [h1, h2]
    have e1 := hshift 1 (by decide)
    have e2 := hshift 0 (by decide)
    have e3 := hshift (-1) (by decide)
    simp only [sub_zero, sub_neg_eq_add] at e2 e3
    rw [e1, e2, e3]
    simp only [← Finset.sum_add_distrib, trinom, add_mul]

lemma trinom_deriv (N : ℕ) :
    ∀ m : ℤ, m * (trinom (N + 1) m : ℤ) =
      ((N : ℤ) + 1) * ((trinom N (m - 1) : ℤ) - (trinom N (m + 1) : ℤ)) := by
  induction N with
  | zero =>
    intro m
    simp only [trinom, Nat.cast_zero, zero_add, one_mul]
    by_cases h1 : m = 1
    · subst h1; decide
    · by_cases h2 : m = -1
      · subst h2; decide
      · by_cases h0 : m = 0
        · subst h0; decide
        · have c1 : ¬ m - 1 = 0 := by omega
          have c2 : ¬ m + 1 = 0 := by omega
          simp [h0, c1, c2]
  | succ N ih =>
    intro m
    have hrec : (trinom (N + 2) m : ℤ) =
        (trinom (N + 1) (m - 1) : ℤ) + (trinom (N + 1) m : ℤ) + (trinom (N + 1) (m + 1) : ℤ) := by
      simp [trinom]
    have hrecL : (trinom (N + 1) (m - 1) : ℤ) =
        (trinom N (m - 2) : ℤ) + (trinom N (m - 1) : ℤ) + (trinom N m : ℤ) := by
      have : m - 1 - 1 = m - 2 := by ring
      have : m - 1 + 1 = m := by ring
      simp [trinom, *]
    have hrecR : (trinom (N + 1) (m + 1) : ℤ) =
        (trinom N m : ℤ) + (trinom N (m + 1) : ℤ) + (trinom N (m + 2) : ℤ) := by
      have : m + 1 - 1 = m := by ring
      have : m + 1 + 1 = m + 2 := by ring
      simp [trinom, *]
    have i1 := ih (m - 1)
    have i2 := ih m
    have i3 := ih (m + 1)
    have s1 : m - 1 - 1 = m - 2 := by ring
    have s2 : m - 1 + 1 = m := by ring
    have s3 : m + 1 - 1 = m := by ring
    have s4 : m + 1 + 1 = m + 2 := by ring
    rw [s1, s2] at i1
    rw [s3, s4] at i3
    have hcast : ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 2 := by push_cast; ring
    rw [hcast, hrec]
    linear_combination i1 + i2 + i3 - ((N : ℤ) + 1) * hrecL + ((N : ℤ) + 1) * hrecR

def PF2 (a : ℤ → ℕ) : Prop :=
  ∀ a₁ b₁ b₂ a₂ : ℤ, a₁ ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ a₂ → a₁ + a₂ = b₁ + b₂ →
    a a₁ * a a₂ ≤ a b₁ * a b₂

lemma pf2_minor {a : ℤ → ℕ} (ha : PF2 a) {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (a (y₁ - x₂) : ℤ) * (a (y₂ - x₁) : ℤ) ≤ (a (y₁ - x₁) : ℤ) * (a (y₂ - x₂) : ℤ) := by
  by_cases h : y₁ - x₁ ≤ y₂ - x₂
  · exact_mod_cast ha (y₁ - x₂) (y₁ - x₁) (y₂ - x₂) (y₂ - x₁) (by omega) h (by omega) (by ring)
  · have := ha (y₁ - x₂) (y₂ - x₂) (y₁ - x₁) (y₂ - x₁) (by omega) (by omega) (by omega) (by ring)
    have hcomm : a (y₂ - x₂) * a (y₁ - x₁) = a (y₁ - x₁) * a (y₂ - x₂) := mul_comm _ _
    rw [hcomm] at this
    exact_mod_cast this

lemma pf2_conv {f g : ℤ → ℕ} {M : ℕ}
    (hf : PF2 f) (hg : PF2 g)
    (hsupp : ∀ k : ℤ, M < k.natAbs → f k = 0) :
    PF2 (fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (t - k)) := by
  intro a₁ b₁ b₂ a₂ h1 h2 h3 hsum
  let d : ℤ := b₁ - a₁
  have hd : 0 ≤ d := by omega
  let S : Finset ℤ := Finset.Icc (-((M : ℤ) + d)) ((M : ℤ) + d)
  have c_eq : ∀ x : ℤ, 0 ≤ x → x ≤ d → ∀ y : ℤ,
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (y - x - k) : ℤ) =
      ∑ k ∈ S, (f (k - x) : ℤ) * (g (y - k) : ℤ) := by
    intro x hx1 hx2 y
    push_cast
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + x) ?_ ?_ ?_ ?_
    · intro k hk _
      simp only [S, Finset.mem_Icc] at hk ⊢
      omega
    · intro u _ _ v _ _ huv
      omega
    · intro k _ hne
      have hfne : f (k - x) ≠ 0 := by
        intro hz
        exact hne (by simp [hz])
      have hle : (k - x).natAbs ≤ M := by
        by_contra hgt
        push_neg at hgt
        exact hfne (hsupp (k - x) hgt)
      refine ⟨k - x, ?_, ?_, by ring⟩
      · simp only [Finset.mem_Icc]
        omega
      · have : y - x - (k - x) = y - k := by ring
        rwa [this]
    · intro k _ _
      have h1' : k + x - x = k := by ring
      have h2' : y - (k + x) = y - x - k := by ring
      rw [h1', h2']
  have hb1 : b₁ = b₁ - 0 := by ring
  have hb2 : b₂ = a₂ - d := by omega
  have ha1 : a₁ = b₁ - d := by omega
  have ha2 : a₂ = a₂ - 0 := by ring
  let F : ℤ → ℤ → ℤ := fun x k => (f (k - x) : ℤ)
  let G : ℤ → ℤ → ℤ := fun y k => (g (y - k) : ℤ)
  have hcb1 : ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (b₁ - k) : ℕ) : ℤ) =
      ∑ k ∈ S, F 0 k * G b₁ k := by
    simpa [F, G] using c_eq 0 le_rfl hd b₁
  have hcb2 : ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (b₂ - k) : ℕ) : ℤ) =
      ∑ k ∈ S, F d k * G a₂ k := by
    have := c_eq d hd le_rfl a₂
    rw [← hb2] at this
    simpa [F, G] using this
  have hca1 : ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (a₁ - k) : ℕ) : ℤ) =
      ∑ k ∈ S, F d k * G b₁ k := by
    have := c_eq d hd le_rfl b₁
    rw [← ha1] at this
    simpa [F, G] using this
  have hca2 : ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (a₂ - k) : ℕ) : ℤ) =
      ∑ k ∈ S, F 0 k * G a₂ k := by
    simpa [F, G] using c_eq 0 le_rfl hd a₂
  suffices hdiff : 0 ≤
      (∑ k ∈ S, F 0 k * G b₁ k) * (∑ l ∈ S, F d l * G a₂ l) -
      (∑ k ∈ S, F d k * G b₁ k) * (∑ l ∈ S, F 0 l * G a₂ l) by
    have hnat : ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (a₁ - k) : ℕ) : ℤ) *
        ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (a₂ - k) : ℕ) : ℤ) ≤
        ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (b₁ - k) : ℕ) : ℤ) *
        ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k * g (b₂ - k) : ℕ) : ℤ) := by
      rw [hcb1, hcb2, hca1, hca2]
      linarith
    exact_mod_cast hnat
  have h2 : 2 * ((∑ k ∈ S, F 0 k * G b₁ k) * (∑ l ∈ S, F d l * G a₂ l) -
      (∑ k ∈ S, F d k * G b₁ k) * (∑ l ∈ S, F 0 l * G a₂ l)) =
      ∑ k ∈ S, ∑ l ∈ S,
        (F 0 k * F d l - F 0 l * F d k) * (G b₁ k * G a₂ l - G a₂ k * G b₁ l) := by
    have hswap : ∀ P : ℤ → ℤ → ℤ, ∑ k ∈ S, ∑ l ∈ S, P k l = ∑ k ∈ S, ∑ l ∈ S, P l k := by
      intro P
      exact Finset.sum_comm
    have hexp :
        ∑ k ∈ S, ∑ l ∈ S,
          (F 0 k * F d l - F 0 l * F d k) * (G b₁ k * G a₂ l - G a₂ k * G b₁ l) =
        (∑ k ∈ S, ∑ l ∈ S, F 0 k * F d l * G b₁ k * G a₂ l) -
        (∑ k ∈ S, ∑ l ∈ S, F 0 k * F d l * G a₂ k * G b₁ l) -
        (∑ k ∈ S, ∑ l ∈ S, F 0 l * F d k * G b₁ k * G a₂ l) +
        (∑ k ∈ S, ∑ l ∈ S, F 0 l * F d k * G a₂ k * G b₁ l) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hexp]
    have t1 : ∑ k ∈ S, ∑ l ∈ S, F 0 k * F d l * G b₁ k * G a₂ l =
        (∑ k ∈ S, F 0 k * G b₁ k) * (∑ l ∈ S, F d l * G a₂ l) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have t4 : ∑ k ∈ S, ∑ l ∈ S, F 0 l * F d k * G a₂ k * G b₁ l =
        (∑ k ∈ S, F 0 k * G b₁ k) * (∑ l ∈ S, F d l * G a₂ l) := by
      rw [hswap, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have t2 : ∑ k ∈ S, ∑ l ∈ S, F 0 k * F d l * G a₂ k * G b₁ l =
        (∑ k ∈ S, F d k * G b₁ k) * (∑ l ∈ S, F 0 l * G a₂ l) := by
      rw [hswap, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have t3 : ∑ k ∈ S, ∑ l ∈ S, F 0 l * F d k * G b₁ k * G a₂ l =
        (∑ k ∈ S, F d k * G b₁ k) * (∑ l ∈ S, F 0 l * G a₂ l) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [t1, t2, t3, t4]
    ring
  have hterm : ∀ k ∈ S, ∀ l ∈ S,
      0 ≤ (F 0 k * F d l - F 0 l * F d k) * (G b₁ k * G a₂ l - G a₂ k * G b₁ l) := by
    intro k _ l _
    by_cases hkl : k ≤ l
    · apply mul_nonneg
      · have := pf2_minor hf hd hkl
        dsimp only [F]
        linarith
      · have := pf2_minor hg hkl (by omega : b₁ ≤ a₂)
        dsimp only [G]
        linarith
    · have hlk : l ≤ k := by omega
      have h1' : 0 ≤ F 0 l * F d k - F 0 k * F d l := by
        have := pf2_minor hf hd hlk
        dsimp only [F]
        linarith
      have h2' : 0 ≤ G b₁ l * G a₂ k - G a₂ l * G b₁ k := by
        have := pf2_minor hg hlk (by omega : b₁ ≤ a₂)
        dsimp only [G]
        linarith
      have hprod := mul_nonneg h1' h2'
      nlinarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ S, ∑ l ∈ S,
      (F 0 k * F d l - F 0 l * F d k) * (G b₁ k * G a₂ l - G a₂ k * G b₁ l) :=
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => hterm k hk l hl
  linarith

lemma pf2_trinom (h : ℕ) : PF2 (trinom h) := by
  induction h with
  | zero =>
    intro a₁ b₁ b₂ a₂ h1 h2 h3 hsum
    simp only [trinom]
    by_cases h10 : a₁ = 0
    · by_cases h20 : a₂ = 0
      · have : b₁ = 0 := by omega
        have : b₂ = 0 := by omega
        simp [*]
      · simp [h20]
    · simp [h10]
  | succ h ih =>
    have h1 : PF2 (trinom 1) := by
      intro a₁ b₁ b₂ a₂ h1 h2 h3 hsum
      by_cases z1 : trinom 1 a₁ = 0
      · simp [z1]
      · by_cases z2 : trinom 1 a₂ = 0
        · simp [z2]
        · have ha1 : |a₁| ≤ 1 := by
            by_contra hgt
            push_neg at hgt
            exact z1 (trinom_eq_zero_of_gt 1 a₁ (by exact_mod_cast hgt))
          have ha2 : |a₂| ≤ 1 := by
            by_contra hgt
            push_neg at hgt
            exact z2 (trinom_eq_zero_of_gt 1 a₂ (by exact_mod_cast hgt))
          rw [abs_le] at ha1 ha2
          have hb1 : trinom 1 b₁ = 1 := by
            have : b₁ = -1 ∨ b₁ = 0 ∨ b₁ = 1 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          have hb2 : trinom 1 b₂ = 1 := by
            have : b₂ = -1 ∨ b₂ = 0 ∨ b₂ = 1 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          have ha1' : trinom 1 a₁ = 1 := by
            have : a₁ = -1 ∨ a₁ = 0 ∨ a₁ = 1 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          have ha2' : trinom 1 a₂ = 1 := by
            have : a₂ = -1 ∨ a₂ = 0 ∨ a₂ = 1 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          rw [ha1', ha2', hb1, hb2]
    have hconv := pf2_conv (M := 1) h1 ih (fun k hk => trinom_eq_zero_of_gt 1 k (by
      have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
      omega))
    have heq : (fun t => ∑ k ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), trinom 1 k * trinom h (t - k)) =
        trinom (h + 1) := by
      funext t
      have := trinom_add 1 h t
      rw [Nat.add_comm 1 h] at this
      exact this.symm
    rwa [heq] at hconv

lemma trinom_le_center (h : ℕ) (t : ℤ) : trinom h t ≤ trinom h 0 := by
  by_cases h0 : t = 0
  · subst h0; exact le_rfl
  · have hpf := pf2_trinom h
    have hsq : trinom h t * trinom h t ≤ trinom h 0 * trinom h 0 := by
      by_cases hp : 0 ≤ t
      · have := hpf (-t) 0 0 t (by omega) le_rfl hp (by ring)
        rwa [trinom_neg] at this
      · have := hpf t 0 0 (-t) (by omega) le_rfl (by omega) (by ring)
        rwa [trinom_neg] at this
    nlinarith

lemma trinom_anti_nonneg (h : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    trinom h b ≤ trinom h a := by
  have hpf := pf2_trinom h
  have hsq : trinom h b * trinom h b ≤ trinom h a * trinom h a := by
    have := hpf (-b) (-a) a b (by omega) (by omega) hab (by ring)
    rwa [trinom_neg, trinom_neg] at this
  nlinarith

def sliceA (n : ℕ) (m : ℤ) : ℕ :=
  trinom (3 * n) (6 * m + (if n % 2 = 1 then 0 else 3))

def Jcore (n : ℕ) (q : ℤ) : ℕ :=
  ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), sliceA n m * sliceA n (m + q)

lemma sliceA_eq_zero_of_gt (n : ℕ) (m : ℤ) (hm : n < m.natAbs) : sliceA n m = 0 := by
  unfold sliceA
  apply trinom_eq_zero_of_gt
  have hma : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
  split_ifs <;>
  · by_cases hm0 : 0 ≤ m
    · rw [abs_of_nonneg hm0] at hma
      rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)] at hma
      rw [abs_of_neg (by omega)]
      omega

lemma pf2_sliceA (n : ℕ) : PF2 (sliceA n) := by
  intro a₁ b₁ b₂ a₂ h1 h2 h3 hsum
  unfold sliceA
  exact pf2_trinom (3 * n) _ _ _ _ (by omega) (by omega) (by omega) (by ring_nf; omega)

lemma pf2_Jcore (n : ℕ) : PF2 (Jcore n) := by
  have hf : PF2 (sliceA n) := pf2_sliceA n
  have hg : PF2 (fun x => sliceA n (-x)) := by
    intro a₁ b₁ b₂ a₂ h1 h2 h3 hsum
    have := hf (-a₂) (-b₂) (-b₁) (-a₁) (by omega) (by omega) (by omega) (by omega)
    linarith [mul_comm (sliceA n (-a₂)) (sliceA n (-a₁)), mul_comm (sliceA n (-b₂)) (sliceA n (-b₁))]
  have hconv := pf2_conv (M := n) hg hf (fun k hk => sliceA_eq_zero_of_gt n (-k) (by simpa using hk))
  have heq : (fun t => ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), sliceA n (-k) * sliceA n (t - k)) =
      Jcore n := by
    funext q
    unfold Jcore
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro m hm
      refine ⟨-m, ?_, by ring⟩
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro k _
      have : q - k = -k + q := by ring
      rw [this]
  rwa [heq] at hconv

lemma Jcore_neg (n : ℕ) (q : ℤ) : Jcore n (-q) = Jcore n q := by
  unfold Jcore
  refine Finset.sum_bij_ne_zero (fun m _ _ => m - q) ?_ ?_ ?_ ?_
  · intro m _ hne
    have h2 : sliceA n (m + -q) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    have hle : (m + -q).natAbs ≤ n := by
      by_contra hgt
      push_neg at hgt
      exact h2 (sliceA_eq_zero_of_gt n (m + -q) hgt)
    simp only [Finset.mem_Icc]
    omega
  · intro a _ _ b _ _ hab
    omega
  · intro m _ hne
    have h1 : sliceA n (m + q) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    have hle : (m + q).natAbs ≤ n := by
      by_contra hgt
      push_neg at hgt
      exact h1 (sliceA_eq_zero_of_gt n (m + q) hgt)
    refine ⟨m + q, ?_, ?_, by ring⟩
    · simp only [Finset.mem_Icc]
      omega
    · have : m + q + -q = m := by ring
      rw [this, mul_comm]
      exact hne
  · intro m _ _
    have h1 : m - q + q = m := by ring
    have h2 : m + -q = m - q := by ring
    rw [h1, h2, mul_comm]

lemma Jcore_pos (n : ℕ) (hn : 0 < n) : 0 < Jcore n 0 := by
  unfold Jcore
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hle : sliceA n 0 * sliceA n (0 + 0) ≤
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), sliceA n m * sliceA n (m + 0) :=
    Finset.single_le_sum (f := fun m => sliceA n m * sliceA n (m + 0)) (fun _ _ => Nat.zero_le _) hmem
  have hpos : 0 < sliceA n 0 := by
    unfold sliceA
    apply trinom_pos_of_le
    split_ifs <;> simp <;> omega
  have : 0 < sliceA n 0 * sliceA n (0 + 0) := Nat.mul_pos hpos hpos
  omega

lemma Jcore_tail_bound (n : ℕ) (hn : 0 < n) (d : ℕ) :
    Jcore n d * (Jcore n 0) ^ d ≤ Jcore n 0 * (Jcore n 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simp [mul_comm]
    · have hlc : Jcore n (d + 1) * Jcore n 0 ≤ Jcore n d * Jcore n 1 := by
        have hpf := pf2_Jcore n 0 1 d (d + 1) (by omega) (by omega) (by omega) (by ring)
        linarith [mul_comm (Jcore n 0) (Jcore n (d + 1)), mul_comm (Jcore n 1) (Jcore n d)]
      have hpos : 0 < Jcore n 0 := Jcore_pos n hn
      have hstep : Jcore n (d + 1) * (Jcore n 0) ^ (d + 1) * Jcore n 0 ≤
          Jcore n 0 * (Jcore n 1) ^ (d + 1) * Jcore n 0 := by
        calc
          Jcore n (d + 1) * (Jcore n 0) ^ (d + 1) * Jcore n 0
              = (Jcore n (d + 1) * Jcore n 0) * ((Jcore n 0) ^ d * Jcore n 0) := by ring
          _ ≤ (Jcore n d * Jcore n 1) * ((Jcore n 0) ^ d * Jcore n 0) :=
                Nat.mul_le_mul_right _ hlc
          _ = (Jcore n d * (Jcore n 0) ^ d) * (Jcore n 1 * Jcore n 0) := by ring
          _ ≤ (Jcore n 0 * (Jcore n 1) ^ d) * (Jcore n 1 * Jcore n 0) :=
                Nat.mul_le_mul_right _ ih
          _ = Jcore n 0 * (Jcore n 1) ^ (d + 1) * Jcore n 0 := by ring
      exact Nat.le_of_mul_le_mul_right hstep hpos

def cstep (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def nextPair (a b w : Fin 3) : Fin 3 × Fin 3 :=
  if w = 0 then (b, a)
  else if w = 1 then (a + 1, b + 1)
  else (a + 2, b + 2)

def wval (w : Fin 3) : ℤ :=
  if w = 0 then 0 else if w = 1 then 1 else -1

def stepCode (a b a' b' : Fin 3) : Fin 3 :=
  if a' = b ∧ b' = a then 0 else if a' = a + 1 then 1 else 2

lemma nextPair_valid (a b w : Fin 3) (hab : a ≠ b) :
    (nextPair a b w).1 ≠ (nextPair a b w).2 ∧
    (nextPair a b w).1 ≠ a ∧ (nextPair a b w).2 ≠ b := by
  revert a b w hab
  decide

lemma nextPair_stepCode (a b a' b' : Fin 3)
    (hab : a ≠ b) (hab' : a' ≠ b') (ha : a' ≠ a) (hb : b' ≠ b) :
    nextPair a b (stepCode a b a' b') = (a', b') := by
  revert a b a' b' hab hab' ha hb
  decide

lemma stepCode_nextPair (a b w : Fin 3) (hab : a ≠ b) :
    stepCode a b (nextPair a b w).1 (nextPair a b w).2 = w := by
  revert a b w hab
  decide

lemma nextPair_height (a b w : Fin 3) (hab : a ≠ b) :
    2 * cstep b (nextPair a b w).2 + cstep (nextPair a b w).2 (nextPair a b w).1 =
    cstep b a + 2 * wval w := by
  revert a b w hab
  decide

lemma nextPair_ori (a b w : Fin 3) (hab : a ≠ b) :
    cstep (nextPair a b w).2 (nextPair a b w).1 =
    (if w = 0 then -1 else 1) * cstep b a := by
  revert a b w hab
  decide

lemma nextPair_mod3 (a b w : Fin 3) (hab : a ≠ b) :
    (((nextPair a b w).2.val : ℤ) - ((b.val : ℤ) + cstep b (nextPair a b w).2)) % 3 = 0 := by
  revert a b w hab
  decide

lemma pair_eq_zero_one (a b : Fin 3) (hab : a ≠ b) :
    (a = 0 ∧ b = 1) ↔ cstep b a = -1 ∧ b = 1 := by
  revert a b hab
  decide

def runPair : (h : ℕ) → (Fin h → Fin 3) → Fin (h + 1) → Fin 3 × Fin 3
  | 0, _, _ => (1, 0)
  | h + 1, w, j =>
    if hj : j.val = h + 1 then
      nextPair (runPair h (fun i => w i.castSucc) (Fin.last h)).1
        (runPair h (fun i => w i.castSucc) (Fin.last h)).2
        (w (Fin.last h))
    else
      runPair h (fun i => w i.castSucc) ⟨j.val, by omega⟩

lemma runPair_zero (h : ℕ) (w : Fin h → Fin 3) :
    runPair h w 0 = (1, 0) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [runPair, Fin.val_zero, show (0 : ℕ) ≠ h + 1 by omega, ↓reduceDIte]
    exact ih (fun i => w i.castSucc)

lemma runPair_castSucc (h : ℕ) (w : Fin (h + 1) → Fin 3) (j : Fin (h + 1)) :
    runPair (h + 1) w j.castSucc = runPair h (fun i => w i.castSucc) j := by
  rw [runPair]
  simp only [Fin.val_castSucc]
  rw [dif_neg (by omega)]

lemma runPair_last (h : ℕ) (w : Fin (h + 1) → Fin 3) :
    runPair (h + 1) w (Fin.last (h + 1)) =
    nextPair (runPair h (fun i => w i.castSucc) (Fin.last h)).1
      (runPair h (fun i => w i.castSucc) (Fin.last h)).2
      (w (Fin.last h)) := by
  rw [runPair]
  simp

lemma runPair_step (h : ℕ) (w : Fin h → Fin 3) (j : Fin h) :
    runPair h w j.succ =
    nextPair (runPair h w j.castSucc).1 (runPair h w j.castSucc).2 (w j) := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    by_cases hlast : j.val = h
    · have hj : j = Fin.last h := Fin.ext hlast
      subst hj
      rw [Fin.succ_last, runPair_last, runPair_castSucc]
    · have hlt : j.val < h := by omega
      let j' : Fin h := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      rw [hj]
      have h1 : j'.castSucc.succ = j'.succ.castSucc := Fin.ext rfl
      rw [h1, runPair_castSucc, runPair_castSucc, ih (fun i => w i.castSucc) j']

lemma runPair_ne (h : ℕ) (w : Fin h → Fin 3) (j : Fin (h + 1)) :
    (runPair h w j).1 ≠ (runPair h w j).2 := by
  induction h with
  | zero =>
    simp only [runPair]
    decide
  | succ h ih =>
    by_cases hlast : j.val = h + 1
    · have hj : j = Fin.last (h + 1) := Fin.ext hlast
      subst hj
      rw [runPair_last]
      exact (nextPair_valid _ _ _ (ih _ (Fin.last h))).1
    · let j' : Fin (h + 1) := ⟨j.val, by omega⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      rw [hj, runPair_castSucc]
      exact ih _ j'

lemma runPair_height_sum (h : ℕ) (w : Fin h → Fin 3) :
    2 * (∑ j : Fin h, cstep (runPair h w j.castSucc).2 (runPair h w j.succ).2) +
    cstep (runPair h w (Fin.last h)).2 (runPair h w (Fin.last h)).1 =
    1 + 2 * (∑ j : Fin h, wval (w j)) := by
  induction h with
  | zero =>
    simp [runPair_zero, cstep]
  | succ h ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum1 :
        ∑ i : Fin h, cstep (runPair (h + 1) w i.castSucc.castSucc).2
          (runPair (h + 1) w i.castSucc.succ).2 =
        ∑ i : Fin h, cstep (runPair h (fun k => w k.castSucc) i.castSucc).2
          (runPair h (fun k => w k.castSucc) i.succ).2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [runPair_castSucc, h1, runPair_castSucc]
    rw [hsum1, Fin.succ_last, runPair_last, runPair_castSucc]
    have hstep := nextPair_height
      (runPair h (fun k => w k.castSucc) (Fin.last h)).1
      (runPair h (fun k => w k.castSucc) (Fin.last h)).2
      (w (Fin.last h))
      (runPair_ne h (fun k => w k.castSucc) (Fin.last h))
    have ih' := ih (fun k => w k.castSucc)
    linarith

lemma runPair_ori_prod (h : ℕ) (w : Fin h → Fin 3) :
    cstep (runPair h w (Fin.last h)).2 (runPair h w (Fin.last h)).1 =
    ∏ j : Fin h, (if w j = 0 then (-1 : ℤ) else 1) := by
  induction h with
  | zero =>
    simp [runPair_zero, cstep]
  | succ h ih =>
    rw [Fin.prod_univ_castSucc, runPair_last, nextPair_ori _ _ _ (runPair_ne h _ (Fin.last h)),
      ih (fun k => w k.castSucc)]
    ring

lemma runPair_mod3 (h : ℕ) (w : Fin h → Fin 3) :
    (((runPair h w (Fin.last h)).2.val : ℤ) -
      ∑ j : Fin h, cstep (runPair h w j.castSucc).2 (runPair h w j.succ).2) % 3 = 0 := by
  induction h with
  | zero =>
    simp [runPair_zero]
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum1 :
        ∑ i : Fin h, cstep (runPair (h + 1) w i.castSucc.castSucc).2
          (runPair (h + 1) w i.castSucc.succ).2 =
        ∑ i : Fin h, cstep (runPair h (fun k => w k.castSucc) i.castSucc).2
          (runPair h (fun k => w k.castSucc) i.succ).2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [runPair_castSucc, h1, runPair_castSucc]
    rw [hsum1, Fin.succ_last, runPair_last, runPair_castSucc]
    have hm := nextPair_mod3
      (runPair h (fun k => w k.castSucc) (Fin.last h)).1
      (runPair h (fun k => w k.castSucc) (Fin.last h)).2
      (w (Fin.last h))
      (runPair_ne h (fun k => w k.castSucc) (Fin.last h))
    have ih' := ih (fun k => w k.castSucc)
    omega

lemma prod_sign_eq_neg_one_iff (h : ℕ) (w : Fin h → Fin 3) :
    (∏ j : Fin h, (if w j = 0 then (-1 : ℤ) else 1)) = -1 ↔
    (∑ j : Fin h, wval (w j)) % 2 = (if h % 2 = 1 then 0 else 1) := by
  induction h with
  | zero =>
    simp
  | succ h ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih' := ih (fun i => w i.castSucc)
    have hprod_pm : (∏ i : Fin h, if w i.castSucc = 0 then (-1 : ℤ) else 1) = 1 ∨
        (∏ i : Fin h, if w i.castSucc = 0 then (-1 : ℤ) else 1) = -1 := by
      clear ih ih'
      induction h with
      | zero => left; simp
      | succ m ihm =>
        rw [Fin.prod_univ_castSucc]
        rcases ihm (fun i => w i.castSucc) with h1 | h1 <;>
        · by_cases hz : w (Fin.last m).castSucc = 0 <;> simp [h1, hz]
    by_cases hz : w (Fin.last h) = 0
    · have hw : wval 0 = 0 := rfl
      rw [hz, hw]
      simp only [↓reduceIte, mul_neg, mul_one, add_zero]
      rcases hprod_pm with h1 | h1
      · have hnot : ¬ (∑ i : Fin h, wval (w i.castSucc)) % 2 = (if h % 2 = 1 then 0 else 1) := by
          intro hbad
          have := ih'.mpr hbad
          omega
        rw [h1]
        constructor
        · intro _
          split_ifs at hnot ⊢ <;> omega
        · intro _
          rfl
      · have hok := ih'.mp h1
        rw [h1]
        constructor
        · intro hbad
          omega
        · intro hbad
          split_ifs at hok hbad <;> omega
    · have hw : wval (w (Fin.last h)) = 1 ∨ wval (w (Fin.last h)) = -1 := by
        unfold wval
        simp only [hz, ↓reduceIte]
        split_ifs <;> simp
      simp only [hz, ↓reduceIte, mul_one]
      rw [ih']
      rcases hw with h1 | h1 <;> rw [h1] <;> split_ifs <;> omega

lemma runPair_end_iff (n : ℕ) (w : Fin (3 * n) → Fin 3) :
    runPair (3 * n) w (Fin.last (3 * n)) = (0, 1) ↔
    (∑ j : Fin (3 * n), wval (w j)) % 6 = (if n % 2 = 1 then 0 else 3) := by
  have hne := runPair_ne (3 * n) w (Fin.last (3 * n))
  have hpair := pair_eq_zero_one (runPair (3 * n) w (Fin.last (3 * n))).1
    (runPair (3 * n) w (Fin.last (3 * n))).2 hne
  have hprod : runPair (3 * n) w (Fin.last (3 * n)) = (0, 1) ↔
      (runPair (3 * n) w (Fin.last (3 * n))).1 = 0 ∧
      (runPair (3 * n) w (Fin.last (3 * n))).2 = 1 := Prod.ext_iff
  rw [hprod, hpair, runPair_ori_prod, prod_sign_eq_neg_one_iff]
  have hh := runPair_height_sum (3 * n) w
  have hm := runPair_mod3 (3 * n) w
  constructor
  · intro h
    have hori : cstep (runPair (3 * n) w (Fin.last (3 * n))).2
        (runPair (3 * n) w (Fin.last (3 * n))).1 = -1 := by
      rw [runPair_ori_prod, prod_sign_eq_neg_one_iff]
      exact h.1
    have hsum_eq : ∑ j : Fin (3 * n),
        cstep (runPair (3 * n) w j.castSucc).2 (runPair (3 * n) w j.succ).2 =
        1 + ∑ j : Fin (3 * n), wval (w j) := by linarith
    rw [hsum_eq, h.2] at hm
    have hb1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
    rw [hb1] at hm
    have hmod2 := h.1
    split_ifs at hmod2 ⊢ <;> omega
  · intro hmod6
    have hmod2 : (∑ j : Fin (3 * n), wval (w j)) % 2 = (if (3 * n) % 2 = 1 then 0 else 1) := by
      split_ifs at hmod6 ⊢ <;> omega
    refine ⟨hmod2, ?_⟩
    have hori : cstep (runPair (3 * n) w (Fin.last (3 * n))).2
        (runPair (3 * n) w (Fin.last (3 * n))).1 = -1 := by
      rw [runPair_ori_prod, prod_sign_eq_neg_one_iff]
      exact hmod2
    have hsum_eq : ∑ j : Fin (3 * n),
        cstep (runPair (3 * n) w j.castSucc).2 (runPair (3 * n) w j.succ).2 =
        1 + ∑ j : Fin (3 * n), wval (w j) := by linarith
    rw [hsum_eq] at hm
    have hlt := (runPair (3 * n) w (Fin.last (3 * n))).2.isLt
    apply Fin.ext
    split_ifs at hmod6 <;> omega

lemma card_walks_eq_trinom (h : ℕ) :
    ∀ t : ℤ, (Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = t)).card =
      trinom h t := by
  induction h with
  | zero =>
    intro t
    by_cases h0 : t = 0
    · subst h0
      simp [trinom]
    · have hempty : (Finset.univ.filter (fun w : Fin 0 → Fin 3 => ∑ j : Fin 0, wval (w j) = t)) = ∅ := by
        ext w
        simp [Ne.symm h0]
      rw [hempty]
      simp [trinom, h0]
  | succ h ih =>
    intro t
    let e : (Fin (h + 1) → Fin 3) ≃ (Fin h → Fin 3) × Fin 3 :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last h))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by
          funext i
          by_cases hi : i.val = h
          · have : i = Fin.last h := Fin.ext hi
            subst this
            simp
          · let j : Fin h := ⟨i.val, by omega⟩
            have : i = j.castSucc := Fin.ext rfl
            rw [this]
            simp
        right_inv := fun p => by
          ext i
          · simp
          · simp }
    have hcard :
        (Finset.univ.filter (fun w : Fin (h + 1) → Fin 3 => ∑ j : Fin (h + 1), wval (w j) = t)).card =
        (Finset.univ.filter (fun p : (Fin h → Fin 3) × Fin 3 =>
          (∑ j : Fin h, wval (p.1 j)) + wval p.2 = t)).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [Fin.sum_univ_castSucc] at hw
        exact hw
      · intro w₁ _ w₂ _ heq
        exact e.injective heq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.sum_univ_castSucc]
        have h1 : ∀ i : Fin h, e.symm p i.castSucc = p.1 i := fun i => by simp [e]
        have h2 : e.symm p (Fin.last h) = p.2 := by simp [e]
        simp_rw [h1, h2]
        exact hp
    rw [hcard]
    let S0 := Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = t)
    let S1 := Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = t - 1)
    let S2 := Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = t + 1)
    have hpart :
        Finset.univ.filter (fun p : (Fin h → Fin 3) × Fin 3 =>
          (∑ j : Fin h, wval (p.1 j)) + wval p.2 = t) =
        (S1.image (fun w => (w, (1 : Fin 3)))) ∪
        ((S0.image (fun w => (w, (0 : Fin 3)))) ∪
         (S2.image (fun w => (w, (2 : Fin 3))))) := by
      ext p
      rcases p with ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, S0, S1, S2]
      have hfin : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 := by
        have hv := p2.isLt
        by_cases hv0 : p2.val = 0
        · left; exact Fin.ext hv0
        · by_cases hv1 : p2.val = 1
          · right; left; exact Fin.ext hv1
          · right; right; exact Fin.ext (by omega)
      rcases hfin with rfl | rfl | rfl
      · have hw : wval (0 : Fin 3) = 0 := rfl
        rw [hw, add_zero]
        constructor
        · intro hsum
          exact Or.inr (Or.inl ⟨p1, hsum, rfl⟩)
        · rintro (⟨w, _, he⟩ | ⟨w, hs, he⟩ | ⟨w, _, he⟩)
          · have := congrArg Prod.snd he; simp at this
          · have h1 := congrArg Prod.fst he; subst h1; exact hs
          · have := congrArg Prod.snd he; simp at this
      · have hw : wval (1 : Fin 3) = 1 := rfl
        rw [hw]
        constructor
        · intro hsum
          exact Or.inl ⟨p1, by omega, rfl⟩
        · rintro (⟨w, hs, he⟩ | ⟨w, _, he⟩ | ⟨w, _, he⟩)
          · have h1 := congrArg Prod.fst he; subst h1; dsimp only at hs ⊢; omega
          · have := congrArg Prod.snd he; simp at this
          · have := congrArg Prod.snd he; simp at this
      · have hw : wval (2 : Fin 3) = -1 := rfl
        rw [hw]
        constructor
        · intro hsum
          exact Or.inr (Or.inr ⟨p1, by omega, rfl⟩)
        · rintro (⟨w, _, he⟩ | ⟨w, _, he⟩ | ⟨w, hs, he⟩)
          · have := congrArg Prod.snd he; simp at this
          · have := congrArg Prod.snd he; simp at this
          · have h1 := congrArg Prod.fst he; subst h1; dsimp only at hs ⊢; omega
    rw [hpart]
    have d1 : Disjoint (S1.image (fun w => (w, (1 : Fin 3))))
        ((S0.image (fun w => (w, (0 : Fin 3)))) ∪ (S2.image (fun w => (w, (2 : Fin 3))))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_union] at hp1 hp2
      obtain ⟨_, _, h1⟩ := hp1
      rcases hp2 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · have := congrArg Prod.snd (h1.trans h2.symm); simp at this
      · have := congrArg Prod.snd (h1.trans h2.symm); simp at this
    have d2 : Disjoint (S0.image (fun w => (w, (0 : Fin 3))))
        (S2.image (fun w => (w, (2 : Fin 3)))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, h1⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      have := congrArg Prod.snd (h1.trans h2.symm); simp at this
    rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp only [S0, S1, S2, ih, trinom]
    omega

def capPairs : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)

lemma card_capPairs : capPairs.card = 3 := by decide

lemma horiz_zero_bot (a : Fin 3) (ha : a ≠ 0) :
    cstep 0 a + cstep a 0 = 0 := by
  revert a ha
  decide

lemma horiz_zero_top (a : Fin 3) (ha : a ≠ 1) :
    cstep 1 a + cstep a 1 = 0 := by
  revert a ha
  decide

lemma step_eq_cstep (a b : Fin 3) (inst : Decidable ((a.val + 1) % 3 = b.val)) :
    @ite ℤ ((a.val + 1) % 3 = b.val) inst 1 (-1) = cstep a b := by
  unfold cstep
  congr 1

noncomputable def Jfun (k q : ℕ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < 1,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise = 6*(q : Int))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f)).card

lemma J_eq_nine_Jcore (k q : ℕ) : Jfun k q = 9 * Jcore (k + 1) q := by
  unfold Jfun
  dsimp only
  set n := k + 1 with hn_def
  set h := 3 * n with hh_def
  set Y := 1 + 1 * (h + 1) with hY_def
  have hY : Y = h + 2 := by omega
  let r : ℤ := if n % 2 = 1 then 0 else 3
  let Wgood : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin h → Fin 3) × (Fin h → Fin 3)) :=
    capPairs ×ˢ (capPairs ×ˢ
    (Finset.univ.filter (fun p : (Fin h → Fin 3) × (Fin h → Fin 3) =>
      (∑ j : Fin h, wval (p.1 j)) % 6 = r ∧
      (∑ j : Fin h, wval (p.2 j)) % 6 = r ∧
      (∑ j : Fin h, wval (p.2 j)) - (∑ j : Fin h, wval (p.1 j)) = 6 * (q : ℤ))))
  have hcardW : Wgood.card = 9 * Jcore n q := by
    dsimp only [Wgood]
    rw [Finset.card_product, Finset.card_product, card_capPairs, ← mul_assoc]
    have h9 : 3 * 3 = 9 := rfl
    rw [h9]
    congr 1
    let S := Finset.univ.filter (fun p : (Fin h → Fin 3) × (Fin h → Fin 3) =>
      (∑ j : Fin h, wval (p.1 j)) % 6 = r ∧
      (∑ j : Fin h, wval (p.2 j)) % 6 = r ∧
      (∑ j : Fin h, wval (p.2 j)) - (∑ j : Fin h, wval (p.1 j)) = 6 * (q : ℤ))
    have hpart : S = (Finset.Icc (-(n : ℤ)) (n : ℤ)).biUnion (fun m =>
        (Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = 6 * m + r)) ×ˢ
        (Finset.univ.filter (fun w : Fin h → Fin 3 => ∑ j : Fin h, wval (w j) = 6 * (m + q) + r))) := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_product]
      constructor
      · intro hp
        let s1 := ∑ j : Fin h, wval (p.1 j)
        have hbd : |s1| ≤ (h : ℤ) := by
          have h1 : |∑ j : Fin h, wval (p.1 j)| ≤ ∑ j : Fin h, |wval (p.1 j)| :=
            Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ j : Fin h, |wval (p.1 j)| ≤ ∑ _j : Fin h, (1 : ℤ) :=
            Finset.sum_le_sum fun j _ => by
              unfold wval; split_ifs <;> decide
          have h3 : ∑ _j : Fin h, (1 : ℤ) = (h : ℤ) := by simp
          linarith
        have hmod : s1 % 6 = r := hp.1
        let m : ℤ := (s1 - r) / 6
        have hm_eq : 6 * m + r = s1 := by
          dsimp only [m, r] at hmod ⊢
          split_ifs at hmod ⊢ <;> omega
        have hm_bd : -(n : ℤ) ≤ m ∧ m ≤ (n : ℤ) := by
          rw [abs_le] at hbd
          dsimp only [r] at hm_eq
          split_ifs at hm_eq <;> omega
        refine ⟨m, hm_bd, hm_eq.symm, ?_⟩
        have hdiff := hp.2.2
        change ∑ j : Fin h, wval (p.2 j) - s1 = 6 * (q : ℤ) at hdiff
        linarith
      · rintro ⟨m, _, h1, h2⟩
        refine ⟨?_, ?_, by omega⟩
        · rw [h1]; dsimp only [r]; split_ifs <;> omega
        · rw [h2]; dsimp only [r]; split_ifs <;> omega
    change S.card = Jcore n q
    rw [hpart, Finset.card_biUnion]
    · unfold Jcore sliceA
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.card_product, card_walks_eq_trinom, card_walks_eq_trinom]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have := hp1.1.symm.trans hp2.1
      omega
  rw [← hcardW]
  let mkF : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin h → Fin 3) × (Fin h → Fin 3) →
      Fin 5 → Fin (Y + 1) → Fin 3 :=
    fun data x y =>
      if x.val = 0 then
        if y.val = 0 then 0
        else if hy : y.val ≤ h + 1 then (runPair h data.2.2.1 ⟨y.val - 1, by omega⟩).1
        else 1
      else if x.val = 1 then
        if y.val = 0 then 1
        else if hy : y.val ≤ h + 1 then (runPair h data.2.2.1 ⟨y.val - 1, by omega⟩).2
        else 0
      else if x.val = 2 then
        if y.val = 0 then data.1.1
        else if y.val = 1 then data.1.2
        else if y.val = h + 1 then data.2.1.1
        else if y.val = Y then data.2.1.2
        else 0
      else if x.val = 3 then
        if y.val = 0 then 1
        else if hy : y.val ≤ h + 1 then (runPair h data.2.2.2 ⟨y.val - 1, by omega⟩).2
        else 0
      else
        if y.val = 0 then 0
        else if hy : y.val ≤ h + 1 then (runPair h data.2.2.2 ⟨y.val - 1, by omega⟩).1
        else 1
  have hofNat5 : ∀ x : ℕ, x ≤ 4 → (Fin.ofNat 5 x).val = x := by
    intro x hx
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hofNatY : ∀ y : ℕ, y ≤ Y → (Fin.ofNat (Y + 1) y).val = y := by
    intro y hy
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  symm
  refine Finset.card_bij (fun data _ => mkF data) ?_ ?_ ?_
  · intro data hdata
    simp only [Wgood, Finset.mem_product, capPairs, Finset.mem_filter, Finset.mem_univ,
      true_and] at hdata
    obtain ⟨hcap1, hcap2, hmod1, hmod2, hdiff⟩ := hdata
    have hend1 : runPair h data.2.2.1 (Fin.last h) = (0, 1) := (runPair_end_iff n data.2.2.1).mpr hmod1
    have hend2 : runPair h data.2.2.2 (Fin.last h) = (0, 1) := (runPair_end_iff n data.2.2.2).mpr hmod2
    have h01 : runPair h data.2.2.1 0 = (1, 0) := runPair_zero h data.2.2.1
    have h02 : runPair h data.2.2.2 0 = (1, 0) := runPair_zero h data.2.2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hval0 : ∀ y ≤ Y, mkF data (Fin.ofNat 5 0) (Fin.ofNat (Y + 1) y) =
        if y = 0 then 0 else if hy : y ≤ h + 1 then (runPair h data.2.2.1 ⟨y - 1, by omega⟩).1 else 1 := by
      intro y hy
      simp only [mkF, hofNat5 0 (by omega), hofNatY y hy, ↓reduceIte]
    have hval1 : ∀ y ≤ Y, mkF data (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) y) =
        if y = 0 then 1 else if hy : y ≤ h + 1 then (runPair h data.2.2.1 ⟨y - 1, by omega⟩).2 else 0 := by
      intro y hy
      simp only [mkF, hofNat5 1 (by omega), hofNatY y hy]
      norm_num
    have hval2 : ∀ y ≤ Y, mkF data (Fin.ofNat 5 2) (Fin.ofNat (Y + 1) y) =
        if y = 0 then data.1.1 else if y = 1 then data.1.2
        else if y = h + 1 then data.2.1.1 else if y = Y then data.2.1.2 else 0 := by
      intro y hy
      simp only [mkF, hofNat5 2 (by omega), hofNatY y hy]
      norm_num
    have hval3 : ∀ y ≤ Y, mkF data (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) y) =
        if y = 0 then 1 else if hy : y ≤ h + 1 then (runPair h data.2.2.2 ⟨y - 1, by omega⟩).2 else 0 := by
      intro y hy
      simp only [mkF, hofNat5 3 (by omega), hofNatY y hy]
      norm_num
    have hval4 : ∀ y ≤ Y, mkF data (Fin.ofNat 5 4) (Fin.ofNat (Y + 1) y) =
        if y = 0 then 0 else if hy : y ≤ h + 1 then (runPair h data.2.2.2 ⟨y - 1, by omega⟩).1 else 1 := by
      intro y hy
      simp only [mkF, hofNat5 4 (by omega), hofNatY y hy]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      refine ⟨?_, ?_⟩
      · intro hnot
        have hx2 : x = 2 ∧ 1 < y ∧ y < 1 + h := by
          by_contra hbad
          apply hnot
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [zero_mul, add_zero]
          exact hbad
        rw [hx2.1, hval2 y hy]
        have c1 : y ≠ 0 := by omega
        have c2 : y ≠ 1 := by omega
        have c3 : y ≠ h + 1 := by omega
        have c4 : y ≠ Y := by omega
        simp [c1, c2, c3, c4]
      · intro hlive
        have hlive' : ¬ (x = 2 ∧ 1 < y ∧ y < 1 + h) := by
          have := hlive 0 (by omega)
          simpa using this
        refine ⟨?_, ?_⟩
        · intro hx4 hliveR
          have hliveR' : ¬ (x + 1 = 2 ∧ 1 < y ∧ y < 1 + h) := by
            have := hliveR 0 (by omega)
            simpa using this
          have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hx_cases with rfl | rfl | rfl | rfl
          · rw [hval0 y hy, hval1 y hy]
            by_cases hy0 : y = 0
            · subst hy0; simp
            · by_cases hyh : y ≤ h + 1
              · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
                exact runPair_ne h data.2.2.1 ⟨y - 1, by omega⟩
              · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
                decide
          · rw [hval1 y hy, hval2 y hy]
            have hy_cases : y = 0 ∨ y = 1 ∨ y = h + 1 ∨ y = Y := by omega
            rcases hy_cases with rfl | rfl | rfl | rfl
            · simp only [↓reduceIte]; exact hcap1.1.symm
            · simp only [one_ne_zero, ↓reduceIte, show (1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h01]
              exact hcap1.2.1.symm
            · have hne0 : h + 1 ≠ 0 := by omega
              have hne1 : h + 1 ≠ 1 := by omega
              simp only [hne0, hne1, ↓reduceIte, le_rfl, ↓reduceDIte]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
              rw [this, hend1]
              exact hcap2.1.symm
            · have hne0 : Y ≠ 0 := by omega
              have hne1 : Y ≠ 1 := by omega
              have hneh : ¬ Y ≤ h + 1 := by omega
              have hneh' : Y ≠ h + 1 := by omega
              simp only [hne0, hne1, hneh, hneh', ↓reduceIte, ↓reduceDIte]
              exact hcap2.2.1.symm
          · rw [hval2 y hy, hval3 y hy]
            have hy_cases : y = 0 ∨ y = 1 ∨ y = h + 1 ∨ y = Y := by omega
            rcases hy_cases with rfl | rfl | rfl | rfl
            · simp only [↓reduceIte]; exact hcap1.1
            · simp only [one_ne_zero, ↓reduceIte, show (1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h02]
              exact hcap1.2.1
            · have hne0 : h + 1 ≠ 0 := by omega
              have hne1 : h + 1 ≠ 1 := by omega
              simp only [hne0, hne1, ↓reduceIte, le_rfl, ↓reduceDIte]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
              rw [this, hend2]
              exact hcap2.1
            · have hne0 : Y ≠ 0 := by omega
              have hne1 : Y ≠ 1 := by omega
              have hneh : ¬ Y ≤ h + 1 := by omega
              have hneh' : Y ≠ h + 1 := by omega
              simp only [hne0, hne1, hneh, hneh', ↓reduceIte, ↓reduceDIte]
              exact hcap2.2.1
          · rw [hval3 y hy, hval4 y hy]
            by_cases hy0 : y = 0
            · subst hy0; simp
            · by_cases hyh : y ≤ h + 1
              · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
                exact (runPair_ne h data.2.2.2 ⟨y - 1, by omega⟩).symm
              · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
                decide
        · intro hyY hliveU
          have hliveU' : ¬ (x = 2 ∧ 1 < y + 1 ∧ y + 1 < 1 + h) := by
            have := hliveU 0 (by omega)
            simpa using this
          have hy1 : y + 1 ≤ Y := by omega
          have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
          rcases hx_cases with rfl | rfl | rfl | rfl | rfl
          · rw [hval0 y hy, hval0 (y + 1) hy1]
            by_cases hy0 : y = 0
            · subst hy0
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                show (0 + 1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨0 + 1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h01]; decide
            · by_cases hyh : y + 1 ≤ h + 1
              · have hyh0 : y ≤ h + 1 := by omega
                have hy10 : y + 1 ≠ 0 := by omega
                simp only [hy0, hyh0, hy10, hyh, ↓reduceIte, ↓reduceDIte]
                let j : Fin h := ⟨y - 1, by omega⟩
                have hj1 : (⟨y - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext rfl
                have hj2 : (⟨y + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
                rw [hj1, hj2, runPair_step]
                exact (nextPair_valid _ _ _ (runPair_ne h data.2.2.1 j.castSucc)).2.1.symm
              · have hy_eq : y = h + 1 := by omega
                subst hy_eq
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl,
                  ↓reduceDIte, show ¬ (h + 1 + 1 ≤ h + 1) by omega]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
                rw [this, hend1]; decide
          · rw [hval1 y hy, hval1 (y + 1) hy1]
            by_cases hy0 : y = 0
            · subst hy0
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                show (0 + 1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨0 + 1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h01]; decide
            · by_cases hyh : y + 1 ≤ h + 1
              · have hyh0 : y ≤ h + 1 := by omega
                have hy10 : y + 1 ≠ 0 := by omega
                simp only [hy0, hyh0, hy10, hyh, ↓reduceIte, ↓reduceDIte]
                let j : Fin h := ⟨y - 1, by omega⟩
                have hj1 : (⟨y - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext rfl
                have hj2 : (⟨y + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
                rw [hj1, hj2, runPair_step]
                exact (nextPair_valid _ _ _ (runPair_ne h data.2.2.1 j.castSucc)).2.2.symm
              · have hy_eq : y = h + 1 := by omega
                subst hy_eq
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl,
                  ↓reduceDIte, show ¬ (h + 1 + 1 ≤ h + 1) by omega]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
                rw [this, hend1]; decide
          · rw [hval2 y hy, hval2 (y + 1) hy1]
            have hy_cases : y = 0 ∨ y = h + 1 := by omega
            rcases hy_cases with rfl | rfl
            · simp only [↓reduceIte, show (0 + 1 : ℕ) ≠ 0 by omega]
              exact hcap1.2.2
            · have c1 : h + 1 ≠ 0 := by omega
              have c2 : h + 1 ≠ 1 := by omega
              have c3 : h + 1 + 1 ≠ 0 := by omega
              have c4 : h + 1 + 1 ≠ 1 := by omega
              have c5 : h + 1 + 1 ≠ h + 1 := by omega
              have c6 : h + 1 + 1 = Y := by omega
              simp only [c1, c2, c3, c4, c5, ↓reduceIte]
              rw [c6]
              simp only [↓reduceIte]
              exact hcap2.2.2
          · rw [hval3 y hy, hval3 (y + 1) hy1]
            by_cases hy0 : y = 0
            · subst hy0
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                show (0 + 1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨0 + 1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h02]; decide
            · by_cases hyh : y + 1 ≤ h + 1
              · have hyh0 : y ≤ h + 1 := by omega
                have hy10 : y + 1 ≠ 0 := by omega
                simp only [hy0, hyh0, hy10, hyh, ↓reduceIte, ↓reduceDIte]
                let j : Fin h := ⟨y - 1, by omega⟩
                have hj1 : (⟨y - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext rfl
                have hj2 : (⟨y + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
                rw [hj1, hj2, runPair_step]
                exact (nextPair_valid _ _ _ (runPair_ne h data.2.2.2 j.castSucc)).2.2.symm
              · have hy_eq : y = h + 1 := by omega
                subst hy_eq
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl,
                  ↓reduceDIte, show ¬ (h + 1 + 1 ≤ h + 1) by omega]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
                rw [this, hend2]; decide
          · rw [hval4 y hy, hval4 (y + 1) hy1]
            by_cases hy0 : y = 0
            · subst hy0
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                show (0 + 1 : ℕ) ≤ h + 1 by omega, ↓reduceDIte]
              have : (⟨0 + 1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
              rw [this, h02]; decide
            · by_cases hyh : y + 1 ≤ h + 1
              · have hyh0 : y ≤ h + 1 := by omega
                have hy10 : y + 1 ≠ 0 := by omega
                simp only [hy0, hyh0, hy10, hyh, ↓reduceIte, ↓reduceDIte]
                let j : Fin h := ⟨y - 1, by omega⟩
                have hj1 : (⟨y - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext rfl
                have hj2 : (⟨y + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
                rw [hj1, hj2, runPair_step]
                exact (nextPair_valid _ _ _ (runPair_ne h data.2.2.2 j.castSucc)).2.1.symm
              · have hy_eq : y = h + 1 := by omega
                subst hy_eq
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl,
                  ↓reduceDIte, show ¬ (h + 1 + 1 ≤ h + 1) by omega]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
                rw [this, hend2]; decide
    · intro x hx hx2
      have hx_cases : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
      have h0le : (0 : ℕ) ≤ Y := by omega
      have h1le : (1 : ℕ) ≤ Y := by omega
      have h1h : (1 : ℕ) ≤ h + 1 := by omega
      have hhl : 1 + h ≤ Y := by omega
      have hYle : ¬ Y ≤ h + 1 := by omega
      have hY0 : Y ≠ 0 := by omega
      have h1h0 : 1 + h ≠ 0 := by omega
      have h1h1 : 1 + h ≤ h + 1 := by omega
      rcases hx_cases with rfl | rfl | rfl | rfl
      · simp only [true_or, or_true, ↓reduceIte]
        refine ⟨by rw [hval0 0 h0le]; simp, by rw [hval0 Y le_rfl]; simp [hY0, hYle], ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hval0 1 h1le]; simp only [one_ne_zero, h1h, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h01]
        · rw [hval0 (1 + h) hhl]; simp only [h1h0, h1h1, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend1]
      · simp only [if_neg (by decide : ¬ ((1 : ℕ) = 0 ∨ 1 = 4))]
        refine ⟨by rw [hval1 0 h0le]; simp, by rw [hval1 Y le_rfl]; simp [hY0, hYle], ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hval1 1 h1le]; simp only [one_ne_zero, h1h, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h01]
        · rw [hval1 (1 + h) hhl]; simp only [h1h0, h1h1, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend1]
      · simp only [if_neg (by decide : ¬ ((3 : ℕ) = 0 ∨ 3 = 4))]
        refine ⟨by rw [hval3 0 h0le]; simp, by rw [hval3 Y le_rfl]; simp [hY0, hYle], ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hval3 1 h1le]; simp only [one_ne_zero, h1h, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h02]
        · rw [hval3 (1 + h) hhl]; simp only [h1h0, h1h1, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend2]
      · simp only [true_or, or_true, ↓reduceIte]
        refine ⟨by rw [hval4 0 h0le]; simp, by rw [hval4 Y le_rfl]; simp [hY0, hYle], ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hval4 1 h1le]; simp only [one_ne_zero, h1h, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h02]
        · rw [hval4 (1 + h) hhl]; simp only [h1h0, h1h1, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend2]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [zero_mul, add_zero]
      have hhor :
          (∑ x ∈ Finset.range 2,
            (cstep (mkF data (Fin.ofNat 5 (1 + x)) (Fin.ofNat (Y + 1) 1))
              (mkF data (Fin.ofNat 5 (2 + x)) (Fin.ofNat (Y + 1) 1)) -
            cstep (mkF data (Fin.ofNat 5 (1 + x)) (Fin.ofNat (Y + 1) (1 + h)))
              (mkF data (Fin.ofNat 5 (2 + x)) (Fin.ofNat (Y + 1) (1 + h))))) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have b1 : mkF data (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) 1) = 0 := by
          rw [hval1 1 (by omega)]
          simp only [one_ne_zero, show (1 : ℕ) ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h01]
        have b2 : mkF data (Fin.ofNat 5 2) (Fin.ofNat (Y + 1) 1) = data.1.2 := by
          rw [hval2 1 (by omega)]; simp
        have b3 : mkF data (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) 1) = 0 := by
          rw [hval3 1 (by omega)]
          simp only [one_ne_zero, show (1 : ℕ) ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext rfl
          rw [this, h02]
        have t1 : mkF data (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (1 + h)) = 1 := by
          rw [hval1 (1 + h) (by omega)]
          simp only [show 1 + h ≠ 0 by omega, show 1 + h ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend1]
        have t2 : mkF data (Fin.ofNat 5 2) (Fin.ofNat (Y + 1) (1 + h)) = data.2.1.1 := by
          rw [hval2 (1 + h) (by omega)]
          have : 1 + h = h + 1 := by omega
          simp [this, show h + 1 ≠ 0 by omega, show h + 1 ≠ 1 by omega]
        have t3 : mkF data (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (1 + h)) = 1 := by
          rw [hval3 (1 + h) (by omega)]
          simp only [show 1 + h ≠ 0 by omega, show 1 + h ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte]
          have : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
          rw [this, hend2]
        simp only [Nat.add_zero]
        rw [b1, b2, b3, t1, t2, t3]
        have hz1 := horiz_zero_bot data.1.2 hcap1.2.1
        have hz2 := horiz_zero_top data.2.1.1 hcap2.1
        linarith
      have hvert :
          (∑ j ∈ Finset.range h,
            (cstep (mkF data (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (1 + j)))
              (mkF data (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (1 + j + 1))) -
            cstep (mkF data (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (1 + j)))
              (mkF data (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (1 + j + 1))))) =
          (∑ j : Fin h, cstep (runPair h data.2.2.2 j.castSucc).2 (runPair h data.2.2.2 j.succ).2) -
          (∑ j : Fin h, cstep (runPair h data.2.2.1 j.castSucc).2 (runPair h data.2.2.1 j.succ).2) := by
        rw [Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hval3 (1 + j.val) (by omega), hval3 (1 + j.val + 1) (by omega)]
          simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤ h + 1 by omega,
            show 1 + j.val + 1 ≠ 0 by omega, show 1 + j.val + 1 ≤ h + 1 by omega,
            ↓reduceIte, ↓reduceDIte]
          have h1 : (⟨1 + j.val - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext (by simp)
          have h2 : (⟨1 + j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by simp; omega)
          rw [h1, h2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hval1 (1 + j.val) (by omega), hval1 (1 + j.val + 1) (by omega)]
          simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤ h + 1 by omega,
            show 1 + j.val + 1 ≠ 0 by omega, show 1 + j.val + 1 ≤ h + 1 by omega,
            ↓reduceIte, ↓reduceDIte]
          have h1 : (⟨1 + j.val - 1, by omega⟩ : Fin (h + 1)) = j.castSucc := Fin.ext (by simp)
          have h2 : (⟨1 + j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j.succ := Fin.ext (by simp; omega)
          rw [h1, h2]
      have hs1 := runPair_height_sum h data.2.2.1
      have hs2 := runPair_height_sum h data.2.2.2
      rw [hend1] at hs1
      rw [hend2] at hs2
      have hcs : cstep 1 0 = -1 := by decide
      rw [hcs] at hs1 hs2
      simp_rw [step_eq_cstep]
      rw [hhor, hvert]
      linarith
  · intro d1 _ d2 _ heq
    have hc11 : d1.1.1 = d2.1.1 := by
      have heq' := congrFun (congrFun heq ⟨2, by omega⟩) ⟨0, by omega⟩
      dsimp only [mkF] at heq'
      norm_num at heq'
      exact heq'
    have hc12 : d1.1.2 = d2.1.2 := by
      have heq' := congrFun (congrFun heq ⟨2, by omega⟩) ⟨1, by omega⟩
      dsimp only [mkF] at heq'
      norm_num at heq'
      exact heq'
    have hc21 : d1.2.1.1 = d2.2.1.1 := by
      have heq' := congrFun (congrFun heq ⟨2, by omega⟩) ⟨h + 1, by omega⟩
      dsimp only [mkF] at heq'
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show h + 1 ≠ 0 by omega, show h + 1 ≠ 1 by omega, ↓reduceIte] at heq'
      exact heq'
    have hc22 : d1.2.1.2 = d2.2.1.2 := by
      have heq' := congrFun (congrFun heq ⟨2, by omega⟩) ⟨Y, by omega⟩
      dsimp only [mkF] at heq'
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show Y ≠ 0 by omega, show Y ≠ 1 by omega, show Y ≠ h + 1 by omega, ↓reduceIte] at heq'
      exact heq'
    have hr1 : ∀ j : Fin (h + 1), runPair h d1.2.2.1 j = runPair h d2.2.2.1 j := by
      intro j
      have h0 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨j.val + 1, by omega⟩
      have h1 := congrFun (congrFun heq ⟨1, by omega⟩) ⟨j.val + 1, by omega⟩
      dsimp only [mkF] at h0 h1
      simp only [show (1 : ℕ) ≠ 0 by omega, show j.val + 1 ≠ 0 by omega,
        show j.val + 1 ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at h0 h1
      exact Prod.ext h0 h1
    have hr2 : ∀ j : Fin (h + 1), runPair h d1.2.2.2 j = runPair h d2.2.2.2 j := by
      intro j
      have h3 := congrFun (congrFun heq ⟨3, by omega⟩) ⟨j.val + 1, by omega⟩
      have h4 := congrFun (congrFun heq ⟨4, by omega⟩) ⟨j.val + 1, by omega⟩
      dsimp only [mkF] at h3 h4
      simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (4 : ℕ) ≠ 3 by omega, show j.val + 1 ≠ 0 by omega,
        show j.val + 1 ≤ h + 1 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at h3 h4
      exact Prod.ext h4 h3
    have hw1 : d1.2.2.1 = d2.2.2.1 := by
      funext j
      have hstep1 := runPair_step h d1.2.2.1 j
      have hstep2 := runPair_step h d2.2.2.1 j
      rw [hr1 j.succ, hr1 j.castSucc] at hstep1
      have hnp := hstep1.symm.trans hstep2
      have hne := runPair_ne h d2.2.2.1 j.castSucc
      have := congrArg (fun p : Fin 3 × Fin 3 =>
        stepCode (runPair h d2.2.2.1 j.castSucc).1 (runPair h d2.2.2.1 j.castSucc).2 p.1 p.2) hnp
      rw [stepCode_nextPair _ _ _ hne, stepCode_nextPair _ _ _ hne] at this
      exact this
    have hw2 : d1.2.2.2 = d2.2.2.2 := by
      funext j
      have hstep1 := runPair_step h d1.2.2.2 j
      have hstep2 := runPair_step h d2.2.2.2 j
      rw [hr2 j.succ, hr2 j.castSucc] at hstep1
      have hnp := hstep1.symm.trans hstep2
      have hne := runPair_ne h d2.2.2.2 j.castSucc
      have := congrArg (fun p : Fin 3 × Fin 3 =>
        stepCode (runPair h d2.2.2.2 j.castSucc).1 (runPair h d2.2.2.2 j.castSucc).2 p.1 p.2) hnp
      rw [stepCode_nextPair _ _ _ hne, stepCode_nextPair _ _ _ hne] at this
      exact this
    exact Prod.ext (Prod.ext hc11 hc12) (Prod.ext (Prod.ext hc21 hc22) (Prod.ext hw1 hw2))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hgrid, hbdry, hrise⟩ := hf
    let c := fun (x y : ℕ) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
    have hc_eq : ∀ (x : Fin 5) (y : Fin (Y + 1)), f x y = c x.val y.val := by
      intro x y
      dsimp only [c]
      congr 1
      · apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt x.isLt]
      · apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt y.isLt]
    have hb0 : c 0 0 = 0 ∧ c 0 Y = 1 ∧ c 0 1 = 1 ∧ c 0 (1 + h) = 0 := by
      have h0 := hbdry 0 (by omega) (by omega)
      simp only [if_pos (Or.inl rfl : (0 : ℕ) = 0 ∨ 0 = 4)] at h0
      have h0i := h0.2.2 0 (by omega)
      simp only [zero_mul, add_zero] at h0i
      exact ⟨h0.1, h0.2.1, h0i.1, h0i.2⟩
    have hb1 : c 1 0 = 1 ∧ c 1 Y = 0 ∧ c 1 1 = 0 ∧ c 1 (1 + h) = 1 := by
      have h1 := hbdry 1 (by omega) (by omega)
      simp only [if_neg (by decide : ¬ ((1 : ℕ) = 0 ∨ 1 = 4))] at h1
      have h1i := h1.2.2 0 (by omega)
      simp only [zero_mul, add_zero] at h1i
      exact ⟨h1.1, h1.2.1, h1i.1, h1i.2⟩
    have hb3 : c 3 0 = 1 ∧ c 3 Y = 0 ∧ c 3 1 = 0 ∧ c 3 (1 + h) = 1 := by
      have h3 := hbdry 3 (by omega) (by omega)
      simp only [if_neg (by decide : ¬ ((3 : ℕ) = 0 ∨ 3 = 4))] at h3
      have h3i := h3.2.2 0 (by omega)
      simp only [zero_mul, add_zero] at h3i
      exact ⟨h3.1, h3.2.1, h3i.1, h3i.2⟩
    have hb4 : c 4 0 = 0 ∧ c 4 Y = 1 ∧ c 4 1 = 1 ∧ c 4 (1 + h) = 0 := by
      have h4 := hbdry 4 (by omega) (by omega)
      simp only [if_pos (Or.inr rfl : (4 : ℕ) = 0 ∨ 4 = 4)] at h4
      have h4i := h4.2.2 0 (by omega)
      simp only [zero_mul, add_zero] at h4i
      exact ⟨h4.1, h4.2.1, h4i.1, h4i.2⟩
    let wL : Fin h → Fin 3 := fun j =>
      stepCode (c 0 (1 + j.val)) (c 1 (1 + j.val)) (c 0 (1 + j.val + 1)) (c 1 (1 + j.val + 1))
    let wR : Fin h → Fin 3 := fun j =>
      stepCode (c 4 (1 + j.val)) (c 3 (1 + j.val)) (c 4 (1 + j.val + 1)) (c 3 (1 + j.val + 1))
    let data := ((c 2 0, c 2 1), (c 2 (h + 1), c 2 Y), wL, wR)
    have hrunL : ∀ j : Fin (h + 1), runPair h wL j = (c 0 (1 + j.val), c 1 (1 + j.val)) := by
      intro j
      induction j using Fin.induction with
      | zero =>
        rw [runPair_zero]
        exact Prod.ext hb0.2.2.1.symm hb1.2.2.1.symm
      | succ j ih =>
        rw [runPair_step, ih]
        have hlive0 : ∀ i < 1, ¬ (0 = 2 ∧ 1 + i * (h + 1) < 1 + j.val ∧ 1 + j.val < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive1 : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < 1 + j.val ∧ 1 + j.val < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive0' : ∀ i < 1, ¬ (0 = 2 ∧ 1 + i * (h + 1) < 1 + j.val + 1 ∧ 1 + j.val + 1 < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive1' : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < 1 + j.val + 1 ∧ 1 + j.val + 1 < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hab : c 0 (1 + j.val) ≠ c 1 (1 + j.val) :=
          ((hgrid 0 (by omega) (1 + j.val) (by omega)).2 hlive0).1 (by omega) hlive1
        have hab' : c 0 (1 + j.val + 1) ≠ c 1 (1 + j.val + 1) :=
          ((hgrid 0 (by omega) (1 + j.val + 1) (by omega)).2 hlive0').1 (by omega) hlive1'
        have ha : c 0 (1 + j.val + 1) ≠ c 0 (1 + j.val) :=
          (((hgrid 0 (by omega) (1 + j.val) (by omega)).2 hlive0).2 (by omega) hlive0').symm
        have hb : c 1 (1 + j.val + 1) ≠ c 1 (1 + j.val) :=
          (((hgrid 1 (by omega) (1 + j.val) (by omega)).2 hlive1).2 (by omega) hlive1').symm
        have hstep := nextPair_stepCode _ _ _ _ hab hab' ha hb
        have hadd : 1 + j.succ.val = 1 + j.val + 1 := by simp [Nat.add_assoc]
        rw [hadd]
        exact hstep
    have hrunR : ∀ j : Fin (h + 1), runPair h wR j = (c 4 (1 + j.val), c 3 (1 + j.val)) := by
      intro j
      induction j using Fin.induction with
      | zero =>
        rw [runPair_zero]
        exact Prod.ext hb4.2.2.1.symm hb3.2.2.1.symm
      | succ j ih =>
        rw [runPair_step, ih]
        have hlive3 : ∀ i < 1, ¬ (3 = 2 ∧ 1 + i * (h + 1) < 1 + j.val ∧ 1 + j.val < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive4 : ∀ i < 1, ¬ (4 = 2 ∧ 1 + i * (h + 1) < 1 + j.val ∧ 1 + j.val < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive3' : ∀ i < 1, ¬ (3 = 2 ∧ 1 + i * (h + 1) < 1 + j.val + 1 ∧ 1 + j.val + 1 < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hlive4' : ∀ i < 1, ¬ (4 = 2 ∧ 1 + i * (h + 1) < 1 + j.val + 1 ∧ 1 + j.val + 1 < 1 + i * (h + 1) + h) := by
          intro _ _; omega
        have hab : c 4 (1 + j.val) ≠ c 3 (1 + j.val) :=
          (((hgrid 3 (by omega) (1 + j.val) (by omega)).2 hlive3).1 (by omega) hlive4).symm
        have hab' : c 4 (1 + j.val + 1) ≠ c 3 (1 + j.val + 1) :=
          (((hgrid 3 (by omega) (1 + j.val + 1) (by omega)).2 hlive3').1 (by omega) hlive4').symm
        have ha : c 4 (1 + j.val + 1) ≠ c 4 (1 + j.val) :=
          (((hgrid 4 (by omega) (1 + j.val) (by omega)).2 hlive4).2 (by omega) hlive4').symm
        have hb : c 3 (1 + j.val + 1) ≠ c 3 (1 + j.val) :=
          (((hgrid 3 (by omega) (1 + j.val) (by omega)).2 hlive3).2 (by omega) hlive3').symm
        have hstep := nextPair_stepCode _ _ _ _ hab hab' ha hb
        have hadd : 1 + j.succ.val = 1 + j.val + 1 := by simp [Nat.add_assoc]
        rw [hadd]
        exact hstep
    have hhendL : runPair h wL (Fin.last h) = (0, 1) := by
      rw [hrunL (Fin.last h)]
      exact Prod.ext hb0.2.2.2 hb1.2.2.2
    have hhendR : runPair h wR (Fin.last h) = (0, 1) := by
      rw [hrunR (Fin.last h)]
      exact Prod.ext hb4.2.2.2 hb3.2.2.2
    have hcap1_ok : (c 2 0, c 2 1) ∈ capPairs := by
      simp only [capPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hl10 : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < 0 ∧ 0 < 1 + i * (h + 1) + h) := by intro _ _; omega
      have hl20 : ∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < 0 ∧ 0 < 1 + i * (h + 1) + h) := by intro _ _; omega
      have hl11 : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < 1 ∧ 1 < 1 + i * (h + 1) + h) := by intro _ _; omega
      have hl21 : ∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < 1 ∧ 1 < 1 + i * (h + 1) + h) := by intro _ _; omega
      have a1 : c 1 0 ≠ c 2 0 := ((hgrid 1 (by omega) 0 (by omega)).2 hl10).1 (by omega) hl20
      have a2 : c 1 1 ≠ c 2 1 := ((hgrid 1 (by omega) 1 (by omega)).2 hl11).1 (by omega) hl21
      have a3 : c 2 0 ≠ c 2 1 := ((hgrid 2 (by omega) 0 (by omega)).2 hl20).2 (by omega) hl21
      rw [hb1.1] at a1
      rw [hb1.2.2.1] at a2
      exact ⟨a1.symm, a2.symm, a3⟩
    have hcap2_ok : (c 2 (h + 1), c 2 Y) ∈ capPairs := by
      simp only [capPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1h' : c 1 (h + 1) = 1 := by simpa [Nat.add_comm] using hb1.2.2.2
      have hl1h : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < h + 1 ∧ h + 1 < 1 + i * (h + 1) + h) := by intro _ _; omega
      have hl2h : ∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < h + 1 ∧ h + 1 < 1 + i * (h + 1) + h) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        omega
      have hl1Y : ∀ i < 1, ¬ (1 = 2 ∧ 1 + i * (h + 1) < Y ∧ Y < 1 + i * (h + 1) + h) := by intro _ _; omega
      have hl2Y : ∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < Y ∧ Y < 1 + i * (h + 1) + h) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [zero_mul, add_zero]
        omega
      have a1 : c 1 (h + 1) ≠ c 2 (h + 1) := ((hgrid 1 (by omega) (h + 1) (by omega)).2 hl1h).1 (by omega) hl2h
      have a2 : c 1 Y ≠ c 2 Y := ((hgrid 1 (by omega) Y (by omega)).2 hl1Y).1 (by omega) hl2Y
      have a3 : c 2 (h + 1) ≠ c 2 (h + 1 + 1) :=
        ((hgrid 2 (by omega) (h + 1) (by omega)).2 hl2h).2 (by omega) (by simpa [hY] using hl2Y)
      rw [h1h'] at a1
      rw [hb1.2.1] at a2
      rw [← hY] at a3
      exact ⟨a1.symm, a2.symm, a3⟩
    have hdata_mem : data ∈ Wgood := by
      simp only [Wgood, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcap1_ok, hcap2_ok, (runPair_end_iff n wL).mp hhendL, (runPair_end_iff n wR).mp hhendR, ?_⟩
      have hr0 := hrise 0 (by omega)
      simp only [zero_mul, add_zero] at hr0
      simp_rw [step_eq_cstep] at hr0
      have hhor0 :
          (∑ x ∈ Finset.range 2,
            (cstep (c (1 + x) 1) (c (2 + x) 1) - cstep (c (1 + x) (1 + h)) (c (2 + x) (1 + h)))) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.add_zero]
        have hc21 : c 2 1 ≠ 0 := by
          simp only [capPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hcap1_ok
          exact hcap1_ok.2.1
        have hc2h : c 2 (1 + h) ≠ 1 := by
          simp only [capPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hcap2_ok
          simpa [Nat.add_comm] using hcap2_ok.1
        rw [hb1.2.2.1, hb3.2.2.1, hb1.2.2.2, hb3.2.2.2]
        have hz1 := horiz_zero_bot (c 2 1) hc21
        have hz2 := horiz_zero_top (c 2 (1 + h)) hc2h
        linarith
      have hvert0 :
          (∑ j ∈ Finset.range h,
            (cstep (c 3 (1 + j)) (c 3 (1 + j + 1)) - cstep (c 1 (1 + j)) (c 1 (1 + j + 1)))) =
          (∑ j : Fin h, cstep (runPair h wR j.castSucc).2 (runPair h wR j.succ).2) -
          (∑ j : Fin h, cstep (runPair h wL j.castSucc).2 (runPair h wL j.succ).2) := by
        rw [Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrunR j.castSucc, hrunR j.succ]
          simp [Nat.add_assoc]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrunL j.castSucc, hrunL j.succ]
          simp [Nat.add_assoc]
      have hsL := runPair_height_sum h wL
      have hsR := runPair_height_sum h wR
      rw [hhendL] at hsL
      rw [hhendR] at hsR
      have hcs : cstep 1 0 = -1 := by decide
      rw [hcs] at hsL hsR
      change (∑ x ∈ Finset.range 2,
          (cstep (c (1 + x) 1) (c (2 + x) 1) - cstep (c (1 + x) (1 + h)) (c (2 + x) (1 + h)))) +
        (∑ j ∈ Finset.range h,
          (cstep (c 3 (1 + j)) (c 3 (1 + j + 1)) - cstep (c 1 (1 + j)) (c 1 (1 + j + 1)))) =
        6 * (q : ℤ) at hr0
      rw [hhor0, hvert0] at hr0
      linarith
    refine ⟨data, hdata_mem, ?_⟩
    funext x y
    rw [hc_eq x y]
    have hx_cases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by
      have := x.isLt; omega
    have hy_le : y.val ≤ Y := by have := y.isLt; omega
    rcases hx_cases with hx | hx | hx | hx | hx
    · simp only [mkF, hx, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte]; exact hb0.1.symm
      · by_cases hyh : y.val ≤ h + 1
        · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hrunL ⟨y.val - 1, by omega⟩]
          have : 1 + (y.val - 1) = y.val := by omega
          simp [this]
        · have hyY : y.val = Y := by omega
          simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hyY]
          exact hb0.2.1.symm
    · simp only [mkF, hx, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte]; exact hb1.1.symm
      · by_cases hyh : y.val ≤ h + 1
        · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hrunL ⟨y.val - 1, by omega⟩]
          have : 1 + (y.val - 1) = y.val := by omega
          simp [this]
        · have hyY : y.val = Y := by omega
          simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hyY]
          exact hb1.2.1.symm
    · simp only [mkF, hx, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte, data]
      · by_cases hy1 : y.val = 1
        · simp only [hy0, ↓reduceIte]
          rw [hy1]
          simp only [↓reduceIte, data]
        · by_cases hyh : y.val = h + 1
          · simp only [hy0, hy1, ↓reduceIte]
            rw [hyh]
            simp only [↓reduceIte, data]
          · by_cases hyY : y.val = Y
            · simp only [hy0, hy1, hyh, ↓reduceIte]
              rw [hyY]
              simp only [↓reduceIte, data]
            · simp only [hy0, hy1, hyh, hyY, ↓reduceIte]
              have hnot : ¬ (∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < y.val ∧ y.val < 1 + i * (h + 1) + h)) := by
                intro hl
                have := hl 0 (by omega)
                simp only [zero_mul, add_zero] at this
                exact this ⟨trivial, by omega, by omega⟩
              exact ((hgrid 2 (by omega) y.val hy_le).1 hnot).symm
    · simp only [mkF, hx, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte]; exact hb3.1.symm
      · by_cases hyh : y.val ≤ h + 1
        · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hrunR ⟨y.val - 1, by omega⟩]
          have : 1 + (y.val - 1) = y.val := by omega
          simp [this]
        · have hyY : y.val = Y := by omega
          simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hyY]
          exact hb3.2.1.symm
    · simp only [mkF, hx, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte]; exact hb4.1.symm
      · by_cases hyh : y.val ≤ h + 1
        · simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hrunR ⟨y.val - 1, by omega⟩]
          have : 1 + (y.val - 1) = y.val := by omega
          simp [this]
        · have hyY : y.val = Y := by omega
          simp only [hy0, hyh, ↓reduceIte, ↓reduceDIte]
          rw [hyY]
          exact hb4.2.1.symm

lemma trinom_fourier (h : ℕ) (θ : ℝ) :
    ∑ t ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (trinom h t : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) =
      (((1 + 2 * Real.cos θ : ℝ) : ℂ)) ^ h := by
  induction h with
  | zero => simp [trinom]
  | succ h ih =>
    have hcos : Complex.exp ((θ : ℂ) * Complex.I) + 1 + Complex.exp (-((θ : ℂ) * Complex.I)) =
        ((1 + 2 * Real.cos θ : ℝ) : ℂ) := by
      have h1 : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
          2 * Complex.cos (θ : ℂ) := by
        rw [Complex.cos]
        ring
      push_cast
      linear_combination h1
    rw [pow_succ, ← ih, ← hcos]
    have hstep :
        ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trinom (h + 1) t : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) =
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trinom h (t - 1) : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)) +
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trinom h t : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)) +
        (∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trinom h (t + 1) : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)) := by
      simp only [trinom, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hstep]
    have hshift : ∀ c : ℤ, |c| ≤ 1 →
        ∑ t ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trinom h (t - c) : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) =
        (∑ s ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          (trinom h s : ℂ) * Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp ((c : ℂ) * (θ : ℂ) * Complex.I) := by
      intro c hc
      rw [abs_le] at hc
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij_ne_zero (fun s _ _ => s + c) ?_ ?_ ?_ ?_
      · intro s hs _
        simp only [Finset.mem_Icc] at hs ⊢
        omega
      · intro a _ _ b _ _ hab
        omega
      · intro t _ hne
        have ha : trinom h (t - c) ≠ 0 := by
          intro hz
          exact hne (by simp [hz])
        have hle : |t - c| ≤ (h : ℤ) := by
          by_contra hgt
          push_neg at hgt
          exact ha (trinom_eq_zero_of_gt h (t - c) hgt)
        rw [abs_le] at hle
        refine ⟨t - c, ?_, ?_, by ring⟩
        · simp only [Finset.mem_Icc]
          omega
        · intro hz
          apply hne
          have h1 : (trinom h (t - c) : ℂ) *
              (Complex.exp (((t - c : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
               Complex.exp ((c : ℂ) * (θ : ℂ) * Complex.I)) =
              (trinom h (t - c) : ℂ) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
          rw [← h1]
          simpa [mul_assoc] using hz
      · intro s _ _
        have h1 : s + c - c = s := by ring
        rw [h1, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
    have e1 := hshift 1 (by decide)
    have e2 := hshift 0 (by decide)
    have e3 := hshift (-1) (by decide)
    simp only [sub_zero, sub_neg_eq_add, Int.cast_one, Int.cast_zero, Int.cast_neg,
      one_mul, zero_mul, neg_mul, Complex.exp_zero, mul_one] at e1 e2 e3
    rw [e1, e2, e3]
    ring

lemma root_sum_eq (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ s ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hpow : ∀ s : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (M : ℂ)) = r ^ s := by
    intro s
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hdvd : (M : ℤ) ∣ k
  · obtain ⟨q, hq⟩ := hdvd
    have hr1 : r = 1 := by
      dsimp only [r]
      rw [hq]
      push_cast
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : 2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM0]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I q
    have hdvd' : (M : ℤ) ∣ k := ⟨q, hq⟩
    simp [hr1, hdvd']
  · have hrne : r ≠ 1 := by
      intro hr1
      have hre : r.re = 1 := by rw [hr1]; exact Complex.one_re
      have hre2 : r.re = Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
        have hr_eq : r = Complex.exp (((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [r]
          congr 1
          push_cast
          ring
        rw [hr_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre2, Real.cos_eq_one_iff] at hre
      obtain ⟨q, hq⟩ := hre
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hM0] at hq
      have hkeq : (k : ℝ) = (M : ℝ) * (q : ℝ) := by linarith
      have hkz : k = (M : ℤ) * q := by exact_mod_cast hkeq
      exact hdvd ⟨q, hkz⟩
    rw [if_neg hdvd, geom_sum_eq hrne]
    have hrM : r ^ M = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM0]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hrM, sub_self, zero_div]

lemma cos_prod_bound (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    |(1 + 2 * Real.cos θ) * (1 + 2 * Real.cos (θ + 2 * Real.pi * (j : ℝ) / 6))| ≤ 8 := by
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  · let u := Real.cos (θ + Real.pi / 6)
    let v := Real.sin (θ + Real.pi / 6)
    have h1 : Real.cos θ = Real.sqrt 3 / 2 * u + 1 / 2 * v := by
      have e : θ = (θ + Real.pi / 6) - Real.pi / 6 := by ring
      rw [e, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      dsimp only [u, v]
      ring
    have h2 : Real.cos (θ + 2 * Real.pi * ((1 : ℕ) : ℝ) / 6) = Real.sqrt 3 / 2 * u - 1 / 2 * v := by
      have e : θ + 2 * Real.pi * ((1 : ℕ) : ℝ) / 6 = (θ + Real.pi / 6) + Real.pi / 6 := by
        push_cast; ring
      rw [e, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
      dsimp only [u, v]
      ring
    have hsq : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3 : Real.sqrt 3 ≤ 2 := by
      have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hrt3_0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hu : |u| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hu ⊢
    rw [h1, h2]
    have hprod : (1 + 2 * (Real.sqrt 3 / 2 * u + 1 / 2 * v)) *
        (1 + 2 * (Real.sqrt 3 / 2 * u - 1 / 2 * v)) = 4 * u ^ 2 + 2 * Real.sqrt 3 * u := by
      nlinarith
    rw [hprod]
    constructor <;> nlinarith
  · let u := Real.cos (θ + Real.pi / 3)
    let v := Real.sin (θ + Real.pi / 3)
    have h1 : Real.cos θ = 1 / 2 * u + Real.sqrt 3 / 2 * v := by
      have e : θ = (θ + Real.pi / 3) - Real.pi / 3 := by ring
      rw [e, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp only [u, v]
      ring
    have h2 : Real.cos (θ + 2 * Real.pi * ((2 : ℕ) : ℝ) / 6) = 1 / 2 * u - Real.sqrt 3 / 2 * v := by
      have e : θ + 2 * Real.pi * ((2 : ℕ) : ℝ) / 6 = (θ + Real.pi / 3) + Real.pi / 3 := by
        push_cast; ring
      rw [e, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp only [u, v]
      ring
    have hsq : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu : |u| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hu ⊢
    rw [h1, h2]
    have hprod : (1 + 2 * (1 / 2 * u + Real.sqrt 3 / 2 * v)) *
        (1 + 2 * (1 / 2 * u - Real.sqrt 3 / 2 * v)) = 4 * u ^ 2 + 2 * u - 2 := by
      nlinarith
    rw [hprod]
    constructor <;> nlinarith
  · have h2 : Real.cos (θ + 2 * Real.pi * ((3 : ℕ) : ℝ) / 6) = -Real.cos θ := by
      have e : θ + 2 * Real.pi * ((3 : ℕ) : ℝ) / 6 = θ + Real.pi := by push_cast; ring
      rw [e, Real.cos_add_pi]
    rw [h2]
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith
  · let u := Real.cos (θ - Real.pi / 3)
    let v := Real.sin (θ - Real.pi / 3)
    have h1 : Real.cos θ = 1 / 2 * u - Real.sqrt 3 / 2 * v := by
      have e : θ = (θ - Real.pi / 3) + Real.pi / 3 := by ring
      rw [e, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp only [u, v]
      ring
    have h2 : Real.cos (θ + 2 * Real.pi * ((4 : ℕ) : ℝ) / 6) = 1 / 2 * u + Real.sqrt 3 / 2 * v := by
      have e : θ + 2 * Real.pi * ((4 : ℕ) : ℝ) / 6 = ((θ - Real.pi / 3) - Real.pi / 3) + 2 * Real.pi := by
        push_cast; ring
      rw [e, Real.cos_add_two_pi, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp only [u, v]
      ring
    have hsq : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu : |u| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hu ⊢
    rw [h1, h2]
    have hprod : (1 + 2 * (1 / 2 * u - Real.sqrt 3 / 2 * v)) *
        (1 + 2 * (1 / 2 * u + Real.sqrt 3 / 2 * v)) = 4 * u ^ 2 + 2 * u - 2 := by
      nlinarith
    rw [hprod]
    constructor <;> nlinarith
  · let u := Real.cos (θ - Real.pi / 6)
    let v := Real.sin (θ - Real.pi / 6)
    have h1 : Real.cos θ = Real.sqrt 3 / 2 * u - 1 / 2 * v := by
      have e : θ = (θ - Real.pi / 6) + Real.pi / 6 := by ring
      rw [e, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
      dsimp only [u, v]
      ring
    have h2 : Real.cos (θ + 2 * Real.pi * ((5 : ℕ) : ℝ) / 6) = Real.sqrt 3 / 2 * u + 1 / 2 * v := by
      have e : θ + 2 * Real.pi * ((5 : ℕ) : ℝ) / 6 = ((θ - Real.pi / 6) - Real.pi / 6) + 2 * Real.pi := by
        push_cast; ring
      rw [e, Real.cos_add_two_pi, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      dsimp only [u, v]
      ring
    have hsq : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3 : Real.sqrt 3 ≤ 2 := by
      have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hrt3_0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hu : |u| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hu ⊢
    rw [h1, h2]
    have hprod : (1 + 2 * (Real.sqrt 3 / 2 * u - 1 / 2 * v)) *
        (1 + 2 * (Real.sqrt 3 / 2 * u + 1 / 2 * v)) = 4 * u ^ 2 + 2 * Real.sqrt 3 * u := by
      nlinarith
    rw [hprod]
    constructor <;> nlinarith

lemma Jcore_approx_trinom (n d : ℕ) :
    |(Jcore n d : ℝ) - (trinom (6 * n) (6 * (d : ℤ)) : ℝ) / 6| ≤ (8 : ℝ) ^ (3 * n) := by
  let r : ℤ := if n % 2 = 1 then 0 else 3
  let M : ℕ := 6 * n + 6 * d + 1
  have hMpos : 0 < M := by omega
  let h : ℕ := 3 * n
  let I : Finset ℤ := Finset.Icc (-(h : ℤ)) (h : ℤ)
  have hJ_sum : (Jcore n d : ℂ) =
      ∑ t ∈ I, if (6 : ℤ) ∣ (t - r) then
        (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) else 0 := by
    unfold Jcore sliceA
    push_cast
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun t _ _ => (t - r) / 6) ?_ ?_ ?_ ?_
    · intro t ht _
      simp only [I, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      dsimp only [r] at ht ⊢
      split_ifs at ht ⊢ <;> omega
    · intro a ha _ b hb _ hab
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨qa, hqa⟩ := ha.2
      obtain ⟨qb, hqb⟩ := hb.2
      omega
    · intro m hm hne
      have h1 : trinom h (6 * m + r) ≠ 0 := by
        intro hz
        dsimp only [h, r] at hz
        simp [hz] at hne
      have hle : |6 * m + r| ≤ (h : ℤ) := by
        by_contra hgt
        push_neg at hgt
        exact h1 (trinom_eq_zero_of_gt h (6 * m + r) hgt)
      rw [abs_le] at hle
      refine ⟨6 * m + r, ?_, ?_, by omega⟩
      · simp only [I, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hle, ⟨m, by ring⟩⟩
      · have heq : 6 * m + r + 6 * (d : ℤ) = 6 * (m + (d : ℤ)) + r := by ring
        rwa [heq]
    · intro t ht _
      simp only [Finset.mem_filter] at ht
      obtain ⟨q, hq⟩ := ht.2
      have h1 : 6 * ((t - r) / 6) + r = t := by omega
      have h2 : 6 * ((t - r) / 6 + (d : ℤ)) + r = t + 6 * (d : ℤ) := by omega
      rw [h1, h2]
  have hT_sum : (trinom (6 * n) (6 * (d : ℤ)) : ℂ) =
      ∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) := by
    have ha := trinom_add h h (6 * (d : ℤ))
    have h6n : h + h = 6 * n := by omega
    rw [h6n] at ha
    rw [ha]
    push_cast
    refine Finset.sum_bij (fun s _ => -s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [I, Finset.mem_Icc] at hs ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro t ht
      refine ⟨-t, ?_, by ring⟩
      simp only [I, Finset.mem_Icc] at ht ⊢
      omega
    · intro s _
      rw [trinom_neg]
      have : 6 * (d : ℤ) - s = -s + 6 * (d : ℤ) := by ring
      rw [this]
  have hterm_fourier : ∀ j : ℕ,
      (M : ℂ) * (∑ t ∈ I,
        (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6)) =
      ∑ s ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ)) *
        ((((1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6)) *
           (1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ))) : ℝ) : ℂ)) ^ h := by
    intro j
    have hprod_eq : ∀ s : ℕ,
        ((((1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6)) *
           (1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ))) : ℝ) : ℂ)) ^ h =
        (∑ t₁ ∈ I, (trinom h t₁ : ℂ) *
          Complex.exp ((t₁ : ℂ) * ((2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6 : ℝ) : ℂ) * Complex.I)) *
        (∑ t₂ ∈ I, (trinom h t₂ : ℂ) *
          Complex.exp ((t₂ : ℂ) * ((-(2 * Real.pi * (s : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
      intro s
      rw [trinom_fourier, trinom_fourier, Real.cos_neg, ← mul_pow]
      push_cast
      rfl
    simp_rw [hprod_eq]
    have hexp :
        ∑ s ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ)) *
          ((∑ t₁ ∈ I, (trinom h t₁ : ℂ) *
            Complex.exp ((t₁ : ℂ) * ((2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6 : ℝ) : ℂ) * Complex.I)) *
          (∑ t₂ ∈ I, (trinom h t₂ : ℂ) *
            Complex.exp ((t₂ : ℂ) * ((-(2 * Real.pi * (s : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I))) =
        ∑ t₁ ∈ I, ∑ t₂ ∈ I,
          (trinom h t₁ : ℂ) * (trinom h t₂ : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t₁ : ℂ) / 6) *
          (∑ s ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((t₁ - t₂ + 6 * (d : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
      simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      have he :
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ)) *
          (Complex.exp ((t₁ : ℂ) * ((2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6 : ℝ) : ℂ) * Complex.I) *
           Complex.exp ((t₂ : ℂ) * ((-(2 * Real.pi * (s : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t₁ : ℂ) / 6) *
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((t₁ - t₂ + 6 * (d : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (trinom h t₁ : ℂ) * (trinom h t₂ : ℂ) * he
    rw [hexp]
    simp_rw [root_sum_eq M hMpos]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    simp only [I, Finset.mem_Icc] at ht₁
    have hinner :
        ∑ t₂ ∈ I,
          (trinom h t₁ : ℂ) * (trinom h t₂ : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t₁ : ℂ) / 6) *
          (if (M : ℤ) ∣ (t₁ - t₂ + 6 * (d : ℤ)) then (M : ℂ) else 0) =
        (M : ℂ) * ((trinom h t₁ : ℂ) * (trinom h (t₁ + 6 * (d : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t₁ : ℂ) / 6)) := by
      have hdvd_iff : ∀ t₂ ∈ I, ((M : ℤ) ∣ (t₁ - t₂ + 6 * (d : ℤ))) ↔ t₂ = t₁ + 6 * (d : ℤ) := by
        intro t₂ ht₂
        simp only [I, Finset.mem_Icc] at ht₂
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hne
            have hq1 : 1 ≤ |q| := by
              rcases le_or_gt 0 q with hqp | hqn
              · rw [abs_of_nonneg hqp]; omega
              · rw [abs_of_neg hqn]; omega
            have hmul : (M : ℤ) ≤ |(M : ℤ) * q| := by
              rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ M)]
              nlinarith
            rw [← hq] at hmul
            have hle : |t₁ - t₂ + 6 * (d : ℤ)| ≤ 6 * (n : ℤ) + 6 * (d : ℤ) := by
              rw [abs_le]; omega
            omega
          subst hq0
          omega
        · intro he
          rw [he]
          exact ⟨0, by ring⟩
      by_cases hmem : t₁ + 6 * (d : ℤ) ∈ I
      · rw [Finset.sum_eq_single (t₁ + 6 * (d : ℤ))]
        · have : (M : ℤ) ∣ (t₁ - (t₁ + 6 * (d : ℤ)) + 6 * (d : ℤ)) := ⟨0, by ring⟩
          simp only [this, ↓reduceIte]
          ring
        · intro t₂ ht₂ hne
          have hnd : ¬ ((M : ℤ) ∣ (t₁ - t₂ + 6 * (d : ℤ))) := by
            rw [hdvd_iff t₂ ht₂]; exact hne
          simp [hnd]
        · intro hbad; exact (hbad hmem).elim
      · have hzero : trinom h (t₁ + 6 * (d : ℤ)) = 0 := by
          apply trinom_eq_zero_of_gt
          simp only [I, Finset.mem_Icc] at hmem
          by_cases h0 : 0 ≤ t₁ + 6 * (d : ℤ)
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg (by omega)]; omega
        rw [hzero]
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        apply Finset.sum_eq_zero
        intro t₂ ht₂
        have hnd : ¬ ((M : ℤ) ∣ (t₁ - t₂ + 6 * (d : ℤ))) := by
          rw [hdvd_iff t₂ ht₂]
          intro he
          exact hmem (he ▸ ht₂)
        simp [hnd]
    exact hinner.symm
  have h6J : (6 : ℂ) * (Jcore n d : ℂ) =
      ∑ j ∈ Finset.range 6,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
        (∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6)) := by
    rw [hJ_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfac :
        ∑ j ∈ Finset.range 6,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
          ((trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6)) =
        (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
        ∑ j ∈ Finset.range 6,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((t - r : ℤ) : ℂ) / (6 : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he :
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((t - r : ℤ) : ℂ) / (6 : ℕ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) * he
    rw [hfac, root_sum_eq 6 (by omega) (t - r)]
    norm_cast
    split_ifs <;> ring
  have hsplit : (6 : ℂ) * (Jcore n d : ℂ) - (trinom (6 * n) (6 * (d : ℤ)) : ℂ) =
      ∑ j ∈ Finset.Icc (1 : ℕ) 5,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
        (∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6)) := by
    rw [h6J, hT_sum]
    have hr6 : Finset.range 6 = insert 0 (Finset.Icc (1 : ℕ) 5) := by decide
    rw [hr6, Finset.sum_insert (by decide)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      one_mul, mul_one, add_sub_cancel_left]
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm_bd : ∀ j ∈ Finset.Icc (1 : ℕ) 5,
      ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
        (∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6))‖ ≤ (8 : ℝ) ^ h := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6)‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6 =
          ((2 * Real.pi * (j : ℝ) * (-r : ℝ) / 6 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp1, one_mul]
    have hmul := hterm_fourier j
    have hnormM : ‖(M : ℂ) * (∑ t ∈ I,
        (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6))‖ ≤ (M : ℝ) * (8 : ℝ) ^ h := by
      rw [hmul]
      calc
        ‖∑ s ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ)) *
            ((((1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6)) *
               (1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ))) : ℝ) : ℂ)) ^ h‖
            ≤ ∑ s ∈ Finset.range M,
                ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ)) *
                ((((1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ) + 2 * Real.pi * (j : ℝ) / 6)) *
                   (1 + 2 * Real.cos (2 * Real.pi * (s : ℝ) / (M : ℝ))) : ℝ) : ℂ)) ^ h‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range M, (8 : ℝ) ^ h := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [norm_mul, norm_pow]
              have he1 : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ))‖ = 1 := by
                have : 2 * Real.pi * Complex.I * (s : ℂ) * (6 * (d : ℤ) : ℂ) / (M : ℂ) =
                    ((2 * Real.pi * (s : ℝ) * (6 * (d : ℝ)) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [he1, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hcb := cos_prod_bound (2 * Real.pi * (s : ℝ) / (M : ℝ)) j hj.1 hj.2
              rw [mul_comm] at hcb
              exact pow_le_pow_left₀ (abs_nonneg _) hcb h
        _ = (M : ℝ) * (8 : ℝ) ^ h := by simp
    rw [norm_mul, Complex.norm_natCast] at hnormM
    exact le_of_mul_le_mul_left hnormM hMposR
  have hnorm6 : ‖(6 : ℂ) * (Jcore n d : ℂ) - (trinom (6 * n) (6 * (d : ℤ)) : ℂ)‖ ≤ 5 * (8 : ℝ) ^ h := by
    rw [hsplit]
    calc
      ‖∑ j ∈ Finset.Icc (1 : ℕ) 5,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
          (∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6))‖
          ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 5,
              ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-r : ℂ) / 6) *
              (∑ t ∈ I, (trinom h t : ℂ) * (trinom h (t + 6 * (d : ℤ)) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / 6))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) 5, (8 : ℝ) ^ h := Finset.sum_le_sum hterm_bd
      _ = 5 * (8 : ℝ) ^ h := by norm_num
  have hcast_eq : (6 : ℂ) * (Jcore n d : ℂ) - (trinom (6 * n) (6 * (d : ℤ)) : ℂ) =
      (((6 : ℝ) * (Jcore n d : ℝ) - (trinom (6 * n) (6 * (d : ℤ)) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm6
  have hpow0 : (0 : ℝ) ≤ (8 : ℝ) ^ h := by positivity
  rw [abs_le] at hnorm6 ⊢
  constructor <;> linarith

lemma trinom_telescoping (N j : ℕ) :
    ((N : ℝ) + 1) * ((trinom N 0 : ℝ) - (trinom N (2 * (j : ℤ)) : ℝ)) =
    ∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1) * (trinom (N + 1) (2 * (i : ℤ) + 1) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hd := trinom_deriv N (2 * (j : ℤ) + 1)
    have h1 : 2 * (j : ℤ) + 1 - 1 = 2 * (j : ℤ) := by ring
    have h2 : 2 * (j : ℤ) + 1 + 1 = 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2] at hd
    have hdR : (2 * (j : ℝ) + 1) * (trinom (N + 1) (2 * (j : ℤ) + 1) : ℝ) =
        ((N : ℝ) + 1) * ((trinom N (2 * (j : ℤ)) : ℝ) - (trinom N (2 * ((j + 1 : ℕ) : ℤ)) : ℝ)) := by
      exact_mod_cast hd
    linarith

lemma trinom_diff_le (N j : ℕ) :
    (trinom N 0 : ℝ) - (trinom N (2 * (j : ℤ)) : ℝ) ≤
    (3 * ((j : ℝ) ^ 2) / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) := by
  have hodd : ∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1) = (j : ℝ) ^ 2 := by
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Finset.sum_range_succ, ihj]
      push_cast
      ring
  have htel := trinom_telescoping N j
  have hle_sum :
      ∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1) * (trinom (N + 1) (2 * (i : ℤ) + 1) : ℝ) ≤
      ∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1) * (3 * (trinom N 0 : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hrec : trinom (N + 1) (2 * (i : ℤ) + 1) =
        trinom N (2 * (i : ℤ)) + trinom N (2 * (i : ℤ) + 1) + trinom N (2 * (i : ℤ) + 2) := by
      simp [trinom, add_assoc]
    have c1 := trinom_le_center N (2 * (i : ℤ))
    have c2 := trinom_le_center N (2 * (i : ℤ) + 1)
    have c3 := trinom_le_center N (2 * (i : ℤ) + 2)
    have : trinom (N + 1) (2 * (i : ℤ) + 1) ≤ 3 * trinom N 0 := by omega
    exact_mod_cast this
  have hsum_eq : ∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1) * (3 * (trinom N 0 : ℝ)) =
      3 * ((j : ℝ) ^ 2) * (trinom N 0 : ℝ) := by
    rw [← Finset.sum_mul, hodd]
    ring
  rw [hsum_eq] at hle_sum
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
  linarith

lemma trinom_center_lower (N : ℕ) :
    (3 : ℝ) ^ N ≤ (2 * (N : ℝ) + 1) * (trinom N 0 : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), trinom N t ≤
      ∑ _t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), trinom N 0 :=
    Finset.sum_le_sum fun t _ => trinom_le_center N t
  rw [trinom_sum] at hsum
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [Finset.sum_const, hcard, smul_eq_mul] at hsum
  exact_mod_cast hsum

lemma tendsto_trinom_ratio (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - (trinom (6 * (k + 1)) (6 * (d : ℤ)) : ℝ) /
        (trinom (6 * (k + 1)) 0 : ℝ)))
      Filter.atTop (nhds (9 * (d : ℝ) ^ 2 / 2)) := by
  let lo : ℕ → ℝ := fun k =>
    let n : ℝ := ((k + 1 : ℕ) : ℝ)
    (27 * (d : ℝ) ^ 2 * n / (6 * n + 1)) * (1 - 27 * (d : ℝ) ^ 2 / (6 * n + 1))
  let hi : ℕ → ℝ := fun k =>
    let n : ℝ := ((k + 1 : ℕ) : ℝ)
    27 * (d : ℝ) ^ 2 * n / (6 * n + 1)
  have hinv_nat : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by push_cast; rfl
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds (9 * (d : ℝ) ^ 2 / 2)) := by
    have hrew : ∀ k : ℕ, hi k =
        27 * (d : ℝ) ^ 2 / (6 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro k
      dsimp only [hi]
      have hn0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hden : Filter.Tendsto (fun k : ℕ => 6 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (6 + 0)) :=
      tendsto_const_nhds.add hinv_nat
    have hdiv := (tendsto_const_nhds (x := 27 * (d : ℝ) ^ 2)).div hden (by norm_num : (6 + 0 : ℝ) ≠ 0)
    have heq : 27 * (d : ℝ) ^ 2 / (6 + 0) = 9 * (d : ℝ) ^ 2 / 2 := by ring
    rw [heq] at hdiv
    exact hdiv.congr fun k => (hrew k).symm
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds (9 * (d : ℝ) ^ 2 / 2)) := by
    have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (6 * ((k + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) hinv_nat
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hfac : Filter.Tendsto
        (fun k : ℕ => 1 - 27 * (d : ℝ) ^ 2 * ((1 : ℝ) / (6 * ((k + 1 : ℕ) : ℝ) + 1)))
        Filter.atTop (nhds (1 - 27 * (d : ℝ) ^ 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hprod := hhi_lim.mul hfac
    have heq : 9 * (d : ℝ) ^ 2 / 2 * (1 - 27 * (d : ℝ) ^ 2 * 0) = 9 * (d : ℝ) ^ 2 / 2 := by ring
    rw [heq] at hprod
    refine hprod.congr fun k => ?_
    dsimp only [lo, hi]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim ?_ ?_
  · intro k
    let N := 6 * (k + 1)
    have hT0 : (0 : ℝ) < (trinom N 0 : ℝ) := Nat.cast_pos.mpr (trinom_pos_of_le N 0 (by simp))
    have htel := trinom_telescoping N (3 * d)
    have h6d : (2 * ((3 * d : ℕ) : ℤ)) = 6 * (d : ℤ) := by push_cast; ring
    rw [h6d] at htel
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlow_term : ∀ i ∈ Finset.range (3 * d),
        3 * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) ≤
        (trinom (N + 1) (2 * (i : ℤ) + 1) : ℝ) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hrec : trinom (N + 1) (2 * (i : ℤ) + 1) =
          trinom N (2 * (i : ℤ)) + trinom N (2 * (i : ℤ) + 1) + trinom N (2 * (i : ℤ) + 2) := by
        simp [trinom, add_assoc]
      have hdiff := trinom_diff_le N (3 * d)
      have h6d' : (2 * ((3 * d : ℕ) : ℤ)) = 6 * (d : ℤ) := by push_cast; ring
      have h9 : 3 * (((3 * d : ℕ) : ℝ) ^ 2) = 27 * (d : ℝ) ^ 2 := by push_cast; ring
      rw [h6d', h9] at hdiff
      have hbound : (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) ≤
          (trinom N (6 * (d : ℤ)) : ℝ) := by linarith
      have a1 : trinom N (6 * (d : ℤ)) ≤ trinom N (2 * (i : ℤ)) :=
        trinom_anti_nonneg N (by omega) (by omega)
      have a2 : trinom N (6 * (d : ℤ)) ≤ trinom N (2 * (i : ℤ) + 1) :=
        trinom_anti_nonneg N (by omega) (by omega)
      have a3 : trinom N (6 * (d : ℤ)) ≤ trinom N (2 * (i : ℤ) + 2) :=
        trinom_anti_nonneg N (by omega) (by omega)
      have h3le : 3 * (trinom N (6 * (d : ℤ)) : ℝ) ≤ (trinom (N + 1) (2 * (i : ℤ) + 1) : ℝ) := by
        rw [hrec]
        have : 3 * trinom N (6 * (d : ℤ)) ≤
            trinom N (2 * (i : ℤ)) + trinom N (2 * (i : ℤ) + 1) + trinom N (2 * (i : ℤ) + 2) := by
          omega
        exact_mod_cast this
      linarith
    have hsum_low :
        ∑ i ∈ Finset.range (3 * d),
          (2 * (i : ℝ) + 1) * (3 * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ)) ≤
        ∑ i ∈ Finset.range (3 * d), (2 * (i : ℝ) + 1) * (trinom (N + 1) (2 * (i : ℤ) + 1) : ℝ) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlow_term i hi) (by positivity)
    have hodd : ∑ i ∈ Finset.range (3 * d), (2 * (i : ℝ) + 1) = ((3 * d : ℕ) : ℝ) ^ 2 := by
      clear hsum_low hlow_term htel
      induction (3 * d) with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        push_cast; ring
    rw [← Finset.sum_mul, hodd] at hsum_low
    have h27 : ((3 * d : ℕ) : ℝ) ^ 2 * 3 = 27 * (d : ℝ) ^ 2 := by push_cast; ring
    have hNcast : (N : ℝ) = 6 * ((k + 1 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
    have hdiff_lo :
        (27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) ≤
        (trinom N 0 : ℝ) - (trinom N (6 * (d : ℤ)) : ℝ) := by
      have : 27 * (d : ℝ) ^ 2 * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) ≤
          ((N : ℝ) + 1) * ((trinom N 0 : ℝ) - (trinom N (6 * (d : ℤ)) : ℝ)) := by
        linarith [hsum_low, htel, show ((3 * d : ℕ) : ℝ) ^ 2 *
          (3 * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ)) =
          27 * (d : ℝ) ^ 2 * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) by
            linear_combination (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (trinom N 0 : ℝ) * h27]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN1]
      linarith
    have hdiv_lo :
        (27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) * (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) ≤
        1 - (trinom N (6 * (d : ℤ)) : ℝ) / (trinom N 0 : ℝ) := by
      have h1 : 1 - (trinom N (6 * (d : ℤ)) : ℝ) / (trinom N 0 : ℝ) =
          ((trinom N 0 : ℝ) - (trinom N (6 * (d : ℤ)) : ℝ)) / (trinom N 0 : ℝ) := by
        field_simp [ne_of_gt hT0]
      rw [h1, le_div_iff₀ hT0]
      exact hdiff_lo
    have hmul := mul_le_mul_of_nonneg_left hdiv_lo (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    dsimp only [lo]
    rw [← hNcast]
    have hlhs : 27 * (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) *
        (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) =
        ((k + 1 : ℕ) : ℝ) * ((27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) *
        (1 - 27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1))) := by ring
    rw [hlhs]
    exact hmul
  · intro k
    let N := 6 * (k + 1)
    have hT0 : (0 : ℝ) < (trinom N 0 : ℝ) := Nat.cast_pos.mpr (trinom_pos_of_le N 0 (by simp))
    have hdiff := trinom_diff_le N (3 * d)
    have h6d' : (2 * ((3 * d : ℕ) : ℤ)) = 6 * (d : ℤ) := by push_cast; ring
    have h9 : 3 * (((3 * d : ℕ) : ℝ) ^ 2) = 27 * (d : ℝ) ^ 2 := by push_cast; ring
    rw [h6d', h9] at hdiff
    have hdiv_hi :
        1 - (trinom N (6 * (d : ℤ)) : ℝ) / (trinom N 0 : ℝ) ≤
        27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1) := by
      have h1 : 1 - (trinom N (6 * (d : ℤ)) : ℝ) / (trinom N 0 : ℝ) =
          ((trinom N 0 : ℝ) - (trinom N (6 * (d : ℤ)) : ℝ)) / (trinom N 0 : ℝ) := by
        field_simp [ne_of_gt hT0]
      rw [h1, div_le_iff₀ hT0]
      exact hdiff
    have hmul := mul_le_mul_of_nonneg_left hdiv_hi (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    dsimp only [hi]
    have hNcast : (N : ℝ) = 6 * ((k + 1 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
    rw [← hNcast]
    have hrhs : ((k + 1 : ℕ) : ℝ) * (27 * (d : ℝ) ^ 2 / ((N : ℝ) + 1)) =
        27 * (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := by ring
    rwa [hrhs] at hmul

lemma tendsto_poly_geom :
    Filter.Tendsto
      (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2) * ((8 : ℝ) / 9) ^ (3 * (k + 1)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) * ((8 : ℝ) / 9) ^ n)
      Filter.atTop (nhds 0) := by
    have hlt : |(8 : ℝ) / 9| < 1 := by norm_num
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hlt
    exact h0
  have hcomp : Filter.Tendsto (fun k : ℕ => ((3 * (k + 1) : ℕ) : ℝ) ^ 2 * ((8 : ℝ) / 9) ^ (3 * (k + 1)))
      Filter.atTop (nhds 0) :=
    h1.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 3 * (k + 1)) Filter.tendsto_id)
  have hscaled := (tendsto_const_nhds (x := (1 : ℝ) / 9)).mul hcomp
  rw [mul_zero] at hscaled
  refine hscaled.congr fun k => ?_
  push_cast
  ring

lemma tendsto_Jcore_ratio (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - (Jcore (k + 1) d : ℝ) / (Jcore (k + 1) 0 : ℝ)))
      Filter.atTop (nhds (9 * (d : ℝ) ^ 2 / 2)) := by
  let mainF : ℕ → ℝ := fun k =>
    ((k + 1 : ℕ) : ℝ) * (1 - (trinom (6 * (k + 1)) (6 * (d : ℤ)) : ℝ) /
      (trinom (6 * (k + 1)) 0 : ℝ))
  let errF : ℕ → ℝ := fun k =>
    ((k + 1 : ℕ) : ℝ) * (1 - (Jcore (k + 1) d : ℝ) / (Jcore (k + 1) 0 : ℝ)) - mainF k
  have hmain := tendsto_trinom_ratio d
  have herr_zero : Filter.Tendsto errF Filter.atTop (nhds 0) := by
    have hpg : Filter.Tendsto
        (fun k : ℕ => 312 * (((k + 1 : ℕ) : ℝ) ^ 2) * ((8 : ℝ) / 9) ^ (3 * (k + 1)))
        Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (312 : ℝ))).mul tendsto_poly_geom
      rw [mul_zero] at this
      exact this.congr fun k => by ring
    have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
        12 * (12 * ((k + 1 : ℕ) : ℝ) + 1) * ((8 : ℝ) / 9) ^ (3 * (k + 1)) ≤ 1 := by
      have hlim : Filter.Tendsto
          (fun k : ℕ => 156 * (((k + 1 : ℕ) : ℝ) ^ 2) * ((8 : ℝ) / 9) ^ (3 * (k + 1)))
          Filter.atTop (nhds 0) := by
        have := (tendsto_const_nhds (x := (156 : ℝ))).mul tendsto_poly_geom
        rw [mul_zero] at this
        exact this.congr fun k => by ring
      have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      refine hev.mono fun k hk => ?_
      have hn1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : 1 ≤ k + 1 := by omega
        exact_mod_cast this
      have hpoly : 12 * (12 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 156 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith
      have hpow0 : (0 : ℝ) ≤ ((8 : ℝ) / 9) ^ (3 * (k + 1)) := by positivity
      nlinarith
    refine squeeze_zero_norm' ?_ hpg
    refine hsmall.mono fun k hk => ?_
    let n := k + 1
    let A0 : ℝ := (trinom (6 * n) 0 : ℝ) / 6
    let Ad : ℝ := (trinom (6 * n) (6 * (d : ℤ)) : ℝ) / 6
    let J0 : ℝ := (Jcore n 0 : ℝ)
    let Jd : ℝ := (Jcore n d : ℝ)
    have hT0_pos : (0 : ℝ) < (trinom (6 * n) 0 : ℝ) :=
      Nat.cast_pos.mpr (trinom_pos_of_le (6 * n) 0 (by simp))
    have hA0_pos : 0 < A0 := by dsimp only [A0]; linarith
    have hJ0_pos : 0 < J0 := Nat.cast_pos.mpr (Jcore_pos n (by omega))
    have hAd_nonneg : 0 ≤ Ad := by dsimp only [Ad]; positivity
    have hAd_le : Ad ≤ A0 := by
      dsimp only [Ad, A0]
      have : (trinom (6 * n) (6 * (d : ℤ)) : ℝ) ≤ (trinom (6 * n) 0 : ℝ) :=
        Nat.cast_le.mpr (trinom_le_center (6 * n) (6 * (d : ℤ)))
      linarith
    have he0 : |J0 - A0| ≤ (8 : ℝ) ^ (3 * n) := Jcore_approx_trinom n 0
    have hed : |Jd - Ad| ≤ (8 : ℝ) ^ (3 * n) := Jcore_approx_trinom n d
    have hlowT := trinom_center_lower (6 * n)
    have h9pow : (3 : ℝ) ^ (6 * n) = (9 : ℝ) ^ (3 * n) := by
      rw [show 6 * n = 2 * (3 * n) by omega, pow_mul]
      norm_num
    rw [h9pow] at hlowT
    have h2N : 2 * ((6 * n : ℕ) : ℝ) + 1 = 12 * (n : ℝ) + 1 := by push_cast; ring
    rw [h2N] at hlowT
    have hA0_low : (9 : ℝ) ^ (3 * n) ≤ 6 * (12 * (n : ℝ) + 1) * A0 := by
      dsimp only [A0]; linarith
    have h8_le_half : (8 : ℝ) ^ (3 * n) ≤ A0 / 2 := by
      have h9pos : (0 : ℝ) < (9 : ℝ) ^ (3 * n) := by positivity
      have hmul : 12 * (12 * (n : ℝ) + 1) * (8 : ℝ) ^ (3 * n) ≤ (9 : ℝ) ^ (3 * n) := by
        have hdiv : ((8 : ℝ) / 9) ^ (3 * n) = (8 : ℝ) ^ (3 * n) / (9 : ℝ) ^ (3 * n) := by
          rw [div_pow]
        rw [hdiv] at hk
        have := mul_le_mul_of_nonneg_right hk (le_of_lt h9pos)
        field_simp [ne_of_gt h9pos] at this
        linarith
      have h12pos : (0 : ℝ) < 12 * (n : ℝ) + 1 := by positivity
      nlinarith
    have hJ0_low : A0 / 2 ≤ J0 := by
      rw [abs_le] at he0
      linarith
    have hJ0_lb : (9 : ℝ) ^ (3 * n) ≤ 12 * (12 * (n : ℝ) + 1) * J0 := by nlinarith
    have hdiff_id : errF k = (n : ℝ) * ((Ad * (J0 - A0) + A0 * (Ad - Jd)) / (A0 * J0)) := by
      have hA0ne : A0 ≠ 0 := ne_of_gt hA0_pos
      have hJ0ne : J0 ≠ 0 := ne_of_gt hJ0_pos
      have hratio : Ad / A0 = (trinom (6 * n) (6 * (d : ℤ)) : ℝ) / (trinom (6 * n) 0 : ℝ) := by
        dsimp only [Ad, A0]
        rw [div_div_div_cancel_right₀ (by norm_num : (6 : ℝ) ≠ 0)]
      have herr : errF k = (n : ℝ) * (1 - Jd / J0) - (n : ℝ) * (1 - Ad / A0) := by
        rw [hratio]
      rw [herr]
      field_simp [hA0ne, hJ0ne]
      ring
    rw [Real.norm_eq_abs, hdiff_id, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)),
      abs_div, abs_of_pos (mul_pos hA0_pos hJ0_pos)]
    have hnum_le : |Ad * (J0 - A0) + A0 * (Ad - Jd)| ≤ 2 * A0 * (8 : ℝ) ^ (3 * n) := by
      calc
        |Ad * (J0 - A0) + A0 * (Ad - Jd)|
            ≤ |Ad * (J0 - A0)| + |A0 * (Ad - Jd)| := abs_add_le _ _
        _ = Ad * |J0 - A0| + A0 * |Jd - Ad| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hAd_nonneg, abs_of_pos hA0_pos, abs_sub_comm Ad Jd]
        _ ≤ A0 * (8 : ℝ) ^ (3 * n) + A0 * (8 : ℝ) ^ (3 * n) := by
              have h1 := mul_le_mul hAd_le he0 (abs_nonneg _) (le_of_lt hA0_pos)
              have h2 := mul_le_mul_of_nonneg_left hed (le_of_lt hA0_pos)
              linarith
        _ = 2 * A0 * (8 : ℝ) ^ (3 * n) := by ring
    have hfrac_le : |Ad * (J0 - A0) + A0 * (Ad - Jd)| / (A0 * J0) ≤
        24 * (12 * (n : ℝ) + 1) * ((8 : ℝ) / 9) ^ (3 * n) := by
      have h1 : |Ad * (J0 - A0) + A0 * (Ad - Jd)| / (A0 * J0) ≤ 2 * (8 : ℝ) ^ (3 * n) / J0 := by
        rw [div_le_div_iff₀ (mul_pos hA0_pos hJ0_pos) hJ0_pos]
        nlinarith
      have h2 : 2 * (8 : ℝ) ^ (3 * n) / J0 ≤
          24 * (12 * (n : ℝ) + 1) * ((8 : ℝ) / 9) ^ (3 * n) := by
        rw [div_pow, div_le_iff₀ hJ0_pos]
        have h9pos : (0 : ℝ) < (9 : ℝ) ^ (3 * n) := by positivity
        have hmul_eq : (9 : ℝ) ^ (3 * n) * (24 * (12 * (n : ℝ) + 1) * ((8 : ℝ) ^ (3 * n) / (9 : ℝ) ^ (3 * n)) * J0) =
            2 * (8 : ℝ) ^ (3 * n) * (12 * (12 * (n : ℝ) + 1) * J0) := by
          field_simp [ne_of_gt h9pos]
          ring
        have hle_mul : (9 : ℝ) ^ (3 * n) * (2 * (8 : ℝ) ^ (3 * n)) ≤
            (9 : ℝ) ^ (3 * n) * (24 * (12 * (n : ℝ) + 1) * ((8 : ℝ) ^ (3 * n) / (9 : ℝ) ^ (3 * n)) * J0) := by
          rw [hmul_eq]
          have := mul_le_mul_of_nonneg_left hJ0_lb (by positivity : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (3 * n))
          linarith
        exact le_of_mul_le_mul_left hle_mul h9pos
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hpoly : (n : ℝ) * (24 * (12 * (n : ℝ) + 1)) ≤ 312 * ((n : ℝ) ^ 2) := by nlinarith
    calc
      (n : ℝ) * (|Ad * (J0 - A0) + A0 * (Ad - Jd)| / (A0 * J0))
          ≤ (n : ℝ) * (24 * (12 * (n : ℝ) + 1) * ((8 : ℝ) / 9) ^ (3 * n)) :=
            mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = ((n : ℝ) * (24 * (12 * (n : ℝ) + 1))) * ((8 : ℝ) / 9) ^ (3 * n) := by ring
      _ ≤ 312 * ((n : ℝ) ^ 2) * ((8 : ℝ) / 9) ^ (3 * n) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hsum := hmain.add herr_zero
  rw [add_zero] at hsum
  refine hsum.congr fun k => ?_
  dsimp only [mainF, errF]
  ring

lemma solve_of_Jfun :
    (∀ k, 0 < Jfun k 0 ∧ ∀ d : Nat, Jfun k d * (Jfun k 0)^d ≤ Jfun k 0 * (Jfun k 1)^d) ∧
      ∀ d : Nat, Filter.Tendsto
        (fun k : Nat => ((k+1 : Nat) : ℝ) * (1 - (Jfun k d : ℝ) / (Jfun k 0 : ℝ)))
        Filter.atTop (nhds (9*(d : ℝ)^2/2)) := by
  constructor
  · intro k
    refine ⟨?_, ?_⟩
    · rw [J_eq_nine_Jcore k 0, Nat.cast_zero]
      have := Jcore_pos (k + 1) (Nat.succ_pos k)
      omega
    · intro d
      rw [J_eq_nine_Jcore k d, J_eq_nine_Jcore k 0, J_eq_nine_Jcore k 1]
      have hbase := Jcore_tail_bound (k + 1) (Nat.succ_pos k) d
      calc
        9 * Jcore (k + 1) d * (9 * Jcore (k + 1) 0) ^ d
            = 9 * 9 ^ d * (Jcore (k + 1) d * (Jcore (k + 1) 0) ^ d) := by ring
        _ ≤ 9 * 9 ^ d * (Jcore (k + 1) 0 * (Jcore (k + 1) 1) ^ d) :=
              Nat.mul_le_mul_left _ hbase
        _ = 9 * Jcore (k + 1) 0 * (9 * Jcore (k + 1) 1) ^ d := by ring
  · intro d
    refine (tendsto_Jcore_ratio d).congr fun k => ?_
    rw [J_eq_nine_Jcore k d, J_eq_nine_Jcore k 0]
    push_cast
    have h9 : (9 : ℝ) ≠ 0 := by norm_num
    field_simp [h9]

end PEqualNP.Outside.L_lib_2537

theorem PEqualNP.Outside.L_lib_2537 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let J := fun (k q : Nat) =>
    let n := k+1
    let h := 3*n
    let bottom := fun (i : Nat) => 1+i*(h+1)
    let Y := bottom (1)
    let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < 1,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise = 6*(q : Int))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f)).card
  (∀ k, 0 < J k 0 ∧ ∀ d : Nat, J k d * (J k 0)^d ≤ J k 0 * (J k 1)^d) ∧
    ∀ d : Nat, Filter.Tendsto
      (fun k : Nat => ((k+1 : Nat) : ℝ) * (1 - (J k d : ℝ) / (J k 0 : ℝ)))
      Filter.atTop (nhds (9*(d : ℝ)^2/2)) :=
  PEqualNP.Outside.L_lib_2537.solve_of_Jfun
