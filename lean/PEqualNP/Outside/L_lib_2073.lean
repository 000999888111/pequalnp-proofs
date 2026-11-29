import Mathlib

namespace PEqualNP.Outside.L_lib_2073

open Finset

/- Probability part: n independent draws from p. -/

noncomputable def W {α : Type} (p : α → ℝ) {m : ℕ} (s : Fin m → α) : ℝ := ∏ j, p (s j)

noncomputable def Pr {α : Type} [Fintype α] (p : α → ℝ) (m : ℕ)
    (E : (Fin m → α) → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ s : Fin m → α, if E s then W p s else 0

section Prob

variable {α : Type} [Fintype α] (p : α → ℝ)

lemma W_nonneg (hp : ∀ a, 0 ≤ p a) {m : ℕ} (s : Fin m → α) : 0 ≤ W p s :=
  prod_nonneg fun _ _ => hp _

lemma sum_W [DecidableEq α] (hp1 : ∑ a, p a = 1) (m : ℕ) :
    ∑ s : Fin m → α, W p s = 1 := by
  unfold W
  rw [← Fintype.prod_sum (fun (_ : Fin m) a => p a)]
  simp [hp1]

lemma Pr_nonneg (hp : ∀ a, 0 ≤ p a) (m : ℕ) (E : (Fin m → α) → Prop) : 0 ≤ Pr p m E := by
  classical
  unfold Pr
  refine sum_nonneg fun s _ => ?_
  split
  · exact W_nonneg p hp s
  · exact le_refl _

lemma Pr_le_one (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (m : ℕ)
    (E : (Fin m → α) → Prop) : Pr p m E ≤ 1 := by
  classical
  unfold Pr
  rw [← sum_W p hp1 m]
  refine sum_le_sum fun s _ => ?_
  split
  · exact le_refl _
  · exact W_nonneg p hp s

variable {ι : Type} (c : ι → α)

def Hit {m : ℕ} (s : Fin m → α) (i : ι) : Prop := ∃ j, s j = c i

noncomputable def F (D : Finset ι) (m : ℕ) : ℝ := Pr p m (fun s => ∀ i ∈ D, Hit c s i)

def Ev (D : Finset ι) {m : ℕ} (i : ι) (s : Fin m → α) : Prop :=
  ¬ Hit c s i ∧ ∀ i' ∈ D, i' ≠ i → Hit c s i'

lemma Pr_miss [DecidableEq α] (hp1 : ∑ a, p a = 1) (m : ℕ) (T : Finset α) :
    ∑ s : Fin m → α, (∏ j, if s j ∈ T then 0 else p (s j)) = (1 - ∑ a ∈ T, p a) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) a => if a ∈ T then 0 else p a)]
  have h : (∑ a, if a ∈ T then 0 else p a) = 1 - ∑ a ∈ T, p a := by
    rw [← hp1, eq_sub_iff_add_eq]
    have h2 : ∑ a ∈ T, p a = ∑ a, if a ∈ T then p a else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split <;> simp
  rw [h, prod_const, card_univ, Fintype.card_fin]

lemma F_incl_excl (hc : Function.Injective c) (hp1 : ∑ a, p a = 1) (D : Finset ι) (m : ℕ) :
    F p c D m = ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card * (1 - ∑ i ∈ T, p (c i)) ^ m := by
  classical
  have key : ∀ s : Fin m → α, (if ∀ i ∈ D, Hit c s i then W p s else 0)
      = ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card * ∏ j, (if s j ∈ T.image c then 0 else p (s j)) := by
    intro s
    have h1 : (if ∀ i ∈ D, Hit c s i then (1:ℝ) else 0)
        = ∏ i ∈ D, (-(if Hit c s i then (0:ℝ) else 1) + 1) := by
      split
      next h =>
        rw [prod_eq_one]
        intro i hi
        rw [if_pos (h i hi)]; simp
      next h =>
        push Not at h
        obtain ⟨i, hi, hni⟩ := h
        rw [prod_eq_zero hi]
        rw [if_neg hni]; simp
    have h2 : (if ∀ i ∈ D, Hit c s i then W p s else 0)
        = (if ∀ i ∈ D, Hit c s i then (1:ℝ) else 0) * W p s := by
      split <;> simp
    rw [h2, h1, prod_add, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_const_one, mul_one, prod_neg, mul_assoc]
    congr 1
    by_cases h : ∀ i ∈ T, ¬ Hit c s i
    · rw [prod_eq_one (fun i hi => by rw [if_neg (h i hi)]), one_mul]
      unfold W
      refine prod_congr rfl fun j _ => ?_
      rw [if_neg]
      intro hj
      obtain ⟨i, hi, hij⟩ := mem_image.1 hj
      exact h i hi ⟨j, hij.symm⟩
    · push Not at h
      obtain ⟨i, hi, hh⟩ := h
      rw [prod_eq_zero hi (by rw [if_pos hh]), zero_mul]
      obtain ⟨j, hj⟩ := hh
      symm
      refine prod_eq_zero (mem_univ j) ?_
      rw [if_pos]
      exact mem_image.2 ⟨i, hi, hj.symm⟩
  unfold F Pr
  refine Eq.trans (sum_congr rfl fun s _ => ?_) (b := ∑ s : Fin m → α,
      ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card * ∏ j, (if s j ∈ T.image c then 0 else p (s j))) ?_
  · rw [← key s]
    congr
  · rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← mul_sum, Pr_miss p hp1, sum_image (fun a _ b _ h => hc h)]

lemma F_succ (hc : Function.Injective c) (D : Finset ι) (m : ℕ) (hp1 : ∑ a, p a = 1) :
    F p c D (m+1) = F p c D m + ∑ i ∈ D, p (c i) * Pr p m (Ev c D i) := by
  classical
  have hit_cons : ∀ (a : α) (s : Fin m → α) (i : ι),
      Hit c (Fin.cons a s : Fin (m+1) → α) i ↔ a = c i ∨ Hit c s i := by
    intro a s i
    unfold Hit
    rw [Fin.exists_fin_succ]
    simp
  have ind : ∀ (a : α) (s : Fin m → α),
      (if ∀ i ∈ D, a = c i ∨ Hit c s i then (1:ℝ) else 0)
      = (if ∀ i ∈ D, Hit c s i then (1:ℝ) else 0)
        + ∑ i ∈ D, (if a = c i then (if Ev c D i s then (1:ℝ) else 0) else 0) := by
    intro a s
    by_cases h : ∀ i ∈ D, Hit c s i
    · rw [if_pos (fun i hi => Or.inr (h i hi)), if_pos h, sum_eq_zero, add_zero]
      intro i hi
      have : ¬ Ev c D i s := fun he => he.1 (h i hi)
      simp [this]
    · rw [if_neg h, zero_add]
      push Not at h
      obtain ⟨i0, hi0, hn⟩ := h
      by_cases h' : ∀ i ∈ D, a = c i ∨ Hit c s i
      · rw [if_pos h']
        have ha : a = c i0 := (h' i0 hi0).resolve_right hn
        have he : Ev c D i0 s := by
          refine ⟨hn, fun i' hi' hne => ?_⟩
          refine (h' i' hi').resolve_left fun h2 => hne ?_
          exact hc (h2.symm.trans ha)
        rw [sum_eq_single i0]
        · rw [if_pos ha, if_pos he]
        · intro b _ hb
          rw [if_neg]
          intro hab
          exact hb (hc (hab.symm.trans ha))
        · exact fun h => absurd hi0 h
      · rw [if_neg h', sum_eq_zero]
        intro i hi
        by_cases ha : a = c i
        · rw [if_pos ha, if_neg]
          intro he
          apply h'
          intro i' hi'
          by_cases hii : i' = i
          · left; rw [hii]; exact ha
          · right; exact he.2 i' hi' hii
        · rw [if_neg ha]
  have expand : F p c D (m+1) = ∑ a, ∑ s : Fin m → α, p a * W p s *
      (if ∀ i ∈ D, a = c i ∨ Hit c s i then (1:ℝ) else 0) := by
    unfold F Pr
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)), Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun s _ => ?_
    have hw : W p (Fin.cons a s : Fin (m+1) → α) = p a * W p s := by
      unfold W
      rw [Fin.prod_univ_succ]
      simp
    have hiff : (∀ i ∈ D, Hit c (Fin.cons a s : Fin (m+1) → α) i)
        ↔ (∀ i ∈ D, a = c i ∨ Hit c s i) :=
      forall₂_congr fun i _ => hit_cons a s i
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, hiff, hw]
    by_cases h : ∀ i ∈ D, a = c i ∨ Hit c s i
    · simp [h]
    · simp [h]
  rw [expand]
  simp only [ind, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    unfold F Pr
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← sum_mul, hp1, one_mul]
    by_cases h : ∀ i ∈ D, Hit c s i
    · simp [h]
    · simp [h]
  · simp only [mul_sum]
    refine Eq.trans (sum_congr rfl fun a _ => sum_comm) ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold Pr
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (c i)]
    · by_cases h : Ev c D i s
      · simp [h]
      · simp [h]
    · intro b _ hb
      simp [hb]
    · exact fun h => absurd (mem_univ _) h

lemma Ev_sum_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (D : Finset ι) (m : ℕ) :
    ∑ i ∈ D, Pr p m (Ev c D i) ≤ 1 := by
  classical
  unfold Pr
  rw [sum_comm, ← sum_W p hp1 m]
  refine sum_le_sum fun s _ => ?_
  by_cases h : ∃ i ∈ D, Ev c D i s
  · obtain ⟨i0, hi0, he⟩ := h
    rw [sum_eq_single i0]
    · rw [if_pos he]
    · intro b hb hne
      rw [if_neg]
      intro heb
      exact heb.1 (he.2 b hb hne)
    · exact fun h => absurd hi0 h
  · rw [sum_eq_zero]
    · exact W_nonneg p hp s
    · intro i hi
      rw [if_neg]
      exact fun he => h ⟨i, hi, he⟩

lemma Ev_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (D : Finset ι) (m : ℕ) (i : ι) :
    Pr p m (Ev c D i) ≤ (1 - p (c i)) ^ m := by
  classical
  have h := Pr_miss p hp1 m {c i}
  rw [sum_singleton] at h
  rw [← h]
  unfold Pr
  refine sum_le_sum fun s _ => ?_
  have nn : 0 ≤ ∏ j, (if s j ∈ ({c i} : Finset α) then 0 else p (s j)) := by
    refine prod_nonneg fun j _ => ?_
    split
    · exact le_refl _
    · exact hp _
  by_cases he : Ev c D i s
  · rw [if_pos he]
    unfold W
    refine le_of_eq (prod_congr rfl fun j _ => ?_)
    rw [if_neg]
    rw [mem_singleton]
    exact fun hj => he.1 ⟨j, hj⟩
  · rw [if_neg he]
    exact nn

lemma F_step (hc : Function.Injective c) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (D : Finset ι) (n m : ℕ) (hn : 2 ≤ n) (hm : (n:ℝ)/2 ≤ m) :
    F p c D m ≤ F p c D (m+1) ∧
    F p c D (m+1) - F p c D m ≤ (2 * Real.log n + 1) / n := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [F_succ p c hc D m hp1]
  constructor
  · have : 0 ≤ ∑ i ∈ D, p (c i) * Pr p m (Ev c D i) :=
      sum_nonneg fun i _ => mul_nonneg (hp _) (Pr_nonneg p hp _ _)
    linarith
  rw [add_sub_cancel_left]
  set τ : ℝ := 2 * Real.log n / n with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hterm : ∀ i ∈ D, p (c i) * Pr p m (Ev c D i)
      ≤ τ * Pr p m (Ev c D i) + p (c i) * (1 / n) := by
    intro i _
    have hP := Pr_nonneg p hp m (Ev c D i)
    have hq := hp (c i)
    by_cases h : p (c i) ≤ τ
    · have h1 := mul_le_mul_of_nonneg_right h hP
      have h2 : 0 ≤ p (c i) * (1 / (n:ℝ)) := mul_nonneg hq (by positivity)
      linarith
    · have h' : τ < p (c i) := not_le.1 h
      have hq1 : p (c i) ≤ 1 := by
        rw [← hp1]
        exact single_le_sum (fun a _ => hp a) (mem_univ _)
      have h1 : Pr p m (Ev c D i) ≤ 1 / n := by
        refine (Ev_le p c hp hp1 D m i).trans ?_
        have h2 : (1 - p (c i)) ^ m ≤ Real.exp (-p (c i)) ^ m :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) m
        rw [← Real.exp_nat_mul] at h2
        refine h2.trans ?_
        have h3 : (1:ℝ) / n = Real.exp (- Real.log n) := by
          rw [Real.exp_neg, Real.exp_log hn0, one_div]
        rw [h3, Real.exp_le_exp]
        have h4 : (n:ℝ)/2 * τ = Real.log n := by
          rw [hτ]; field_simp
        have h5 : (n:ℝ)/2 * τ ≤ (m:ℝ) * p (c i) :=
          mul_le_mul hm h'.le hτ0 (Nat.cast_nonneg _)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h1 hq
      have h7 : 0 ≤ τ * Pr p m (Ev c D i) := mul_nonneg hτ0 hP
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  have h1 := mul_le_mul_of_nonneg_left (Ev_sum_le p c hp hp1 D m) hτ0
  have h2 : ∑ i ∈ D, p (c i) ≤ 1 := by
    rw [← sum_image (f := p) (g := c) (fun a _ b _ h => hc h), ← hp1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hp a)
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 1/n)
  have h4 : (2 * Real.log n + 1) / n = τ + 1 / n := by
    rw [hτ]; ring
  rw [h4]
  linarith

lemma F_lip (hc : Function.Injective c) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (D : Finset ι) (n a b : ℕ) (hn : 2 ≤ n) (ha : (n:ℝ)/2 ≤ a) (hab : a ≤ b) :
    |F p c D b - F p c D a| ≤ (2 * Real.log n + 1) / n * ((b:ℝ) - a) := by
  have key : 0 ≤ F p c D b - F p c D a ∧
      F p c D b - F p c D a ≤ (2 * Real.log n + 1) / n * ((b:ℝ) - a) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hb : (n:ℝ)/2 ≤ b := ha.trans (by exact_mod_cast hab)
      have h := F_step p c hc hp hp1 D n b hn hb
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := ih
      constructor
      · linarith
      · push_cast
        have : (2 * Real.log n + 1) / n * ((b:ℝ) + 1 - a)
            = (2 * Real.log n + 1) / n * ((b:ℝ) - a) + (2 * Real.log n + 1) / n := by ring
        rw [this]
        linarith
  rw [abs_of_nonneg key.1]
  exact key.2

end Prob

/- Poisson weights. -/

noncomputable def pm (x : ℝ) (m : ℕ) : ℝ := Real.exp (-x) * (x ^ m / m.factorial)

lemma exp_hasSum (x : ℝ) : HasSum (fun m : ℕ => x ^ m / m.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma pm_gen (x y : ℝ) : HasSum (fun m => pm x m * y ^ m) (Real.exp (-x) * Real.exp (x * y)) := by
  have h := (exp_hasSum (x * y)).mul_left (Real.exp (-x))
  refine h.congr_fun fun m => ?_
  unfold pm
  rw [mul_pow]; ring

lemma pm_sum (x : ℝ) : HasSum (pm x) 1 := by
  have h := pm_gen x 1
  simp only [one_pow, mul_one] at h
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

lemma pm_shift (x : ℝ) (m : ℕ) : pm x (m+1) * ((m:ℝ)+1) = x * pm x m := by
  unfold pm
  rw [Nat.factorial_succ]
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m:ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma pm_mean (x : ℝ) : HasSum (fun m => pm x m * (m:ℝ)) x := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have h := (pm_sum x).mul_left x
  rw [mul_one] at h
  refine h.congr_fun fun m => ?_
  push_cast
  exact pm_shift x m

lemma pm_second (x : ℝ) : HasSum (fun m => pm x m * (m:ℝ)^2) (x * (x+1)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : (∑ i ∈ range 1, pm x i * (i:ℝ)^2) = 0 := by simp
  rw [h0, sub_zero]
  have h := ((pm_mean x).add (pm_sum x)).mul_left x
  refine h.congr_fun fun m => ?_
  push_cast
  have := pm_shift x m
  linear_combination ((m:ℝ)+1) * this

lemma pm_var (x : ℝ) : HasSum (fun m => pm x m * ((m:ℝ) - x)^2) x := by
  have h := ((pm_second x).sub ((pm_mean x).mul_left (2*x))).add ((pm_sum x).mul_left (x^2))
  have e : x * (x + 1) - 2 * x * x + x ^ 2 * 1 = x := by ring
  rw [e] at h
  refine h.congr_fun fun m => ?_
  ring

lemma approx {α ι : Type} [Fintype α] (p : α → ℝ) (c : ι → α)
    (hc : Function.Injective c) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (D : Finset ι) (n : ℕ) (hn : 2 ≤ n) :
    |F p c D n - ∏ i ∈ D, (1 - Real.exp (-(n:ℝ) * p (c i)))|
      ≤ (2 * Real.log n + 1) / Real.sqrt n + 4/(n:ℝ) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  set δ : ℝ := (2 * Real.log n + 1) / n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hEF : HasSum (fun m => pm n m * F p c D m)
      (∏ i ∈ D, (1 - Real.exp (-(n:ℝ) * p (c i)))) := by
    have h : HasSum (fun m => ∑ T ∈ D.powerset,
        (-1 : ℝ) ^ T.card * (pm n m * (1 - ∑ i ∈ T, p (c i)) ^ m))
        (∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card *
          (Real.exp (-(n:ℝ)) * Real.exp ((n:ℝ) * (1 - ∑ i ∈ T, p (c i))))) :=
      hasSum_sum fun T _ => (pm_gen n _).mul_left _
    have e : (∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card *
          (Real.exp (-(n:ℝ)) * Real.exp ((n:ℝ) * (1 - ∑ i ∈ T, p (c i)))))
        = ∏ i ∈ D, (1 - Real.exp (-(n:ℝ) * p (c i))) := by
      have e1 : ∏ i ∈ D, (1 - Real.exp (-(n:ℝ) * p (c i)))
          = ∏ i ∈ D, (-Real.exp (-(n:ℝ) * p (c i)) + 1) :=
        prod_congr rfl fun i _ => by ring
      rw [e1, prod_add]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_const_one, mul_one, prod_neg, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
      congr 2
      ring
    rw [e] at h
    refine h.congr_fun fun m => ?_
    rw [F_incl_excl p c hc hp1, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  have hconst := (pm_sum n).mul_right (F p c D n)
  rw [one_mul] at hconst
  have hdiff := hEF.sub hconst
  have hbound : HasSum (fun m => δ / (2 * Real.sqrt n) * (pm n m * ((m:ℝ) - n)^2)
        + δ * Real.sqrt n / 2 * pm n m + 4 / (n:ℝ)^2 * (pm n m * ((m:ℝ) - n)^2))
      (δ / (2 * Real.sqrt n) * n + δ * Real.sqrt n / 2 * 1 + 4 / (n:ℝ)^2 * n) :=
    (((pm_var n).mul_left _).add ((pm_sum n).mul_left _)).add ((pm_var n).mul_left _)
  have pt : ∀ m, ‖pm n m * F p c D m - pm n m * F p c D n‖
      ≤ δ / (2 * Real.sqrt n) * (pm n m * ((m:ℝ) - n)^2)
        + δ * Real.sqrt n / 2 * pm n m + 4 / (n:ℝ)^2 * (pm n m * ((m:ℝ) - n)^2) := by
    intro m
    have hpm : 0 ≤ pm n m := by unfold pm; positivity
    have core : |F p c D m - F p c D n|
        ≤ δ / (2 * Real.sqrt n) * ((m:ℝ) - n)^2 + δ * Real.sqrt n / 2
          + 4 / (n:ℝ)^2 * ((m:ℝ) - n)^2 := by
      have t1 : 0 ≤ δ / (2 * Real.sqrt n) * ((m:ℝ) - n)^2 := by positivity
      have t2 : 0 ≤ δ * Real.sqrt n / 2 := by positivity
      have t3 : 0 ≤ 4 / (n:ℝ)^2 * ((m:ℝ) - n)^2 := by positivity
      by_cases h : (n:ℝ)/2 ≤ m
      · have hl : |F p c D m - F p c D n| ≤ δ * |(m:ℝ) - n| := by
          rcases le_total n m with hnm | hmn
          · have h' : (n:ℝ) ≤ m := by exact_mod_cast hnm
            rw [abs_of_nonneg (sub_nonneg.2 h')]
            exact F_lip p c hc hp hp1 D n n m hn (by linarith) hnm
          · have h' : (m:ℝ) ≤ n := by exact_mod_cast hmn
            rw [abs_sub_comm, abs_sub_comm (m:ℝ), abs_of_nonneg (sub_nonneg.2 h')]
            exact F_lip p c hc hp hp1 D n m n hn h hmn
        have am : |(m:ℝ) - n| ≤ ((m:ℝ) - n)^2 / (2 * Real.sqrt n) + Real.sqrt n / 2 := by
          have e : ((m:ℝ) - n)^2 / (2 * Real.sqrt n) + Real.sqrt n / 2 - |(m:ℝ) - n|
              = (|(m:ℝ) - n| - Real.sqrt n)^2 / (2 * Real.sqrt n) := by
            rw [← sq_abs ((m:ℝ) - n)]
            field_simp
            ring
          have : 0 ≤ (|(m:ℝ) - n| - Real.sqrt n)^2 / (2 * Real.sqrt n) := by positivity
          linarith
        have := hl.trans (mul_le_mul_of_nonneg_left am hδ0)
        have e : δ * (((m:ℝ) - n)^2 / (2 * Real.sqrt n) + Real.sqrt n / 2)
            = δ / (2 * Real.sqrt n) * ((m:ℝ) - n)^2 + δ * Real.sqrt n / 2 := by ring
        linarith
      · have h' : (m:ℝ) < n/2 := not_le.1 h
        have h1 : |F p c D m - F p c D n| ≤ 1 := by
          have a1 : 0 ≤ F p c D m := Pr_nonneg p hp _ _
          have a2 : F p c D m ≤ 1 := Pr_le_one p hp hp1 _ _
          have a3 : 0 ≤ F p c D n := Pr_nonneg p hp _ _
          have a4 : F p c D n ≤ 1 := Pr_le_one p hp hp1 _ _
          rw [abs_le]; constructor <;> linarith
        have h2 : (1:ℝ) ≤ 4 / (n:ℝ)^2 * ((m:ℝ) - n)^2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : (n:ℝ)/2 ≤ n - m := by linarith
          have := pow_le_pow_left₀ (by positivity) this 2
          nlinarith
        linarith
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpm]
    refine (mul_le_mul_of_nonneg_left core hpm).trans (le_of_eq ?_)
    ring
  have h := tsum_of_norm_bounded hbound pt
  rw [hdiff.tsum_eq, Real.norm_eq_abs, abs_sub_comm] at h
  refine h.trans (le_of_eq ?_)
  have e1 : δ / (2 * Real.sqrt n) * n = δ * Real.sqrt n / 2 := by
    field_simp
    rw [hs2]
  have e2 : δ * Real.sqrt n = (2 * Real.log n + 1) / Real.sqrt n := by
    rw [hδ, div_mul_eq_mul_div, div_eq_div_iff hn0.ne' hs0.ne', mul_assoc, ← pow_two, hs2]
  have e3 : 4 / (n:ℝ)^2 * n = 4 / n := by
    field_simp
  rw [e1, e3, ← e2]
  ring

/- Combinatorics of orders and observed gaps. -/

section Comb

variable {k : ℕ}

def cm (i : Fin k) : Fin (k+2) := i.succ.castSucc

lemma cm_val (i : Fin k) : (cm i).val = i.val + 1 := by simp [cm]

lemma cm_inj : Function.Injective (cm (k := k)) := by
  intro a b h
  have := congrArg Fin.val h
  rw [cm_val, cm_val] at this
  exact Fin.ext (by omega)

def blk (G : Finset (Fin k)) (x : Fin (k+1)) : ℕ := (G.filter (fun i => i.val < x.val)).card

lemma blk_mono (G : Finset (Fin k)) : Monotone (blk G) := by
  intro x y h
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  have : x.val ≤ y.val := h
  exact ⟨hi.1, by omega⟩

lemma blk_lt (G : Finset (Fin k)) (x y : Fin (k+1)) (i : Fin k) (hi : i ∈ G)
    (h1 : x.val ≤ i.val) (h2 : i.val < y.val) : blk G x < blk G y := by
  refine card_lt_card ?_
  rw [ssubset_iff_of_subset]
  · refine ⟨i, mem_filter.2 ⟨hi, h2⟩, fun h => ?_⟩
    have := (mem_filter.1 h).2
    omega
  · intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩

def Inc (G : Finset (Fin k)) (σ : Equiv.Perm (Fin (k+1))) : Prop :=
  ∀ x y, x < y → blk G x = blk G y → σ x < σ y

lemma inc_iff (G : Finset (Fin k)) (σ : Equiv.Perm (Fin (k+1))) :
    Inc G σ ↔ ∀ i : Fin k, σ i.succ < σ i.castSucc → i ∈ G := by
  constructor
  · intro h i hd
    by_contra hi
    have hb : blk G i.castSucc = blk G i.succ := by
      unfold blk
      congr 1
      refine filter_congr fun j hj => ?_
      have : j.val ≠ i.val := fun e => hi (by rwa [← Fin.ext e])
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    exact lt_asymm hd (h _ _ (Fin.castSucc_lt_succ (i := i)) hb)
  · intro h x y hxy hb
    have key : ∀ d : ℕ, ∀ z : Fin (k+1), z.val = x.val + d → z.val ≤ y.val → 0 < d → σ x < σ z := by
      intro d
      induction d with
      | zero => intro z _ _ h0; omega
      | succ d ih =>
        intro z hz hzy _
        have hk : x.val + d < k := by have := z.isLt; omega
        set i : Fin k := ⟨x.val + d, hk⟩ with hi
        have hz' : z = i.succ := Fin.ext (by simp [hi, hz]; omega)
        have hni : i ∉ G := by
          intro hiG
          have : blk G x < blk G y := blk_lt G x y i hiG (by simp [hi]) (by simp [hi]; omega)
          omega
        have hstep : σ i.castSucc < σ i.succ := by
          rcases lt_trichotomy (σ i.castSucc) (σ i.succ) with h1 | h1 | h1
          · exact h1
          · exact absurd (σ.injective h1) (Fin.castSucc_lt_succ (i := i)).ne
          · exact absurd (h i h1) hni
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · have : i.castSucc = x := Fin.ext (by simp [hi, h0])
          rw [this] at hstep
          rw [hz']; exact hstep
        · have := ih i.castSucc (by simp [hi]) (by simp [hi]; omega) h0
          rw [hz']; exact this.trans hstep
    have hxy' : x.val < y.val := hxy
    exact key (y.val - x.val) y (by omega) (le_refl _) (by omega)

noncomputable def Hs (G : Finset (Fin k)) : Finset (Equiv.Perm (Fin (k+1))) :=
  letI := Classical.decPred (fun τ : Equiv.Perm (Fin (k+1)) => ∀ x, blk G (τ x) = blk G x)
  univ.filter (fun τ => ∀ x, blk G (τ x) = blk G x)

noncomputable def Ss (G : Finset (Fin k)) : Finset (Equiv.Perm (Fin (k+1))) :=
  letI := Classical.decPred (Inc G)
  univ.filter (Inc G)

lemma mem_Hs (G : Finset (Fin k)) (τ : Equiv.Perm (Fin (k+1))) :
    τ ∈ Hs G ↔ ∀ x, blk G (τ x) = blk G x := by
  classical
  simp [Hs]

lemma mem_Ss (G : Finset (Fin k)) (σ : Equiv.Perm (Fin (k+1))) : σ ∈ Ss G ↔ Inc G σ := by
  classical
  simp [Ss]

def key (G : Finset (Fin k)) (σ : Equiv.Perm (Fin (k+1))) (x : Fin (k+1)) : ℕ ×ₗ Fin (k+1) :=
  toLex (blk G x, σ x)

lemma key_strict (G : Finset (Fin k)) (σ : Equiv.Perm (Fin (k+1))) (h : Inc G σ) :
    StrictMono (key G σ) := by
  intro x y hxy
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  rcases (blk_mono G hxy.le).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h x y hxy h1⟩

lemma count (G : Finset (Fin k)) : (Ss G).card * (Hs G).card = (k+1).factorial := by
  classical
  have hu : (univ : Finset (Equiv.Perm (Fin (k+1)))).card = (k+1).factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← card_product, ← hu]
  refine card_bij (fun a _ => a.1 * a.2) (fun _ _ => mem_univ _) ?_ ?_
  · rintro ⟨σ, τ⟩ h ⟨σ', τ'⟩ h' e
    rw [mem_product, mem_Ss, mem_Hs] at h h'
    simp only at h h' e
    set ρ : Equiv.Perm (Fin (k+1)) := τ * τ'⁻¹ with hρ
    have hσ' : σ' = σ * ρ := by
      rw [hρ, ← mul_assoc, e, mul_inv_cancel_right]
    have hρb : ∀ x, blk G (ρ x) = blk G x := by
      intro x
      have h1 := h.2 (τ'⁻¹ x)
      have h2 := h'.2 (τ'⁻¹ x)
      rw [show τ' (τ'⁻¹ x) = x from τ'.apply_symm_apply x] at h2
      rw [hρ, Equiv.Perm.mul_apply, h1, ← h2]
    have e2 : key G σ ∘ ρ = key G σ' := by
      funext x
      simp only [Function.comp, key]
      rw [hρb x, hσ']
      rfl
    have m1 : Monotone (key G σ ∘ ρ) := by
      rw [e2]; exact (key_strict G σ' h'.1).monotone
    have m2 : Monotone (key G σ ∘ (Equiv.refl (Fin (k+1)))) := (key_strict G σ h.1).monotone
    have u := Tuple.unique_monotone m1 m2
    have hρ1 : ρ = 1 := by
      refine Equiv.ext fun x => ?_
      exact (key_strict G σ h.1).injective (congrFun u x)
    have ht : τ = τ' := mul_inv_eq_one.1 (hρ.symm.trans hρ1)
    have hs : σ = σ' := by rw [hσ', hρ1, mul_one]
    rw [ht, hs]
  · intro r _
    set e : Equiv.Perm (Fin (k+1)) := Tuple.sort (key G r) with he
    have kinj : Function.Injective (key G r) := by
      intro a b h
      have := congrArg (fun z => (ofLex z).2) h
      exact r.injective this
    have mon : Monotone (key G r ∘ e) := Tuple.monotone_sort _
    have strict : StrictMono (key G r ∘ e) := mon.strictMono_of_injective (kinj.comp e.injective)
    have bmon : Monotone (blk G ∘ e) := by
      intro a b hab
      have := mon hab
      simp only [Function.comp, key] at this
      rcases Prod.Lex.toLex_le_toLex.1 this with h1 | h1
      · exact h1.le
      · exact h1.1.le
    have bmon' : Monotone (blk G ∘ (Equiv.refl (Fin (k+1)))) := blk_mono G
    have u := Tuple.unique_monotone bmon bmon'
    have hb : ∀ x, blk G (e x) = blk G x := fun x => congrFun u x
    have hinv : e⁻¹ ∈ Hs G := by
      rw [mem_Hs]
      intro x
      have := hb (e⁻¹ x)
      rw [show e (e⁻¹ x) = x from e.apply_symm_apply x] at this
      exact this.symm
    have hinc : r * e ∈ Ss G := by
      rw [mem_Ss]
      intro x y hxy hbxy
      have := strict hxy
      simp only [Function.comp, key] at this
      rw [Prod.Lex.toLex_lt_toLex] at this
      simp only [hb] at this
      rcases this with h1 | h1
      · omega
      · exact h1.2
    exact ⟨(r * e, e⁻¹), mem_product.2 ⟨hinc, hinv⟩, mul_inv_cancel_right r e⟩

noncomputable def gaps {n : ℕ} (s : Fin n → Fin (k+2)) : Finset (Fin k) :=
  letI := Classical.decPred (fun i : Fin k => Hit cm s i)
  univ.filter (fun i => Hit cm s i)

lemma mem_gaps {n : ℕ} (s : Fin n → Fin (k+2)) (i : Fin k) : i ∈ gaps s ↔ Hit cm s i := by
  classical
  simp [gaps]

lemma same_iff {n : ℕ} (s : Fin n → Fin (k+2)) (τ : Equiv.Perm (Fin (k+1))) :
    (∀ j y, ((τ y).val < (s j).val ↔ y.val < (s j).val)) ↔
      ∀ y, blk (gaps s) (τ y) = blk (gaps s) y := by
  constructor
  · intro h y
    unfold blk
    congr 1
    refine filter_congr fun i hi => ?_
    obtain ⟨j, hj⟩ := (mem_gaps s i).1 hi
    have := h j y
    rw [hj, cm_val] at this
    omega
  · intro h j y
    by_cases h0 : (s j).val = 0
    · omega
    by_cases h1 : (s j).val = k+1
    · rw [h1]
      exact ⟨fun _ => y.isLt, fun _ => (τ y).isLt⟩
    have h2 : (s j).val - 1 < k := by have := (s j).isLt; omega
    set i : Fin k := ⟨(s j).val - 1, h2⟩ with hi
    have hiv : i.val = (s j).val - 1 := rfl
    have hiG : i ∈ gaps s := by
      rw [mem_gaps]
      exact ⟨j, Fin.ext (by rw [cm_val]; omega)⟩
    have char : ∀ z : Fin (k+1), z.val < (s j).val ↔ blk (gaps s) z ≤ blk (gaps s) i.castSucc := by
      intro z
      constructor
      · intro hz
        apply blk_mono
        show z.val ≤ i.val
        omega
      · intro hz
        by_contra hc
        have := blk_lt (gaps s) i.castSucc z i hiG (by simp) (by omega)
        omega
    rw [char, char, h y]

end Comb

section Main

variable {k n : ℕ} (pref : Equiv.Perm (Fin (k+1)) → Fin (k+2) → Finset (Fin (k+1)))
  (hpref : ∀ π l x, x ∈ pref π l ↔ (π x).val < l.val)

include hpref

lemma pref_card (π : Equiv.Perm (Fin (k+1))) (l : Fin (k+2)) : (pref π l).card = l.val := by
  classical
  have e : pref π l = (univ.filter (fun y : Fin (k+1) => y.val < l.val)).image π.symm := by
    ext x
    rw [hpref, mem_image]
    constructor
    · intro h
      exact ⟨π x, mem_filter.2 ⟨mem_univ _, h⟩, π.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [π.apply_symm_apply]
      exact (mem_filter.1 hy).2
  rw [e, card_image_of_injective _ π.symm.injective, Fin.card_filter_val_lt]
  have := l.isLt
  omega

lemma trace_iff (s : Fin n → Fin (k+2)) (π τ : Equiv.Perm (Fin (k+1))) :
    (∀ j, pref (τ * π) (s j) = pref π (s j)) ↔ τ ∈ Hs (gaps s) := by
  rw [mem_Hs, ← same_iff]
  constructor
  · intro h j y
    have := Finset.ext_iff.1 (h j) (π.symm y)
    rw [hpref, hpref, Equiv.Perm.mul_apply, π.apply_symm_apply] at this
    exact this
  · intro h j
    ext x
    rw [hpref, hpref, Equiv.Perm.mul_apply]
    exact h j (π x)

noncomputable def Cons (t : Fin n → Finset (Fin (k+1))) : Finset (Equiv.Perm (Fin (k+1))) :=
  letI := Classical.decPred
    (fun π : Equiv.Perm (Fin (k+1)) => ∀ j, ∃ l, pref π l = t j)
  univ.filter (fun π => ∀ j, ∃ l, pref π l = t j)

omit hpref in
lemma mem_Cons (t : Fin n → Finset (Fin (k+1))) (π : Equiv.Perm (Fin (k+1))) :
    π ∈ Cons pref t ↔ ∀ j, ∃ l, pref π l = t j := by
  classical
  simp [Cons]

lemma Cons_trace (s : Fin n → Fin (k+2)) (π : Equiv.Perm (Fin (k+1))) :
    (Cons pref (fun j => pref π (s j))).card = (Hs (gaps s)).card := by
  classical
  have e : Cons pref (fun j => pref π (s j)) = (Hs (gaps s)).image (fun τ => τ * π) := by
    ext π'
    rw [mem_Cons, mem_image]
    constructor
    · intro h
      refine ⟨π' * π⁻¹, ?_, inv_mul_cancel_right π' π⟩
      rw [← trace_iff pref hpref s π, inv_mul_cancel_right]
      intro j
      obtain ⟨l, hl⟩ := h j
      have c := congrArg Finset.card hl
      rw [pref_card pref hpref, pref_card pref hpref] at c
      rwa [Fin.ext c] at hl
    · rintro ⟨τ, hτ, rfl⟩ j
      exact ⟨s j, (trace_iff pref hpref s π τ).2 hτ j⟩
  rw [e, card_image_of_injective _ (mul_left_injective π)]

lemma value (w : (Fin n → Fin (k+2)) → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∃ D : (Fin n → Finset (Fin (k+1))) → Equiv.Perm (Fin (k+1)) → ℝ,
      (∀ t, (∀ π, 0 ≤ D t π) ∧ ∑ π, D t π = 1) ∧
      ∀ π, (∑ s, w s / ((Hs (gaps s)).card : ℝ)) ≤ ∑ s, w s * D (fun j => pref π (s j)) π) ∧
    ∀ v : ℝ, (∃ D : (Fin n → Finset (Fin (k+1))) → Equiv.Perm (Fin (k+1)) → ℝ,
      (∀ t, (∀ π, 0 ≤ D t π) ∧ ∑ π, D t π = 1) ∧
      ∀ π, v ≤ ∑ s, w s * D (fun j => pref π (s j)) π) →
      v ≤ ∑ s, w s / ((Hs (gaps s)).card : ℝ) := by
  classical
  constructor
  · let D : (Fin n → Finset (Fin (k+1))) → Equiv.Perm (Fin (k+1)) → ℝ := fun t π =>
      if (Cons pref t).Nonempty then
        (if π ∈ Cons pref t then 1 / ((Cons pref t).card : ℝ) else 0)
      else 1 / (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ)
    refine ⟨D, fun t => ⟨fun π => ?_, ?_⟩, fun π => ?_⟩
    · simp only [D]
      split
      · split
        · positivity
        · exact le_refl _
      · positivity
    · simp only [D]
      by_cases h : (Cons pref t).Nonempty
      · simp only [if_pos h]
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        have : ((Cons pref t).card : ℝ) ≠ 0 := by
          exact_mod_cast (card_pos.2 h).ne'
        field_simp
      · simp only [if_neg h]
        rw [sum_const, card_univ, nsmul_eq_mul]
        have : (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        field_simp
    · refine le_of_eq (sum_congr rfl fun s _ => ?_)
      have hm : π ∈ Cons pref (fun j => pref π (s j)) := by
        rw [mem_Cons]; exact fun j => ⟨s j, rfl⟩
      simp only [D]
      rw [if_pos ⟨π, hm⟩, if_pos hm, Cons_trace pref hpref, mul_one_div]
  · rintro v ⟨D, hD, hv⟩
    set N : ℝ := (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ) with hN
    have hN0 : 0 < N := by
      rw [hN]; exact_mod_cast Fintype.card_pos
    have bound : ∀ s : Fin n → Fin (k+2),
        ∑ π, D (fun j => pref π (s j)) π ≤ N / ((Hs (gaps s)).card : ℝ) := by
      intro s
      have hH : (0:ℝ) < ((Hs (gaps s)).card : ℝ) := by
        have : (1 : Equiv.Perm (Fin (k+1))) ∈ Hs (gaps s) := by
          rw [mem_Hs]; intro x; rfl
        exact_mod_cast card_pos.2 ⟨_, this⟩
      rw [le_div_iff₀ hH, mul_comm]
      have inv : ∀ τ ∈ Hs (gaps s), ∑ π, D (fun j => pref π (s j)) π
          = ∑ π, D (fun j => pref π (s j)) (τ * π) := by
        intro τ hτ
        rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun π => D (fun j => pref π (s j)) π)]
        refine sum_congr rfl fun π _ => ?_
        have : (fun j => pref (τ * π) (s j)) = (fun j => pref π (s j)) :=
          funext fun j => (trace_iff pref hpref s π τ).2 hτ j
        simp only [Equiv.coe_mulLeft]
        rw [this]
      have e : ((Hs (gaps s)).card : ℝ) * ∑ π, D (fun j => pref π (s j)) π
          = ∑ π, ∑ τ ∈ Hs (gaps s), D (fun j => pref π (s j)) (τ * π) := by
        rw [sum_comm, ← sum_congr rfl inv, sum_const, nsmul_eq_mul]
      rw [e, hN, ← card_univ, card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun π _ => ?_
      rw [Nat.cast_one, ← (hD (fun j => pref π (s j))).2]
      rw [← sum_image (s := Hs (gaps s)) (g := fun τ => τ * π)
        (f := fun x => D (fun j => pref π (s j)) x) (fun a _ b _ h => mul_right_cancel h)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (hD _).1 a)
    have h1 : N * v ≤ N * ∑ s, w s / ((Hs (gaps s)).card : ℝ) := by
      have a : N * v ≤ ∑ π, ∑ s, w s * D (fun j => pref π (s j)) π := by
        have := sum_le_sum (s := univ) (fun π (_ : π ∈ univ) => hv π)
        rwa [sum_const, card_univ, nsmul_eq_mul] at this
      refine a.trans ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (bound s) (hw s)).trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h1 hN0

omit hpref in
lemma final (p : Fin (k+2) → ℝ) (hp : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) (hn : 2 ≤ n)
    (desc : Equiv.Perm (Fin (k+1)) → Finset (Fin k))
    (hdesc : ∀ σ i, i ∈ desc σ ↔ σ i.succ < σ i.castSucc) :
    |(∑ s : Fin n → Fin (k+2), W p s / ((Hs (gaps s)).card : ℝ))
      - (∑ σ, ∏ i ∈ desc σ, (1 - Real.exp (-(n:ℝ) * p i.succ.castSucc))) / (k+1).factorial|
      ≤ (2 * Real.log n + 1) / Real.sqrt n + 4/(n:ℝ) := by
  classical
  have hf : (0:ℝ) < ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e : (∑ s : Fin n → Fin (k+2), W p s / ((Hs (gaps s)).card : ℝ))
      = (∑ σ, F p cm (desc σ) n) / (k+1).factorial := by
    have one : ∀ s : Fin n → Fin (k+2), W p s / ((Hs (gaps s)).card : ℝ)
        = (∑ σ, if ∀ i ∈ desc σ, Hit cm s i then W p s else 0) / (k+1).factorial := by
      intro s
      have hS : (univ.filter (fun σ => ∀ i ∈ desc σ, Hit cm s i)) = Ss (gaps s) := by
        ext σ
        rw [mem_filter, mem_Ss, inc_iff]
        simp only [mem_univ, true_and, mem_gaps, hdesc]
      rw [← sum_filter, hS, sum_const, nsmul_eq_mul]
      have c := count (gaps s)
      have c' : ((Ss (gaps s)).card : ℝ) * ((Hs (gaps s)).card : ℝ) = ((k+1).factorial : ℝ) := by
        exact_mod_cast c
      have hH : ((Hs (gaps s)).card : ℝ) ≠ 0 := by
        intro h
        rw [h, mul_zero] at c'
        exact hf.ne c'
      rw [div_eq_div_iff hH hf.ne', ← c']
      ring
    rw [sum_congr rfl (fun s _ => one s), ← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    unfold F Pr
    refine sum_congr rfl fun s _ => ?_
    congr
  rw [e, ← sub_div, abs_div, abs_of_pos hf, div_le_iff₀ hf, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set B : ℝ := (2 * Real.log n + 1) / Real.sqrt n + 4/(n:ℝ) with hB
  have : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (k+1)))),
      |F p cm (desc σ) n - ∏ i ∈ desc σ, (1 - Real.exp (-(n:ℝ) * p i.succ.castSucc))| ≤ B :=
    fun σ _ => approx p cm cm_inj hp hp1 (desc σ) n hn
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Main

end PEqualNP.Outside.L_lib_2073

theorem PEqualNP.Outside.L_lib_2073 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k n : Nat), 2 ≤ n →
let V := Fin (k+1)
let Order := Equiv.Perm V
let Cut := Fin (k+2)
let A := Finset V
let Trace := Fin n → A
let Schedule := Fin n → Cut
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let desc := fun (σ : Order) => (Finset.univ : Finset (Fin k)).filter
  (fun i => σ i.succ < σ i.castSucc)
∀ (p : Cut → ℝ), (∀ l, 0 ≤ p l) → Finset.univ.sum p = 1 →
let weight := fun (s : Schedule) => Finset.univ.prod (fun j => p (s j))
let feasible := fun (v : ℝ) => ∃ D : Trace → Order → ℝ,
  (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) ∧
  ∀ π, v ≤ (Finset.univ : Finset Schedule).sum
    (fun s => weight s * D (fun j => pref π (s j)) π)
let U := (Finset.univ : Finset Order).sum (fun σ => (desc σ).prod
  (fun i => 1 - Real.exp (-(n : ℝ) * p i.succ.castSucc))) / (k+1).factorial
∃ v : ℝ, feasible v ∧ (∀ w, feasible w → w ≤ v) ∧
  |v-U| ≤ (2 * Real.log n + 1) / Real.sqrt n + 4/(n : ℝ) := by
  intro k n hn V Order Cut A Trace Schedule pref desc p hp0 hp1 weight feasible U
  have hpref : ∀ π l x, x ∈ pref π l ↔ (π x).val < l.val := by
    intro π l x
    simp [pref]
  have hdesc : ∀ σ i, i ∈ desc σ ↔ σ i.succ < σ i.castSucc := by
    intro σ i
    simp [desc]
  have hv := PEqualNP.Outside.L_lib_2073.value (n := n) pref hpref
    (fun s => PEqualNP.Outside.L_lib_2073.W p s)
    (fun s => PEqualNP.Outside.L_lib_2073.W_nonneg p hp0 s)
  have hf := PEqualNP.Outside.L_lib_2073.final (n := n) p hp0 hp1 hn desc hdesc
  refine ⟨∑ s : Fin n → Fin (k+2), PEqualNP.Outside.L_lib_2073.W p s /
    ((PEqualNP.Outside.L_lib_2073.Hs (PEqualNP.Outside.L_lib_2073.gaps s)).card : ℝ), ?_, ?_, ?_⟩
  · obtain ⟨D, h1, h2⟩ := hv.1
    refine ⟨D, ?_, ?_⟩
    · intro t
      refine ⟨(h1 t).1, ?_⟩
      convert (h1 t).2
    · intro π
      convert h2 π
      rfl
  · rintro w ⟨D, h1, h2⟩
    refine hv.2 w ⟨D, ?_, ?_⟩
    · intro t
      refine ⟨(h1 t).1, ?_⟩
      convert (h1 t).2
    · intro π
      convert h2 π
      rfl
  · convert hf
