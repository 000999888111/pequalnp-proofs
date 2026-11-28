import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_1749

theorem key1 {ρ y : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    2 * ρ * y ≤ (1+y)^ρ - (1-y)^ρ := by
  have hm : MonotoneOn (fun y : ℝ => (1+y)^ρ - (1-y)^ρ - 2*ρ*y) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun y => ρ*(1+y)^(ρ-1) + ρ*(1-y)^(ρ-1) - 2*ρ)
    · have c1 : Continuous (fun y : ℝ => (1+y)^(ρ)) :=
        Continuous.rpow_const (f := fun y : ℝ => 1+y) (continuous_const.add continuous_id) (fun _ => Or.inr (by linarith))
      have c2 : Continuous (fun y : ℝ => (1-y)^(ρ)) :=
        Continuous.rpow_const (f := fun y : ℝ => 1-y) (continuous_const.sub continuous_id) (fun _ => Or.inr (by linarith))
      have c3 : Continuous (fun y : ℝ => 2*ρ*y) := by fun_prop
      exact ((c1.sub c2).sub c3).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      apply HasDerivAt.hasDerivWithinAt
      have a : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
      have b : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
      have a' := a.rpow_const (p := ρ) (Or.inl (by linarith [hx.1]))
      have b' := b.rpow_const (p := ρ) (Or.inl (by linarith [hx.2]))
      have c : HasDerivAt (fun y : ℝ => 2*ρ*y) (2*ρ) x := by
        simpa using (hasDerivAt_id x).const_mul (2*ρ)
      convert (a'.sub b').sub c using 1
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have p1 : 0 < 1 + x := by linarith [hx.1]
      have p2 : 0 < 1 - x := by linarith [hx.2]
      have u := Real.rpow_pos_of_pos p1 (ρ-1)
      have w := Real.rpow_pos_of_pos p2 (ρ-1)
      have uw : 1 ≤ (1+x)^(ρ-1) * (1-x)^(ρ-1) := by
        rw [← Real.mul_rpow p1.le p2.le]
        apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by nlinarith [hx.1])
        linarith
      have : 2 ≤ (1+x)^(ρ-1) + (1-x)^(ρ-1) := by
        nlinarith [sq_nonneg ((1+x)^(ρ-1) - (1-x)^(ρ-1))]
      show 0 ≤ ρ*(1+x)^(ρ-1) + ρ*(1-x)^(ρ-1) - 2*ρ
      nlinarith
  have := hm (Set.left_mem_Icc.2 zero_le_one) hy hy.1
  simp at this
  linarith

theorem key2 {ρ y : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    2 + (1+ρ)*ρ*y^2 ≤ (1+y)^(1+ρ) + (1-y)^(1+ρ) := by
  have hm : MonotoneOn (fun y : ℝ => (1+y)^(1+ρ) + (1-y)^(1+ρ) - (1+ρ)*ρ*y^2) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun y => (1+ρ)*((1+y)^ρ - (1-y)^ρ - 2*ρ*y))
    · have c1 : Continuous (fun y : ℝ => (1+y)^(1+ρ)) :=
        Continuous.rpow_const (f := fun y : ℝ => 1+y) (continuous_const.add continuous_id) (fun _ => Or.inr (by linarith))
      have c2 : Continuous (fun y : ℝ => (1-y)^(1+ρ)) :=
        Continuous.rpow_const (f := fun y : ℝ => 1-y) (continuous_const.sub continuous_id) (fun _ => Or.inr (by linarith))
      have c3 : Continuous (fun y : ℝ => (1+ρ)*ρ*y^2) := by fun_prop
      exact ((c1.add c2).sub c3).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      apply HasDerivAt.hasDerivWithinAt
      have a : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
      have b : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
      have a' := a.rpow_const (p := 1+ρ) (Or.inl (by linarith [hx.1]))
      have b' := b.rpow_const (p := 1+ρ) (Or.inl (by linarith [hx.2]))
      have c : HasDerivAt (fun y : ℝ => (1+ρ)*ρ*y^2) ((1+ρ)*ρ*(2*x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul ((1+ρ)*ρ)
      convert (a'.add b').sub c using 1
      rw [show 1 + ρ - 1 = ρ by ring]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have := key1 h0 h1 (Set.Ioo_subset_Icc_self hx)
      show 0 ≤ (1+ρ)*((1+x)^ρ - (1-x)^ρ - 2*ρ*x)
      exact mul_nonneg (by linarith) (by linarith)
  have := hm (Set.left_mem_Icc.2 zero_le_one) hy hy.1
  simp at this
  linarith

theorem one0 {ρ y : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    1 + ρ*y^2 ≤ ((((1+y)^(1+ρ) + (1-y)^(1+ρ))/2)^(1/(1+ρ)))^2 := by
  have k := key2 h0 h1 hy
  have hb : (1+ρ*y^2)^((1+ρ)/2) ≤ 1 + (1+ρ)/2*(ρ*y^2) :=
    rpow_one_add_le_one_add_mul_self (by nlinarith [mul_nonneg h0 (sq_nonneg y)]) (by linarith) (by linarith)
  have pos : 0 ≤ 1+ρ*y^2 := by positivity
  have h2 : (1+ρ*y^2)^((1+ρ)/2) ≤ ((1+y)^(1+ρ) + (1-y)^(1+ρ))/2 := by linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ 1/(1+ρ) by positivity)
  rw [← Real.rpow_mul pos, show (1+ρ)/2*(1/(1+ρ)) = 1/2 by field_simp, ← Real.sqrt_eq_rpow] at h3
  calc 1+ρ*y^2 = (√(1+ρ*y^2))^2 := (Real.sq_sqrt pos).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

noncomputable def N2 (ρ a b : ℝ) : ℝ := ((a^(1+ρ)+b^(1+ρ))/2)^(1/(1+ρ))

theorem N2_comm (ρ a b : ℝ) : N2 ρ a b = N2 ρ b a := by unfold N2; rw [add_comm (a^(1+ρ))]

theorem N2_nonneg {ρ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ N2 ρ a b := by unfold N2; positivity

theorem one1 {ρ a b : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hb : 0 ≤ b) (hab : b ≤ a) :
    ((a+b)/2)^2 + ρ*((a-b)/2)^2 ≤ (N2 ρ a b)^2 := by
  rcases eq_or_lt_of_le (show 0 ≤ (a+b)/2 by linarith) with hs | hs
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst_vars
    simp
    positivity
  · set s := (a+b)/2 with hsd
    set y := ((a-b)/2)/s with hyd
    have hsy : s*y = (a-b)/2 := by rw [hyd]; field_simp
    have hy : y ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · apply div_nonneg <;> linarith
      · rw [div_le_one hs]; linarith
    have ha' : a = s*(1+y) := by rw [mul_add, hsy]; linarith
    have hb' : b = s*(1-y) := by rw [mul_sub, hsy]; linarith
    have k := one0 h0 h1 hy
    have e : N2 ρ a b = s * (((1+y)^(1+ρ) + (1-y)^(1+ρ))/2)^(1/(1+ρ)) := by
      unfold N2
      rw [ha', hb', Real.mul_rpow hs.le (by linarith [hy.1]), Real.mul_rpow hs.le (by linarith [hy.2]),
        ← mul_add, mul_div_assoc, Real.mul_rpow (by positivity) (by
          have := hy.1; have := hy.2
          have := Real.rpow_nonneg (show 0 ≤ 1+y by linarith) (1+ρ)
          have := Real.rpow_nonneg (show 0 ≤ 1-y by linarith) (1+ρ)
          linarith), ← Real.rpow_mul hs.le,
        mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [e, ← hsy, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg s)]

theorem one {ρ a b : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)/2)^2 + ρ*((a-b)/2)^2 ≤ (N2 ρ a b)^2 := by
  rcases le_total b a with h | h
  · exact one1 h0 h1 hb h
  · have := one1 h0 h1 ha h
    rw [N2_comm]
    nlinarith

theorem two {ρ a b c d : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (1+ρ)*(a*c) + (1-ρ)*(a*d) + (1-ρ)*(b*c) + (1+ρ)*(b*d) ≤ 4*(N2 ρ a b * N2 ρ c d) := by
  have p := one h0 h1 ha hb
  have q := one h0 h1 hc hd
  have n1 := N2_nonneg (ρ := ρ) ha hb
  have n2 := N2_nonneg (ρ := ρ) hc hd
  have m := mul_le_mul p q (by positivity) (by positivity)
  have : (a+b)/2*((c+d)/2) + ρ*((a-b)/2*((c-d)/2)) ≤ N2 ρ a b * N2 ρ c d := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg n1 n2) |>.2
    rw [mul_pow]
    refine le_trans ?_ m
    nlinarith [mul_nonneg h0 (sq_nonneg ((a+b)/2*((c-d)/2) - (a-b)/2*((c+d)/2)))]
  linarith

theorem sum_cons {k : ℕ} (F : (Fin (k+1) → Bool) → ℝ) :
    ∑ x, F x = ∑ x : Fin k → Bool, F (Fin.cons true x) + ∑ x : Fin k → Bool, F (Fin.cons false x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

def ep (b : Bool) : ℝ := if b then -1 else 1

theorem ep_sq (b : Bool) : ep b * ep b = 1 := by cases b <;> simp [ep]

noncomputable def nrm (ρ : ℝ) {k : ℕ} (f : (Fin k → Bool) → ℝ) : ℝ :=
  ((∑ x, f x ^ (1+ρ)) / 2^k) ^ (1/(1+ρ))

theorem nrm_nonneg {ρ : ℝ} {k : ℕ} {f : (Fin k → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ nrm ρ f := by
  unfold nrm
  have : ∀ x, 0 ≤ f x ^ (1+ρ) := fun x => Real.rpow_nonneg (hf x) _
  have := Finset.sum_nonneg (s := Finset.univ) (fun x _ => this x)
  positivity

theorem nrm_rpow {ρ : ℝ} (h0 : 0 ≤ ρ) {k : ℕ} {f : (Fin k → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    nrm ρ f ^ (1+ρ) = (∑ x, f x ^ (1+ρ)) / 2^k := by
  unfold nrm
  have : ∀ x, 0 ≤ f x ^ (1+ρ) := fun x => Real.rpow_nonneg (hf x) _
  have := Finset.sum_nonneg (s := Finset.univ) (fun x _ => this x)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]

theorem nrm_succ {ρ : ℝ} (h0 : 0 ≤ ρ) {k : ℕ} {f : (Fin (k+1) → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    N2 ρ (nrm ρ fun x => f (Fin.cons true x)) (nrm ρ fun x => f (Fin.cons false x)) = nrm ρ f := by
  unfold N2
  rw [nrm_rpow h0 (fun x => hf _), nrm_rpow h0 (fun x => hf _)]
  conv_rhs => rw [nrm, sum_cons]
  congr 1
  rw [pow_succ]
  ring

theorem hyper {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∀ (k : ℕ) (f g : (Fin k → Bool) → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    ∑ x, ∑ y, f x * g y * ∏ i, (1 + ρ * (ep (x i) * ep (y i))) ≤ 4^k * (nrm ρ f * nrm ρ g) := by
  intro k
  induction k with
  | zero =>
    intro f g hf hg
    have e : ∀ f : (Fin 0 → Bool) → ℝ, (∀ x, 0 ≤ f x) → nrm ρ f = f default := by
      intro f hf
      unfold nrm
      rw [Fintype.sum_unique, pow_zero, div_one, ← Real.rpow_mul (hf _),
        mul_one_div_cancel (by linarith), Real.rpow_one]
      first | done | exact congrArg f (Subsingleton.elim _ _)
    rw [e f hf, e g hg, Fintype.sum_unique, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty,
      pow_zero, one_mul, mul_one]
    exact le_of_eq (congrArg₂ (fun a b => f a * g b) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | succ k ih =>
    intro f g hf hg
    have key : ∀ (s t : Bool) , ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        f (Fin.cons s x) * g (Fin.cons t y) *
          ∏ i, (1 + ρ * (ep ((Fin.cons s x : Fin (k+1) → Bool) i) * ep ((Fin.cons t y : Fin (k+1) → Bool) i)))
        ≤ (1 + ρ * (ep s * ep t)) * (4^k * (nrm ρ (fun x => f (Fin.cons s x)) * nrm ρ (fun x => g (Fin.cons t x)))) := by
      intro s t
      have := ih (fun x => f (Fin.cons s x)) (fun x => g (Fin.cons t x)) (fun _ => hf _) (fun _ => hg _)
      have hp : 0 ≤ 1 + ρ * (ep s * ep t) := by
        cases s <;> cases t <;> simp [ep] <;> linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hp)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [sum_cons]
    simp only [sum_cons, Finset.sum_add_distrib]
    have k1 := key true true
    have k2 := key true false
    have k3 := key false true
    have k4 := key false false
    have t := two h0 h1 (nrm_nonneg (ρ := ρ) (f := fun x : Fin k → Bool => f (Fin.cons true x)) fun _ => hf _)
      (nrm_nonneg (ρ := ρ) (f := fun x : Fin k → Bool => f (Fin.cons false x)) fun _ => hf _)
      (nrm_nonneg (ρ := ρ) (f := fun x : Fin k → Bool => g (Fin.cons true x)) fun _ => hg _)
      (nrm_nonneg (ρ := ρ) (f := fun x : Fin k → Bool => g (Fin.cons false x)) fun _ => hg _)
    rw [nrm_succ h0 hf, nrm_succ h0 hg] at t
    have t' := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 4^k by positivity)
    simp only [ep] at k1 k2 k3 k4 ⊢
    norm_num at k1 k2 k3 k4 ⊢
    rw [pow_succ]
    linarith

section Fourier
open scoped Classical
variable {k : ℕ}

noncomputable def chi (W : Finset (Fin k)) (x : Fin k → Bool) : ℝ := ∏ i ∈ W, ep (x i)

noncomputable def F (f : (Fin k → Bool) → ℝ) (W : Finset (Fin k)) : ℝ := ∑ x, f x * chi W x

theorem chi_sum (c : ℝ) (x y : Fin k → Bool) :
    ∑ W : Finset (Fin k), c ^ W.card * (chi W x * chi W y) = ∏ i, (1 + c * (ep (x i) * ep (y i))) := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib]
  rfl

theorem quad (c : ℝ) (f g : (Fin k → Bool) → ℝ) :
    ∑ W, c ^ W.card * (F f W * F g W) = ∑ x, ∑ y, f x * g y * ∏ i, (1 + c * (ep (x i) * ep (y i))) := by
  simp_rw [← chi_sum, F, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun W _ => ?_
  ring

theorem inversion (g : (Fin k → Bool) → ℝ) (y : Fin k → Bool) :
    ∑ W, F g W * chi W y = 2^k * g y := by
  simp_rw [F, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ z, ∑ W, g z * chi W z * chi W y = if z = y then 2^k * g y else 0 := by
    intro z
    have e := chi_sum 1 z y
    simp only [one_pow, one_mul] at e
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, e]
    split_ifs with h
    · subst h
      simp_rw [ep_sq]
      norm_num
      ring
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      revert hi
      cases z i <;> cases y i <;> simp [ep]
  simp_rw [this]
  simp

variable {m B : ℕ}

def rf (block : Fin k → Fin m) (slot : Fin k → Fin B) (x : Fin k → Bool) (s : Fin m → Fin B)
    (b : Fin m → Bool) : Fin k → Bool :=
  fun u => if s (block u) = slot u then b (block u) else x u

theorem chi_rf (block : Fin k → Fin m) (slot : Fin k → Fin B)
    (hi : Function.Injective (fun u => (block u, slot u))) (W : Finset (Fin k))
    (x : Fin k → Bool) (s : Fin m → Fin B) :
    ∑ b, chi W (rf block slot x s b) = if ∀ u ∈ W, s (block u) ≠ slot u then 2^m * chi W x else 0 := by
  split_ifs with h
  · have : ∀ b, chi W (rf block slot x s b) = chi W x := by
      intro b
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [rf, ite_eq_right (h u hu)]
    simp [this]
  · push Not at h
    obtain ⟨u, hu, hs⟩ := h
    have flip : ∀ b : Fin m → Bool, chi W (rf block slot x s (Function.update b (block u) (!b (block u)))) =
        - chi W (rf block slot x s b) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase W _ hu, ← Finset.mul_prod_erase W _ hu, ← neg_mul]
      congr 1
      · simp only [rf, hs, ite_true, Function.update_self]
        cases b (block u) <;> simp [ep]
      · refine Finset.prod_congr rfl fun v hv => ?_
        simp only [rf]
        by_cases hv' : s (block v) = slot v
        · rw [ite_eq_left hv', ite_eq_left hv', Function.update_of_ne]
          intro hb
          apply (Finset.mem_erase.1 hv).1
          apply hi
          show (block v, slot v) = (block u, slot u)
          rw [← hv', ← hs, hb]
        · rw [ite_eq_right hv', ite_eq_right hv']
    have inv : Function.Involutive (fun b : Fin m → Bool => Function.update b (block u) (!b (block u))) := by
      intro b
      simp
    have e := Equiv.sum_comp (inv.toPerm _) (fun b => chi W (rf block slot x s b))
    have e2 : ∑ b, chi W (rf block slot x s ((inv.toPerm _) b)) = - ∑ b, chi W (rf block slot x s b) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => flip b
    linarith

noncomputable def lam (block : Fin k → Fin m) (slot : Fin k → Fin B) (W : Finset (Fin k)) : ℝ :=
  ((Finset.univ.filter fun s : Fin m → Fin B => ∀ u ∈ W, s (block u) ≠ slot u).card : ℝ)

theorem form (block : Fin k → Fin m) (slot : Fin k → Fin B)
    (hi : Function.Injective (fun u => (block u, slot u))) (f g : (Fin k → Bool) → ℝ) :
    2^k * ∑ x, ∑ s, ∑ b, f x * g (rf block slot x s b) = 2^m * ∑ W, lam block slot W * (F f W * F g W) := by
  have h : ∀ (x : Fin k → Bool) (s : Fin m → Fin B), 2^k * ∑ b, f x * g (rf block slot x s b) =
      ∑ W, if ∀ u ∈ W, s (block u) ≠ slot u then 2^m * (F g W * (f x * chi W x)) else 0 := by
    intro x s
    calc 2^k * ∑ b, f x * g (rf block slot x s b)
        = ∑ b, f x * ∑ W, F g W * chi W (rf block slot x s b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [inversion]; ring
      _ = ∑ W, f x * F g W * ∑ b, chi W (rf block slot x s b) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [chi_rf block slot hi]
          split_ifs <;> ring
  calc 2^k * ∑ x, ∑ s, ∑ b, f x * g (rf block slot x s b)
      = ∑ x : Fin k → Bool, ∑ s : Fin m → Fin B, ∑ W, if ∀ u ∈ W, s (block u) ≠ slot u then 2^m * (F g W * (f x * chi W x)) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => h x s
    _ = ∑ x, ∑ W, lam block slot W * (2^m * (F g W * (f x * chi W x))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        conv_rhs => rw [F, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

theorem lam_le (hB : 0 < B) (block : Fin k → Fin m) (slot : Fin k → Fin B)
    (hi : Function.Injective (fun u => (block u, slot u))) (W : Finset (Fin k)) :
    lam block slot W ≤ (B:ℝ)^m * (1 - 1/(B:ℝ))^W.card := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have e : (Finset.univ.filter fun s : Fin m → Fin B => ∀ u ∈ W, s (block u) ≠ slot u) =
      Fintype.piFinset fun v => Finset.univ \ (W.filter fun u => block u = v).image slot := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_sdiff,
      Finset.mem_image, not_exists, not_and]
    constructor
    · rintro h v u ⟨hu, rfl⟩ hs
      exact h u hu hs.symm
    · intro h u hu hs
      exact h (block u) u ⟨hu, rfl⟩ hs.symm
  have c : ∀ v, ((W.filter fun u => block u = v).image slot).card = (W.filter fun u => block u = v).card := by
    intro v
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp at ha hb
    apply hi
    show (block a, slot a) = (block b, slot b)
    rw [ha.2, hb.2, hab]
  have tot : W.card = ∑ v, (W.filter fun u => block u = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  unfold lam
  rw [e, Fintype.card_piFinset, Nat.cast_prod, tot, ← Finset.prod_pow_eq_pow_sum,
    show (B:ℝ)^m = ∏ _v : Fin m, (B:ℝ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
  have hle : ((W.filter fun u => block u = v).image slot).card ≤ B := by
    simpa using Finset.card_le_univ ((W.filter fun u => block u = v).image slot)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hle, c]
  have ber := one_add_mul_le_pow (a := -(1/(B:ℝ))) (by
    have : 1/(B:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    linarith) (W.filter fun u => block u = v).card
  rw [← sub_eq_add_neg] at ber
  have := mul_le_mul_of_nonneg_left ber (show (0:ℝ) ≤ B by linarith)
  refine le_trans (le_of_eq ?_) this
  field_simp
  ring

theorem rect (hB : 0 < B) (block : Fin k → Fin m) (slot : Fin k → Fin B)
    (hi : Function.Injective (fun u => (block u, slot u))) (f g : (Fin k → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∑ x, ∑ s, ∑ b, f x * g (rf block slot x s b) ≤
      2^k * B^m * 2^m * (nrm (1-1/(B:ℝ)) f * nrm (1-1/(B:ℝ)) g) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have i0 : 0 < 1/(B:ℝ) := by positivity
  have i1 : 1/(B:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
  set ρ := 1 - 1/(B:ℝ) with hρ
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ < 1 := by linarith
  have nn : ∀ W, 0 ≤ lam block slot W := fun W => Nat.cast_nonneg _
  have one : ∀ f : (Fin k → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      ∑ W, lam block slot W * (F f W * F f W) ≤ B^m * 4^k * (nrm ρ f)^2 := by
    intro f hf
    have := hyper h0 h1 k f f hf hf
    rw [← quad] at this
    calc ∑ W, lam block slot W * (F f W * F f W)
        ≤ ∑ W, B^m * (ρ^W.card * (F f W * F f W)) := by
          refine Finset.sum_le_sum fun W _ => ?_
          rw [← mul_assoc (_ ^ m : ℝ)]
          exact mul_le_mul_of_nonneg_right (lam_le hB block slot hi W) (mul_self_nonneg _)
      _ = B^m * ∑ W, ρ^W.card * (F f W * F f W) := by rw [Finset.mul_sum]
      _ ≤ B^m * (4^k * (nrm ρ f * nrm ρ f)) := by gcongr
      _ = _ := by ring
  have cs : (∑ W, lam block slot W * (F f W * F g W))^2 ≤
      (∑ W, lam block slot W * (F f W * F f W)) * ∑ W, lam block slot W * (F g W * F g W) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun W => √(lam block slot W) * F f W)
      (fun W => √(lam block slot W) * F g W)
    have e : ∀ a b : Finset (Fin k) → ℝ, ∀ W, (√(lam block slot W) * a W) * (√(lam block slot W) * b W) =
        lam block slot W * (a W * b W) := by
      intro a b W
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (nn W)]
    simp_rw [sq (√(lam block slot _) * _), e] at this
    exact this
  have n1 := nrm_nonneg (ρ := ρ) hf
  have n2 := nrm_nonneg (ρ := ρ) hg
  have b : ∑ W, lam block slot W * (F f W * F g W) ≤ B^m * 4^k * (nrm ρ f * nrm ρ g) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine cs.trans ((mul_le_mul (one f hf) (one g hg)
      (Finset.sum_nonneg fun W _ => mul_nonneg (nn W) (mul_self_nonneg _)) (by positivity)).trans (le_of_eq ?_))
    ring
  have fm := form block slot hi f g
  have p2 : (0:ℝ) < 2^k := by positivity
  apply le_of_mul_le_mul_left _ p2
  rw [fm]
  have := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^m by positivity)
  refine this.trans (le_of_eq ?_)
  rw [show (4:ℝ)^k = 2^k*2^k by rw [← mul_pow]; norm_num]
  ring

noncomputable def ind (A : (Fin k → Bool) → ℕ) (l : ℕ) (x : Fin k → Bool) : ℝ := if A x = l then 1 else 0

theorem ind_nonneg (A : (Fin k → Bool) → ℕ) (l : ℕ) (x : Fin k → Bool) : 0 ≤ ind A l x := by
  unfold ind; split_ifs <;> norm_num

theorem nrm_ind {ρ : ℝ} (h0 : 0 ≤ ρ) (A : (Fin k → Bool) → ℕ) (l : ℕ) :
    nrm ρ (ind A l) = ((∑ x, ind A l x) / 2^k)^(1/(1+ρ)) := by
  unfold nrm
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ind
  split_ifs
  · simp
  · exact Real.zero_rpow (by linarith)

theorem sum_ind_le (A : (Fin k → Bool) → ℕ) (I : Finset ℕ) :
    ∑ l ∈ I, (∑ x, ind A l x) / 2^k ≤ 1 := by
  rw [← Finset.sum_div, div_le_one (by positivity), Finset.sum_comm]
  calc ∑ x, ∑ l ∈ I, ind A l x ≤ ∑ _x : Fin k → Bool, (1:ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold ind
        rw [Finset.sum_ite_eq]
        split_ifs <;> norm_num
    _ = 2^k := by simp

theorem ind_pair (A C : (Fin k → Bool) → ℕ) (x y : Fin k → Bool) :
    ∑ l ∈ Finset.univ.image A, ind A l x * ind C l y = if A x = C y then 1 else 0 := by
  unfold ind
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  simp only [eq_comm]

theorem perI (hB : 0 < B) (block : Fin k → Fin m) (slot : Fin k → Fin B)
    (hi : Function.Injective (fun u => (block u, slot u))) (A C : (Fin k → Bool) → ℕ) :
    ∑ x, ∑ s, ∑ b, (if A x = C (rf block slot x s b) then (1:ℝ) else 0) ≤
      2^k * B^m * 2^m * ((∑ x, ∑ y, if A x = C y then (1:ℝ) else 0) / 4^k) ^ (2*(B:ℝ)-1)⁻¹ := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have i1 : 1/(B:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
  have h0 : 0 ≤ 1 - 1/(B:ℝ) := by linarith
  set I := Finset.univ.image A
  let a : ℕ → ℝ := fun l => (∑ x, ind A l x) / 2^k
  let c : ℕ → ℝ := fun l => (∑ x, ind C l x) / 2^k
  have ha : ∀ l, 0 ≤ a l := fun l => div_nonneg (Finset.sum_nonneg fun x _ => ind_nonneg _ _ _) (by positivity)
  have hc : ∀ l, 0 ≤ c l := fun l => div_nonneg (Finset.sum_nonneg fun x _ => ind_nonneg _ _ _) (by positivity)
  set p : ℝ := 2*(B:ℝ)-1 with hp
  have p1 : 1 ≤ p := by linarith
  have e1 : ∑ x : Fin k → Bool, ∑ s : Fin m → Fin B, ∑ b : Fin m → Bool, (if A x = C (rf block slot x s b) then (1:ℝ) else 0) =
      ∑ l ∈ I, ∑ x : Fin k → Bool, ∑ s : Fin m → Fin B, ∑ b : Fin m → Bool, ind A l x * ind C l (rf block slot x s b) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ind_pair A C _ _
  have e2 : ∀ l ∈ I, ∑ x : Fin k → Bool, ∑ s : Fin m → Fin B, ∑ b : Fin m → Bool, ind A l x * ind C l (rf block slot x s b) ≤
      2^k * B^m * 2^m * (√(a l * c l) * (√(a l * c l))^p⁻¹) := by
    intro l _
    have := rect hB block slot hi (ind A l) (ind C l) (ind_nonneg A l) (ind_nonneg C l)
    rw [nrm_ind h0, nrm_ind h0, ← Real.mul_rpow (ha l) (hc l)] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    show (a l * c l) ^ (1/(1+(1-1/(B:ℝ)))) = _
    have nn := mul_nonneg (ha l) (hc l)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul nn, ← Real.rpow_add_of_nonneg nn (by positivity) (by positivity)]
    congr 1
    have : (2*(B:ℝ)-1) ≠ 0 := by linarith
    have h3 : 1+(1-1/(B:ℝ)) = (2*(B:ℝ)-1)/B := by field_simp; ring
    rw [h3, hp]
    field_simp
    ring
  have w := Real.inner_le_weight_mul_Lp_of_nonneg I p1 (fun l => √(a l * c l)) (fun l => (√(a l * c l))^p⁻¹)
    (fun l => Real.sqrt_nonneg _) (fun l => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have e3 : ∀ l, √(a l * c l) * ((√(a l * c l))^p⁻¹)^p = a l * c l := by
    intro l
    rw [← Real.rpow_mul (Real.sqrt_nonneg _), inv_mul_cancel₀ (by linarith), Real.rpow_one,
      Real.mul_self_sqrt (mul_nonneg (ha l) (hc l))]
  simp only [e3] at w
  have e4 : ∑ l ∈ I, √(a l * c l) ≤ 1 := by
    have q : ∀ l ∈ I, √(a l * c l) ≤ (a l + c l)/2 := by
      intro l _
      apply Real.sqrt_le_iff.2
      have := ha l
      have := hc l
      exact ⟨by linarith, by nlinarith [sq_nonneg (a l - c l)]⟩
    have := Finset.sum_le_sum q
    rw [← Finset.sum_div, Finset.sum_add_distrib] at this
    have s1 : ∑ l ∈ I, a l ≤ 1 := sum_ind_le A I
    have s2 : ∑ l ∈ I, c l ≤ 1 := sum_ind_le C I
    linarith
  have e5 : ∑ l ∈ I, a l * c l = (∑ x, ∑ y, if A x = C y then (1:ℝ) else 0) / 4^k := by
    have : ∀ l, a l * c l = (∑ x, ∑ y, ind A l x * ind C l y) / 4^k := by
      intro l
      show _ / _ * (_ / _) = _
      rw [div_mul_div_comm, Finset.sum_mul_sum, ← mul_pow]
      norm_num
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => ind_pair A C x y
  rw [e5] at w
  have e6 : (∑ l ∈ I, √(a l * c l))^(1-p⁻¹) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _) e4
      (by have := inv_le_one_of_one_le₀ p1; linarith)
  have vn : 0 ≤ (∑ x, ∑ y, if A x = C y then (1:ℝ) else 0) / 4^k := by
    rw [← e5]; exact Finset.sum_nonneg fun l _ => mul_nonneg (ha l) (hc l)
  rw [e1]
  refine (Finset.sum_le_sum e2).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine w.trans ?_
  exact mul_le_of_le_one_left (Real.rpow_nonneg vn _) e6

theorem univ_irrel {α : Type*} (i j : Fintype α) : @Finset.univ α i = @Finset.univ α j := by
  rw [Subsingleton.elim i j]

end Fourier
theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m B h : Nat), 0 < B →
  ∀ (block : Fin k → Fin m) (slot : Fin k → Fin B),
    Function.Injective (fun u => (block u, slot u)) →
    ∀ (L R : Fin h → (Fin k → Bool) → Nat),
      let accepted := fun x y => ∃ i, L i x = R i y
      let cells : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
      let V := (cells.filter (fun z => accepted z.1 z.2)).card
      let trials : Finset ((Fin k → Bool) × (Fin m → Fin B) × (Fin m → Bool)) := Finset.univ
      let M := (trials.filter (fun z => accepted z.1 (fun u =>
        if z.2.1 (block u) = slot u then z.2.2 (block u) else z.1 u))).card
      let p := 2*B-1
      M^p * 2^(2*k) ≤ trials.card^p * h^p * V) := by
  intro k m B h hB block slot hi L R accepted cells V trials M p
  classical
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hcells : cells = Finset.univ := univ_irrel _ _
  have htr : trials = Finset.univ := univ_irrel _ _
  have hT : trials.card = 2^k * B^m * 2^m := by
    rw [htr]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring
  have rfe : ∀ z : (Fin k → Bool) × (Fin m → Fin B) × (Fin m → Bool),
      (fun u => if z.2.1 (block u) = slot u then z.2.2 (block u) else z.1 u) = rf block slot z.1 z.2.1 z.2.2 := by
    intro z
    funext u
    unfold rf
    congr
  have hV : (V:ℝ) = ∑ x, ∑ y, if accepted x y then (1:ℝ) else 0 := by
    simp only [V]
    rw [hcells]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr
  have hM : (M:ℝ) = ∑ x, ∑ s, ∑ b, if accepted x (rf block slot x s b) then (1:ℝ) else 0 := by
    simp only [M]
    rw [htr]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    have := rfe (x, s, b)
    simp only at this
    rw [this]
  have hp : ((p:ℕ):ℝ) = 2*(B:ℝ)-1 := by
    simp only [p]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp0 : p ≠ 0 := by simp only [p]; omega
  have T0 : (0:ℝ) ≤ 2^k * B^m * 2^m := by positivity
  have V0 : (0:ℝ) ≤ V / 4^k := by positivity
  have step : ∀ i, ∑ x, ∑ s, ∑ b, (if L i x = R i (rf block slot x s b) then (1:ℝ) else 0) ≤
      2^k * B^m * 2^m * ((V:ℝ)/4^k)^((p:ℕ):ℝ)⁻¹ := by
    intro i
    have q := perI hB block slot hi (L i) (R i)
    rw [← hp] at q
    refine le_trans (le_trans (le_of_eq ?_) q) ?_
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      congr
    · apply mul_le_mul_of_nonneg_left _ T0
      apply Real.rpow_le_rpow _ _ (by positivity)
      · apply div_nonneg _ (by positivity)
        exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
      · rw [hV]
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hh : L i x = R i y
        · have : accepted x y := ⟨i, hh⟩
          simp [hh, this]
        · rw [ite_eq_right hh]
          split_ifs <;> norm_num
  have union : (M:ℝ) ≤ ∑ i, ∑ x, ∑ s, ∑ b, (if L i x = R i (rf block slot x s b) then (1:ℝ) else 0) := by
    rw [hM]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have nn : ∀ i ∈ Finset.univ, (0:ℝ) ≤ if L i x = R i (rf block slot x s b) then (1:ℝ) else 0 :=
      fun i _ => by split_ifs <;> norm_num
    by_cases hh : accepted x (rf block slot x s b)
    · rw [ite_eq_left hh]
      obtain ⟨i, hi'⟩ := hh
      refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ i))
      rw [ite_eq_left hi']
    · rw [ite_eq_right hh]
      exact Finset.sum_nonneg nn
  have fin : (M:ℝ) ≤ h * (2^k * B^m * 2^m * ((V:ℝ)/4^k)^((p:ℕ):ℝ)⁻¹) := by
    refine union.trans ((Finset.sum_le_sum fun i _ => step i).trans (le_of_eq ?_))
    simp
  have fp := pow_le_pow_left₀ (Nat.cast_nonneg M) fin p
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow V0 hp0] at fp
  have goal : (M:ℝ)^p * 2^(2*k) ≤ (2^k * B^m * 2^m)^p * h^p * V := by
    have p4 : (0:ℝ) < 4^k := by positivity
    have := mul_le_mul_of_nonneg_right fp p4.le
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [hT]
  exact_mod_cast goal

end PEqualNP.Outside.L_lib_1749

theorem PEqualNP.Outside.L_lib_1749 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m B h : Nat), 0 < B →
  ∀ (block : Fin k → Fin m) (slot : Fin k → Fin B),
    Function.Injective (fun u => (block u, slot u)) →
    ∀ (L R : Fin h → (Fin k → Bool) → Nat),
      let accepted := fun x y => ∃ i, L i x = R i y
      let cells : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
      let V := (cells.filter (fun z => accepted z.1 z.2)).card
      let trials : Finset ((Fin k → Bool) × (Fin m → Fin B) × (Fin m → Bool)) := Finset.univ
      let M := (trials.filter (fun z => accepted z.1 (fun u =>
        if z.2.1 (block u) = slot u then z.2.2 (block u) else z.1 u))).card
      let p := 2*B-1
      M^p * 2^(2*k) ≤ trials.card^p * h^p * V) := by
  exact PEqualNP.Outside.L_lib_1749.main
