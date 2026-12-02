import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_583

open Finset

theorem farkas_fin : ∀ (n : ℕ) {ι : Type} [Fintype ι] (A : ι → Fin n → ℚ) (b : ι → ℚ),
    (∃ x : Fin n → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ l : ι → ℚ, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = 0) ∧ ∑ i, l i * b i < 0) := by
  intro n
  induction n with
  | zero =>
    intro ι _ A b
    classical
    by_cases h : ∀ i, 0 ≤ b i
    · left; exact ⟨Fin.elim0, fun i => by simpa using h i⟩
    · right
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      refine ⟨fun i => if i = i0 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num,
        fun j => j.elim0, ?_⟩
      simpa using hi0
  | succ n ih =>
    intro ι _ A b
    classical
    let coef : ι ⊕ (ι × ι) → ι → ℚ := fun k i =>
      match k with
      | Sum.inl z => if A z 0 = 0 ∧ i = z then 1 else 0
      | Sum.inr (p, q) => if 0 < A p 0 ∧ A q 0 < 0 then
          (if i = p then -A q 0 else 0) + (if i = q then A p 0 else 0) else 0
    have coef_nonneg : ∀ k i, 0 ≤ coef k i := by
      intro k i
      rcases k with z | ⟨p, q⟩
      · simp only [coef]; split_ifs <;> norm_num
      · by_cases h1 : 0 < A p 0 ∧ A q 0 < 0
        · simp only [coef, h1, and_self, ite_true]
          have := h1.1; have := h1.2
          split_ifs <;> linarith
        · simp [coef, h1]
    have coef_zero : ∀ k, ∑ i, coef k i * A i 0 = 0 := by
      intro k
      rcases k with z | ⟨p, q⟩
      · simp only [coef]
        by_cases hz : A z 0 = 0
        · simp [hz]
        · simp [hz]
      · simp only [coef]
        by_cases h : 0 < A p 0 ∧ A q 0 < 0
        · simp only [h, and_self, ite_true, add_mul, sum_add_distrib, ite_mul, zero_mul,
            sum_ite_eq', mem_univ]
          ring
        · simp [h]
    let A' : ι ⊕ (ι × ι) → Fin n → ℚ := fun k j => ∑ i, coef k i * A i j.succ
    let b' : ι ⊕ (ι × ι) → ℚ := fun k => ∑ i, coef k i * b i
    rcases ih A' b' with ⟨x', hx'⟩ | ⟨l', hl0, hlA, hlb⟩
    · left
      let S : ι → ℚ := fun i => ∑ j, A i j.succ * x' j
      let r : ι → ℚ := fun i => b i - S i
      have hk : ∀ k, 0 ≤ ∑ i, coef k i * r i := by
        intro k
        have h1 := hx' k
        have e1 : ∑ j, A' k j * x' j = ∑ i, coef k i * S i := by
          simp only [A', S, sum_mul, mul_sum, mul_assoc]
          exact sum_comm
        simp only [r, mul_sub, sum_sub_distrib]
        rw [e1] at h1
        simp only [b'] at h1
        linarith
      have hZ : ∀ z, A z 0 = 0 → 0 ≤ r z := by
        intro z hz
        have := hk (Sum.inl z)
        simpa [coef, hz] using this
      have hPN : ∀ p q, 0 < A p 0 → A q 0 < 0 → 0 ≤ -A q 0 * r p + A p 0 * r q := by
        intro p q hp hq
        have := hk (Sum.inr (p, q))
        simp only [coef, hp, hq, and_self, ite_true, add_mul, sum_add_distrib, ite_mul,
          zero_mul, sum_ite_eq', mem_univ] at this
        exact this

      have hx0 : ∃ x0 : ℚ, ∀ i, A i 0 * x0 ≤ r i := by
        by_cases hN : ∃ q, A q 0 < 0
        · obtain ⟨q0, hq0⟩ := hN
          obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (univ.filter fun q => A q 0 < 0)
            (fun q => r q / A q 0) ⟨q0, by simp [hq0]⟩
          simp only [mem_filter, mem_univ, true_and] at hq hmax
          refine ⟨r q / A q 0, fun i => ?_⟩
          rcases lt_trichotomy (A i 0) 0 with hi | hi | hi
          · have h := mul_le_mul_of_nonpos_left (hmax i hi) hi.le
            calc A i 0 * (r q / A q 0) ≤ A i 0 * (r i / A i 0) := h
              _ = r i := by field_simp [hi.ne]
          · rw [hi, zero_mul]; exact hZ i hi
          · have := hPN i q hi hq
            rw [mul_div_assoc', div_le_iff_of_neg hq]
            nlinarith
        · push Not at hN
          by_cases hP : ∃ p, 0 < A p 0
          · obtain ⟨p0, hp0⟩ := hP
            obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (univ.filter fun p => 0 < A p 0)
              (fun p => r p / A p 0) ⟨p0, by simp [hp0]⟩
            simp only [mem_filter, mem_univ, true_and] at hp hmin
            refine ⟨r p / A p 0, fun i => ?_⟩
            rcases lt_trichotomy (A i 0) 0 with hi | hi | hi
            · exact absurd (hN i) (not_le.mpr hi)
            · rw [hi, zero_mul]; exact hZ i hi
            · have := hmin i hi
              rw [← le_div_iff₀' hi]
              exact this
          · push Not at hP
            refine ⟨0, fun i => ?_⟩
            have : A i 0 = 0 := le_antisymm (hP i) (hN i)
            rw [mul_zero]; exact hZ i this
      obtain ⟨x0, hx0⟩ := hx0
      refine ⟨Fin.cons x0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := hx0 i
      simp only [r, S] at this
      linarith
    · right
      have swap : ∀ f : ι → ℚ, ∑ i, (∑ k, l' k * coef k i) * f i =
          ∑ k, l' k * ∑ i, coef k i * f i := by
        intro f
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      refine ⟨fun i => ∑ k, l' k * coef k i, ?_, ?_, ?_⟩
      · intro i; exact sum_nonneg fun k _ => mul_nonneg (hl0 k) (coef_nonneg k i)
      · intro j
        rw [swap (fun i => A i j)]
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [coef_zero]
        · exact hlA j
      · rw [swap b]; exact hlb

theorem farkas {κ ι : Type} [Fintype κ] [Fintype ι] (A : ι → κ → ℚ) (b : ι → ℚ) :
    (∃ x : κ → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ l : ι → ℚ, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = 0) ∧ ∑ i, l i * b i < 0) := by
  classical
  let e := Fintype.equivFin κ
  rcases farkas_fin (Fintype.card κ) (fun i j => A i (e.symm j)) b with ⟨x, hx⟩ | ⟨l, h0, hA, hb⟩
  · left
    refine ⟨fun j => x (e j), fun i => ?_⟩
    have h := Equiv.sum_comp e (fun j => A i (e.symm j) * x j)
    simp only [Equiv.symm_apply_apply] at h
    show ∑ j, A i j * x (e j) ≤ b i
    rw [h]; exact hx i
  · right
    refine ⟨l, h0, fun j => ?_, hb⟩
    simpa using hA (e j)

theorem l1_dual {R C : Type} [Fintype R] [Fintype C] (A : R → C → ℚ) (b : R → ℚ)
    (hfeas : ∃ x0 : C → ℚ, ∀ r, ∑ c, A r c * x0 c = b r) :
    ∃ x : C → ℚ, ∃ y : R → ℚ, (∀ r, ∑ c, A r c * x c = b r) ∧
      (∀ c, |∑ r, y r * A r c| ≤ 1) ∧ ∑ c, |x c| ≤ ∑ r, y r * b r := by
  classical
  obtain ⟨x0, hx0⟩ := hfeas

  let M : R ⊕ R ⊕ C ⊕ C ⊕ C ⊕ C ⊕ Unit → C ⊕ C ⊕ R → ℚ :=
    Sum.elim (fun r => Sum.elim (fun c => A r c) (Sum.elim (fun c => -A r c) (fun _ => 0)))
    (Sum.elim (fun r => Sum.elim (fun c => -A r c) (Sum.elim (fun c => A r c) (fun _ => 0)))
    (Sum.elim (fun c => Sum.elim (fun c' => if c' = c then -1 else 0) (fun _ => 0))
    (Sum.elim (fun c => Sum.elim (fun _ => 0) (Sum.elim (fun c' => if c' = c then -1 else 0)
        (fun _ => 0)))
    (Sum.elim (fun c => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun r => A r c)))
    (Sum.elim (fun c => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun r => -A r c)))
    (fun _ => Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun r => -b r))))))))
  let rhs : R ⊕ R ⊕ C ⊕ C ⊕ C ⊕ C ⊕ Unit → ℚ :=
    Sum.elim b (Sum.elim (fun r => -b r) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))))))
  rcases farkas M rhs with ⟨v, hv⟩ | ⟨l, hl0, hlM, hlb⟩
  · let xp : C → ℚ := fun c => v (Sum.inl c)
    let xm : C → ℚ := fun c => v (Sum.inr (Sum.inl c))
    let y : R → ℚ := fun r => v (Sum.inr (Sum.inr r))
    have h1 : ∀ r, ∑ c, A r c * xp c + ∑ c, -A r c * xm c ≤ b r := by
      intro r; have := hv (Sum.inl r); simpa [M, rhs, Fintype.sum_sum_type] using this
    have h2 : ∀ r, ∑ c, -A r c * xp c + ∑ c, A r c * xm c ≤ -b r := by
      intro r; have := hv (Sum.inr (Sum.inl r)); simpa [M, rhs, Fintype.sum_sum_type] using this
    have h3 : ∀ c, 0 ≤ xp c := by
      intro c; have := hv (Sum.inr (Sum.inr (Sum.inl c)))
      simp [M, rhs, Fintype.sum_sum_type] at this; linarith
    have h4 : ∀ c, 0 ≤ xm c := by
      intro c; have := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))
      simp [M, rhs, Fintype.sum_sum_type] at this; linarith
    have h5 : ∀ c, ∑ r, A r c * y r ≤ 1 := by
      intro c; have := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
      simpa [M, rhs, Fintype.sum_sum_type] using this
    have h6 : ∀ c, ∑ r, -A r c * y r ≤ 1 := by
      intro c; have := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))
      simpa [M, rhs, Fintype.sum_sum_type] using this
    have h7 : ∑ c, xp c + ∑ c, xm c + ∑ r, -b r * y r ≤ 0 := by
      have := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
      simp [M, rhs, Fintype.sum_sum_type] at this
      simp only [xp, xm, y, neg_mul, sum_neg_distrib]; linarith
    refine ⟨fun c => xp c - xm c, y, fun r => ?_, fun c => ?_, ?_⟩
    · have a1 := h1 r; have a2 := h2 r
      simp only [neg_mul, sum_neg_distrib] at a1 a2
      simp only [mul_sub, sum_sub_distrib]; linarith
    · have a5 := h5 c; have a6 := h6 c
      simp only [neg_mul, sum_neg_distrib] at a6
      rw [abs_le]; constructor
      · simp only [mul_comm (y _)]; linarith
      · simp only [mul_comm (y _)]; linarith
    · have : ∀ c, |xp c - xm c| ≤ xp c + xm c := by
        intro c; rw [abs_le]; constructor <;> linarith [h3 c, h4 c]
      calc ∑ c, |xp c - xm c| ≤ ∑ c, (xp c + xm c) := sum_le_sum fun c _ => this c
        _ = ∑ c, xp c + ∑ c, xm c := sum_add_distrib
        _ ≤ ∑ r, y r * b r := by
          simp only [neg_mul, sum_neg_distrib] at h7
          simp only [mul_comm (y _)]; linarith
  · exfalso
    let ap : R → ℚ := fun r => l (Sum.inl r)
    let am : R → ℚ := fun r => l (Sum.inr (Sum.inl r))
    let mp : C → ℚ := fun c => l (Sum.inr (Sum.inr (Sum.inl c)))
    let mm : C → ℚ := fun c => l (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))
    let np : C → ℚ := fun c => l (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
    let nm : C → ℚ := fun c => l (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))
    let g : ℚ := l (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    have hmp : ∀ c, 0 ≤ mp c := fun c => hl0 _
    have hmm : ∀ c, 0 ≤ mm c := fun c => hl0 _
    have hnp : ∀ c, 0 ≤ np c := fun c => hl0 _
    have hnm : ∀ c, 0 ≤ nm c := fun c => hl0 _
    have hg : 0 ≤ g := hl0 _
    let P : C → ℚ := fun c => ∑ r, (ap r - am r) * A r c
    have c1 : ∀ c, P c - mp c + g = 0 := by
      intro c; have := hlM (Sum.inl c)
      simp [M, Fintype.sum_sum_type] at this
      simp only [P, sub_mul, sum_sub_distrib]; linarith
    have c2 : ∀ c, -P c - mm c + g = 0 := by
      intro c; have := hlM (Sum.inr (Sum.inl c))
      simp [M, Fintype.sum_sum_type] at this
      simp only [P, sub_mul, sum_sub_distrib]; linarith
    have c3 : ∀ r, ∑ c, (np c - nm c) * A r c - g * b r = 0 := by
      intro r; have := hlM (Sum.inr (Sum.inr r))
      simp [M, Fintype.sum_sum_type] at this
      simp only [sub_mul, sum_sub_distrib]; linarith
    have cb : ∑ r, (ap r - am r) * b r + ∑ c, (np c + nm c) < 0 := by
      simp [rhs, Fintype.sum_sum_type] at hlb
      simp only [sub_mul, sum_sub_distrib, sum_add_distrib]; linarith
    have hP : ∀ c, |P c| ≤ g := by
      intro c; rw [abs_le]; constructor <;> linarith [c1 c, c2 c, hmp c, hmm c]
    have key : g * ∑ r, (ap r - am r) * b r = ∑ c, (np c - nm c) * P c := by
      have : ∀ r, g * b r = ∑ c, (np c - nm c) * A r c := fun r => by linarith [c3 r]
      calc g * ∑ r, (ap r - am r) * b r = ∑ r, (ap r - am r) * (g * b r) := by
            rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
        _ = ∑ r, (ap r - am r) * ∑ c, (np c - nm c) * A r c := by simp only [this]
        _ = ∑ c, (np c - nm c) * P c := by
            simp only [P, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by ring
    have lb : -(g * ∑ c, (np c + nm c)) ≤ ∑ c, (np c - nm c) * P c := by
      rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib, mul_sum]
      apply sum_le_sum; intro c _
      have h1 : |(np c - nm c) * P c| ≤ (np c + nm c) * g := by
        rw [abs_mul]
        have : |np c - nm c| ≤ np c + nm c := by
          rw [abs_le]; constructor <;> linarith [hnp c, hnm c]
        exact mul_le_mul this (hP c) (abs_nonneg _) (by linarith [hnp c, hnm c])
      have := neg_abs_le ((np c - nm c) * P c)
      linarith
    rcases hg.lt_or_eq with hgp | hg0
    · have : g * (∑ r, (ap r - am r) * b r + ∑ c, (np c + nm c)) ≥ 0 := by
        rw [mul_add]; linarith
      have := (mul_nonneg_iff_of_pos_left hgp).mp this
      linarith
    · have hP0 : ∀ c, P c = 0 := fun c => by
        have := hP c; rw [← hg0] at this; exact abs_nonpos_iff.mp this
      have : ∑ r, (ap r - am r) * b r = 0 := by
        calc ∑ r, (ap r - am r) * b r = ∑ r, (ap r - am r) * ∑ c, A r c * x0 c := by
              simp only [hx0]
          _ = ∑ c, x0 c * P c := by
              simp only [P, mul_sum]; rw [sum_comm]
              exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by ring
          _ = 0 := by simp [hP0]
      have : 0 ≤ ∑ c, (np c + nm c) := sum_nonneg fun c _ => by linarith [hnp c, hnm c]
      linarith

open Equiv

section
variable [inst : ∀ Z : Prop, Decidable Z] {n : ℕ} (H : Finset (Fin n × Fin n))

def eps (s : Finset (Fin n × Fin n)) (π : Perm (Fin n)) : ℚ :=
  ∏ i, if (i, π i) ∈ s then -1 else 1

def matH (w : Fin n × Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if (i, j) ∈ H then w (i, j) else 0

def mono (w : Fin n × Fin n → ℚ) (π : Perm (Fin n)) : ℚ := ∏ i, matH H w i (π i)

def TT : Finset (Perm (Fin n)) := univ.filter (fun π : Perm (Fin n) => ∀ i, (i, π i) ∈ H)

def Am (π : Perm (Fin n)) (s : Finset (Fin n × Fin n)) : ℚ :=
  if π ∈ TT H then ((Perm.sign π : ℤ) : ℚ) * eps s π else 0

def wv (s : Finset (Fin n × Fin n)) : Fin n × Fin n → ℚ := fun e => if e ∈ s then -1 else 1

lemma det_rows (M : Matrix (Fin n) (Fin n) ℚ) :
    M.det = ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℚ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

lemma perm_rows (M : Matrix (Fin n) (Fin n) ℚ) :
    M.permanent = ∑ σ : Perm (Fin n), ∏ i, M i (σ i) := by
  rw [← Matrix.permanent_transpose]; rfl

lemma mono_notT (w) (π : Perm (Fin n)) (h : π ∉ TT H) : mono H w π = 0 := by
  simp only [TT, mem_filter, mem_univ, true_and, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [matH, hi])

lemma mono_T (w) (π : Perm (Fin n)) (h : π ∈ TT H) : mono H w π = ∏ i, w (i, π i) := by
  simp only [TT, mem_filter, mem_univ, true_and] at h
  exact prod_congr rfl fun i _ => by simp [matH, h i]

lemma det_expand (s : Finset (Fin n × Fin n)) (w) :
    Matrix.det (fun i j => if (i, j) ∈ s then -(matH H w i j) else matH H w i j :
      Matrix (Fin n) (Fin n) ℚ) =
    ∑ π : Perm (Fin n), ((Perm.sign π : ℤ) : ℚ) * eps s π * mono H w π := by
  refine (det_rows _).trans ?_
  refine sum_congr rfl fun π _ => ?_
  rw [mul_assoc]; congr 1
  rw [eps, mono, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by split_ifs <;> ring

lemma det_expand' (s : Finset (Fin n × Fin n)) (w) :
    Matrix.det (fun i j => if (i, j) ∈ s then -(matH H w i j) else matH H w i j :
      Matrix (Fin n) (Fin n) ℚ) = ∑ π : Perm (Fin n), Am H π s * mono H w π := by
  rw [det_expand]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : π ∈ TT H
  · simp [Am, h]
  · simp [Am, h, mono_notT H w π h]

lemma perm_expand (w) : (matH H w).permanent = ∑ π : Perm (Fin n), mono H w π := by
  rw [perm_rows]; rfl

lemma mono_wv (u : Finset (Fin n × Fin n)) (π : Perm (Fin n)) :
    mono H (wv u) π = if π ∈ TT H then eps u π else 0 := by
  split_ifs with h
  · rw [mono_T H _ π h]; rfl
  · exact mono_notT H _ π h

lemma mono_one (π : Perm (Fin n)) :
    mono H (fun _ => 1) π = if π ∈ TT H then 1 else 0 := by
  split_ifs with h
  · rw [mono_T H _ π h]; simp
  · exact mono_notT H _ π h

lemma eps_sq (u : Finset (Fin n × Fin n)) (π : Perm (Fin n)) : eps u π * eps u π = 1 := by
  rw [eps, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split_ifs <;> norm_num

lemma orth (π σ : Perm (Fin n)) :
    ∑ u : Finset (Fin n × Fin n), eps u π * eps u σ =
      if π = σ then (Fintype.card (Finset (Fin n × Fin n)) : ℚ) else 0 := by
  split_ifs with h
  · subst h; simp [eps_sq]
  · obtain ⟨i0, hi0⟩ : ∃ i0, π i0 ≠ σ i0 := by
      by_contra hc; push Not at hc; exact h (Equiv.ext hc)
    set e : Fin n × Fin n := (i0, π i0)
    let f : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) := fun u => symmDiff u {e}
    have hf : Function.Involutive f := fun u => symmDiff_symmDiff_cancel_right {e} u
    have memf : ∀ u x, x ≠ e → (x ∈ f u ↔ x ∈ u) := by
      intro u x hx; simp [f, mem_symmDiff, hx]
    have meme : ∀ u, (e ∈ f u ↔ e ∉ u) := by
      intro u; simp [f, mem_symmDiff]
    have hσ : ∀ u, eps (f u) σ = eps u σ := by
      intro u
      refine prod_congr rfl fun i _ => ?_
      have : (i, σ i) ≠ e := by
        intro he; simp only [e, Prod.mk.injEq] at he
        obtain ⟨rfl, h2⟩ := he; exact hi0 h2.symm
      simp only [memf u _ this]
    have hπ : ∀ u, eps (f u) π = - eps u π := by
      intro u
      simp only [eps]
      rw [← mul_prod_erase univ _ (mem_univ i0), ← mul_prod_erase univ _ (mem_univ i0)]
      have hrest : ∏ x ∈ univ.erase i0, (if (x, π x) ∈ f u then (-1 : ℚ) else 1) =
          ∏ x ∈ univ.erase i0, (if (x, π x) ∈ u then (-1 : ℚ) else 1) := by
        refine prod_congr rfl fun i hi => ?_
        have : (i, π i) ≠ e := by
          intro he; simp only [e, Prod.mk.injEq] at he
          exact (mem_erase.mp hi).1 he.1
        simp only [memf u _ this]
      rw [hrest]
      have : ((i0, π i0) ∈ f u ↔ (i0, π i0) ∉ u) := meme u
      by_cases hu : (i0, π i0) ∈ u
      · have h2 : (i0, π i0) ∉ f u := by tauto
        simp only [h2, hu, ↓reduceIte]; ring
      · have h2 : (i0, π i0) ∈ f u := by tauto
        simp only [h2, hu, ↓reduceIte]; ring
    have key : ∑ u, eps u π * eps u σ = -∑ u, eps u π * eps u σ := by
      calc ∑ u, eps u π * eps u σ = ∑ u, eps (f u) π * eps (f u) σ :=
            (Equiv.sum_comp (hf.toPerm f) (fun u => eps u π * eps u σ)).symm
        _ = -∑ u, eps u π * eps u σ := by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [hπ, hσ]; ring
    linarith

def detS (s : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℚ) : ℚ :=
  Matrix.det (fun i j => if (i, j) ∈ s then -(matH H w i j) else matH H w i j :
      Matrix (Fin n) (Fin n) ℚ)

def bv (π : Perm (Fin n)) : ℚ := if π ∈ TT H then 1 else 0

def KK (m : ℕ) : ℚ := (Fintype.card (Finset (Fin m × Fin m)) : ℚ)

omit inst in
lemma KK_pos (m : ℕ) : 0 < KK m := by
  unfold KK; exact_mod_cast Fintype.card_pos

omit inst in
lemma unit_sq (u : ℤˣ) : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma AmAm (π σ : Perm (Fin n)) :
    ∑ s, Am H π s * Am H σ s = if π = σ ∧ π ∈ TT H then KK n else 0 := by
  by_cases hπ : π ∈ TT H
  · by_cases hσ : σ ∈ TT H
    · simp only [Am, hπ, hσ, ↓reduceIte]
      have : ∀ s, ((Perm.sign π : ℤ) : ℚ) * eps s π * (((Perm.sign σ : ℤ) : ℚ) * eps s σ) =
          (((Perm.sign π : ℤ) : ℚ) * ((Perm.sign σ : ℤ) : ℚ)) * (eps s π * eps s σ) :=
        fun s => by ring
      simp only [this, ← mul_sum, orth]
      by_cases h : π = σ
      · subst h; simp [unit_sq, KK]
      · simp [h]
    · simp [Am, hσ]
      intro h; exact absurd (h ▸ hπ) hσ
  · simp [Am, hπ]

lemma feasible : ∃ x0 : Finset (Fin n × Fin n) → ℚ, ∀ π, ∑ s, Am H π s * x0 s = bv H π := by
  refine ⟨fun s => (KK n)⁻¹ * ∑ σ, Am H σ s, fun π => ?_⟩
  have : ∀ s, Am H π s * ((KK n)⁻¹ * ∑ σ, Am H σ s) = (KK n)⁻¹ * ∑ σ, Am H π s * Am H σ s :=
    fun s => by rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl (fun s _ => this s), ← mul_sum, sum_comm]
  simp only [AmAm]
  have hK := (KK_pos n).ne'
  by_cases hπ : π ∈ TT H
  · simp [hπ, bv, hK]
  · simp [hπ, bv]

lemma detS_expand (s) (w) : detS H s w = ∑ π, Am H π s * mono H w π := det_expand' H s w

lemma detS_one (s) : detS H s (fun _ => 1) = ∑ π, Am H π s := by
  rw [detS_expand]
  refine sum_congr rfl fun π _ => ?_
  rw [mono_one]; by_cases h : π ∈ TT H
  · simp [h]
  · simp [h, Am]

lemma recover1 (a : Finset (Fin n × Fin n) → ℚ) (ha : ∀ π, ∑ s, Am H π s * a s = bv H π) (w) :
    ∑ s, a s * detS H s w = (matH H w).permanent := by
  rw [perm_expand]
  simp only [detS_expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have : ∑ s, a s * (Am H π s * mono H w π) = (∑ s, Am H π s * a s) * mono H w π := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [this, ha]
  by_cases h : π ∈ TT H
  · simp [bv, h]
  · simp [bv, h, mono_notT H w π h]

def gt (y : Perm (Fin n) → ℚ) (u : Finset (Fin n × Fin n)) : ℚ :=
  ∑ σ, y σ * (if σ ∈ TT H then eps u σ else 0)

lemma test1 (y : Perm (Fin n) → ℚ) (π : Perm (Fin n)) :
    ∑ u, mono H (wv u) π * gt H y u = KK n * (if π ∈ TT H then y π else 0) := by
  simp only [gt, mul_sum]
  rw [sum_comm]
  have : ∀ σ, ∑ u, mono H (wv u) π * (y σ * if σ ∈ TT H then eps u σ else 0) =
      (if π ∈ TT H ∧ σ ∈ TT H then y σ else 0) * ∑ u, eps u π * eps u σ := by
    intro σ
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mono_wv]
    by_cases h1 : π ∈ TT H <;> by_cases h2 : σ ∈ TT H <;> simp [h1, h2] <;> ring
  rw [sum_congr rfl (fun σ _ => this σ)]
  simp only [orth]
  by_cases h1 : π ∈ TT H
  · simp [h1, KK]; ring
  · simp [h1]

lemma test (y f : Perm (Fin n) → ℚ) :
    ∑ u, (∑ π, f π * mono H (wv u) π) * gt H y u =
      KK n * ∑ π, f π * (if π ∈ TT H then y π else 0) := by
  calc ∑ u, (∑ π, f π * mono H (wv u) π) * gt H y u
      = ∑ u, ∑ π, f π * (mono H (wv u) π * gt H y u) := by
        simp only [sum_mul, mul_assoc]
    _ = ∑ π, f π * ∑ u, mono H (wv u) π * gt H y u := by
        rw [sum_comm]; simp only [mul_sum]
    _ = KK n * ∑ π, f π * (if π ∈ TT H then y π else 0) := by
        simp only [test1, mul_sum]
        exact sum_congr rfl fun _ _ => by ring

lemma lower (y : Perm (Fin n) → ℚ) (hy : ∀ s, |∑ π, y π * Am H π s| ≤ 1) (t : ℕ)
    (c : (Fin t → Finset (Fin n × Fin n)) → ℚ)
    (hc : ∀ w : Fin t → Fin n × Fin n → ℚ, (∏ j, (matH H (w j)).permanent) =
      ∑ z : Fin t → Finset (Fin n × Fin n), c z * ∏ j, detS H (z j) (w j)) :
    (∑ π, y π * bv H π) ^ t ≤ ∑ z, |c z| := by
  set B := ∑ π, y π * bv H π
  set p : Finset (Fin n × Fin n) → ℚ := fun s => ∑ π, y π * Am H π s
  have hperm : ∑ u, (matH H (wv u)).permanent * gt H y u = KK n * B := by
    have := test H y (fun _ => 1)
    simp only [one_mul] at this
    simp only [perm_expand, this, B, bv]
    congr 1; refine sum_congr rfl fun π _ => ?_
    split_ifs <;> simp
  have hdet : ∀ s, ∑ u, detS H s (wv u) * gt H y u = KK n * p s := by
    intro s
    simp only [detS_expand, test, p]
    congr 1; refine sum_congr rfl fun π _ => ?_
    by_cases h : π ∈ TT H
    · simp [h]; ring
    · simp [h, Am]
  have total := congrArg (fun F : (Fin t → Finset (Fin n × Fin n)) → ℚ =>
      ∑ U, F U * ∏ j, gt H y (U j))
    (funext fun U => hc (fun j => wv (U j)))
  have L : ∑ U : Fin t → Finset (Fin n × Fin n),
      (∏ j, (matH H (wv (U j))).permanent) * ∏ j, gt H y (U j) = (KK n * B) ^ t := by
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin t) u => (matH H (wv u)).permanent * gt H y u)]
    simp [hperm]
  have R : ∑ U : Fin t → Finset (Fin n × Fin n),
      (∑ z, c z * ∏ j, detS H (z j) (wv (U j))) * ∏ j, gt H y (U j) =
      ∑ z, c z * (KK n ^ t * ∏ j, p (z j)) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
    congr 1
    rw [← Fintype.prod_sum (fun j u => detS H (z j) (wv u) * gt H y u)]
    simp [hdet, prod_mul_distrib]
  rw [L, R] at total
  have hK := KK_pos n
  have hb : ∑ z, c z * (KK n ^ t * ∏ j, p (z j)) ≤ KK n ^ t * ∑ z, |c z| := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hp : |∏ j, p (z j)| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hy _)
    have h1 : c z * ∏ j, p (z j) ≤ |c z| := by
      calc c z * ∏ j, p (z j) ≤ |c z * ∏ j, p (z j)| := le_abs_self _
        _ = |c z| * |∏ j, p (z j)| := abs_mul _ _
        _ ≤ |c z| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = |c z| := mul_one _
    have : c z * (KK n ^ t * ∏ j, p (z j)) = KK n ^ t * (c z * ∏ j, p (z j)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hK.le _)
  rw [mul_pow] at total
  have hKt : 0 < KK n ^ t := pow_pos hK t
  nlinarith

def GG : Finset (Perm (Fin n) × Perm (Fin n)) :=
  univ.filter (fun g : Perm (Fin n) × Perm (Fin n) => ∀ i j, (g.1 i, g.2 j) ∈ H ↔ (i, j) ∈ H)

def act (g : Perm (Fin n) × Perm (Fin n)) (π : Perm (Fin n)) : Perm (Fin n) := g.2 * π * g.1⁻¹

def phi (g : Perm (Fin n) × Perm (Fin n)) (s : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) := s.map (Equiv.prodCongr g.1 g.2).toEmbedding

def sg (g : Perm (Fin n) × Perm (Fin n)) : ℚ :=
  ((Perm.sign g.1 : ℤ) : ℚ) * ((Perm.sign g.2 : ℤ) : ℚ)

lemma sg_sq (g : Perm (Fin n) × Perm (Fin n)) : sg g * sg g = 1 := by
  have h1 := unit_sq (Perm.sign g.1); have h2 := unit_sq (Perm.sign g.2)
  unfold sg; linear_combination ((Perm.sign g.2 : ℤ) : ℚ) * ((Perm.sign g.2 : ℤ) : ℚ) * h1 + h2

lemma abs_sg (g : Perm (Fin n) × Perm (Fin n)) : |sg g| = 1 := by
  rcases mul_self_eq_one_iff.mp (sg_sq g) with h | h <;> rw [h] <;> norm_num

lemma mem_GG {g : Perm (Fin n) × Perm (Fin n)} :
    g ∈ GG H ↔ ∀ i j, (g.1 i, g.2 j) ∈ H ↔ (i, j) ∈ H := by
  simp [GG]

lemma GG_mul {g h} (hg : g ∈ GG H) (hh : h ∈ GG H) : g * h ∈ GG H := by
  rw [mem_GG] at *
  intro i j
  simp only [Prod.fst_mul, Prod.snd_mul, Perm.mul_apply]
  rw [hg, hh]

lemma GG_inv {g} (hg : g ∈ GG H) : g⁻¹ ∈ GG H := by
  rw [mem_GG] at *
  intro i j
  simp only [Prod.fst_inv, Prod.snd_inv]
  rw [← hg]; simp

lemma GG_one : (1 : Perm (Fin n) × Perm (Fin n)) ∈ GG H := by
  rw [mem_GG]; intro i j; simp

omit inst in
lemma act_mul (g h : Perm (Fin n) × Perm (Fin n)) (π) : act (g * h) π = act g (act h π) := by
  simp only [act, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]; group

omit inst in
lemma act_inv_act (g : Perm (Fin n) × Perm (Fin n)) (π) : act g⁻¹ (act g π) = π := by
  simp only [act, Prod.fst_inv, Prod.snd_inv]; group

omit inst in
lemma act_act_inv (g : Perm (Fin n) × Perm (Fin n)) (π) : act g (act g⁻¹ π) = π := by
  simp only [act, Prod.fst_inv, Prod.snd_inv]; group

lemma act_mem {g} (hg : g ∈ GG H) (π : Perm (Fin n)) : act g π ∈ TT H ↔ π ∈ TT H := by
  rw [mem_GG] at hg
  simp only [TT, mem_filter, mem_univ, true_and, act, Perm.mul_apply]
  constructor
  · intro h i
    have := h (g.1 i)
    rw [show g.1⁻¹ (g.1 i) = i from by simp] at this
    exact (hg i (π i)).mp this
  · intro h k
    have := (hg (g.1⁻¹ k) (π (g.1⁻¹ k))).mpr (h _)
    simpa using this

lemma eps_act (g : Perm (Fin n) × Perm (Fin n)) (s) (π : Perm (Fin n)) :
    eps (phi g s) (act g π) = eps s π := by
  unfold eps
  rw [← Equiv.prod_comp g.1]
  refine prod_congr rfl fun i _ => ?_
  simp [act, phi, Perm.mul_apply, Finset.mem_map_equiv]

lemma Am_act {g} (hg : g ∈ GG H) (π : Perm (Fin n)) (s) :
    Am H (act g π) (phi g s) = sg g * Am H π s := by
  by_cases h : π ∈ TT H
  · have h' := (act_mem H hg π).mpr h
    simp only [Am, h, h', ↓reduceIte, eps_act]
    simp only [sg, act, Perm.sign_mul, Perm.sign_inv]
    push_cast; ring
  · have h' : act g π ∉ TT H := fun h2 => h ((act_mem H hg π).mp h2)
    simp [Am, h, h']

lemma Am_act' {g} (hg : g ∈ GG H) (π : Perm (Fin n)) (s) :
    sg g * Am H π (phi g s) = Am H (act g⁻¹ π) s := by
  conv_lhs => rw [← act_act_inv g π, Am_act H hg, ← mul_assoc, sg_sq, one_mul]

lemma trans_upper (best : Finset (Fin n × Fin n)) (hT : (TT H).Nonempty)
    (htr : ∀ π ∈ TT H, ∀ τ ∈ TT H, ∃ g ∈ GG H, τ = act g π)
    (hd : ∑ σ, Am H σ best ≠ 0) :
    ∃ a' : Finset (Fin n × Fin n) → ℚ, (∀ π, ∑ s, Am H π s * a' s = bv H π) ∧
      (∑ s, |a' s|) * |∑ σ, Am H σ best| ≤ ((TT H).card : ℚ) := by
  generalize hdd : ∑ σ, Am H σ best = d at hd ⊢
  let Ψ : Perm (Fin n) → ℚ := fun π => ∑ g ∈ GG H, Am H (act g⁻¹ π) best
  have Ψ_zero : ∀ π, π ∉ TT H → Ψ π = 0 := by
    intro π hπ
    refine sum_eq_zero fun g hg => ?_
    have : act g⁻¹ π ∉ TT H := fun h => hπ ((act_mem H (GG_inv H hg) π).mp h)
    simp [Am, this]
  have Ψ_const : ∀ π ∈ TT H, ∀ τ ∈ TT H, Ψ τ = Ψ π := by
    intro π hπ τ hτ
    obtain ⟨h, hh, rfl⟩ := htr π hπ τ hτ
    refine Finset.sum_nbij' (fun g => h⁻¹ * g) (fun g => h * g) ?_ ?_ ?_ ?_ ?_
    · intro g hg; exact GG_mul H (GG_inv H hh) hg
    · intro g hg; exact GG_mul H hh hg
    · intro g _; simp
    · intro g _; simp
    · intro g _
      simp only [mul_inv_rev, inv_inv, act_mul]
  have Ψ_sum : ∑ π, Ψ π = ((GG H).card : ℚ) * d := by
    simp only [Ψ]
    rw [sum_comm]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    simp only [Nat.cast_one, one_mul, ← hdd]
    let e : Perm (Fin n) ≃ Perm (Fin n) :=
      ⟨act g⁻¹, act g, fun π => act_act_inv g π, fun π => act_inv_act g π⟩
    exact Equiv.sum_comp e (fun σ => Am H σ best)
  obtain ⟨π0, hπ0⟩ := hT
  have hsumT : ∑ π, Ψ π = ((TT H).card : ℚ) * Ψ π0 := by
    rw [← sum_subset (subset_univ (TT H)) (fun π _ h => Ψ_zero π h)]
    rw [sum_congr rfl (fun π hπ => Ψ_const π0 hπ0 π hπ)]
    simp
  have hTpos : (0 : ℚ) < (TT H).card := by exact_mod_cast card_pos.mpr ⟨π0, hπ0⟩
  have hGpos : (0 : ℚ) < (GG H).card := by exact_mod_cast card_pos.mpr ⟨1, GG_one H⟩
  have hΨ0 : Ψ π0 = ((GG H).card : ℚ) * d / (TT H).card := by
    rw [eq_div_iff hTpos.ne', mul_comm, ← hsumT, Ψ_sum]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ, κ = ((TT H).card : ℚ) / (((GG H).card : ℚ) * d) := ⟨_, rfl⟩
  refine ⟨fun s => κ * ∑ g ∈ GG H, sg g * (if s = phi g best then 1 else 0), fun π => ?_, ?_⟩
  · have : ∑ s, Am H π s * (κ * ∑ g ∈ GG H, sg g * (if s = phi g best then 1 else 0)) =
        κ * Ψ π := by
      simp only [Ψ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      rw [← Am_act' H hg]
      have : ∀ s, Am H π s * (κ * (sg g * if s = phi g best then 1 else 0)) =
          if s = phi g best then κ * (sg g * Am H π s) else 0 := by
        intro s; split_ifs <;> ring
      rw [sum_congr rfl fun s _ => this s]
      simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte]
    rw [this]
    by_cases hπ : π ∈ TT H
    · rw [Ψ_const π0 hπ0 π hπ, hΨ0]
      simp only [bv, hπ, ↓reduceIte, hκ]
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hGpos.ne' hd) hTpos.ne')]
      ring
    · rw [Ψ_zero π hπ]; simp [bv, hπ]
  · have hmass : ∑ s, |κ * ∑ g ∈ GG H, sg g * (if s = phi g best then 1 else 0)| ≤
        |κ| * (GG H).card := by
      have h1 : ∀ s, |κ * ∑ g ∈ GG H, sg g * (if s = phi g best then 1 else 0)| ≤
          |κ| * ∑ g ∈ GG H, (if s = phi g best then (1 : ℚ) else 0) := by
        intro s
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun g _ => ?_))
        rw [abs_mul, abs_sg, one_mul]
        split_ifs <;> simp
      refine (sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
      rw [← mul_sum, sum_comm]
      congr 1
      simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte]
      rw [sum_const, nsmul_one]
    calc (∑ s, |κ * ∑ g ∈ GG H, sg g * (if s = phi g best then 1 else 0)|) * |d|
        ≤ |κ| * (GG H).card * |d| := mul_le_mul_of_nonneg_right hmass (abs_nonneg _)
      _ = ((TT H).card : ℚ) := by
          simp only [hκ, abs_div, abs_mul, Nat.abs_cast]
          have hd' : |d| ≠ 0 := abs_ne_zero.mpr hd
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hGpos.ne' hd')]
          ring

end

theorem main [inst : ∀ Z : Prop, Decidable Z] : ∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
  let I := Fin n
  let E := I × I
  let masks := Finset E
  let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => if (i,j) ∈ H then w (i,j) else 0
  let det := fun (s : masks) (w : E → ℚ) =>
    Matrix.det (fun i j => if (i,j) ∈ s then -(mat w i j) else mat w i j : Matrix I I ℚ)
  let T := Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ H)
  let recovers := fun (t : ℕ) (a : (Fin t → masks) → ℚ) =>
    ∀ w : Fin t → E → ℚ, (∏ j, (mat (w j)).permanent) =
      ∑ z : Fin t → masks, a z * ∏ j, det (z j) (w j)
  let transitive := ∀ π ∈ T, ∀ τ ∈ T, ∃ r c : Equiv.Perm I,
    (∀ i j, (r i,c j) ∈ H ↔ (i,j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)
  ∃ (a : masks → ℚ) (best : masks),
    let mass := ∑ s, |a s|
    (∀ s, |det s (fun _ => 1)| ≤ |det best (fun _ => 1)|) ∧
    (T.Nonempty → transitive → mass * |det best (fun _ => 1)| = (T.card : ℚ)) ∧
    ∀ t : ℕ,
      recovers t (fun z => ∏ j, a (z j)) ∧
      ∀ c : (Fin t → masks) → ℚ, recovers t c → mass^t ≤ ∑ z, |c z| := by
  intro n H I E masks mat det T recovers transitive
  obtain ⟨x0, hx0⟩ := feasible H
  obtain ⟨a, y, ha, hy, hab⟩ := l1_dual (Am H) (bv H) ⟨x0, hx0⟩
  obtain ⟨best, -, hbest⟩ := exists_max_image (univ : Finset (Finset (Fin n × Fin n)))
    (fun s => |detS H s (fun _ => 1)|) univ_nonempty
  refine ⟨a, best, ?_⟩
  intro mass
  have hmass0 : 0 ≤ mass := sum_nonneg fun s _ => abs_nonneg _
  have hmB : mass ≤ ∑ π, y π * bv H π := hab
  have weak : ∀ a' : Finset (Fin n × Fin n) → ℚ, (∀ π, ∑ s, Am H π s * a' s = bv H π) →
      mass ≤ ∑ s, |a' s| := by
    intro a' ha'
    refine hmB.trans ?_
    calc ∑ π, y π * bv H π = ∑ π, y π * ∑ s, Am H π s * a' s := by simp only [ha']
      _ = ∑ s, a' s * ∑ π, y π * Am H π s := by
          simp only [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ s, |a' s| := by
          refine sum_le_sum fun s _ => ?_
          calc a' s * ∑ π, y π * Am H π s ≤ |a' s * ∑ π, y π * Am H π s| := le_abs_self _
            _ = |a' s| * |∑ π, y π * Am H π s| := abs_mul _ _
            _ ≤ |a' s| * 1 := mul_le_mul_of_nonneg_left (hy s) (abs_nonneg _)
            _ = |a' s| := mul_one _
  refine ⟨fun s => hbest s (mem_univ s), ?_, fun t => ⟨?_, ?_⟩⟩
  · intro hTne htr
    have hTne' : (TT H).Nonempty := hTne
    have hTcard : (T.card : ℚ) = ∑ π, bv H π := by
      simp only [bv, sum_boole]
      congr 2
      ext π; simp [T, TT]
      exact Iff.rfl
    have hge : (T.card : ℚ) ≤ mass * |detS H best (fun _ => 1)| := by
      rw [hTcard]
      calc ∑ π, bv H π = ∑ π, ∑ s, Am H π s * a s := by simp only [ha]
        _ = ∑ s, a s * detS H s (fun _ => 1) := by
            simp only [detS_one, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ s, |a s| * |detS H best (fun _ => 1)| := by
            refine sum_le_sum fun s _ => ?_
            calc a s * detS H s (fun _ => 1) ≤ |a s * detS H s (fun _ => 1)| := le_abs_self _
              _ = |a s| * |detS H s (fun _ => 1)| := abs_mul _ _
              _ ≤ |a s| * |detS H best (fun _ => 1)| :=
                  mul_le_mul_of_nonneg_left (hbest s (mem_univ s)) (abs_nonneg _)
        _ = mass * |detS H best (fun _ => 1)| := by rw [← sum_mul]
    have hTpos : (0 : ℚ) < T.card := by
      obtain ⟨π0, h0⟩ := hTne'
      exact_mod_cast card_pos.mpr ⟨π0, h0⟩
    have hd : ∑ σ, Am H σ best ≠ 0 := by
      intro h0
      rw [detS_one, h0, abs_zero, mul_zero] at hge
      linarith
    have htr' : ∀ π ∈ TT H, ∀ τ ∈ TT H, ∃ g ∈ GG H, τ = act g π := by
      intro π hπ τ hτ
      obtain ⟨r, c, hrc, hcomp⟩ := htr π hπ τ hτ
      refine ⟨(r, c), (mem_GG H).mpr hrc, ?_⟩
      ext k
      have := hcomp (r⁻¹ k)
      simp only [act, Perm.mul_apply]
      rw [this]; simp
    obtain ⟨a', ha', hle⟩ := trans_upper H best hTne' htr' hd
    rw [← detS_one] at hle
    have hle2 : mass * |detS H best (fun _ => 1)| ≤ T.card :=
      (mul_le_mul_of_nonneg_right (weak a' ha') (abs_nonneg _)).trans hle
    exact le_antisymm hle2 hge
  · intro w
    show ∏ j, (matH H (w j)).permanent =
      ∑ z : Fin t → Finset (Fin n × Fin n), (∏ j, a (z j)) * ∏ j, detS H (z j) (w j)
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j s => a s * detS H s (w j))]
    exact prod_congr rfl fun j _ => (recover1 H a ha (w j)).symm
  · intro c hc
    exact (pow_le_pow_left₀ hmass0 hmB t).trans (lower H y hy t c hc)

end PEqualNP.Outside.L_pcx_583

theorem PEqualNP.Outside.L_pcx_583 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
  let I := Fin n
  let E := I × I
  let masks := Finset E
  let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => if (i,j) ∈ H then w (i,j) else 0
  let det := fun (s : masks) (w : E → ℚ) =>
    Matrix.det (fun i j => if (i,j) ∈ s then -(mat w i j) else mat w i j : Matrix I I ℚ)
  let T := Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ H)
  let recovers := fun (t : ℕ) (a : (Fin t → masks) → ℚ) =>
    ∀ w : Fin t → E → ℚ, (∏ j, (mat (w j)).permanent) =
      ∑ z : Fin t → masks, a z * ∏ j, det (z j) (w j)
  let transitive := ∀ π ∈ T, ∀ τ ∈ T, ∃ r c : Equiv.Perm I,
    (∀ i j, (r i,c j) ∈ H ↔ (i,j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)
  ∃ (a : masks → ℚ) (best : masks),
    let mass := ∑ s, |a s|
    (∀ s, |det s (fun _ => 1)| ≤ |det best (fun _ => 1)|) ∧
    (T.Nonempty → transitive → mass * |det best (fun _ => 1)| = (T.card : ℚ)) ∧
    ∀ t : ℕ,
      recovers t (fun z => ∏ j, a (z j)) ∧
      ∀ c : (Fin t → masks) → ℚ, recovers t c → mass^t ≤ ∑ z, |c z|) := by
  exact @PEqualNP.Outside.L_pcx_583.main Classical.propDecidable
