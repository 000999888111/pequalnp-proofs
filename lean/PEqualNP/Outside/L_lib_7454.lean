import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7454_aux

open PEqualNP.UniformTemplate

def T7454 : List Rule :=
  [Rule.prev 63, Rule.prev 64, Rule.prev 65, Rule.prev 66,
   Rule.eq 1 2, Rule.lt 2 1, Rule.E 1 2,
   Rule.or 1 2, Rule.or 8 3, Rule.not 9,
   Rule.and 5 1, Rule.ex 1 11, Rule.and 7 12, Rule.ex 2 13,
   Rule.and 5 2, Rule.ex 1 15, Rule.and 7 16, Rule.ex 2 17,
   Rule.and 5 3, Rule.ex 1 19, Rule.and 7 20, Rule.ex 2 21,
   Rule.and 14 18, Rule.and 14 22, Rule.and 18 22, Rule.and 23 22, Rule.and 10 26,
   Rule.or 23 24, Rule.or 28 25, Rule.and 10 29,
   Rule.or 14 18, Rule.or 31 22, Rule.and 10 32,
   Rule.ex 1 27, Rule.ex 1 30, Rule.ex 1 33,
   Rule.not 34, Rule.not 35, Rule.not 36,
   Rule.and 37 30, Rule.and 38 33, Rule.and 39 10,
   Rule.or 27 40, Rule.or 41 42, Rule.or 43 44,
   Rule.and 5 45, Rule.ex 1 46, Rule.and 6 47, Rule.ex 2 48, Rule.not 49, Rule.and 45 50,
   Rule.not 14, Rule.not 18, Rule.not 22,
   Rule.and 51 52, Rule.and 14 53, Rule.and 51 56, Rule.and 23 54, Rule.and 51 58,
   Rule.and 23 22, Rule.and 51 60, Rule.ex 1 61,
   Rule.or 1 55, Rule.or 2 57, Rule.or 3 59, Rule.or 4 62, Rule.not 66]

theorem wf_T7454 : WellFormed 2 true T7454 = true := by decide

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2; simp at hp; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, Nat.zero_testBit]
  simp

theorem maskOf_true (N : Nat) : maskOf N (fun _ => true) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
  simp

theorem maskOf_and (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem maskOf_or (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> rfl

theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [← h v (List.mem_range.mp hv)]; exact hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [h v (List.mem_range.mp hv)]; exact hf⟩

theorem dig1 (n t : Nat) : dig n t 1 = t % n := by
  unfold dig; simp

theorem dig2 (n t : Nat) : dig n t 2 = t / n % n := by
  unfold dig; simp

theorem dig2_of_lt {n t : Nat} (ht : t < n ^ 2) : dig n t 2 = t / n := by
  rw [dig2]
  have hlt : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  exact Nat.mod_eq_of_lt hlt

theorem setDig1_lt {n t v : Nat} (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 1 v < n ^ 2 := by
  unfold setDig
  rw [dig1]
  simp only [Nat.sub_self, pow_zero, mul_one]
  have h1 : t - t % n = n * (t / n) := by
    have hdiv := Nat.div_add_mod t n
    omega
  rw [h1]
  have hq : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  rw [sq]
  have : n * (t / n) + n ≤ n * n := by
    have := Nat.mul_le_mul_left n (show t / n + 1 ≤ n by omega)
    linarith
  omega

theorem setDig2_lt {n t v : Nat} (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 2 v < n ^ 2 := by
  unfold setDig
  rw [dig2_of_lt ht]
  simp only [show 2 - 1 = 1 by rfl, pow_one]
  have h1 : t - t / n * n = t % n := by
    have hdiv := Nat.div_add_mod t n
    have hm : t / n * n = n * (t / n) := Nat.mul_comm _ _
    omega
  rw [h1]
  have hn : 0 < n := by omega
  have hr : t % n < n := Nat.mod_lt t hn
  rw [sq]
  have : v * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show v + 1 ≤ n by omega)
    linarith
  omega

theorem dig1_setDig1 {n t v : Nat} (_ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  unfold setDig
  rw [dig1, dig1]
  simp only [Nat.sub_self, pow_zero, mul_one]
  have h1 : t - t % n = n * (t / n) := by
    have hdiv := Nat.div_add_mod t n; omega
  rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hv]

theorem dig2_setDig1 {n t v : Nat} (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 2 = dig n t 2 := by
  rw [dig2_of_lt (setDig1_lt ht hv), dig2_of_lt ht]
  unfold setDig
  rw [dig1]
  simp only [Nat.sub_self, pow_zero, mul_one]
  have h1 : t - t % n = n * (t / n) := by
    have hdiv := Nat.div_add_mod t n; omega
  have hn : 0 < n := by omega
  rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]

theorem dig1_setDig2 {n t v : Nat} (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 1 = dig n t 1 := by
  unfold setDig
  rw [dig1, dig1, dig2_of_lt ht]
  simp only [show 2 - 1 = 1 by rfl, pow_one]
  have h1 : t - t / n * n = t % n := by
    have hdiv := Nat.div_add_mod t n
    have hm : t / n * n = n * (t / n) := Nat.mul_comm _ _
    omega
  have hn : 0 < n := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt t hn)]

theorem dig2_setDig2 {n t v : Nat} (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 2 = v := by
  rw [dig2_of_lt (setDig2_lt ht hv)]
  unfold setDig
  rw [dig2_of_lt ht]
  simp only [show 2 - 1 = 1 by rfl, pow_one]
  have h1 : t - t / n * n = t % n := by
    have hdiv := Nat.div_add_mod t n
    have hm : t / n * n = n * (t / n) := Nat.mul_comm _ _
    omega
  have hn : 0 < n := by omega
  rw [h1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt t hn), Nat.zero_add]

theorem ex1_maskOf (n : Nat) (p : Nat → Nat → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => p (dig n s 1) (dig n s 2))).testBit (setDig n t 1 v)) =
    maskOf (n ^ 2) (fun t => (List.range n).any fun v => p v (dig n t 2)) := by
  apply maskOf_congr
  intro t ht
  apply any_range_congr
  intro v hv
  rw [testBit_maskOf]
  simp [setDig1_lt ht hv, dig1_setDig1 ht hv, dig2_setDig1 ht hv]

theorem ex2_maskOf (n : Nat) (p : Nat → Nat → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => p (dig n s 1) (dig n s 2))).testBit (setDig n t 2 v)) =
    maskOf (n ^ 2) (fun t => (List.range n).any fun v => p (dig n t 1) v) := by
  apply maskOf_congr
  intro t ht
  apply any_range_congr
  intro v hv
  rw [testBit_maskOf]
  simp [setDig2_lt ht hv, dig1_setDig2 ht hv, dig2_setDig2 ht hv]

theorem any_eq_self (n x : Nat) (hx : x < n) (P : Nat → Bool) :
    ((List.range n).any fun v => (v == x) && P v) = P x := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨v, _, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]; exact h.2
  · intro h
    exact ⟨x, List.mem_range.mpr hx, by simp [h]⟩

def Edge (n m : Nat) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ adj m u v = true

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [Nat.min_comm, Nat.max_comm]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

theorem edge_symm {n m u v : Nat} (h : Edge n m u v) : Edge n m v u :=
  ⟨h.2.1, h.1, by rw [adj_symm]; exact h.2.2⟩

def Reach (n m : Nat) : Nat → Nat → Prop :=
  Relation.ReflTransGen (Edge n m)

theorem reach_symm {n m u v : Nat} (h : Reach n m u v) : Reach n m v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact Relation.ReflTransGen.head (edge_symm he) ih

theorem reach_boundary {n m u v : Nat} {P : Nat → Bool}
    (hr : Reach n m u v) (hu : P u = true) (hv : P v = false) :
    ∃ a b, a < n ∧ b < n ∧ adj m a b = true ∧ P a = true ∧ P b = false := by
  induction hr with
  | refl => rw [hu] at hv; exact Bool.noConfusion hv
  | @tail b c hrb hbc ih =>
    cases hPb : P b
    · exact ih hPb
    · exact ⟨b, c, hbc.1, hbc.2.1, hbc.2.2, hPb, hv⟩

structure Inv (n m : Nat) (col : Fin n → Bool) (C0 C1 : Nat → Bool) : Prop where
  disj : ∀ u, u < n → ¬(C0 u = true ∧ C1 u = true)
  agree : ∀ u (hu : u < n) v (hv : v < n),
    Reach n m u v →
    (C0 u || C1 u) = true →
    (C0 v || C1 v) = true →
    (C1 u == C1 v) = (col ⟨u, hu⟩ == col ⟨v, hv⟩)

def U (n : Nat) (P : Nat → Bool) : Nat :=
  maskOf (n ^ 2) (fun t => P (dig n t 1))

theorem inv_no_both_nbrs {n m : Nat} {col : Fin n → Bool}
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u ≠ col v)
    {C0 C1 : Nat → Bool} (hI : Inv n m col C0 C1)
    {x : Nat} (hx : x < n)
    (h0 : (List.range n).any (fun y => adj m x y && C0 y) = true)
    (h1 : (List.range n).any (fun y => adj m x y && C1 y) = true) : False := by
  rw [List.any_eq_true] at h0 h1
  obtain ⟨y0, hy0, h0e⟩ := h0
  obtain ⟨y1, hy1, h1e⟩ := h1
  have hy0lt : y0 < n := List.mem_range.mp hy0
  have hy1lt : y1 < n := List.mem_range.mp hy1
  simp only [Bool.and_eq_true] at h0e h1e
  have hne0 : col ⟨x, hx⟩ ≠ col ⟨y0, hy0lt⟩ := hcol ⟨x, hx⟩ ⟨y0, hy0lt⟩ h0e.1
  have hne1 : col ⟨x, hx⟩ ≠ col ⟨y1, hy1lt⟩ := hcol ⟨x, hx⟩ ⟨y1, hy1lt⟩ h1e.1
  have hceq : col ⟨y0, hy0lt⟩ = col ⟨y1, hy1lt⟩ := by
    cases hcx : col ⟨x, hx⟩ <;> cases hcy0 : col ⟨y0, hy0lt⟩ <;> cases hcy1 : col ⟨y1, hy1lt⟩ <;> simp_all
  have hreach : Reach n m y0 y1 :=
    Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (edge_symm ⟨hx, hy0lt, h0e.1⟩))
      (Relation.ReflTransGen.single ⟨hx, hy1lt, h1e.1⟩)
  have hag := hI.agree y0 hy0lt y1 hy1lt hreach (by simp [h0e.2]) (by simp [h1e.2])
  have hc1y0 : C1 y0 = false := by
    cases h : C1 y0
    · rfl
    · exact False.elim (hI.disj y0 hy0lt ⟨h0e.2, h⟩)
  rw [hc1y0, h1e.2, hceq] at hag
  simp at hag

def nextC0 (n m : Nat) (C0 C1 : Nat → Bool) : Nat → Bool :=
  let uncol := fun x => !(C0 x || C1 x)
  let n0 := fun x => (List.range n).any (fun y => adj m x y && C0 y)
  let n1 := fun x => (List.range n).any (fun y => adj m x y && C1 y)
  let s1 := fun x => uncol x && (n0 x || n1 x)
  let any1 := (List.range n).any s1
  let cand := fun x => s1 x || (!any1 && uncol x)
  let pick := fun x => cand x && !((List.range n).any (fun y => decide (y < x) && cand y))
  fun x => C0 x || (pick x && !n0 x)

def nextC1 (n m : Nat) (C0 C1 : Nat → Bool) : Nat → Bool :=
  let uncol := fun x => !(C0 x || C1 x)
  let n0 := fun x => (List.range n).any (fun y => adj m x y && C0 y)
  let n1 := fun x => (List.range n).any (fun y => adj m x y && C1 y)
  let s1 := fun x => uncol x && (n0 x || n1 x)
  let any1 := (List.range n).any s1
  let cand := fun x => s1 x || (!any1 && uncol x)
  let pick := fun x => cand x && !((List.range n).any (fun y => decide (y < x) && cand y))
  fun x => C1 x || (pick x && (n0 x && !n1 x))

theorem inv_step {n m : Nat} {col : Fin n → Bool}
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u ≠ col v)
    {C0 C1 : Nat → Bool} (hI : Inv n m col C0 C1) :
    Inv n m col (nextC0 n m C0 C1) (nextC1 n m C0 C1) := by
  let uncol := fun x => !(C0 x || C1 x)
  let n0 := fun x => (List.range n).any (fun y => adj m x y && C0 y)
  let n1 := fun x => (List.range n).any (fun y => adj m x y && C1 y)
  let s1 := fun x => uncol x && (n0 x || n1 x)
  let any1 := (List.range n).any s1
  let cand := fun x => s1 x || (!any1 && uncol x)
  let pick := fun x => cand x && !((List.range n).any (fun y => decide (y < x) && cand y))
  have hpick_uncol : ∀ x, pick x = true → uncol x = true := by
    intro x hp
    have hc : cand x = true := (Bool.and_eq_true_iff.mp hp).1
    rcases Bool.or_eq_true_iff.mp hc with hs | ha
    · exact (Bool.and_eq_true_iff.mp hs).1
    · exact (Bool.and_eq_true_iff.mp ha).2
  have hpick_uniq : ∀ x y, x < n → y < n → pick x = true → pick y = true → x = y := by
    intro x y hx hy hpx hpy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hno := (Bool.and_eq_true_iff.mp hpy).2
      rw [Bool.not_eq_true', List.any_eq_false] at hno
      have hcx := (Bool.and_eq_true_iff.mp hpx).1
      have hbad := hno x (List.mem_range.mpr hx)
      simp [hlt, hcx] at hbad
    · have hno := (Bool.and_eq_true_iff.mp hpx).2
      rw [Bool.not_eq_true', List.any_eq_false] at hno
      have hcy := (Bool.and_eq_true_iff.mp hpy).1
      have hbad := hno y (List.mem_range.mpr hy)
      simp [hgt, hcy] at hbad
  have hdisj : ∀ u, u < n → ¬(nextC0 n m C0 C1 u = true ∧ nextC1 n m C0 C1 u = true) := by
    intro u hu ⟨h0, h1⟩
    change (C0 u || (pick u && !n0 u)) = true at h0
    change (C1 u || (pick u && (n0 u && !n1 u))) = true at h1
    rcases Bool.or_eq_true_iff.mp h0 with hC0 | hP0 <;> rcases Bool.or_eq_true_iff.mp h1 with hC1 | hP1
    · exact hI.disj u hu ⟨hC0, hC1⟩
    · have hpu := hpick_uncol u (Bool.and_eq_true_iff.mp hP1).1
      simp [uncol, hC0] at hpu
    · have hpu := hpick_uncol u (Bool.and_eq_true_iff.mp hP0).1
      simp [uncol, hC1] at hpu
    · have ha := (Bool.and_eq_true_iff.mp hP0).2
      have hb := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hP1).2).1
      simp [hb] at ha
  refine ⟨hdisj, ?_⟩

  have hpick_old : ∀ x (hx : x < n) v (hv : v < n),
      pick x = true → (C0 v || C1 v) = true → Reach n m x v →
      (nextC1 n m C0 C1 x == C1 v) = (col ⟨x, hx⟩ == col ⟨v, hv⟩) := by
    intro x hx v hv hpx hcolv hrxv
    have hux : uncol x = true := hpick_uncol x hpx
    have hnotcolx : (C0 x || C1 x) = false := by
      cases h : (C0 x || C1 x)
      · rfl
      · simp [uncol] at hux; simp [hux.1, hux.2] at h
    have hC0x : C0 x = false := by cases h : C0 x <;> simp_all
    have hC1x : C1 x = false := by cases h : C1 x <;> simp_all

    have hany1 : any1 = true := by
      obtain ⟨a, b, ha, hb, hab, hcola, hcolb⟩ := reach_boundary (P := fun z => C0 z || C1 z) (reach_symm hrxv) hcolv hnotcolx
      rw [List.any_eq_true]
      refine ⟨b, List.mem_range.mpr hb, ?_⟩
      simp only [s1, uncol, hcolb, Bool.not_false, Bool.true_and, Bool.or_eq_true]
      rcases Bool.or_eq_true_iff.mp hcola with hC0a | hC1a
      · left; rw [List.any_eq_true]; exact ⟨a, List.mem_range.mpr ha, by rw [adj_symm]; simp [hab, hC0a]⟩
      · right; rw [List.any_eq_true]; exact ⟨a, List.mem_range.mpr ha, by rw [adj_symm]; simp [hab, hC1a]⟩

    have hcandx : cand x = true := (Bool.and_eq_true_iff.mp hpx).1
    have hs1x : s1 x = true := by
      simpa [cand, hany1] using hcandx
    have hnbrx : (n0 x || n1 x) = true := (Bool.and_eq_true_iff.mp hs1x).2

    cases hn0x : n0 x
    ·
      have hn1x : n1 x = true := by simpa [hn0x] using hnbrx
      have hnc1x : nextC1 n m C0 C1 x = false := by
        change (C1 x || (pick x && (n0 x && !n1 x))) = false
        simp [hC1x, hn0x]
      rw [hnc1x]
      rw [List.any_eq_true] at hn1x
      obtain ⟨y, hy, hye⟩ := hn1x
      have hylt : y < n := List.mem_range.mp hy
      simp only [Bool.and_eq_true] at hye
      have hne : col ⟨x, hx⟩ ≠ col ⟨y, hylt⟩ := hcol ⟨x, hx⟩ ⟨y, hylt⟩ hye.1
      have hryv : Reach n m y v :=
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single (edge_symm ⟨hx, hylt, hye.1⟩)) hrxv
      have hag := hI.agree y hylt v hv hryv (by simp [hye.2]) hcolv
      rw [hye.2] at hag
      cases hc1v : C1 v <;> cases hcx : col ⟨x, hx⟩ <;> cases hcy : col ⟨y, hylt⟩ <;> cases hcv : col ⟨v, hv⟩ <;> simp_all
    ·
      have hn1x : n1 x = false := by
        cases h : n1 x
        · rfl
        · exact False.elim (inv_no_both_nbrs hcol hI hx hn0x h)
      have hnc1x : nextC1 n m C0 C1 x = true := by
        change (C1 x || (pick x && (n0 x && !n1 x))) = true
        simp [hpx, hn0x, hn1x]
      rw [hnc1x]
      rw [List.any_eq_true] at hn0x
      obtain ⟨y, hy, hye⟩ := hn0x
      have hylt : y < n := List.mem_range.mp hy
      simp only [Bool.and_eq_true] at hye
      have hne : col ⟨x, hx⟩ ≠ col ⟨y, hylt⟩ := hcol ⟨x, hx⟩ ⟨y, hylt⟩ hye.1
      have hryv : Reach n m y v :=
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single (edge_symm ⟨hx, hylt, hye.1⟩)) hrxv
      have hc1y : C1 y = false := by
        cases h : C1 y
        · rfl
        · exact False.elim (hI.disj y hylt ⟨hye.2, h⟩)
      have hag := hI.agree y hylt v hv hryv (by simp [hye.2]) hcolv
      rw [hc1y] at hag
      cases hc1v : C1 v <;> cases hcx : col ⟨x, hx⟩ <;> cases hcy : col ⟨y, hylt⟩ <;> cases hcv : col ⟨v, hv⟩ <;> simp_all

  have hold_c1 : ∀ u, (C0 u || C1 u) = true → nextC1 n m C0 C1 u = C1 u := by
    intro u hcu
    change (C1 u || (pick u && (n0 u && !n1 u))) = C1 u
    have hnp : pick u = false := by
      cases h : pick u
      · rfl
      · have hux := hpick_uncol u h
        simp [uncol] at hux
        simp [hux.1, hux.2] at hcu
    simp [hnp]

  have hcol_or_pick : ∀ u, (nextC0 n m C0 C1 u || nextC1 n m C0 C1 u) = true →
      (C0 u || C1 u) = true ∨ pick u = true := by
    intro u h
    change ((C0 u || (pick u && !n0 u)) || (C1 u || (pick u && (n0 u && !n1 u)))) = true at h
    generalize C0 u = a at h ⊢
    generalize C1 u = b at h ⊢
    generalize pick u = c at h ⊢
    cases a <;> cases b <;> cases c <;> simp at h ⊢
  intro u hu v hv hruv hnu hnv
  rcases hcol_or_pick u hnu with hou | hpu <;> rcases hcol_or_pick v hnv with hov | hpv
  · rw [hold_c1 u hou, hold_c1 v hov]
    exact hI.agree u hu v hv hruv hou hov
  · rw [hold_c1 u hou]
    have h := hpick_old v hv u hu hpv hou (reach_symm hruv)
    generalize nextC1 n m C0 C1 v = a at h ⊢
    generalize C1 u = b at h ⊢
    generalize col ⟨v, hv⟩ = c at h ⊢
    generalize col ⟨u, hu⟩ = d at h ⊢
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rw [hold_c1 v hov]
    exact hpick_old u hu v hv hpu hov hruv
  · have heq := hpick_uniq u v hu hv hpu hpv
    subst heq
    simp

theorem round_eval {n m : Nat} {col : Fin n → Bool}
    (hn : 1 ≤ n)
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u ≠ col v)
    {C0 C1 : Nat → Bool} (hI : Inv n m col C0 C1)
    {prv : List Nat}
    (h63 : getRel prv 63 = U n C0)
    (h64 : getRel prv 64 = U n C1)
    (h65 : getRel prv 65 = 0)
    (h66 : getRel prv 66 = 0) :
    let nxt := round n 2 m T7454 prv
    getRel nxt 63 = U n (nextC0 n m C0 C1) ∧
    getRel nxt 64 = U n (nextC1 n m C0 C1) ∧
    getRel nxt 65 = 0 ∧
    getRel nxt 66 = 0 ∧
    getRel nxt 67 = 2 ^ (n ^ 2) - 1 := by
  have hn0 : 0 < n := by omega
  have hdig1_lt : ∀ t, dig n t 1 < n := fun t => by rw [dig1]; exact Nat.mod_lt t hn0
  have hdig2_lt : ∀ t, dig n t 2 < n := fun t => by rw [dig2]; exact Nat.mod_lt _ hn0
  let uncol : Nat → Bool := fun x => !(C0 x || C1 x)
  let n0 : Nat → Bool := fun x => (List.range n).any (fun y => adj m x y && C0 y)
  let n1 : Nat → Bool := fun x => (List.range n).any (fun y => adj m x y && C1 y)
  let s1 : Nat → Bool := fun x => uncol x && (n0 x || n1 x)
  let any1 : Bool := (List.range n).any s1
  let cand : Nat → Bool := fun x => s1 x || (!any1 && uncol x)
  let pick : Nat → Bool := fun x => cand x && !((List.range n).any (fun y => decide (y < x) && cand y))
  have hnoboth : ∀ x, x < n → (n0 x && n1 x) = false := by
    intro x hx
    cases h0 : n0 x
    · rfl
    · cases h1 : n1 x
      · rfl
      · exact False.elim (inv_no_both_nbrs hcol hI hx h0 h1)

  have hU_and : ∀ P Q : Nat → Bool, U n P &&& U n Q = U n (fun x => P x && Q x) :=
    fun P Q => maskOf_and (n ^ 2) _ _
  have hU_or : ∀ P Q : Nat → Bool, U n P ||| U n Q = U n (fun x => P x || Q x) :=
    fun P Q => maskOf_or (n ^ 2) _ _
  have hU_not : ∀ P : Nat → Bool, (2 ^ (n ^ 2) - 1) ^^^ U n P = U n (fun x => !P x) :=
    fun P => maskOf_not (n ^ 2) _
  have hU_false : U n (fun _ => false) = 0 := maskOf_false (n ^ 2)
  have hU_true : U n (fun _ => true) = 2 ^ (n ^ 2) - 1 := maskOf_true (n ^ 2)
  have h_and_zero_l : ∀ x : Nat, 0 &&& x = 0 := fun x => by simp
  have h_and_zero_r : ∀ x : Nat, x &&& 0 = 0 := fun x => by simp
  have h_or_zero_l : ∀ x : Nat, 0 ||| x = x := fun x => by simp
  have h_or_zero_r : ∀ x : Nat, x ||| 0 = x := fun x => by simp
  have h_not_zero : (2 ^ (n ^ 2) - 1) ^^^ 0 = 2 ^ (n ^ 2) - 1 := by simp
  have h_and_full_l : ∀ P : Nat → Bool, (2 ^ (n ^ 2) - 1) &&& U n P = U n P := by
    intro P; rw [← hU_true, hU_and]; simp [U]
  have h_and_full_r : ∀ P : Nat → Bool, U n P &&& (2 ^ (n ^ 2) - 1) = U n P := by
    intro P; rw [← hU_true, hU_and]; simp [U]
  have h_ex1_zero : maskOf (n ^ 2) (fun t => (List.range n).any fun v => (0 : Nat).testBit (setDig n t 1 v)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro t; rw [testBit_maskOf, Nat.zero_testBit]; simp
  have h_ex2_zero : maskOf (n ^ 2) (fun t => (List.range n).any fun v => (0 : Nat).testBit (setDig n t 2 v)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro t; rw [testBit_maskOf, Nat.zero_testBit]; simp

  have h_nbr : ∀ P : Nat → Bool,
      let wA := maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2) &&& U n P
      let wB := maskOf (n ^ 2) (fun t => (List.range n).any fun v => wA.testBit (setDig n t 1 v))
      let wC := maskOf (n ^ 2) (fun t => adj m (dig n t 1) (dig n t 2)) &&& wB
      maskOf (n ^ 2) (fun t => (List.range n).any fun v => wC.testBit (setDig n t 2 v)) =
      U n (fun x => (List.range n).any fun y => adj m x y && P y) := by
    intro P
    dsimp only
    have hwA : maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2) &&& U n P =
        maskOf (n ^ 2) (fun t => (dig n t 1 == dig n t 2) && P (dig n t 1)) :=
      maskOf_and (n ^ 2) _ _
    have hwB : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
          (maskOf (n ^ 2) (fun s => (dig n s 1 == dig n s 2) && P (dig n s 1))).testBit (setDig n t 1 v)) =
        maskOf (n ^ 2) (fun t => P (dig n t 2)) := by
      rw [ex1_maskOf n (fun a b => (a == b) && P a)]
      apply maskOf_congr; intro t _
      exact any_eq_self n (dig n t 2) (hdig2_lt t) P
    rw [hwA, hwB, maskOf_and, ex2_maskOf n (fun a b => adj m a b && P b)]
    rfl

  have h_ex1_U : ∀ P : Nat → Bool,
      maskOf (n ^ 2) (fun t => (List.range n).any fun v => (U n P).testBit (setDig n t 1 v)) =
      U n (fun _ => (List.range n).any P) := by
    intro P
    exact ex1_maskOf n (fun a _ => P a)

  have h_ltmin : ∀ P : Nat → Bool,
      let wA := maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2) &&& U n P
      let wB := maskOf (n ^ 2) (fun t => (List.range n).any fun v => wA.testBit (setDig n t 1 v))
      let wC := maskOf (n ^ 2) (fun t => decide (dig n t 2 < dig n t 1)) &&& wB
      maskOf (n ^ 2) (fun t => (List.range n).any fun v => wC.testBit (setDig n t 2 v)) =
      U n (fun x => (List.range n).any fun y => decide (y < x) && P y) := by
    intro P
    dsimp only
    have hwA : maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2) &&& U n P =
        maskOf (n ^ 2) (fun t => (dig n t 1 == dig n t 2) && P (dig n t 1)) :=
      maskOf_and (n ^ 2) _ _
    have hwB : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
          (maskOf (n ^ 2) (fun s => (dig n s 1 == dig n s 2) && P (dig n s 1))).testBit (setDig n t 1 v)) =
        maskOf (n ^ 2) (fun t => P (dig n t 2)) := by
      rw [ex1_maskOf n (fun a b => (a == b) && P a)]
      apply maskOf_congr; intro t _
      exact any_eq_self n (dig n t 2) (hdig2_lt t) P
    rw [hwA, hwB, maskOf_and, ex2_maskOf n (fun a b => decide (b < a) && P b)]
    rfl

  have hU_n0n1 : U n (fun x => n0 x && n1 x) = 0 := by
    rw [← hU_false]
    apply maskOf_congr
    intro t _
    exact hnoboth (dig n t 1) (hdig1_lt t)

  let R5 := maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2)
  let R6 := maskOf (n ^ 2) (fun t => decide (dig n t 2 < dig n t 1))
  let R7 := maskOf (n ^ 2) (fun t => adj m (dig n t 1) (dig n t 2))
  let F := 2 ^ (n ^ 2) - 1
  let R11 := R5 &&& U n C0
  let R12 := maskOf (n ^ 2) (fun t => (List.range n).any fun v => R11.testBit (setDig n t 1 v))
  let R13 := R7 &&& R12
  let R15 := R5 &&& U n C1
  let R16 := maskOf (n ^ 2) (fun t => (List.range n).any fun v => R15.testBit (setDig n t 1 v))
  let R17 := R7 &&& R16
  let R46 := R5 &&& U n cand
  let R47 := maskOf (n ^ 2) (fun t => (List.range n).any fun v => R46.testBit (setDig n t 1 v))
  let R48 := R6 &&& R47
  let R49 := U n (fun x => (List.range n).any fun y => decide (y < x) && cand y)
  let R50 := U n (fun x => !((List.range n).any fun y => decide (y < x) && cand y))
  have step : ∀ (acc : List Nat) (rl : Rule) (rest : List Rule) (v : Nat),
      evalRule n 2 m prv acc rl = v →
      List.foldl (fun cur r => cur ++ [evalRule n 2 m prv cur r]) acc (rl :: rest) =
      List.foldl (fun cur r => cur ++ [evalRule n 2 m prv cur r]) (acc ++ [v]) rest := by
    intro acc rl rest v hv; rw [List.foldl_cons, hv]
  have h14 : maskOf (n ^ 2) (fun t => (List.range n).any fun v => R13.testBit (setDig n t 2 v)) = U n n0 := h_nbr C0
  have h18 : maskOf (n ^ 2) (fun t => (List.range n).any fun v => R17.testBit (setDig n t 2 v)) = U n n1 := h_nbr C1
  have h49 : maskOf (n ^ 2) (fun t => (List.range n).any fun v => R48.testBit (setDig n t 2 v)) = R49 := h_ltmin cand
  have hround : UniformTemplate.round n 2 m T7454 prv =
      [U n C0, U n C1, 0, 0, R5, R6, R7,
       U n (fun x => C0 x || C1 x), U n (fun x => C0 x || C1 x), U n uncol,
       R11, R12, R13, U n n0,
       R15, R16, R17, U n n1,
       0, 0, 0, 0,
       0, 0, 0, 0, 0,
       0, 0, 0,
       U n (fun x => n0 x || n1 x), U n (fun x => n0 x || n1 x), U n s1,
       0, 0, U n (fun _ => any1),
       F, F, U n (fun _ => !any1),
       0, U n s1, U n (fun x => !any1 && uncol x),
       0, U n cand, U n cand,
       R46, R47, R48, R49, R50, U n pick,
       U n (fun x => !n0 x), U n (fun x => !n1 x), F,
       U n (fun x => pick x && !n0 x), U n (fun x => n0 x && !n1 x), U n (fun x => pick x && (n0 x && !n1 x)),
       0, 0, 0, 0, 0,
       U n (nextC0 n m C0 C1), U n (nextC1 n m C0 C1), 0, 0, F] := by
    unfold UniformTemplate.round T7454
    refine (step _ _ _ (U n C0) ?_).trans ?_; · exact h63
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n C1) ?_).trans ?_; · exact h64
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h65
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h66
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R5 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R6 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R7 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => C0 x || C1 x)) ?_).trans ?_; · exact hU_or C0 C1
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => C0 x || C1 x)) ?_).trans ?_; · exact h_or_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n uncol) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_not
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R11 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R12 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R13 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n n0) ?_).trans ?_; · exact h14
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R15 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R16 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R17 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n n1) ?_).trans ?_; · exact h18
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_ex1_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_ex2_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · show U n n0 &&& U n n1 = 0; rw [hU_and, hU_n0n1]
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_or_zero_r 0
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_or_zero_r 0
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => n0 x || n1 x)) ?_).trans ?_; · exact hU_or n0 n1
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => n0 x || n1 x)) ?_).trans ?_; · exact h_or_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n s1) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_ex1_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_ex1_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun _ => any1)) ?_).trans ?_; · exact h_ex1_U s1
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ F ?_).trans ?_; · exact h_not_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ F ?_).trans ?_; · exact h_not_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun _ => !any1)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_not
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n s1) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply h_and_full_l
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => !any1 && uncol x)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_or_zero_r 0
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n cand) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_or
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n cand) ?_).trans ?_; · exact h_or_zero_l _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R46 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R47 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R48 ?_).trans ?_; · exact rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R49 ?_).trans ?_; · exact h49
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ R50 ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_not
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n pick) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => !n0 x)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_not
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => !n1 x)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_not
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ F ?_).trans ?_; · exact h_not_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => pick x && !n0 x)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => n0 x && !n1 x)) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (fun x => pick x && (n0 x && !n1 x))) ?_).trans ?_; · dsimp only [evalRule, getRel, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; apply hU_and
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_l _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_l _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_and_zero_r _
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_ex1_zero
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (nextC0 n m C0 C1)) ?_).trans ?_; · show U n C0 ||| U n (fun x => pick x && !n0 x) = _; rw [hU_or]; rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ (U n (nextC1 n m C0 C1)) ?_).trans ?_; · show U n C1 ||| U n (fun x => pick x && (n0 x && !n1 x)) = _; rw [hU_or]; rfl
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_or_zero_r 0
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ 0 ?_).trans ?_; · exact h_or_zero_r 0
    dsimp only [List.nil_append, List.cons_append]
    refine (step _ _ _ F ?_).trans ?_; · exact h_not_zero
    dsimp only [List.nil_append, List.cons_append]
    rfl
  dsimp only
  rw [hround]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem iter_preserves {n m : Nat} {col : Fin n → Bool}
    (hn : 1 ≤ n)
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u ≠ col v) :
    ∀ k s,
      (∃ C0 C1, Inv n m col C0 C1 ∧
        getRel s 63 = U n C0 ∧ getRel s 64 = U n C1 ∧
        getRel s 65 = 0 ∧ getRel s 66 = 0 ∧ getRel s 67 = 2 ^ (n ^ 2) - 1) →
      getRel (iter n 2 m T7454 k s) 67 = 2 ^ (n ^ 2) - 1 := by
  intro k
  induction k with
  | zero =>
    intro s ⟨_, _, _, _, _, _, _, h67⟩
    exact h67
  | succ k ih =>
    intro s ⟨C0, C1, hI, h63, h64, h65, h66, _⟩
    simp only [iter]
    obtain ⟨n63, n64, n65, n66, n67⟩ := round_eval hn hcol hI h63 h64 h65 h66
    exact ih (UniformTemplate.round n 2 m T7454 s) ⟨nextC0 n m C0 C1, nextC1 n m C0 C1, inv_step hcol hI, n63, n64, n65, n66, n67⟩

theorem main_accept (n m : Nat) (hn : 1 ≤ n)
    (hcol : ∃ col : Fin n → Bool, ∀ u v : Fin n, adj m u.val v.val = true → col u ≠ col v) :
    answer n 2 m T7454 = true := by
  obtain ⟨col, hcol⟩ := hcol
  unfold answer
  have hlen : T7454.length = 67 := rfl
  have hsteps : T7454.length * n ^ 2 = (T7454.length * n ^ 2 - 1) + 1 := by
    have hsq : 1 ≤ n ^ 2 := by nlinarith
    have hpos : 1 ≤ T7454.length * n ^ 2 := by rw [hlen]; nlinarith
    omega
  rw [hsteps, iter]
  have hinit_inv : Inv n m col (fun _ => false) (fun _ => false) := by
    refine ⟨fun u _ ⟨h, _⟩ => Bool.noConfusion h, fun u _ v _ _ hu _ => by simp at hu⟩
  have h0_63 : getRel (T7454.map fun _ => 0) 63 = U n (fun _ => false) := by
    unfold U; rw [maskOf_false]; rfl
  have h0_64 : getRel (T7454.map fun _ => 0) 64 = U n (fun _ => false) := by
    unfold U; rw [maskOf_false]; rfl
  have h0_65 : getRel (T7454.map fun _ => 0) 65 = 0 := rfl
  have h0_66 : getRel (T7454.map fun _ => 0) 66 = 0 := rfl
  obtain ⟨n63, n64, n65, n66, n67⟩ := round_eval hn hcol hinit_inv h0_63 h0_64 h0_65 h0_66
  have hres := iter_preserves hn hcol (T7454.length * n ^ 2 - 1) (UniformTemplate.round n 2 m T7454 (T7454.map fun _ => 0))
    ⟨nextC0 n m (fun _ => false) (fun _ => false), nextC1 n m (fun _ => false) (fun _ => false),
     inv_step hcol hinit_inv, n63, n64, n65, n66, n67⟩
  rw [hlen] at hres ⊢
  dsimp only
  rw [hres, beq_self_eq_true]

end PEqualNP.Outside.L_lib_7454_aux

theorem PEqualNP.Outside.L_lib_7454 : (let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 63, PEqualNP.UniformTemplate.Rule.prev 64, PEqualNP.UniformTemplate.Rule.prev 65, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 7 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 7 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.and 18 22, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 10 26, PEqualNP.UniformTemplate.Rule.or 23 24, PEqualNP.UniformTemplate.Rule.or 28 25, PEqualNP.UniformTemplate.Rule.and 10 29, PEqualNP.UniformTemplate.Rule.or 14 18, PEqualNP.UniformTemplate.Rule.or 31 22, PEqualNP.UniformTemplate.Rule.and 10 32, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 37 30, PEqualNP.UniformTemplate.Rule.and 38 33, PEqualNP.UniformTemplate.Rule.and 39 10, PEqualNP.UniformTemplate.Rule.or 27 40, PEqualNP.UniformTemplate.Rule.or 41 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 6 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 45 50, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 51 52, PEqualNP.UniformTemplate.Rule.and 14 53, PEqualNP.UniformTemplate.Rule.and 51 56, PEqualNP.UniformTemplate.Rule.and 23 54, PEqualNP.UniformTemplate.Rule.and 51 58, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 51 60, PEqualNP.UniformTemplate.Rule.ex 1 61, PEqualNP.UniformTemplate.Rule.or 1 55, PEqualNP.UniformTemplate.Rule.or 2 57, PEqualNP.UniformTemplate.Rule.or 3 59, PEqualNP.UniformTemplate.Rule.or 4 62, PEqualNP.UniformTemplate.Rule.not 66]; PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧ ∀ n m : ℕ, 1 ≤ n → (∃ col : Fin n → Bool, ∀ u v : Fin n, PEqualNP.UniformTemplate.adj m u.val v.val = true → col u ≠ col v) → PEqualNP.UniformTemplate.answer n 2 m T = true) := by
  exact ⟨PEqualNP.Outside.L_lib_7454_aux.wf_T7454, PEqualNP.Outside.L_lib_7454_aux.main_accept⟩
