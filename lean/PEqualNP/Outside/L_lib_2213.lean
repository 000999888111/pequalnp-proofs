import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2213

open Finset

private def cst (a b : Bool) : ℤ := if a = b then 0 else 1

private theorem cst_comm (a b : Bool) : cst a b = cst b a := by
  cases a <;> cases b <;> rfl

private theorem cst_self (a : Bool) : cst a a = 0 := by
  cases a <;> rfl

private theorem cst_nonneg (a b : Bool) : 0 ≤ cst a b := by
  cases a <;> cases b <;> decide

private theorem cst_tri (a b c : Bool) : cst a c ≤ cst a b + cst b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem cst_ne (a h x : Bool) (hx : x ≠ h) : cst a h + cst a x = cst h x := by
  revert hx; cases a <;> cases h <;> cases x <;> decide

private def AC (l : ℕ) (w : ℕ → Bool) (h : Bool) (f : ℕ → Bool) : ℤ :=
  (∑ t ∈ range l, (cst (w (t+1)) h + cst (w (t+1)) (f t))) +
    ∑ a ∈ range (l+1), cst (w a) (w (a+1))

private def chn (l : ℕ) (a z h : Bool) (flank : ℕ → Bool) : ℤ :=
  (∑ t ∈ range l, cst h (flank t)) +
    (if ∃ t < l, flank t = h then cst a h + cst z h else cst a z)

private def fullB (D : ℕ) (rim : Fin 4 → ℕ → Bool) (bit : ℕ → ℕ → Bool) : ℤ :=
  (∑ v ∈ range D ×ˢ range D,
      ((if v.1+1 < D then cst (bit v.1 v.2) (bit (v.1+1) v.2) else 0) +
       (if v.2+1 < D then cst (bit v.1 v.2) (bit v.1 (v.2+1)) else 0))) +
    ∑ t ∈ range D,
      (cst (bit t 0) (rim 0 t) + cst (bit (D-1) t) (rim 1 t) +
       cst (bit t (D-1)) (rim 2 t) + cst (bit 0 t) (rim 3 t))

private def hH (hole : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  hole i (if j = 0 then 0 else j-1)

private def fH (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole : ℕ → ℕ → Bool) (i j : ℕ) : ℕ → Bool :=
  fun t : ℕ => if j = 0 then rim 0 (i*(l+1)+1+t)
    else if j = s then rim 2 (i*(l+1)+1+t) else hole i j

private def hV (hole : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  hole (if i = 0 then 0 else i-1) j

private def fV (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole : ℕ → ℕ → Bool) (i j : ℕ) : ℕ → Bool :=
  fun t : ℕ => if i = 0 then rim 3 (j*(l+1)+1+t)
    else if i = s then rim 1 (j*(l+1)+1+t) else hole i j

private def red (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool) : ℤ :=
    (∑ i ∈ range s, ∑ j ∈ range (s+1),
      chn l (J i j) (J (i+1) j) (hH hole i j) (fH s l rim hole i j)) +
    (∑ j ∈ range s, ∑ i ∈ range (s+1),
      chn l (J i j) (J i (j+1)) (hV hole i j) (fV s l rim hole i j)) +
    ∑ t ∈ range (s+1),
      (cst (J t 0) (rim 0 (t*(l+1))) + cst (J s t) (rim 1 (t*(l+1))) +
       cst (J t s) (rim 2 (t*(l+1))) + cst (J 0 t) (rim 3 (t*(l+1))))

private theorem path_le (w : ℕ → Bool) (m n : ℕ) :
    cst (w m) (w (m+n)) ≤ ∑ a ∈ range n, cst (w (m+a)) (w (m+a+1)) := by
  induction n with
  | zero => simp [cst_self]
  | succ n ih =>
    rw [sum_range_succ]
    have h := cst_tri (w m) (w (m+n)) (w (m+n+1))
    have e : m + (n+1) = m + n + 1 := by omega
    rw [e]
    linarith

private theorem path_le0 (w : ℕ → Bool) (n : ℕ) :
    cst (w 0) (w n) ≤ ∑ a ∈ range n, cst (w a) (w (a+1)) := by
  have h := path_le w 0 n
  simp only [Nat.zero_add] at h
  exact h

private theorem chain_le (l : ℕ) (w : ℕ → Bool) (h : Bool) (f : ℕ → Bool) :
    chn l (w 0) (w (l+1)) h f ≤ AC l w h f := by
  unfold chn AC
  have htr : ∀ t ∈ range l, cst h (f t) ≤ cst (w (t+1)) h + cst (w (t+1)) (f t) := by
    intro t _
    have h1 := cst_tri h (w (t+1)) (f t)
    rw [cst_comm h (w (t+1))] at h1
    exact h1
  split_ifs with hex
  · obtain ⟨t0, ht0, hf0⟩ := hex
    have h1 : ∑ t ∈ range l, cst h (f t) + 2 * cst (w (t0+1)) h
        ≤ ∑ t ∈ range l, (cst (w (t+1)) h + cst (w (t+1)) (f t)) := by
      have e : ∑ t ∈ range l, cst h (f t) + 2 * cst (w (t0+1)) h
          = ∑ t ∈ range l, (cst h (f t) + if t = t0 then 2 * cst (w (t0+1)) h else 0) := by
        rw [sum_add_distrib, sum_ite_eq' (range l) t0, if_pos (mem_range.2 ht0)]
      rw [e]
      apply sum_le_sum
      intro t ht
      split_ifs with e2
      · subst e2
        rw [hf0, cst_self]
        linarith
      · have := htr t ht
        linarith
    obtain ⟨k, hk⟩ : ∃ k, l + 1 = t0 + 1 + k := ⟨l - t0, by omega⟩
    have h2 : cst (w 0) (w (t0+1)) + cst (w (t0+1)) (w (l+1))
        ≤ ∑ a ∈ range (l+1), cst (w a) (w (a+1)) := by
      rw [hk, sum_range_add]
      have p1 := path_le0 w (t0+1)
      have p2 := path_le w (t0+1) k
      linarith
    have h3 := cst_tri (w 0) (w (t0+1)) h
    have h4 := cst_tri (w (l+1)) (w (t0+1)) h
    rw [cst_comm (w (l+1)) (w (t0+1))] at h4
    linarith
  · have h1 := sum_le_sum htr
    have h2 := path_le0 w (l+1)
    linarith

private theorem chain_eq (l : ℕ) (hl : 1 ≤ l) (w : ℕ → Bool) (h : Bool) (f : ℕ → Bool)
    (hw : ∀ t < l, w (t+1) = if ∃ t < l, f t = h then h else w 0) :
    AC l w h f = chn l (w 0) (w (l+1)) h f := by
  unfold chn AC
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [sum_range_succ (fun a => cst (w a) (w (a+1))), sum_range_succ' (fun a => cst (w a) (w (a+1)))]
  by_cases hex : ∃ t < l' + 1, f t = h
  · simp only [if_pos hex] at hw ⊢
    have e1 : ∑ t ∈ range (l'+1), (cst (w (t+1)) h + cst (w (t+1)) (f t))
        = ∑ t ∈ range (l'+1), cst h (f t) := by
      apply sum_congr rfl
      intro t ht
      rw [hw t (mem_range.1 ht), cst_self, zero_add]
    have e2 : ∑ a ∈ range l', cst (w (a+1)) (w (a+1+1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      have := mem_range.1 ha
      rw [hw a (by omega), hw (a+1) (by omega), cst_self]
    rw [e1, e2, hw 0 (by omega), hw l' (by omega), cst_comm h (w (l'+1+1))]
    ring
  · simp only [if_neg hex] at hw ⊢
    have e1 : ∑ t ∈ range (l'+1), (cst (w (t+1)) h + cst (w (t+1)) (f t))
        = ∑ t ∈ range (l'+1), cst h (f t) := by
      apply sum_congr rfl
      intro t ht
      rw [hw t (mem_range.1 ht)]
      exact cst_ne _ _ _ (fun e => hex ⟨t, mem_range.1 ht, e⟩)
    have e2 : ∑ a ∈ range l', cst (w (a+1)) (w (a+1+1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      have := mem_range.1 ha
      rw [hw a (by omega), hw (a+1) (by omega), cst_self]
    rw [e1, e2, hw 0 (by omega), hw l' (by omega), cst_self]
    ring

private theorem sum_blocks (s P : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ range (s * P), f x = ∑ i ∈ range s, ∑ a ∈ range P, f (i * P + a) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem sum_blocks1 (s l : ℕ) (g : ℕ → ℤ) :
    ∑ t ∈ range (s * (l+1) + 1), g t
      = ∑ i ∈ range s, (g (i*(l+1)) + ∑ u ∈ range l, g (i*(l+1) + (u+1))) + g (s*(l+1)) := by
  rw [sum_range_succ, sum_blocks]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ', add_comm]
  rfl

private theorem row (s l : ℕ) (hl : 1 ≤ l) (b hole : ℕ → ℕ → Bool)
    (hh : ∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l, b (i*(l+1)+(x+1)) (j*(l+1)+(y+1)) = hole i j)
    (i j y : ℕ) (hi : i < s) (hj : j < s) (hy : y < l) :
    ∑ a ∈ range (l+1), cst (b (i*(l+1)+a) (j*(l+1)+(y+1))) (b (i*(l+1)+(a+1)) (j*(l+1)+(y+1)))
      = cst (b (i*(l+1)) (j*(l+1)+(y+1))) (hole i j)
        + cst (b ((i+1)*(l+1)) (j*(l+1)+(y+1))) (hole i j) := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ]
  have h0 : ∑ a ∈ range l', cst (b (i*(l'+1+1)+(a+1)) (j*(l'+1+1)+(y+1)))
      (b (i*(l'+1+1)+(a+1+1)) (j*(l'+1+1)+(y+1))) = 0 := by
    apply sum_eq_zero
    intro a ha
    have := mem_range.1 ha
    rw [hh i hi j hj a (by omega) y hy, hh i hi j hj (a+1) (by omega) y hy, cst_self]
  rw [h0, hh i hi j hj l' (by omega) y hy, hh i hi j hj 0 (by omega) y hy,
    Nat.add_one_mul, cst_comm (hole i j), zero_add, add_comm]
  rfl

private theorem a1 (a t : ℕ) : a + 1 + t = a + (t + 1) := by omega

private theorem hsum (s l : ℕ) (hl : 1 ≤ l) (b hole : ℕ → ℕ → Bool)
    (hh : ∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l, b (i*(l+1)+(x+1)) (j*(l+1)+(y+1)) = hole i j) :
    ∑ x ∈ range (s*(l+1)+1), ∑ y ∈ range (s*(l+1)+1),
      (if x+1 < s*(l+1)+1 then cst (b x y) (b (x+1) y) else 0)
    = ∑ i ∈ range s, ∑ j ∈ range (s+1), ∑ a ∈ range (l+1),
        cst (b (i*(l+1)+a) (j*(l+1))) (b (i*(l+1)+(a+1)) (j*(l+1)))
      + ∑ j ∈ range s, ∑ i ∈ range s,
        (∑ y ∈ range l, cst (b (i*(l+1)) (j*(l+1)+(y+1))) (hole i j)
          + ∑ y ∈ range l, cst (b ((i+1)*(l+1)) (j*(l+1)+(y+1))) (hole i j)) := by
  have e1 : ∑ x ∈ range (s*(l+1)+1), ∑ y ∈ range (s*(l+1)+1),
      (if x+1 < s*(l+1)+1 then cst (b x y) (b (x+1) y) else 0)
      = ∑ y ∈ range (s*(l+1)+1), ∑ i ∈ range s, ∑ a ∈ range (l+1),
          cst (b (i*(l+1)+a) y) (b (i*(l+1)+(a+1)) y) := by
    rw [sum_range_succ]
    have z : ∑ y ∈ range (s*(l+1)+1),
        (if s*(l+1)+1 < s*(l+1)+1 then cst (b (s*(l+1)) y) (b (s*(l+1)+1) y) else 0) = 0 := by
      apply sum_eq_zero
      intro y _
      rw [if_neg (lt_irrefl _)]
    rw [z, add_zero, sum_comm]
    apply sum_congr rfl
    intro y _
    have hb := sum_blocks s (l+1) (fun x => cst (b x y) (b (x+1) y))
    refine Eq.trans ?_ hb
    apply sum_congr rfl
    intro x hx
    rw [if_pos (Nat.succ_lt_succ (mem_range.1 hx))]
  have key : ∑ y ∈ range (s*(l+1)+1), ∑ i ∈ range s, ∑ a ∈ range (l+1),
          cst (b (i*(l+1)+a) y) (b (i*(l+1)+(a+1)) y)
      = ∑ i ∈ range s, (∑ j ∈ range (s+1), ∑ a ∈ range (l+1),
        cst (b (i*(l+1)+a) (j*(l+1))) (b (i*(l+1)+(a+1)) (j*(l+1)))
      + ∑ j ∈ range s,
        (∑ y ∈ range l, cst (b (i*(l+1)) (j*(l+1)+(y+1))) (hole i j)
          + ∑ y ∈ range l, cst (b ((i+1)*(l+1)) (j*(l+1)+(y+1))) (hole i j))) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.1 hi
    have e2 : ∀ j ∈ range s, ∑ u ∈ range l, ∑ a ∈ range (l+1),
        cst (b (i*(l+1)+a) (j*(l+1)+(u+1))) (b (i*(l+1)+(a+1)) (j*(l+1)+(u+1)))
        = ∑ y ∈ range l, cst (b (i*(l+1)) (j*(l+1)+(y+1))) (hole i j)
          + ∑ y ∈ range l, cst (b ((i+1)*(l+1)) (j*(l+1)+(y+1))) (hole i j) := by
      intro j hj
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y hy
      exact row s l hl b hole hh i j y hi' (mem_range.1 hj) (mem_range.1 hy)
    rw [sum_blocks1 s l (fun y => ∑ a ∈ range (l+1), cst (b (i*(l+1)+a) y) (b (i*(l+1)+(a+1)) y)),
      sum_range_succ (fun j => ∑ a ∈ range (l+1),
        cst (b (i*(l+1)+a) (j*(l+1))) (b (i*(l+1)+(a+1)) (j*(l+1)))),
      sum_add_distrib, sum_congr rfl e2]
    ring
  rw [e1, key, sum_add_distrib]
  congr 1
  exact sum_comm

private theorem reidx (s : ℕ) (hs : 1 ≤ s) (A B T : ℕ → ℤ) (R0 R2 : ℤ)
    (h0 : T 0 = A 0 + R0) (hS : T s = B (s-1) + R2)
    (hm : ∀ j, 0 < j → j < s → T j = B (j-1) + A j) :
    ∑ j ∈ range s, (A j + B j) + R0 + R2 = ∑ j ∈ range (s+1), T j := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have e : ∑ j ∈ range s', T (j+1) = ∑ j ∈ range s', (B j + A (j+1)) := by
    apply sum_congr rfl
    intro j hj
    have h1 := hm (j+1) (by omega) (by have := mem_range.1 hj; omega)
    rw [Nat.add_sub_cancel] at h1
    exact h1
  rw [Nat.add_sub_cancel] at hS
  rw [sum_add_distrib, sum_range_succ' A, sum_range_succ B, sum_range_succ T, sum_range_succ' T,
    h0, hS, e, sum_add_distrib]
  ring

private theorem transH (s l : ℕ) (hs : 1 ≤ s) (c : ℕ → ℕ → Bool) (hl0 : ℕ → Bool)
    (r0 r2 : ℕ → Bool) :
    ∑ j ∈ range s, (∑ x ∈ range l, cst (c j x) (hl0 j) + ∑ x ∈ range l, cst (c (j+1) x) (hl0 j))
      + ∑ u ∈ range l, cst (c 0 u) (r0 u) + ∑ u ∈ range l, cst (c s u) (r2 u)
    = ∑ j ∈ range (s+1), ∑ t ∈ range l,
        (cst (c j t) (hl0 (if j = 0 then 0 else j-1))
          + cst (c j t) (if j = 0 then r0 t else if j = s then r2 t else hl0 j)) := by
  have hs0 : s ≠ 0 := by omega
  refine reidx s hs (fun j => ∑ x ∈ range l, cst (c j x) (hl0 j))
    (fun j => ∑ x ∈ range l, cst (c (j+1) x) (hl0 j))
    (fun j => ∑ t ∈ range l,
        (cst (c j t) (hl0 (if j = 0 then 0 else j-1))
          + cst (c j t) (if j = 0 then r0 t else if j = s then r2 t else hl0 j))) _ _ ?_ ?_ ?_
  · simp only [if_true, sum_add_distrib]
  · simp only [if_neg hs0, if_true, sum_add_distrib, Nat.sub_add_cancel hs]
  · intro j hj0 hjs
    have hj1 : j ≠ 0 := by omega
    have hj2 : j ≠ s := by omega
    simp only [if_neg hj1, if_neg hj2, sum_add_distrib, Nat.sub_add_cancel hj0]

private theorem decomp (s l : ℕ) (hs : 1 ≤ s) (hl : 1 ≤ l) (rim : Fin 4 → ℕ → Bool)
    (hole b : ℕ → ℕ → Bool)
    (hh : ∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l, b (i*(l+1)+(x+1)) (j*(l+1)+(y+1)) = hole i j) :
    fullB (s*(l+1)+1) rim b =
    (∑ i ∈ range s, ∑ j ∈ range (s+1),
      AC l (fun a => b (i*(l+1)+a) (j*(l+1))) (hH hole i j) (fH s l rim hole i j)) +
    (∑ j ∈ range s, ∑ i ∈ range (s+1),
      AC l (fun a => b (i*(l+1)) (j*(l+1)+a)) (hV hole i j) (fV s l rim hole i j)) +
    ∑ t ∈ range (s+1),
      (cst (b (t*(l+1)) 0) (rim 0 (t*(l+1))) + cst (b (s*(l+1)) (t*(l+1))) (rim 1 (t*(l+1))) +
       cst (b (t*(l+1)) (s*(l+1))) (rim 2 (t*(l+1))) + cst (b 0 (t*(l+1))) (rim 3 (t*(l+1)))) := by
  have H := hsum s l hl b hole hh
  have U := hsum s l hl (fun x y => b y x) (fun i j => hole j i)
    (fun i hi j hj x hx y hy => hh j hj i hi y hy x hx)
  rw [sum_comm] at U
  have R0 := sum_blocks1 s l (fun t => cst (b t 0) (rim 0 t))
  have R1 := sum_blocks1 s l (fun t => cst (b (s*(l+1)) t) (rim 1 t))
  have R2 := sum_blocks1 s l (fun t => cst (b t (s*(l+1))) (rim 2 t))
  have R3 := sum_blocks1 s l (fun t => cst (b 0 t) (rim 3 t))
  have J0 := sum_range_succ (fun t => cst (b (t*(l+1)) 0) (rim 0 (t*(l+1)))) s
  have J1 := sum_range_succ (fun t => cst (b (s*(l+1)) (t*(l+1))) (rim 1 (t*(l+1)))) s
  have J2 := sum_range_succ (fun t => cst (b (t*(l+1)) (s*(l+1))) (rim 2 (t*(l+1)))) s
  have J3 := sum_range_succ (fun t => cst (b 0 (t*(l+1))) (rim 3 (t*(l+1)))) s
  have TH : ∑ i ∈ range s, _ = ∑ i ∈ range s, _ := sum_congr rfl (fun i _ =>
    transH s l hs (fun j t => b (i*(l+1)+(t+1)) (j*(l+1))) (fun j => hole i j)
      (fun u => rim 0 (i*(l+1)+1+u)) (fun u => rim 2 (i*(l+1)+1+u)))
  have TV : ∑ j ∈ range s, _ = ∑ j ∈ range s, _ := sum_congr rfl (fun j _ =>
    transH s l hs (fun i t => b (i*(l+1)) (j*(l+1)+(t+1))) (fun i => hole i j)
      (fun u => rim 3 (j*(l+1)+1+u)) (fun u => rim 1 (j*(l+1)+1+u)))
  unfold fullB
  rw [sum_product]
  simp only [AC, hH, fH, hV, fV, sum_add_distrib, Nat.add_sub_cancel, Nat.zero_mul, a1]
    at H U R0 R1 R2 R3 TH TV ⊢
  linarith

private def hv (l : ℕ) (a h : Bool) (f : ℕ → Bool) : Bool :=
  if ∃ t < l, f t = h then h else a

private def bcore (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j a c : ℕ) : Bool :=
  if a = 0 then
    (if c = 0 then J i j else hv l (J i j) (hV hole i j) (fV s l rim hole i j))
  else if c = 0 then hv l (J i j) (hH hole i j) (fH s l rim hole i j)
  else hole i j

private def bopt (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (x y : ℕ) : Bool :=
  if x < s*(l+1)+1 ∧ y < s*(l+1)+1 then
    bcore s l rim hole J (x/(l+1)) (y/(l+1)) (x % (l+1)) (y % (l+1))
  else false

private theorem bnd_lt (s l i a : ℕ) (hi : i < s) (ha : a < l+1) :
    i*(l+1)+a < s*(l+1)+1 := by
  have h := Nat.mul_le_mul_right (l+1) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

private theorem bnd_le (s l i : ℕ) (hi : i ≤ s) :
    i*(l+1)+0 < s*(l+1)+1 := by
  have h := Nat.mul_le_mul_right (l+1) hi
  omega

private theorem bopt_at (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j a c : ℕ) (ha : a < l+1) (hc : c < l+1)
    (hx : i*(l+1)+a < s*(l+1)+1) (hy : j*(l+1)+c < s*(l+1)+1) :
    bopt s l rim hole J (i*(l+1)+a) (j*(l+1)+c) = bcore s l rim hole J i j a c := by
  have d1 : (i*(l+1)+a)/(l+1) = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
  have d2 : (j*(l+1)+c)/(l+1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  have m1 : (i*(l+1)+a) % (l+1) = a := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have m2 : (j*(l+1)+c) % (l+1) = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold bopt
  rw [if_pos ⟨hx, hy⟩, d1, d2, m1, m2]

private theorem bopt_J (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s) :
    bopt s l rim hole J (i*(l+1)) (j*(l+1)) = J i j := by
  have h := bopt_at s l rim hole J i j 0 0 (by omega) (by omega) (bnd_le s l i hi) (bnd_le s l j hj)
  exact h

private theorem bopt_hole (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j x y : ℕ) (hi : i < s) (hj : j < s) (hx : x < l) (hy : y < l) :
    bopt s l rim hole J (i*(l+1)+(x+1)) (j*(l+1)+(y+1)) = hole i j := by
  have h := bopt_at s l rim hole J i j (x+1) (y+1) (by omega) (by omega)
    (bnd_lt s l i (x+1) hi (by omega)) (bnd_lt s l j (y+1) hj (by omega))
  exact h

private theorem bopt_H (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j t : ℕ) (hi : i < s) (hj : j ≤ s) (ht : t < l) :
    bopt s l rim hole J (i*(l+1)+(t+1)) (j*(l+1))
      = hv l (J i j) (hH hole i j) (fH s l rim hole i j) := by
  have h := bopt_at s l rim hole J i j (t+1) 0 (by omega) (by omega)
    (bnd_lt s l i (t+1) hi (by omega)) (bnd_le s l j hj)
  exact h

private theorem bopt_V (s l : ℕ) (rim : Fin 4 → ℕ → Bool) (hole J : ℕ → ℕ → Bool)
    (i j t : ℕ) (hi : i ≤ s) (hj : j < s) (ht : t < l) :
    bopt s l rim hole J (i*(l+1)) (j*(l+1)+(t+1))
      = hv l (J i j) (hV hole i j) (fV s l rim hole i j) := by
  have h := bopt_at s l rim hole J i j 0 (t+1) (by omega) (by omega)
    (bnd_le s l i hi) (bnd_lt s l j (t+1) hj (by omega))
  exact h

private theorem main (s l : ℕ) (hs : 2 ≤ s) (hl : 2 ≤ l) (rim : Fin 4 → ℕ → Bool)
    (hole J : ℕ → ℕ → Bool) :
    (∃ b : ℕ → ℕ → Bool,
      (∀ x y, b x y = true → x < s*(l+1)+1 ∧ y < s*(l+1)+1) ∧
      (∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l, b (i*(l+1)+1+x) (j*(l+1)+1+y) = hole i j) ∧
      (∀ i ≤ s, ∀ j ≤ s, b (i*(l+1)) (j*(l+1)) = J i j) ∧
      fullB (s*(l+1)+1) rim b = red s l rim hole J) ∧
    ∀ b : ℕ → ℕ → Bool,
      (∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l, b (i*(l+1)+1+x) (j*(l+1)+1+y) = hole i j) →
      (∀ i ≤ s, ∀ j ≤ s, b (i*(l+1)) (j*(l+1)) = J i j) →
      red s l rim hole J ≤ fullB (s*(l+1)+1) rim b := by
  have hs1 : 1 ≤ s := by omega
  have hl1 : 1 ≤ l := by omega
  refine ⟨⟨bopt s l rim hole J, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y h
    by_contra hc
    rw [bopt, if_neg hc] at h
    cases h
  · intro i hi j hj x hx y hy
    rw [a1, a1]
    exact bopt_hole s l rim hole J i j x y hi hj hx hy
  · intro i hi j hj
    exact bopt_J s l rim hole J i j hi hj
  · rw [decomp s l hs1 hl1 rim hole (bopt s l rim hole J)
      (fun i hi j hj x hx y hy => bopt_hole s l rim hole J i j x y hi hj hx hy)]
    unfold red
    congr 1
    · congr 1
      · apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have hi' := mem_range.1 hi
        have hj' := mem_range.1 hj
        have e0 : bopt s l rim hole J (i*(l+1)+0) (j*(l+1)) = J i j :=
          bopt_J s l rim hole J i j (by omega) (by omega)
        have e1 : bopt s l rim hole J (i*(l+1)+(l+1)) (j*(l+1)) = J (i+1) j := by
          rw [← Nat.add_one_mul]
          exact bopt_J s l rim hole J (i+1) j (by omega) (by omega)
        have key := chain_eq l hl1 (fun a => bopt s l rim hole J (i*(l+1)+a) (j*(l+1)))
          (hH hole i j) (fH s l rim hole i j) (by
            intro t ht
            show bopt s l rim hole J (i*(l+1)+(t+1)) (j*(l+1))
              = if ∃ t < l, fH s l rim hole i j t = hH hole i j then hH hole i j
                else bopt s l rim hole J (i*(l+1)+0) (j*(l+1))
            rw [bopt_H s l rim hole J i j t hi' (by omega) ht, e0]
            rfl)
        rw [e0, e1] at key
        exact key
      · apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.1 hi
        have hj' := mem_range.1 hj
        have e0 : bopt s l rim hole J (i*(l+1)) (j*(l+1)+0) = J i j :=
          bopt_J s l rim hole J i j (by omega) (by omega)
        have e1 : bopt s l rim hole J (i*(l+1)) (j*(l+1)+(l+1)) = J i (j+1) := by
          rw [← Nat.add_one_mul]
          exact bopt_J s l rim hole J i (j+1) (by omega) (by omega)
        have key := chain_eq l hl1 (fun a => bopt s l rim hole J (i*(l+1)) (j*(l+1)+a))
          (hV hole i j) (fV s l rim hole i j) (by
            intro t ht
            show bopt s l rim hole J (i*(l+1)) (j*(l+1)+(t+1))
              = if ∃ t < l, fV s l rim hole i j t = hV hole i j then hV hole i j
                else bopt s l rim hole J (i*(l+1)) (j*(l+1)+0)
            rw [bopt_V s l rim hole J i j t (by omega) hj' ht, e0]
            rfl)
        rw [e0, e1] at key
        exact key
    · apply sum_congr rfl
      intro t ht
      have ht' := mem_range.1 ht
      have h0 := bopt_J s l rim hole J t 0 (by omega) (by omega)
      have h1 := bopt_J s l rim hole J s t (by omega) (by omega)
      have h2 := bopt_J s l rim hole J t s (by omega) (by omega)
      have h3 := bopt_J s l rim hole J 0 t (by omega) (by omega)
      rw [Nat.zero_mul] at h0 h3
      rw [h0, h1, h2, h3]
  · intro b hh hJ
    have hh' : ∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l,
        b (i*(l+1)+(x+1)) (j*(l+1)+(y+1)) = hole i j := by
      intro i hi j hj x hx y hy
      have h := hh i hi j hj x hx y hy
      rw [a1, a1] at h
      exact h
    rw [decomp s l hs1 hl1 rim hole b hh']
    unfold red
    refine add_le_add (add_le_add (sum_le_sum ?_) (sum_le_sum ?_)) (le_of_eq ?_)
    · intro i hi
      apply sum_le_sum
      intro j hj
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      have e0 : b (i*(l+1)+0) (j*(l+1)) = J i j := hJ i (by omega) j (by omega)
      have e1 : b (i*(l+1)+(l+1)) (j*(l+1)) = J (i+1) j := by
        rw [← Nat.add_one_mul]
        exact hJ (i+1) (by omega) j (by omega)
      have key := chain_le l (fun a => b (i*(l+1)+a) (j*(l+1)))
        (hH hole i j) (fH s l rim hole i j)
      rw [e0, e1] at key
      exact key
    · intro j hj
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      have e0 : b (i*(l+1)) (j*(l+1)+0) = J i j := hJ i (by omega) j (by omega)
      have e1 : b (i*(l+1)) (j*(l+1)+(l+1)) = J i (j+1) := by
        rw [← Nat.add_one_mul]
        exact hJ i (by omega) (j+1) (by omega)
      have key := chain_le l (fun a => b (i*(l+1)) (j*(l+1)+a))
        (hV hole i j) (fV s l rim hole i j)
      rw [e0, e1] at key
      exact key
    · apply sum_congr rfl
      intro t ht
      have ht' := mem_range.1 ht
      have h0 := hJ t (by omega) 0 (by omega)
      have h1 := hJ s (by omega) t (by omega)
      have h2 := hJ t (by omega) s (by omega)
      have h3 := hJ 0 (by omega) t (by omega)
      rw [Nat.zero_mul] at h0 h3
      rw [h0, h1, h2, h3]

private theorem ite_c {α : Sort _} (P : Prop) [d : Decidable P] (a b : α) :
    @ite α P (Classical.propDecidable P) a b = @ite α P d a b := by
  congr

private theorem dec_c (P : Prop) [d : Decidable P] :
    @decide P (Classical.propDecidable P) = @decide P d := by
  congr

private theorem dec_of_iff (P : Prop) [Decidable P] (b : Bool) (h : P ↔ b = true) :
    decide P = b := by
  cases b <;> simp_all

end PEqualNP.Outside.L_lib_2213

theorem PEqualNP.Outside.L_lib_2213 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s l : Nat, 2 ≤ s → 2 ≤ l →
  let p := l+1
  let D := s*p+1
  let cells := Finset.range D ×ˢ Finset.range D
  let cost := fun (a b : Bool) => if a = b then (0 : Int) else 1
  ∀ (rim : Fin 4 → Nat → Bool) (hole : Nat → Nat → Bool),
  let valid := fun (U : Finset (Nat × Nat)) => U ⊆ cells ∧
    ∀ i < s, ∀ j < s, ∀ x < l, ∀ y < l,
      (i*p+1+x,j*p+1+y) ∈ U ↔ hole i j = true
  let full := fun (U : Finset (Nat × Nat)) =>
    let bit := fun (x y : Nat) => decide ((x,y) ∈ U)
    (∑ v ∈ cells,
      ((if v.1+1 < D then cost (bit v.1 v.2) (bit (v.1+1) v.2) else 0) +
       (if v.2+1 < D then cost (bit v.1 v.2) (bit v.1 (v.2+1)) else 0))) +
    ∑ t ∈ Finset.range D,
      (cost (bit t 0) (rim 0 t) + cost (bit (D-1) t) (rim 1 t) +
       cost (bit t (D-1)) (rim 2 t) + cost (bit 0 t) (rim 3 t))
  let chain := fun (a z h : Bool) (flank : Nat → Bool) =>
    (∑ t ∈ Finset.range l, cost h (flank t)) +
    (if ∃ t < l, flank t = h then cost a h + cost z h else cost a z)
  let reduced := fun (J : Nat → Nat → Bool) =>
    (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (s+1),
      let h := hole i (if j = 0 then 0 else j-1)
      let flank := fun t : Nat => if j = 0 then rim 0 (i*p+1+t)
        else if j = s then rim 2 (i*p+1+t) else hole i j
      chain (J i j) (J (i+1) j) h flank) +
    (∑ j ∈ Finset.range s, ∑ i ∈ Finset.range (s+1),
      let h := hole (if i = 0 then 0 else i-1) j
      let flank := fun t : Nat => if i = 0 then rim 3 (j*p+1+t)
        else if i = s then rim 1 (j*p+1+t) else hole i j
      chain (J i j) (J i (j+1)) h flank) +
    ∑ t ∈ Finset.range (s+1),
      (cost (J t 0) (rim 0 (t*p)) + cost (J s t) (rim 1 (t*p)) +
       cost (J t s) (rim 2 (t*p)) + cost (J 0 t) (rim 3 (t*p)))
  ∀ J : Nat → Nat → Bool,
    let fits := fun (U : Finset (Nat × Nat)) => valid U ∧
      ∀ i ≤ s, ∀ j ≤ s, (i*p,j*p) ∈ U ↔ J i j = true
    (∃ U, fits U ∧ full U = reduced J) ∧ ∀ V, fits V → reduced J ≤ full V) := by
  intro s l hs hl p D cells cost rim hole valid full chain reduced J fits
  have hfull : ∀ U : Finset (ℕ × ℕ),
      full U = PEqualNP.Outside.L_lib_2213.fullB (s*(l+1)+1) rim (fun x y => decide ((x, y) ∈ U)) := by
    intro U
    simp only [full, PEqualNP.Outside.L_lib_2213.fullB, PEqualNP.Outside.L_lib_2213.cst, cost, cells, D, p, PEqualNP.Outside.L_lib_2213.ite_c, PEqualNP.Outside.L_lib_2213.dec_c]
  have hred : reduced J = PEqualNP.Outside.L_lib_2213.red s l rim hole J := by
    simp only [reduced, PEqualNP.Outside.L_lib_2213.red, PEqualNP.Outside.L_lib_2213.chn, chain, PEqualNP.Outside.L_lib_2213.cst, cost, p, PEqualNP.Outside.L_lib_2213.hH, PEqualNP.Outside.L_lib_2213.fH, PEqualNP.Outside.L_lib_2213.hV, PEqualNP.Outside.L_lib_2213.fV, PEqualNP.Outside.L_lib_2213.ite_c]
    rfl
  obtain ⟨hex, hall⟩ := PEqualNP.Outside.L_lib_2213.main s l hs hl rim hole J
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hh, hJ, hfb⟩ := hex
    have hmem : ∀ x y, (x, y) ∈ cells.filter (fun v => b v.1 v.2 = true) ↔ b x y = true := by
      intro x y
      simp only [cells, D, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hb x y h, h⟩⟩
    refine ⟨cells.filter (fun v => b v.1 v.2 = true),
      ⟨⟨Finset.filter_subset _ _, ?_⟩, ?_⟩, ?_⟩
    · intro i hi j hj x hx y hy
      rw [hmem, hh i hi j hj x hx y hy]
    · intro i hi j hj
      rw [hmem, hJ i hi j hj]
    · rw [hfull, hred, ← hfb]
      congr 1
      funext x y
      exact PEqualNP.Outside.L_lib_2213.dec_of_iff _ _ (hmem x y)
  · intro V PEqualNP.Outside.L_lib_2213.hV
    obtain ⟨⟨_, hval⟩, hjun⟩ := PEqualNP.Outside.L_lib_2213.hV
    rw [hfull, hred]
    apply hall
    · intro i hi j hj x hx y hy
      exact PEqualNP.Outside.L_lib_2213.dec_of_iff _ _ (hval i hi j hj x hx y hy)
    · intro i hi j hj
      exact PEqualNP.Outside.L_lib_2213.dec_of_iff _ _ (hjun i hi j hj)
