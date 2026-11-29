import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60452.Loss

open Finset

variable {n : ℕ}

abbrev W (n : ℕ) := Finset (Fin n)

def lows (i : Fin n) : Finset (W n) := univ.filter (fun x : W n => i ∉ x)

theorem lowMem (i : Fin n) (x : W n) : x ∈ lows i ↔ i ∉ x := by simp [lows]

theorem splitSum (i : Fin n) (f : W n → ℕ) :
    ∑ x, f x = (lows i).sum (fun x => f x + f (insert i x)) := by
  classical
  let U := (lows i).image (insert i)
  have split : (univ : Finset (W n)) = lows i ∪ U := by
    ext x; simp only [mem_univ, true_iff, mem_union, lowMem]
    by_cases h : i ∈ x
    · exact Or.inr (mem_image.mpr ⟨x.erase i, (lowMem ..).mpr (by simp), insert_erase h⟩)
    · exact Or.inl h
  have dis : Disjoint (lows i) U := by
    apply disjoint_left.mpr; intro x hx h
    obtain ⟨y, _, rfl⟩ := mem_image.mp h
    exact (lowMem ..).mp hx (mem_insert_self ..)
  have inj {x y : W n} (a : x ∈ lows i) (b : y ∈ lows i) (eq : insert i x = insert i y) : x = y := by
    simpa [erase_insert ((lowMem ..).mp a), erase_insert ((lowMem ..).mp b)] using
      congrArg (fun z : W n => z.erase i) eq
  rw [split, sum_union dis, sum_add_distrib]
  congr 1
  exact sum_image (fun _ => fun a _ b eq => inj a b eq)

def pairsAt (w : W n → ℕ) (i : Fin n) : ℕ := (lows i).sum (fun x => min (w x) (w (insert i x)))

theorem sum_lows (i : Fin n) (f : W n → ℕ) :
    (lows i).sum f = ∑ x, if i ∉ x then f x else 0 := by
  rw [lows, sum_filter]

theorem twoSplit (b i : Fin n) (hib : i ≠ b) (f : W n → ℕ) :
    (lows b).sum f = (lows i).sum (fun v => if b ∉ v then f v + f (insert i v) else 0) := by
  rw [sum_lows, splitSum i]
  apply sum_congr rfl
  intro v _
  have : b ∉ insert i v ↔ b ∉ v := by simp [mem_insert, Ne.symm hib]
  by_cases h : b ∈ v
  · simp [h]
  · rw [if_pos h, if_pos h, if_pos (this.mpr h)]

theorem hit (w : W n → ℕ) (b : Fin n) (X : W n → Prop) {inst : DecidablePred X}
    (h : ∀ v, b ∉ v → X v ∨ X (insert b v)) :
    pairsAt w b ≤ (univ.filter X).sum w := by
  rw [sum_filter, splitSum b]
  apply sum_le_sum
  intro v hv
  have hb := (lowMem _ _).mp hv
  rcases h v hb with h1 | h1
  · have : min (w v) (w (insert b v)) ≤ w v := min_le_left _ _
    rw [if_pos h1]; omega
  · have : min (w v) (w (insert b v)) ≤ w (insert b v) := min_le_right _ _
    rw [if_pos h1]; omega

theorem both (w : W n → ℕ) (b i : Fin n) (hib : i ≠ b) (T : ℕ)
    (hT : ∀ u, b ∉ u → w u + w (insert b u) = T) (X : W n → Prop) {inst : DecidablePred X}
    (h : ∀ v, b ∉ v → i ∉ v → (X v ∧ X (insert b v)) ∨
      (X (insert i v) ∧ X (insert b (insert i v)))) :
    pairsAt w b ≤ (univ.filter X).sum w := by
  rw [sum_filter, splitSum b, pairsAt, twoSplit b i hib, twoSplit b i hib]
  apply sum_le_sum
  intro v hv
  have hi := (lowMem _ _).mp hv
  by_cases hb : b ∈ v
  · simp [hb]
  rw [if_pos hb, if_pos hb]
  have t1 := hT v hb
  have t2 := hT (insert i v) (by simp [mem_insert, Ne.symm hib, hb])
  have m1 : 2 * min (w v) (w (insert b v)) ≤ T := by
    have := min_le_left (w v) (w (insert b v)); have := min_le_right (w v) (w (insert b v)); omega
  have m2 : 2 * min (w (insert i v)) (w (insert b (insert i v))) ≤ T := by
    have := min_le_left (w (insert i v)) (w (insert b (insert i v)))
    have := min_le_right (w (insert i v)) (w (insert b (insert i v))); omega
  rcases h v hb hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_pos h2]; split_ifs <;> omega
  · rw [if_pos h1, if_pos h2]; split_ifs <;> omega

theorem pairs_ge (w : W n → ℕ) (b j : Fin n) (T : ℕ)
    (hT : ∀ u, b ∉ u → w u + w (insert b u) = T) : pairsAt w b ≤ pairsAt w j := by
  by_cases hjb : j = b
  · subst hjb; exact le_rfl
  have L := twoSplit b j hjb (fun x => min (w x) (w (insert b x)))
  have R := twoSplit j b (Ne.symm hjb) (fun x => min (w x) (w (insert j x)))
  unfold pairsAt
  rw [L, R, sum_lows, sum_lows]
  apply sum_le_sum
  intro v _
  by_cases hj : j ∈ v
  · simp [hj]
  by_cases hb : b ∈ v
  · simp [hb]
  rw [if_pos hj, if_pos hb, if_pos hb, if_pos hj]
  have t1 := hT v hb
  have t2 := hT (insert j v) (by simp [mem_insert, Ne.symm hjb, hb])
  rw [insert_comm j b v]
  generalize w v = x at *
  generalize w (insert b v) = x' at *
  generalize w (insert j v) = y at *
  generalize w (insert b (insert j v)) = y' at *
  simp only [min_def]
  split_ifs <;> omega

end PEqualNP.Outside.L_meta_60452.Loss

namespace PEqualNP.Outside.L_meta_60452.Coef

open Finset

def phi (k h : ℕ) (t : ℕ) : ℤ := min ((k : ℤ) - t) ((k : ℤ) + 1 - h + t)

def beta (k h s : ℕ) : ℤ := (fwdDiff 1)^[s] (phi k h) 0

theorem newton (k h t : ℕ) (ht : t ≤ h) :
    phi k h t = ∑ s ∈ range (h + 1), (t.choose s : ℤ) * beta k h s := by
  have e := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) (phi k h) t 0
  simp only [smul_eq_mul, zero_add, mul_one] at e
  rw [e]
  have sub : range (t + 1) ⊆ range (h + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro s _
    simp [beta, nsmul_eq_mul]
  · intro s _ hs
    have : t < s := by simp at hs; omega
    simp [Nat.choose_eq_zero_of_lt this]

theorem second (k h : ℕ) :
    (fwdDiff 1) ((fwdDiff 1) (phi k h)) =
      fun t => -(if t + 1 = (h - 1) / 2 then 1 else 0) - (if t + 1 = h / 2 then 1 else 0) := by
  funext t
  simp only [fwdDiff, phi]
  push_cast
  rcases Nat.even_or_odd h with ⟨u, hu⟩ | ⟨u, hu⟩
  · subst hu
    have h1 : (u + u - 1) / 2 = u - 1 := by omega
    have h2 : (u + u) / 2 = u := by omega
    rw [h1, h2]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> push_cast at * <;> omega
  · subst hu
    have h1 : (2 * u + 1 - 1) / 2 = u := by omega
    have h2 : (2 * u + 1) / 2 = u := by omega
    rw [h1, h2]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> push_cast at * <;> omega

theorem delta_sum (n c : ℕ) (hc : c ≤ n) :
    ∑ t ∈ range (n + 1), ((-1 : ℤ) ^ (n - t) * (n.choose t : ℤ)) * (if t = c then 1 else 0) =
      (-1 : ℤ) ^ (n - c) * (n.choose c : ℤ) := by
  rw [sum_eq_single c]
  · simp
  · intro t _ ht; simp [ht]
  · intro hc'; simp at hc'; omega

theorem top_formula (k n : ℕ) (a c : ℕ) (ha : (n + 2 - 1) / 2 = a + 1) (hc : (n + 2) / 2 = c + 1)
    (han : a ≤ n) (hcn : c ≤ n) :
    beta k (n + 2) (n + 2) =
      -((-1 : ℤ) ^ (n - a) * (n.choose a : ℤ)) - (-1 : ℤ) ^ (n - c) * (n.choose c : ℤ) := by
  unfold beta
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, second, ha, hc]
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, zero_add, smul_eq_mul, nsmul_eq_mul, Nat.cast_id, mul_one]
  have e1 : ∀ t : ℕ, (if t + 1 = a + 1 then (1 : ℤ) else 0) = if t = a then 1 else 0 := by
    intro t; congr 1; simp
  have e2 : ∀ t : ℕ, (if t + 1 = c + 1 then (1 : ℤ) else 0) = if t = c then 1 else 0 := by
    intro t; congr 1; simp
  simp only [e1, e2, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
  rw [delta_sum n a han, delta_sum n c hcn]

theorem beta_top_ne (k h : ℕ) (hh : 1 ≤ h) : beta k h h ≠ 0 := by
  rcases (show h = 1 ∨ h = 2 ∨ 3 ≤ h by omega) with rfl | rfl | h3
  · simp [beta, fwdDiff, phi, min_def]
    split_ifs <;> omega
  · simp [beta, fwdDiff, phi, min_def]
    split_ifs <;> omega
  · obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩
    rcases Nat.even_or_odd n with ⟨v, hv⟩ | ⟨v, hv⟩
    ·
      subst hv
      have hv1 : 1 ≤ v := by omega
      rw [top_formula k (v + v) (v - 1) v (by omega) (by omega) (by omega) (by omega)]
      have e1 : v + v - (v - 1) = (v - 1) + 2 := by omega
      have e2 : v + v - v = v := by omega
      rw [e1, e2, pow_add]
      have key : ((v + v).choose (v - 1) : ℤ) ≠ ((v + v).choose v : ℤ) := by
        intro heq
        have heq' : (v + v).choose (v - 1) = (v + v).choose v := by exact_mod_cast heq
        have id := Nat.choose_succ_right_eq (v + v) (v - 1)
        rw [show v - 1 + 1 = v by omega, heq', show v + v - (v - 1) = v + 1 by omega] at id
        have pos : 0 < (v + v).choose v := Nat.choose_pos (by omega)
        nlinarith
      rcases Nat.even_or_odd (v - 1) with hp | hp
      · rw [hp.neg_one_pow]
        rcases Nat.even_or_odd v with hq | hq
        · exfalso; obtain ⟨x, hx⟩ := hp; obtain ⟨y, hy⟩ := hq; omega
        · rw [hq.neg_one_pow]; intro h0; apply key; linarith
      · rw [hp.neg_one_pow]
        rcases Nat.even_or_odd v with hq | hq
        · rw [hq.neg_one_pow]; intro h0; apply key; linarith
        · exfalso; obtain ⟨x, hx⟩ := hp; obtain ⟨y, hy⟩ := hq; omega
    ·
      subst hv
      rw [top_formula k (2 * v + 1) v v (by omega) (by omega) (by omega) (by omega)]
      have pos : 0 < (2 * v + 1).choose v := Nat.choose_pos (by omega)
      rcases neg_one_pow_eq_or ℤ (2 * v + 1 - v) with h1 | h1 <;> rw [h1] <;> intro h0 <;>
        · have : (0 : ℤ) < ((2 * v + 1).choose v : ℤ) := by exact_mod_cast pos
          linarith

def N {ι α : Type*} [DecidableEq α] (F : ι → Finset α) (A : Finset ι) (S : Finset α) : ℕ :=
  (A.filter (fun j => S ⊆ F j)).card

theorem count_choose {ι α : Type*} [DecidableEq α] (F : ι → Finset α) (A : Finset ι)
    (H : Finset α) (s : ℕ) :
    ∑ j ∈ A, ((F j ∩ H).card.choose s : ℤ) = ∑ S ∈ H.powersetCard s, (N F A S : ℤ) := by
  have e : ∀ j, ((F j ∩ H).card.choose s : ℤ) =
      ∑ S ∈ H.powersetCard s, if S ⊆ F j then (1 : ℤ) else 0 := by
    intro j
    rw [sum_boole, ← card_powersetCard]
    congr 2
    ext S
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_boole]
  rfl

theorem response {ι α : Type*} [DecidableEq α] (k : ℕ) (F : ι → Finset α) (A : Finset ι)
    (H : Finset α) :
    ∑ j ∈ A, phi k H.card (F j ∩ H).card =
      ∑ s ∈ range (H.card + 1), beta k H.card s * ∑ S ∈ H.powersetCard s, (N F A S : ℤ) := by
  have e : ∀ j ∈ A, phi k H.card (F j ∩ H).card =
      ∑ s ∈ range (H.card + 1), ((F j ∩ H).card.choose s : ℤ) * beta k H.card s :=
    fun j _ => newton k _ _ (card_le_card inter_subset_right)
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← count_choose, ← sum_mul, mul_comm]

theorem difference {ι α : Type*} [DecidableEq α] (k : ℕ) (F G : ι → Finset α) (A : Finset ι)
    (H : Finset α) (low : ∀ S : Finset α, S.card < H.card → N F A S = N G A S) :
    ∑ j ∈ A, phi k H.card (F j ∩ H).card - ∑ j ∈ A, phi k H.card (G j ∩ H).card =
      beta k H.card H.card * ((N F A H : ℤ) - N G A H) := by
  rw [response, response, ← sum_sub_distrib, sum_range_succ, powersetCard_self, sum_singleton,
    sum_singleton]
  rw [sum_eq_zero]
  · ring
  · intro s hs
    rw [← mul_sub, ← sum_sub_distrib]
    rw [sum_eq_zero]
    · ring
    · intro S hS
      rw [mem_powersetCard] at hS
      rw [low S (by simp at hs; omega)]
      ring

end PEqualNP.Outside.L_meta_60452.Coef

namespace PEqualNP.Outside.L_meta_60452.Bal

open Finset

def Ballot (B : Finset ℕ) : Prop := ∀ i : ℕ, 2 * (B.filter (· ≤ i)).card ≤ i + 1

theorem bal_empty : Ballot ∅ := by intro i; simp

theorem bal_le {N : ℕ} {B : Finset ℕ} (hB : B ⊆ range N) (hb : Ballot B) (hN : 1 ≤ N) :
    2 * B.card ≤ N := by
  have h := hb (N - 1)
  have e : B.filter (· ≤ N - 1) = B := by
    apply filter_true_of_mem
    intro x hx; have := mem_range.mp (hB hx); omega
  rw [e] at h; omega

theorem bal_insert {N : ℕ} {B : Finset ℕ} (hB : B ⊆ range N) :
    Ballot (insert N B) ↔ Ballot B ∧ 2 * (B.card + 1) ≤ N + 1 := by
  have hN : N ∉ B := fun h => by simpa using hB h
  have low : ∀ i, i < N → (insert N B).filter (· ≤ i) = B.filter (· ≤ i) := by
    intro i hi
    rw [filter_insert, if_neg (by omega)]
  have high : ∀ i, N ≤ i → (insert N B).filter (· ≤ i) = insert N B := by
    intro i hi
    apply filter_true_of_mem
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hi
    · have := mem_range.mp (hB hx); omega
  have highB : ∀ i, N ≤ i → B.filter (· ≤ i) = B := by
    intro i hi
    apply filter_true_of_mem
    intro x hx; have := mem_range.mp (hB hx); omega
  constructor
  · intro h
    have top := h N
    rw [high N le_rfl, card_insert_of_notMem hN] at top
    refine ⟨fun i => ?_, top⟩
    by_cases hi : i < N
    · have := h i; rwa [low i hi] at this
    · rw [highB i (by omega)]; omega
  · rintro ⟨h, top⟩ i
    by_cases hi : i < N
    · rw [low i hi]; exact h i
    · rw [high i (by omega), card_insert_of_notMem hN]; omega

open Classical in

noncomputable def bc (N r : ℕ) : ℕ := ((range N).powersetCard r |>.filter Ballot).card

open Classical in
theorem bc_zero (N : ℕ) : bc N 0 = 1 := by
  unfold bc
  rw [powersetCard_zero, filter_singleton, if_pos bal_empty, card_singleton]

open Classical in
theorem bc_succ (N r : ℕ) :
    bc (N + 1) (r + 1) = bc N (r + 1) + if 2 * (r + 1) ≤ N + 1 then bc N r else 0 := by
  unfold bc
  rw [range_add_one, powersetCard_succ_insert (by simp), filter_union, card_union_of_disjoint]
  · congr 1
    rw [filter_image, card_image_of_injOn]
    · split_ifs with hc
      · congr 1
        apply filter_congr
        intro B hB
        rw [mem_powersetCard] at hB
        rw [bal_insert hB.1, hB.2]
        tauto
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro B hB hb
        rw [mem_powersetCard] at hB
        exact hc (hB.2 ▸ ((bal_insert hB.1).mp hb).2)
    · intro X hX Y hY e
      simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hX hY
      have nX : N ∉ X := fun h => by simpa using hX.1.1 h
      have nY : N ∉ Y := fun h => by simpa using hY.1.1 h
      have := congrArg (fun Z => Z.erase N) e
      simpa [erase_insert nX, erase_insert nY] using this
  · apply disjoint_filter_filter
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨Y, _, rfl⟩ := mem_image.mp hX'
    rw [mem_powersetCard] at hX
    simpa using hX.1 (mem_insert_self N Y)

open Classical in
theorem bc_big (N r : ℕ) (hr : 1 ≤ r) (h : N < 2 * r) : bc N r = 0 := by
  unfold bc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro B hB hb
  rw [mem_powersetCard] at hB
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : B = ∅ := by simpa using hB.1
    rw [this] at hB; simp at hB; omega
  · have := bal_le hB.1 hb hN; omega

theorem bc_count : ∀ N r : ℕ, 1 ≤ r → 2 * r ≤ N + 1 →
    (bc N r : ℤ) + (N.choose (r - 1) : ℤ) = (N.choose r : ℤ) := by
  intro N
  induction N with
  | zero => intro r hr h; omega
  | succ N ih =>
    intro r hr h
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [bc_succ]
    simp only [Nat.add_sub_cancel]
    by_cases hc : 2 * (r + 1) ≤ N + 1
    · rw [if_pos hc]
      have i1 := ih (r + 1) (by omega) hc
      simp only [Nat.add_sub_cancel] at i1
      rw [Nat.choose_succ_succ' N r]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [bc_zero]; simp at i1 ⊢; push_cast; linarith
      · have i2 := ih r hr0 (by omega)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at i2
        rw [Nat.choose_succ_succ' N r']
        push_cast
        linarith
    · rw [if_neg hc, bc_big N (r + 1) (by omega) (by omega)]
      have e : N + 1 = 2 * r + 1 := by omega
      rw [e, Nat.choose_symm_half r]
      simp

def up (N : ℕ) (f : Finset ℕ → ℤ) (S : Finset ℕ) : ℤ := ∑ x ∈ range N \ S, f (insert x S)

def dn (f : Finset ℕ → ℤ) (T : Finset ℕ) : ℤ := ∑ y ∈ T, f (T.erase y)

theorem adj (N j : ℕ) (f g : Finset ℕ → ℤ) :
    ∑ T ∈ (range N).powersetCard (j + 1), g T * dn f T =
      ∑ H ∈ (range N).powersetCard j, f H * up N g H := by
  simp only [dn, up, mul_sum]
  rw [sum_comm' (t' := range N) (s' := fun y => ((range N).powersetCard (j + 1)).filter (y ∈ ·))]
  · rw [sum_comm' (t' := range N) (s' := fun x => ((range N).powersetCard j).filter (x ∉ ·))]
    · apply sum_congr rfl
      intro y hy
      apply sum_nbij' (fun T => T.erase y) (fun H => insert y H)
      · intro T hT
        simp only [mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨⟨(erase_subset _ _).trans hT.1.1, ?_⟩, notMem_erase _ _⟩
        rw [card_erase_of_mem hT.2, hT.1.2]; rfl
      · intro H hH
        simp only [mem_filter, mem_powersetCard] at hH ⊢
        refine ⟨⟨insert_subset hy hH.1.1, ?_⟩, mem_insert_self _ _⟩
        rw [card_insert_of_notMem hH.2, hH.1.2]
      · intro T hT
        simp only [mem_filter] at hT
        exact insert_erase hT.2
      · intro H hH
        simp only [mem_filter] at hH
        exact erase_insert hH.2
      · intro T hT
        simp only [mem_filter] at hT
        rw [insert_erase hT.2]
        ring
    · intro H x
      simp only [mem_powersetCard, mem_sdiff, mem_filter]
      tauto
  · intro T y
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1.1 h2⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

theorem key_identity (N j : ℕ) (f : Finset ℕ → ℤ) (H : Finset ℕ) (hH : H ⊆ range N)
    (hc : H.card = j) (hk : ∀ y ∈ H, up N f (H.erase y) = 0) :
    up N (dn f) H = ((N : ℤ) - 2 * j) * f H := by
  have e1 : up N (dn f) H = ((N : ℤ) - j) * f H +
      ∑ x ∈ range N \ H, ∑ y ∈ H, f (insert x (H.erase y)) := by
    unfold up dn
    have : ∀ x ∈ range N \ H, ∑ y ∈ insert x H, f ((insert x H).erase y) =
        f H + ∑ y ∈ H, f (insert x (H.erase y)) := by
      intro x hx
      have hxH : x ∉ H := (mem_sdiff.mp hx).2
      rw [sum_insert hxH, erase_insert hxH]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [erase_insert_of_ne (by rintro rfl; exact hxH hy)]
    have hjN : j ≤ N := hc ▸ (card_range N ▸ card_le_card hH)
    rw [sum_congr rfl this, sum_add_distrib, sum_const, card_sdiff_of_subset hH, card_range, hc]
    simp only [nsmul_eq_mul]
    rw [Nat.cast_sub hjN]
  have e2 : (0 : ℤ) = (j : ℤ) * f H + ∑ y ∈ H, ∑ x ∈ range N \ H, f (insert x (H.erase y)) := by
    have this : ∀ y ∈ H, up N f (H.erase y) =
        f H + ∑ x ∈ range N \ H, f (insert x (H.erase y)) := by
      intro y hy
      unfold up
      have e : range N \ H.erase y = insert y (range N \ H) := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_insert]
        constructor
        · rintro ⟨hz, hz'⟩
          by_cases h : z = y
          · exact Or.inl h
          · exact Or.inr ⟨hz, fun h' => hz' ⟨h, h'⟩⟩
        · rintro (rfl | ⟨hz, hz'⟩)
          · exact ⟨hH hy, fun h => h.1 rfl⟩
          · exact ⟨hz, fun h => hz' h.2⟩
      rw [e, sum_insert (by simp [hy]), insert_erase hy]
    have hz : ∑ y ∈ H, up N f (H.erase y) = 0 := sum_eq_zero hk
    rw [sum_congr rfl this, sum_add_distrib, sum_const, hc] at hz
    simp only [nsmul_eq_mul] at hz
    linarith
  rw [e1, sum_comm]
  linear_combination -e2

theorem sl2 (N j : ℕ) (hj : N < 2 * j) (f : Finset ℕ → ℤ)
    (hk : ∀ S ⊆ range N, S.card + 1 = j → up N f S = 0) :
    ∀ H ⊆ range N, H.card = j → f H = 0 := by
  have key : ∀ H ∈ (range N).powersetCard j, f H * up N (dn f) H = ((N : ℤ) - 2 * j) * f H ^ 2 := by
    intro H hH
    rw [mem_powersetCard] at hH
    rw [key_identity N j f H hH.1 hH.2]
    · ring
    · intro y hy
      apply hk _ ((erase_subset _ _).trans hH.1)
      rw [card_erase_of_mem hy, hH.2]
      have : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · omega
        · exact h
      omega
  have total := adj N j f (dn f)
  rw [sum_congr rfl key, ← mul_sum] at total
  have pos : 0 ≤ ∑ T ∈ (range N).powersetCard (j + 1), dn f T * dn f T :=
    sum_nonneg (fun T _ => mul_self_nonneg _)
  have pos2 : 0 ≤ ∑ H ∈ (range N).powersetCard j, f H ^ 2 := sum_nonneg (fun H _ => sq_nonneg _)
  have neg : ((N : ℤ) - 2 * j) < 0 := by
    have : (N : ℤ) < 2 * j := by exact_mod_cast hj
    linarith
  have zero : ∑ H ∈ (range N).powersetCard j, f H ^ 2 = 0 := by nlinarith
  intro H hH hc
  have := (sum_eq_zero_iff_of_nonneg (fun H _ => sq_nonneg (f H))).mp zero H
    (mem_powersetCard.mpr ⟨hH, hc⟩)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

theorem kernel : ∀ N r : ℕ, 2 * r ≤ N → ∀ D : Finset ℕ → ℤ,
    (∀ S ⊆ range N, S.card + 1 = r → up N D S = 0) →
    (∀ B ⊆ range N, B.card = r → Ballot B → D B = 0) →
    ∀ H ⊆ range N, H.card = r → D H = 0 := by
  intro N
  induction N with
  | zero =>
    intro r hr D _ hb H hH hc
    have : H = ∅ := by simpa using hH
    subst this
    exact hb ∅ (empty_subset _) hc bal_empty
  | succ N ih =>
    intro r hr D hk hb H hH hc
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have : H = ∅ := card_eq_zero.mp hc
      subst this
      exact hb ∅ (empty_subset _) rfl bal_empty
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsd : ∀ S : Finset ℕ, S ⊆ range N → range (N + 1) \ insert N S = range N \ S := by
      intro S hS
      ext z
      simp only [mem_sdiff, mem_range, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, fun h => h.elim (by omega) h2⟩
    have hsd2 : ∀ S : Finset ℕ, S ⊆ range N → range (N + 1) \ S = insert N (range N \ S) := by
      intro S hS
      ext z
      simp only [mem_sdiff, mem_range, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : z = N
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, fun h => by simpa using hS h⟩
        · exact ⟨by omega, h2⟩
    have nS : ∀ S : Finset ℕ, S ⊆ range N → N ∉ S := fun S hS h => by simpa using hS h
    have sub : ∀ S : Finset ℕ, S ⊆ range N → S ⊆ range (N + 1) :=
      fun S hS => hS.trans (range_subset_range.mpr (by omega))
    let D1 : Finset ℕ → ℤ := fun S => D (insert N S)
    have k1 : ∀ S ⊆ range N, S.card + 1 = r → up N D1 S = 0 := by
      intro S hS hcS
      have := hk (insert N S) (insert_subset (by simp) (sub S hS))
        (by rw [card_insert_of_notMem (nS S hS)]; omega)
      unfold up at this ⊢
      rw [hsd S hS] at this
      rw [← this]
      apply sum_congr rfl
      intro x _
      simp only [D1, insert_comm]
    have b1 : ∀ B ⊆ range N, B.card = r → Ballot B → D1 B = 0 := by
      intro B hB hcB hbB
      exact hb (insert N B) (insert_subset (by simp) (sub B hB))
        (by rw [card_insert_of_notMem (nS B hB)]; omega) ((bal_insert hB).mpr ⟨hbB, by omega⟩)
    have z1 := ih r (by omega) D1 k1 b1
    have k0 : ∀ S ⊆ range N, S.card + 1 = r + 1 → up N D S = 0 := by
      intro S hS hcS
      have := hk S (sub S hS) hcS
      unfold up at this ⊢
      rw [hsd2 S hS, sum_insert (by simp)] at this
      have z := z1 S hS (by omega)
      simp only [D1] at z
      rw [z, zero_add] at this
      exact this
    have b0 : ∀ B ⊆ range N, B.card = r + 1 → Ballot B → D B = 0 :=
      fun B hB => hb B (sub B hB)
    have z0 : ∀ H ⊆ range N, H.card = r + 1 → D H = 0 := by
      by_cases h2 : 2 * (r + 1) ≤ N
      · exact ih (r + 1) h2 D k0 b0
      · exact sl2 N (r + 1) (by omega) D k0
    by_cases hN : N ∈ H
    · have e : H = insert N (H.erase N) := (insert_erase hN).symm
      have hs : H.erase N ⊆ range N := by
        intro z hz
        have h1 := mem_range.mp (hH (mem_of_mem_erase hz))
        have h2 := ne_of_mem_erase hz
        exact mem_range.mpr (by omega)
      have := z1 (H.erase N) hs (by rw [card_erase_of_mem hN, hc]; rfl)
      simp only [D1] at this
      rw [e]; exact this
    · apply z0 H _ hc
      intro z hz
      have h1 := mem_range.mp (hH hz)
      have h2 : z ≠ N := fun h => hN (h ▸ hz)
      exact mem_range.mpr (by omega)

end PEqualNP.Outside.L_meta_60452.Bal

namespace PEqualNP.Outside.L_meta_60452.Kern

open Finset Matrix

theorem small {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : R → C → ℤ) (hM : ∀ i j, |M i j| ≤ 1) (hlt : Fintype.card R < Fintype.card C) :
    ∃ d : C → ℤ, d ≠ 0 ∧ (∀ i, ∑ j, M i j * d j = 0) ∧
      ∀ j, |d j| ≤ ((Fintype.card R).factorial : ℤ) := by
  classical
  let P : ℕ → Prop := fun s => ∃ ι : Fin s ↪ R, ∃ κ : Fin s ↪ C,
    (Matrix.of fun a b => M (ι a) (κ b)).det ≠ 0
  have P0 : P 0 := ⟨⟨Fin.elim0, fun a => a.elim0⟩, ⟨Fin.elim0, fun a => a.elim0⟩, by simp⟩
  have Pbound : ∀ s, P s → s ≤ Fintype.card R := by
    rintro s ⟨ι, _, _⟩
    simpa using Fintype.card_le_of_embedding ι
  let s := Nat.findGreatest P (Fintype.card R)
  have Ps : P s := Nat.findGreatest_spec (P := P) (Nat.zero_le _) P0
  have notP : ¬ P (s + 1) := by
    intro h
    have hle := Pbound _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self s) hle h
  obtain ⟨ι, κ, hdet⟩ := Ps
  have hsR : s ≤ Fintype.card R := Nat.findGreatest_le _
  obtain ⟨j0, hj0⟩ : ∃ j0 : C, j0 ∉ Set.range κ := by
    by_contra hall
    push Not at hall
    have : Function.Surjective κ := fun c => hall c
    have := Fintype.card_le_of_surjective κ this
    simp at this
    omega
  let κ' : Fin (s + 1) → C := Fin.cons j0 κ
  have κinj : Function.Injective κ' := by
    rw [Fin.cons_injective_iff]
    exact ⟨hj0, κ.injective⟩
  let cof : Fin (s + 1) → ℤ := fun b =>
    (-1) ^ (b : ℕ) * (Matrix.of fun a b' => M (ι a) (κ' (b.succAbove b'))).det
  let d : C → ℤ := fun j => ∑ b, if κ' b = j then cof b else 0
  have dval : ∀ b, d (κ' b) = cof b := by
    intro b
    simp only [d]
    rw [sum_eq_single b]
    · simp
    · intro b' _ hb'; rw [if_neg (fun h => hb' (κinj h))]
    · simp
  have doff : ∀ j, j ∉ Set.range κ' → d j = 0 := by
    intro j hj
    simp only [d]
    apply sum_eq_zero
    intro b _
    rw [if_neg (fun h => hj ⟨b, h⟩)]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro hz
    have := dval 0
    rw [hz] at this
    simp only [Pi.zero_apply, cof, Fin.val_zero, pow_zero, one_mul] at this
    apply hdet
    rw [this]
    congr 1
  · intro i
    have row : ∑ j, M i j * d j = ∑ b, M i (κ' b) * cof b := by
      simp only [d, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_eq_single (κ' b)]
      · simp
      · intro j _ hj; rw [if_neg (fun h => hj h.symm), mul_zero]
      · simp
    rw [row]
    let A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
      Matrix.of fun a b => M ((Fin.cons i ι : Fin (s + 1) → R) a) (κ' b)
    have lap := Matrix.det_succ_row_zero A
    have lap' : A.det = ∑ b, M i (κ' b) * cof b := by
      rw [lap]
      apply sum_congr rfl
      intro b _
      simp only [A, cof, Matrix.of_apply, Fin.cons_zero, Matrix.submatrix]
      have : (Matrix.of fun a b' => M ((Fin.cons i ι : Fin (s + 1) → R) (Fin.succ a))
          (κ' (b.succAbove b'))) = Matrix.of fun a b' => M (ι a) (κ' (b.succAbove b')) := by
        ext a b'; simp
      rw [← this]
      ring
    rw [← lap']
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a0, rfl⟩ := hi
      apply Matrix.det_zero_of_row_eq (i := 0) (j := a0.succ) (Fin.succ_ne_zero a0).symm
      ext b
      simp [A]
    · by_contra hne
      apply notP
      have inj : Function.Injective (Fin.cons i ι : Fin (s + 1) → R) := by
        rw [Fin.cons_injective_iff]
        exact ⟨hi, ι.injective⟩
      exact ⟨⟨_, inj⟩, ⟨κ', κinj⟩, hne⟩
  · intro j
    have cb : ∀ b, |cof b| ≤ (s.factorial : ℤ) := by
      intro b
      simp only [cof, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have := Matrix.det_le (A := Matrix.of fun a b' => M (ι a) (κ' (b.succAbove b')))
        (abv := AbsoluteValue.abs) (x := (1 : ℤ)) (fun a b' => by simpa using hM _ _)
      simpa using this
    have fs : (s.factorial : ℤ) ≤ ((Fintype.card R).factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hsR
    by_cases hj : j ∈ Set.range κ'
    · obtain ⟨b, rfl⟩ := hj
      rw [dval]
      exact (cb b).trans fs
    · rw [doff j hj]
      simp

end PEqualNP.Outside.L_meta_60452.Kern

namespace PEqualNP.Outside.L_meta_60452.Trade

open Finset

variable {K : ℕ}

def pick (B : Finset (Fin K)) (a : B → Fin K) (τ : B → Bool) (x : B) : Fin K :=
  if τ x then a x else x.val

def tset (B : Finset (Fin K)) (a : B → Fin K) (R : Finset (Fin K)) (τ : B → Bool) : Finset (Fin K) :=
  R ∪ (univ : Finset B).image (pick B a τ)

def sgn {B : Finset (Fin K)} (τ : B → Bool) : ℤ := ∏ x : B, if τ x then -1 else 1

def flip {B : Finset (Fin K)} (x0 : B) (τ : B → Bool) : B → Bool := Function.update τ x0 (!τ x0)

def I (B : Finset (Fin K)) (a : B → Fin K) (R : Finset (Fin K)) (S : Finset (Fin K)) : ℤ :=
  ∑ τ : B → Bool, sgn τ * if S ⊆ tset B a R τ then 1 else 0

structure Good (B : Finset (Fin K)) (a : B → Fin K) (R : Finset (Fin K)) : Prop where
  inj : Function.Injective a
  out : ∀ x, a x ∉ B
  lt : ∀ x, a x < x.val
  disjB : Disjoint R B
  outR : ∀ x, a x ∉ R

theorem flip_flip {B : Finset (Fin K)} (x0 : B) (τ : B → Bool) : flip x0 (flip x0 τ) = τ := by
  funext x
  by_cases h : x = x0
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem sgn_flip {B : Finset (Fin K)} (x0 : B) (τ : B → Bool) : sgn (flip x0 τ) = - sgn τ := by
  unfold sgn
  rw [← mul_prod_erase univ _ (mem_univ x0), ← mul_prod_erase univ _ (mem_univ x0)]
  have e : ∏ x ∈ univ.erase x0, (if flip x0 τ x then (-1 : ℤ) else 1) =
      ∏ x ∈ univ.erase x0, (if τ x then (-1 : ℤ) else 1) := by
    apply prod_congr rfl
    intro x hx
    rw [flip, Function.update_of_ne (ne_of_mem_erase hx)]
  rw [e]
  simp only [flip, Function.update_self]
  cases τ x0 <;> simp

theorem sgn_cases {B : Finset (Fin K)} (τ : B → Bool) : sgn τ = 1 ∨ sgn τ = -1 := by
  unfold sgn
  induction (univ : Finset B) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx]
    rcases ih with h | h <;> rw [h] <;> cases τ x <;> simp

theorem pick_inj {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (τ : B → Bool) : Function.Injective (pick B a τ) := by
  intro x y h
  unfold pick at h
  by_cases hx : τ x <;> by_cases hy : τ y <;> simp only [hx, hy, if_true, if_false] at h
  · exact g.inj h
  · exact absurd (h ▸ y.property) (g.out x)
  · exact absurd (h.symm ▸ x.property) (g.out y)
  · exact Subtype.ext h

theorem mem_tset {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (τ : B → Bool)
    (y : Fin K) : y ∈ tset B a R τ ↔ y ∈ R ∨ ∃ x, pick B a τ x = y := by
  simp [tset]

theorem card_tset {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (τ : B → Bool) : (tset B a R τ).card = R.card + B.card := by
  unfold tset
  rw [card_union_of_disjoint, card_image_of_injective _ (pick_inj g τ), card_univ,
    Fintype.card_coe]
  rw [disjoint_left]
  intro y hR hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  unfold pick at hR
  split_ifs at hR
  · exact g.outR x hR
  · exact disjoint_left.mp g.disjB hR x.property

theorem cancel {B : Finset (Fin K)} (a : B → Fin K) (R : Finset (Fin K)) (S : Finset (Fin K))
    (x0 : B) (h1 : a x0 ∉ S) (h2 : x0.val ∉ S) : I B a R S = 0 := by
  have same : ∀ τ, (S ⊆ tset B a R τ) → S ⊆ tset B a R (flip x0 τ) := by
    intro τ hs y hy
    rcases (mem_tset τ y).mp (hs hy) with hR | ⟨x, hx⟩
    · exact (mem_tset _ y).mpr (Or.inl hR)
    · apply (mem_tset _ y).mpr
      right
      by_cases hxx : x = x0
      · subst hxx
        unfold pick at hx
        split_ifs at hx
        · exact absurd (hx ▸ hy) h1
        · exact absurd (hx ▸ hy) h2
      · refine ⟨x, ?_⟩
        rw [← hx]
        simp [pick, flip, Function.update_of_ne hxx]
  have iff : ∀ τ, (S ⊆ tset B a R (flip x0 τ)) ↔ S ⊆ tset B a R τ := by
    intro τ
    constructor
    · intro h; have := same _ h; rwa [flip_flip] at this
    · exact same τ
  let e : (B → Bool) ≃ (B → Bool) := ⟨flip x0, flip x0, flip_flip x0, flip_flip x0⟩
  have h := (Equiv.sum_comp e (fun τ => sgn τ * if S ⊆ tset B a R τ then (1 : ℤ) else 0)).symm
  simp only [e, Equiv.coe_fn_mk, sgn_flip, iff] at h
  unfold I
  simp only [neg_mul, sum_neg_distrib] at h
  linarith

theorem free_of_lt {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) (hc : S.card < B.card) : ∃ x0 : B, a x0 ∉ S ∧ x0.val ∉ S := by
  by_contra hno
  push Not at hno
  let p : B → Fin K := fun x => if x.val ∈ S then x.val else a x
  have hp : ∀ x ∈ (univ : Finset B), p x ∈ S := by
    intro x _
    simp only [p]
    split_ifs with h
    · exact h
    · by_contra h'
      exact h (hno x h')
  have inj : Set.InjOn p (univ : Finset B) := by
    intro x _ y _ h
    simp only [p] at h
    split_ifs at h with hx hy hy
    · exact Subtype.ext h
    · exact absurd (h ▸ x.property) (g.out y)
    · exact absurd (h.symm ▸ y.property) (g.out x)
    · exact g.inj h
  have := card_le_card_of_injOn p hp inj
  rw [card_univ, Fintype.card_coe] at this
  omega

theorem low {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) (hc : S.card < B.card) : I B a R S = 0 := by
  obtain ⟨x0, h1, h2⟩ := free_of_lt g S hc
  exact cancel a R S x0 h1 h2

theorem forced {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) (τ : B → Bool) (hs : S ⊆ tset B a R τ) (x : B) :
    (x.val ∈ S → τ x = false) ∧ (a x ∈ S → τ x = true) := by
  constructor
  · intro hx
    rcases (mem_tset τ _).mp (hs hx) with hR | ⟨x', hx'⟩
    · exact absurd x.property (disjoint_left.mp g.disjB hR)
    · unfold pick at hx'
      split_ifs at hx' with ht
      · exact absurd (hx' ▸ x.property) (g.out x')
      · have : x' = x := Subtype.ext hx'
        subst this
        simpa using ht
  · intro hx
    rcases (mem_tset τ _).mp (hs hx) with hR | ⟨x', hx'⟩
    · exact absurd hR (g.outR x)
    · unfold pick at hx'
      split_ifs at hx' with ht
      · have : x' = x := g.inj hx'
        subst this
        exact ht
      · exact absurd (hx'.symm ▸ x'.property) (g.out x)

theorem unique {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) (nf : ∀ x : B, a x ∈ S ∨ x.val ∈ S) (τ τ' : B → Bool)
    (h : S ⊆ tset B a R τ) (h' : S ⊆ tset B a R τ') : τ = τ' := by
  funext x
  rcases nf x with hx | hx
  · rw [(forced g S τ h x).2 hx, (forced g S τ' h' x).2 hx]
  · rw [(forced g S τ h x).1 hx, (forced g S τ' h' x).1 hx]

theorem unit {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) : |I B a R S| ≤ 1 := by
  by_cases nf : ∀ x : B, a x ∈ S ∨ x.val ∈ S
  · unfold I
    by_cases ex : ∃ τ, S ⊆ tset B a R τ
    · obtain ⟨τ, hτ⟩ := ex
      rw [sum_eq_single τ]
      · rw [if_pos hτ, mul_one]
        rcases sgn_cases τ with h | h <;> rw [h] <;> norm_num
      · intro τ' _ hne
        rw [if_neg (fun h' => hne (unique g S nf τ' τ h' hτ)), mul_zero]
      · simp
    · push Not at ex
      rw [sum_eq_zero (fun τ _ => by rw [if_neg (ex τ), mul_zero])]
      simp
  · push Not at nf
    obtain ⟨x0, h1, h2⟩ := nf
    rw [cancel a R S x0 h1 h2]
    simp

theorem diag {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R) :
    I B a R B = 1 := by
  have nf : ∀ x : B, a x ∈ B ∨ x.val ∈ B := fun x => Or.inr x.property
  have h0 : B ⊆ tset B a R (fun _ => false) := by
    intro y hy
    exact (mem_tset _ y).mpr (Or.inr ⟨⟨y, hy⟩, by simp [pick]⟩)
  unfold I
  rw [sum_eq_single (fun _ => false)]
  · rw [if_pos h0]; simp [sgn]
  · intro τ _ hne
    rw [if_neg (fun h' => hne (unique g B nf τ _ h' h0)), mul_zero]
  · simp

theorem tri {B : Finset (Fin K)} {a : B → Fin K} {R : Finset (Fin K)} (g : Good B a R)
    (S : Finset (Fin K)) (hc : S.card = B.card) (hne : I B a R S ≠ 0) :
    S = B ∨ ∑ y ∈ S, y.val < ∑ y ∈ B, y.val := by
  by_cases nf : ∀ x : B, a x ∈ S ∨ x.val ∈ S
  · have ex : ∃ τ, S ⊆ tset B a R τ := by
      by_contra hno
      push Not at hno
      apply hne
      unfold I
      exact sum_eq_zero (fun τ _ => by rw [if_neg (hno τ), mul_zero])
    obtain ⟨τ, hτ⟩ := ex
    have sub : (univ : Finset B).image (pick B a τ) ⊆ S := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      unfold pick
      rcases nf x with hx | hx
      · rw [if_pos ((forced g S τ hτ x).2 hx)]; exact hx
      · rw [if_neg (by rw [(forced g S τ hτ x).1 hx]; simp)]; exact hx
    have eq : (univ : Finset B).image (pick B a τ) = S := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injective _ (pick_inj g τ), card_univ, Fintype.card_coe, hc]
    have sumS : ∑ y ∈ S, y.val = ∑ x : B, (pick B a τ x).val := by
      rw [← eq, sum_image (fun x _ y _ h => pick_inj g τ h)]
    have sumB : ∑ y ∈ B, y.val = ∑ x : B, x.val.val := by
      rw [← sum_coe_sort B]
    by_cases allf : ∀ x, τ x = false
    · left
      rw [← eq]
      ext y
      simp only [mem_image, mem_univ, true_and, pick, allf]
      constructor
      · rintro ⟨x, rfl⟩; simpa using x.property
      · intro hy; exact ⟨⟨y, hy⟩, by simp⟩
    · right
      push Not at allf
      obtain ⟨x1, hx1⟩ := allf
      rw [sumS, sumB]
      apply sum_lt_sum
      · intro x _
        unfold pick
        split_ifs
        · exact le_of_lt (g.lt x)
        · exact le_rfl
      · refine ⟨x1, mem_univ _, ?_⟩
        unfold pick
        rw [if_pos (by simpa using hx1)]
        exact g.lt x1
  · push Not at nf
    obtain ⟨x0, h1, h2⟩ := nf
    exact absurd (cancel a R S x0 h1 h2) hne

theorem pairing (B : Finset (Fin K))
    (hb : ∀ i : Fin K, 2 * (B.filter (· ≤ i)).card ≤ i.val + 1) :
    ∃ a : B → Fin K, Function.Injective a ∧ ∀ x, a x ∉ B ∧ a x < x.val := by
  let t : B → Finset (Fin K) := fun x => Iio x.val \ B
  have hall : ∀ s : Finset B, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let m := s.max' hs
    have hm : m ∈ s := max'_mem s hs
    have c1 : s.card ≤ (B.filter (· ≤ m.val)).card := by
      apply card_le_card_of_injOn (fun x : B => x.val)
      · intro x hx
        exact mem_filter.mpr ⟨x.property, Subtype.coe_le_coe.mpr (le_max' s x hx)⟩
      · intro x _ y _ h; exact Subtype.ext h
    have c2 : (t m).card ≤ (s.biUnion t).card := card_le_card (subset_biUnion_of_mem t hm)
    have split : (B.filter (· ≤ m.val)) = insert m.val (B.filter (· < m.val)) := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h2 with h | h
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨m.property, le_rfl⟩
        · exact ⟨h1, le_of_lt h2⟩
    have c3 : (B.filter (· ≤ m.val)).card = (B.filter (· < m.val)).card + 1 := by
      rw [split, card_insert_of_notMem (by simp)]
    have c4 : (t m).card + (B.filter (· < m.val)).card = m.val.val := by
      have := card_sdiff_add_card_inter (Iio m.val) B
      rw [Fin.card_Iio] at this
      have e : Iio m.val ∩ B = B.filter (· < m.val) := by
        ext y; simp [and_comm]
      rw [e] at this
      exact this
    have bal := hb m.val
    omega
  obtain ⟨a, ainj, ha⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨a, ainj, fun x => ?_⟩
  have := ha x
  simp only [t, mem_sdiff, mem_Iio] at this
  exact ⟨this.2, this.1⟩

theorem flipdiff {B : Finset (Fin K)} (x0 : B) (g : (B → Bool) → ℤ) (σ0 : ℤ)
    (hσ : σ0 = 1 ∨ σ0 = -1) :
    ∑ τ, g (if sgn τ ≠ σ0 then flip x0 τ else τ) - ∑ τ, g τ = σ0 * ∑ τ, sgn τ * g τ := by
  let e : (B → Bool) ≃ (B → Bool) := ⟨flip x0, flip x0, flip_flip x0, flip_flip x0⟩
  have key : ∀ τ : B → Bool, (-sgn τ ≠ σ0) ↔ (sgn τ = σ0) := by
    intro τ
    rcases sgn_cases τ with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> norm_num
  have split1 : ∑ τ, g (if sgn τ ≠ σ0 then flip x0 τ else τ) =
      ∑ τ, (if sgn τ = σ0 then g τ else 0) + ∑ τ, (if sgn τ ≠ σ0 then g (flip x0 τ) else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro τ _
    by_cases h : sgn τ = σ0 <;> simp [h]
  have swap : ∑ τ, (if sgn τ ≠ σ0 then g (flip x0 τ) else 0) =
      ∑ τ, (if sgn τ = σ0 then g τ else 0) := by
    rw [← Equiv.sum_comp e (fun τ => if sgn τ ≠ σ0 then g (flip x0 τ) else 0)]
    apply sum_congr rfl
    intro τ _
    simp only [e, Equiv.coe_fn_mk, flip_flip, sgn_flip]
    by_cases h : sgn τ = σ0
    · rw [if_pos ((key τ).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((key τ).mp h')), if_neg h]
  have rhs : σ0 * ∑ τ, sgn τ * g τ =
      ∑ τ, (if sgn τ = σ0 then g τ else 0) - ∑ τ, (if sgn τ = σ0 then 0 else g τ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro τ _
    rcases sgn_cases τ with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> norm_num
  have tot : ∑ τ, g τ =
      ∑ τ, (if sgn τ = σ0 then g τ else 0) + ∑ τ, (if sgn τ = σ0 then 0 else g τ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro τ _
    split_ifs <;> simp
  rw [split1, swap, rhs, tot]
  ring

end PEqualNP.Outside.L_meta_60452.Trade

namespace PEqualNP.Outside.L_meta_60452.Crit

open Finset PEqualNP.Outside.L_meta_60452.Loss

noncomputable def truth (P : Prop) : Bool := @decide P (Classical.propDecidable P)

theorem sameTruth (P : Prop) (d : Decidable P) : @decide P d = truth P := by
  unfold truth; congr

theorem truth_not (P : Prop) : truth (¬P) = !truth P := by
  unfold truth
  by_cases h : P <;> simp [h]

theorem fitsCongr {n : ℕ} {L L' : List (W n → Bool)} {T T' : Finset (W n → Bool)}
    {X X' : Finset (W n)} {Q Q' : Prop} (p : ℕ) (hL : L = L') (hT : T = T') (hX : X = X')
    (hQ : Q ↔ Q') :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ T, ∃ j < L.length+C.size,
        ∀ x ∈ X, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔ Q) ↔
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L'.length C ∧
      C.output < L'.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ T', ∃ j < L'.length+C.size,
        ∀ x ∈ X', (C.wires (L'.map (fun g => g x))).getD j false = f x) ↔ Q') := by
  subst hL; subst hT; subst hX; rw [hQ]

theorem pairSum {n : ℕ} (w : W n → ℕ) (j : Fin n) (A : Finset (W n)) (hA : ∀ u, u ∈ A ↔ 0 < w u)
    (B : Finset (Fin n)) (hB : ∀ i, i ∈ B ↔ i = j)
    (inst : DecidablePred (fun u : W n => Disjoint u B ∧ u ∪ B ∈ A)) :
    (@Finset.filter _ (fun u => Disjoint u B ∧ u ∪ B ∈ A) inst A).sum
      (fun u => min (w u) (w (u ∪ B))) = pairsAt w j := by
  have eB : B = {j} := by ext i; simp [hB]
  subst eB
  have ins : ∀ u : W n, u ∪ {j} = insert j u := fun u => by rw [union_comm, ← insert_eq]
  unfold pairsAt
  have sub : (@Finset.filter _ (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ A) inst A) ⊆ lows j := by
    intro u hu
    rw [mem_filter] at hu
    rw [lowMem]
    exact disjoint_singleton_right.mp hu.2.1
  rw [sum_subset sub]
  · apply sum_congr rfl; intro u _; rw [ins]
  · intro u hu hnot
    rw [lowMem] at hu
    rw [mem_filter] at hnot
    rw [ins]
    by_cases h1 : 0 < w u
    · by_cases h2 : 0 < w (insert j u)
      · exact absurd ⟨(hA u).mpr h1, disjoint_singleton_right.mpr hu, by rw [ins]; exact (hA _).mpr h2⟩ hnot
      · simp at h2; simp [h2]
    · simp at h1; simp [h1]

theorem gapSum {n : ℕ} (w : W n → ℕ) (A : Finset (W n)) (hA : ∀ u, u ∈ A ↔ 0 < w u)
    (X : W n → Prop) (inst : DecidablePred X) :
    (@Finset.filter _ X inst A).sum w = (@Finset.filter _ X inst univ).sum w := by
  apply sum_subset
  · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
  · intro u hu hnot
    simp only [mem_filter, mem_univ, true_and, not_and] at hu hnot
    by_contra hw
    exact hnot ((hA u).mpr (Nat.pos_of_ne_zero hw)) hu

theorem valid_iff (n : ℕ) (b : Fin n) (w : Finset (Fin n) → ℕ) (T : ℕ)
    (hT : ∀ u : Finset (Fin n), b ∉ u → w u + w (insert b u) = T) (D : ℕ) (hD : 1 ≤ D) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    let valid := fun (D : Nat) (w : W → Nat) =>
      ∀ lost : W → Nat, (∑ x, lost x) < D →
        keeps (Finset.univ.filter (fun x => lost x < w x))
    valid D w ↔ D ≤ pairsAt w b := by
  intro W bit neg raw need keeps valid
  have crit := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id
    (by simp) (by intro V; simp)
  dsimp only at crit
  have hA : ∀ u, u ∈ univ.filter (fun u : Finset (Fin n) => 0 < w u) ↔ 0 < w u := by simp
  have h := crit (univ.filter (fun u => 0 < w u)) w (D - 1) (by intro u hu; simpa using hu)
  have hlist : ∀ S : Finset (Fin n), (raw ∪ S.image neg).toList =
      ({fun x => false, fun x => true} ∪ image (fun i u => decide (i ∈ u)) univ ∪
        image (fun (e : Fin n × Fin n) (u : Finset (Fin n)) => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∅ ∪
        image (fun (e : Fin n × Fin n) (u : Finset (Fin n)) => !decide (e.1 ∈ u ↔ e.2 ∈ u)) ∅ ∪
        image (fun i u => decide (i ∉ u)) S).toList := by
    intro S
    congr 1
    ext g
    simp only [raw, neg, bit, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and,
      image_empty, notMem_empty, or_false, sameTruth, truth_not]
    exact Iff.rfl
  have htgt : need = image (fun (f : (Fin n → Bool) → Bool) (u : Finset (Fin n)) => f fun i => decide (i ∈ u))
      (image (fun i (x : Fin n → Bool) => !x i) univ ∪
        image (fun (e : Fin n × Fin n) (x : Fin n → Bool) => !x e.1 && !x e.2) ∅ ∪
        image (fun (e : Fin n × Fin n) (x : Fin n → Bool) => x e.1 && !x e.2) ∅ ∪
        image (fun (e : Fin n × Fin n) (x : Fin n → Bool) => !x e.1 && x e.2) ∅) := by
    ext f
    simp only [need, neg, bit, mem_union, mem_image, mem_univ, true_and, image_empty, notMem_empty,
      or_false, exists_exists_eq_and, sameTruth]
    exact Iff.rfl
  have hQ : ∀ (S : Finset (Fin n)) (p : ℕ), ((∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
      ((∀ (j : Fin n), ∃ i ∈ S, id i = j) ∧ n + 3 * (∅ : Finset (Fin n × Fin n)).card - S.card ≤ p) := by
    intro S p; simp
  refine Iff.trans ?_ (h.trans ?_)
  · constructor
    · intro hv lost hlost S p
      have := hv (fun x => if 0 < w x then lost x else 0) ?_ S p
      · dsimp only at this
        refine (fitsCongr p ?_ htgt ?_ (hQ S p)).mp this
        · rw [← hlist S]
          congr 1
          ext g
          simp only [mem_union, mem_image]
        ext u
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with h1 <;> omega
      · rw [← sum_filter]; exact Nat.lt_of_le_of_lt hlost (by omega)
    · intro hc lost hlost S p
      have := hc lost ?_ S p
      · dsimp only
        refine (fitsCongr p ?_ htgt ?_ (hQ S p)).mpr this
        · rw [← hlist S]
          congr 1
          ext g
          simp only [mem_union, mem_image]
        ext u
        simp only [mem_filter, mem_univ, true_and]
        omega
      · have : (univ.filter (fun u : Finset (Fin n) => 0 < w u)).sum lost ≤ ∑ x, lost x :=
          sum_le_sum_of_subset (subset_univ _)
        omega
  · constructor
    · rintro ⟨h1, -, -⟩
      have := h1 b
      rw [pairSum w b _ hA _ (by simp)] at this
      omega
    · intro hle
      refine ⟨fun j => ?_, ?_, ?_⟩
      · rw [pairSum w j _ hA _ (by simp)]
        have := pairs_ge w b j T hT
        omega
      · intro f hf g hg hne
        rw [gapSum w _ hA]
        refine lt_of_lt_of_le (by omega : D - 1 < pairsAt w b) ?_
        simp only [mem_union, mem_image, mem_univ, true_and, image_empty, notMem_empty,
          or_false] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨i', rfl⟩ := hg
        have hii : i ≠ i' := by rintro rfl; exact hne rfl
        by_cases hib : i = b
        · subst hib
          apply hit
          intro v hv
          by_cases h : i' ∈ v <;> simp [h, hv, Ne.symm hii]
        · by_cases hib' : i' = b
          · subst hib'
            apply hit
            intro v hv
            by_cases h : i ∈ v <;> simp [h, hv, hii]
          · apply both w b i hib T hT
            intro v hb hi
            by_cases h : i' ∈ v <;> simp [h, hb, hi, hii, Ne.symm hii, hib, hib']
      · intro f hf g hg
        rw [gapSum w _ hA]
        refine lt_of_lt_of_le (by omega : D - 1 < pairsAt w b) ?_
        simp only [mem_union, mem_image, mem_univ, true_and, image_empty, notMem_empty,
          or_false, mem_insert, mem_singleton] at hf hg
        obtain ⟨i, rfl⟩ := hf
        rcases hg with (rfl | rfl) | ⟨i', rfl⟩
        · by_cases hib : i = b
          · subst hib; apply hit; intro v hv; simp [hv]
          · apply both w b i hib T hT; intro v hb hi; simp [hb, hi, hib]
        · by_cases hib : i = b
          · subst hib; apply hit; intro v hv; simp [hv]
          · apply both w b i hib T hT; intro v hb hi; simp [hb, hi, hib]
        · by_cases hii : i = i'
          · subst hii; apply hit; intro v hv; by_cases h : i ∈ v <;> simp [h]
          · by_cases hib : i = b
            · subst hib; apply hit; intro v hv
              by_cases h : i' ∈ v <;> simp [h, hv, Ne.symm hii]
            · by_cases hib' : i' = b
              · subst hib'; apply hit; intro v hv
                by_cases h : i ∈ v <;> simp [h, hv, hii]
              · apply both w b i hib T hT
                intro v hb hi
                by_cases h : i' ∈ v <;> simp [h, hb, hi, hii, Ne.symm hii, hib, hib']

end PEqualNP.Outside.L_meta_60452.Crit

namespace PEqualNP.Outside.L_meta_60452.Core

open Finset
open PEqualNP.Outside.L_meta_60452

variable {P K : ℕ}

def BalF (H : Finset (Fin K)) : Prop := ∀ i : Fin K, 2 * (H.filter (· ≤ i)).card ≤ i.val + 1

def pull (K : ℕ) (S : Finset ℕ) : Finset (Fin K) := univ.filter (fun i : Fin K => i.val ∈ S)

theorem pull_map (H : Finset (Fin K)) : pull K (H.map Fin.valEmbedding) = H := by
  ext i; simp [pull, Fin.val_inj]

theorem map_pull (S : Finset ℕ) (hS : S ⊆ range K) : (pull K S).map Fin.valEmbedding = S := by
  ext y
  simp only [pull, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hy; exact ⟨⟨y, mem_range.mp (hS hy)⟩, hy, rfl⟩

theorem card_pull (S : Finset ℕ) (hS : S ⊆ range K) : (pull K S).card = S.card := by
  rw [← map_pull S hS, card_map, map_pull S hS]

theorem pull_insert (S : Finset ℕ) (x : ℕ) (hx : x < K) :
    pull K (insert x S) = insert ⟨x, hx⟩ (pull K S) := by
  ext i; simp [pull, Fin.ext_iff]

theorem filter_map_le (H : Finset (Fin K)) (i : Fin K) :
    ((H.map Fin.valEmbedding).filter (· ≤ i.val)).card = (H.filter (· ≤ i)).card := by
  rw [filter_map, card_map]
  rfl

theorem balF_iff (H : Finset (Fin K)) (hK : 1 ≤ K) :
    BalF H ↔ Bal.Ballot (H.map Fin.valEmbedding) := by
  constructor
  · intro h i
    by_cases hi : i < K
    · have := h ⟨i, hi⟩
      rw [← filter_map_le H ⟨i, hi⟩] at this
      exact this
    · have top := h ⟨K - 1, by omega⟩
      rw [← filter_map_le] at top
      have e1 : (H.map Fin.valEmbedding).filter (· ≤ K - 1) = H.map Fin.valEmbedding := by
        apply filter_true_of_mem; intro y hy
        obtain ⟨z, _, rfl⟩ := mem_map.mp hy; simp; omega
      have e2 : (H.map Fin.valEmbedding).filter (· ≤ i) = H.map Fin.valEmbedding := by
        apply filter_true_of_mem; intro y hy
        obtain ⟨z, _, rfl⟩ := mem_map.mp hy; simp; omega
      simp only [Fin.val_mk] at top
      rw [e1] at top
      rw [e2]
      omega
  · intro h i
    have := h i.val
    rw [filter_map_le] at this
    exact this

theorem scoreBank (k : ℕ) (hK : K = 2 * k + 1) (F : Fin P → Finset (Fin K)) (A : Finset (Fin P))
    (hb : (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅)
    (H : Finset (Fin K)) (hH : H.card ≤ k) :
    ((∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card : ℕ) : ℤ) =
      ∑ j ∈ A, Coef.phi k H.card (F j ∩ H).card := by
  push_cast
  rw [← sum_subset (subset_univ A)]
  · apply sum_congr rfl
    intro j hj
    have hk := hb.1 j hj
    have c1 := card_sdiff_add_card_inter (F j) H
    have c2 := card_union_add_card_inter H (F j)
    have c3 : (univ \ (H ∪ F j)).card = K - (H ∪ F j).card := by
      rw [card_univ_diff, Fintype.card_fin]
    have c4 : (H ∪ F j).card ≤ K := by
      have := card_le_univ (H ∪ F j); simpa using this
    have c5 : (F j ∩ H).card ≤ H.card := card_le_card inter_subset_right
    rw [inter_comm H (F j)] at c2
    unfold Coef.phi
    rw [c3]
    have e1 : (((F j \ H).card : ℕ) : ℤ) = (k : ℤ) - (F j ∩ H).card := by omega
    have e2 : (((K - (H ∪ F j).card : ℕ)) : ℤ) = (k : ℤ) + 1 - H.card + (F j ∩ H).card := by
      rw [Nat.cast_sub c4]; omega
    rw [e1, e2]
  · intro j _ hj
    rw [hb.2 j hj]
    simp

theorem upN (k : ℕ) (F : Fin P → Finset (Fin K)) (A : Finset (Fin P))
    (hb : ∀ j ∈ A, (F j).card = k) (S : Finset (Fin K)) :
    ∑ x ∈ univ \ S, Coef.N F A (insert x S) = (k - S.card) * Coef.N F A S := by
  unfold Coef.N
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hS : S ⊆ F j
  · rw [if_pos hS, mul_one]
    have : ∀ x ∈ univ \ S, (if insert x S ⊆ F j then 1 else 0) = if x ∈ F j then 1 else 0 := by
      intro x _
      simp only [insert_subset_iff, hS, and_true]
    rw [sum_congr rfl this, ← sum_filter, ← card_eq_sum_ones]
    have e : (univ \ S).filter (· ∈ F j) = F j \ S := by
      ext x; simp [and_comm]
    rw [e, card_sdiff_of_subset hS, hb j hj, card_eq_sum_ones]
  · rw [if_neg hS, mul_zero]
    apply sum_eq_zero
    intro x _
    rw [if_neg]
    intro h; exact hS ((subset_insert x S).trans h)

end PEqualNP.Outside.L_meta_60452.Core

namespace PEqualNP.Outside.L_meta_60452.Core2

open Finset
open PEqualNP.Outside.L_meta_60452 PEqualNP.Outside.L_meta_60452.Core

variable {P K : ℕ}

theorem ballot_card (k r : ℕ) (hK : K = 2 * k + 1) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (ballot : Finset (Finset (Fin K))) (hbal : ∀ H, H ∈ ballot ↔ H.card = r ∧ BalF H) :
    ballot.card = Nat.choose K r - Nat.choose K (r - 1) := by
  classical
  have inj : Function.Injective (fun H : Finset (Fin K) => H.map Fin.valEmbedding) :=
    fun H H' h => Finset.map_injective _ h
  have e : ballot.image (fun H => H.map Fin.valEmbedding) =
      ((range K).powersetCard r).filter Bal.Ballot := by
    ext S
    simp only [mem_image, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨H, hH, rfl⟩
      rw [hbal] at hH
      refine ⟨⟨?_, by rw [card_map]; exact hH.1⟩, (balF_iff H (by omega)).mp hH.2⟩
      intro y hy
      obtain ⟨z, _, rfl⟩ := mem_map.mp hy
      simp
    · rintro ⟨⟨hS, hc⟩, hb⟩
      refine ⟨pull K S, ?_, map_pull S hS⟩
      rw [hbal]
      refine ⟨by rw [card_pull S hS, hc], ?_⟩
      rw [balF_iff _ (by omega), map_pull S hS]
      exact hb
  have hc := congrArg card e
  rw [card_image_of_injective _ inj] at hc
  have cnt := Bal.bc_count K r hr1 (by omega)
  have hbc : Bal.bc K r = ballot.card := by
    rw [hc]; unfold Bal.bc; congr 1
  rw [hbc] at cnt
  omega

theorem sumFin (mf t : ℕ) (x : ℤ) (ht : t ≤ mf) :
    ∑ c : Fin mf, (if c.val < t then x else 0) = t * x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then x else 0) mf, ← sum_filter, sum_const,
    nsmul_eq_mul]
  congr 2
  have : (range mf).filter (· < t) = range t := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

section claims

variable (k r : ℕ) (hK : K = 2 * k + 1) (hr1 : 1 ≤ r) (hrk : r ≤ k)
  (score : (Fin P → Finset (Fin K)) → Finset (Fin K) → ℕ)
  (hscore : ∀ F H, score F H = ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card)
  (E ballot : Finset (Finset (Fin K)))
  (hE : ∀ H, H ∈ E ↔ H.card = r)
  (hbal : ∀ H, H ∈ ballot ↔ H.card = r ∧ BalF H)

include hK hscore in
theorem sdiff_formula (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅)
    (hG : (∀ j ∈ A, (G j).card = k) ∧ ∀ j : Fin P, j ∉ A → G j = ∅)
    (H : Finset (Fin K)) (hH : H.card ≤ k)
    (low : ∀ S : Finset (Fin K), S.card < H.card → Coef.N F A S = Coef.N G A S) :
    (score F H : ℤ) - score G H =
      Coef.beta k H.card H.card * ((Coef.N F A H : ℤ) - Coef.N G A H) := by
  rw [hscore, hscore, scoreBank k hK F A hF H hH, scoreBank k hK G A hG H hH]
  exact Coef.difference k F G A H low

include hK hr1 hrk hscore hE hbal in
theorem claim2 (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅)
    (hG : (∀ j ∈ A, (G j).card = k) ∧ ∀ j : Fin P, j ∉ A → G j = ∅)
    (hbef : ∀ H : Finset (Fin K), H.card < r → score F H = score G H)
    (hag : ∀ H ∈ ballot, score F H = score G H) :
    ∀ H ∈ E, score F H = score G H := by
  have diff := sdiff_formula k hK score hscore A F G hF hG
  have lowN : ∀ s, s < r → ∀ S : Finset (Fin K), S.card = s → Coef.N F A S = Coef.N G A S := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs S hS
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · have : S = ∅ := card_eq_zero.mp hS
        subst this
        unfold Coef.N
        rw [filter_true_of_mem (fun j _ => empty_subset _),
          filter_true_of_mem (fun j _ => empty_subset _)]
      · have d := diff S (by omega) (fun S' hS' => ih _ (by omega) (by omega) S' rfl)
        have e : (score F S : ℤ) = score G S := by rw [hbef S (by omega)]
        have bne := Coef.beta_top_ne k S.card (by omega)
        have z : Coef.beta k S.card S.card * ((Coef.N F A S : ℤ) - Coef.N G A S) = 0 := by
          rw [← d, e]; ring
        rcases mul_eq_zero.mp z with h | h
        · exact absurd h bne
        · omega
  let D' : Finset ℕ → ℤ := fun S => (Coef.N F A (pull K S) : ℤ) - Coef.N G A (pull K S)
  have hk : ∀ S ⊆ range K, S.card + 1 = r → Bal.up K D' S = 0 := by
    intro S hS hc
    unfold Bal.up
    have ed : range K \ S = (univ \ pull K S).map Fin.valEmbedding := by
      ext x
      simp only [mem_sdiff, mem_range, mem_map, mem_univ, true_and, pull, mem_filter,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.isLt, hy⟩
    rw [ed, sum_map]
    have e2 : ∀ y : Fin K, pull K (insert (Fin.valEmbedding y) S) = insert y (pull K S) := by
      intro y
      rw [Fin.valEmbedding_apply, pull_insert S y.val y.isLt]
    simp only [D', e2, sum_sub_distrib]
    have uF := upN k F A hF.1 (pull K S)
    have uG := upN k G A hG.1 (pull K S)
    have l := lowN (pull K S).card (by rw [card_pull S hS]; omega) (pull K S) rfl
    have cF : (∑ x ∈ univ \ pull K S, (Coef.N F A (insert x (pull K S)) : ℤ)) =
        ((k - (pull K S).card) * Coef.N F A (pull K S) : ℕ) := by
      rw [← uF]; push_cast; rfl
    have cG : (∑ x ∈ univ \ pull K S, (Coef.N G A (insert x (pull K S)) : ℤ)) =
        ((k - (pull K S).card) * Coef.N G A (pull K S) : ℕ) := by
      rw [← uG]; push_cast; rfl
    rw [cF, cG, l]
    ring
  have hb : ∀ B ⊆ range K, B.card = r → Bal.Ballot B → D' B = 0 := by
    intro B hB hc hbB
    have mem : pull K B ∈ ballot := by
      rw [hbal]
      refine ⟨by rw [card_pull B hB, hc], ?_⟩
      rw [balF_iff _ (by omega), map_pull B hB]
      exact hbB
    have d := diff (pull K B) (by rw [card_pull B hB]; omega)
      (fun S' hS' => lowN _ (by rw [card_pull B hB] at hS'; omega) S' rfl)
    have e : (score F (pull K B) : ℤ) = score G (pull K B) := by rw [hag _ mem]
    have bne := Coef.beta_top_ne k (pull K B).card (by rw [card_pull B hB]; omega)
    have z : Coef.beta k (pull K B).card (pull K B).card *
        ((Coef.N F A (pull K B) : ℤ) - Coef.N G A (pull K B)) = 0 := by
      rw [← d, e]; ring
    rcases mul_eq_zero.mp z with h | h
    · exact absurd h bne
    · exact h
  have ker := Bal.kernel K r (by omega) D' hk hb
  intro H hH
  have hc := (hE H).mp hH
  have z := ker (H.map Fin.valEmbedding)
    (by intro y hy; obtain ⟨z, _, rfl⟩ := mem_map.mp hy; simp)
    (by rw [card_map, hc])
  simp only [D', pull_map] at z
  have d := diff H (by omega) (fun S' hS' => lowN _ (by omega) S' rfl)
  rw [z, mul_zero] at d
  omega

end claims

end PEqualNP.Outside.L_meta_60452.Core2

namespace PEqualNP.Outside.L_meta_60452.Core3

open Finset
open PEqualNP.Outside.L_meta_60452 PEqualNP.Outside.L_meta_60452.Core
  PEqualNP.Outside.L_meta_60452.Core2

variable {P K : ℕ}

theorem claim3 (k r : ℕ) (hK : K = 2 * k + 1) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (score : (Fin P → Finset (Fin K)) → Finset (Fin K) → ℕ)
    (hscore : ∀ F H, score F H = ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card)
    (E ballot : Finset (Finset (Fin K)))
    (hE : ∀ H, H ∈ E ↔ H.card = r)
    (hbal : ∀ H, H ∈ ballot ↔ H.card = r ∧ BalF H)
    (m : ℕ) (hm : ballot.card = m)
    (hP : 2 ^ r * m * m.factorial ≤ P) :
    ∃ (A : Finset (Fin P)) (G : Fin P → Finset (Fin K)),
      A.card = 2 ^ r * m * m.factorial ∧
      ((∀ j ∈ A, (G j).card = k) ∧ ∀ j : Fin P, j ∉ A → G j = ∅) ∧
      ∀ Q : Finset (Finset (Fin K)), Q ⊆ E → Q.card < m →
        ∃ F : Fin P → Finset (Fin K),
          ((∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅) ∧
          (∀ H : Finset (Fin K), H.card < r → score F H = score G H) ∧
          (∀ H ∈ Q, score F H = score G H) ∧ ¬ (∀ H ∈ E, score F H = score G H) := by
  classical
  have hBr : ∀ B : ballot, (B.val).card = r := fun B => ((hbal B.val).mp B.property).1
  have data : ∀ B : ballot, ∃ a : B.val → Fin K, ∃ R : Finset (Fin K),
      Trade.Good B.val a R ∧ R.card = k - r := by
    intro B
    have hB := (hbal B.val).mp B.property
    obtain ⟨a, ainj, ha⟩ := Trade.pairing B.val hB.2
    have hcard : k - r ≤ (univ \ (B.val ∪ univ.image a)).card := by
      rw [card_univ_sdiff, Fintype.card_fin]
      have h1 := card_union_le B.val (univ.image a)
      have h2 : (univ.image a).card ≤ r := by
        have := card_image_le (s := (univ : Finset B.val)) (f := a)
        rw [card_univ, Fintype.card_coe, hB.1] at this
        exact this
      omega
    obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq hcard
    refine ⟨a, R, ⟨ainj, fun x => (ha x).1, fun x => (ha x).2, ?_, ?_⟩, hRc⟩
    · rw [disjoint_left]
      intro y hy hyB
      have := hRsub hy
      simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at this
      exact this.1 hyB
    · intro x hx
      have := hRsub hx
      simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or, mem_image, not_exists] at this
      exact this.2 x rfl
  choose aa RR hgood hRR using data
  have hne : ∀ B : ballot, (B.val).Nonempty := fun B => card_pos.mp (by rw [hBr B]; omega)
  let x0 : (B : ballot) → B.val := fun B => ⟨(hne B).choose, (hne B).choose_spec⟩
  let mf := m.factorial
  let Slot := Σ B : ballot, Fin mf × (B.val → Bool)
  have hcard : Fintype.card Slot = 2 ^ r * m * mf := by
    rw [Fintype.card_sigma]
    have : ∀ B : ballot, Fintype.card (Fin mf × (B.val → Bool)) = mf * 2 ^ r := by
      intro B
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, hBr B]
    rw [sum_congr rfl (fun B _ => this B), sum_const, card_univ, Fintype.card_coe, hm, smul_eq_mul]
    ring
  let M := 2 ^ r * m * mf
  let e : Slot ≃ Fin M := Fintype.equivFinOfCardEq hcard
  let emb : Fin M ↪ Fin P := Fin.castLEEmb hP
  let A : Finset (Fin P) := (univ : Finset (Fin M)).map emb
  have memA : ∀ j : Fin P, j ∈ A ↔ j.val < M := by
    intro j
    simp only [A, mem_map, mem_univ, true_and, emb, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨i, rfl⟩; simp
    · intro h; exact ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  let lift : (Slot → Finset (Fin K)) → Fin P → Finset (Fin K) :=
    fun X j => if h : j.val < M then X (e.symm ⟨j.val, h⟩) else ∅
  have liftEmb : ∀ X (i : Fin M), lift X (emb i) = X (e.symm i) := by
    intro X i
    simp only [lift, emb, Fin.castLEEmb_apply, Fin.val_castLE]
    rw [dif_pos i.isLt]
  have liftN : ∀ X S, (Coef.N (lift X) A S : ℤ) = ∑ σ : Slot, if S ⊆ X σ then (1 : ℤ) else 0 := by
    intro X S
    unfold Coef.N
    rw [filter_map, card_map, card_filter]
    push_cast
    simp only [Function.comp_apply, liftEmb]
    exact Equiv.sum_comp e.symm (fun σ => if S ⊆ X σ then (1 : ℤ) else 0)
  have liftBank : ∀ X, (∀ σ, (X σ).card = k) →
      (∀ j ∈ A, (lift X j).card = k) ∧ ∀ j : Fin P, j ∉ A → lift X j = ∅ := by
    intro X hX
    constructor
    · intro j hj
      have h := (memA j).mp hj
      simp only [lift, dif_pos h]
      exact hX _
    · intro j hj
      have h : ¬ j.val < M := fun h => hj ((memA j).mpr h)
      simp only [lift, dif_neg h]
  let gset : Slot → Finset (Fin K) := fun σ => Trade.tset σ.1.val (aa σ.1) (RR σ.1) σ.2.2
  have tcard : ∀ (B : ballot) (τ : B.val → Bool),
      (Trade.tset B.val (aa B) (RR B) τ).card = k := by
    intro B τ
    rw [Trade.card_tset (hgood B), hRR B, hBr B]
    omega
  have gcard : ∀ σ, (gset σ).card = k := fun σ => tcard σ.1 σ.2.2
  let G := lift gset
  have hG := liftBank gset gcard
  have sc := sdiff_formula (P := P) k hK score hscore A
  refine ⟨A, G, ?_, hG, ?_⟩
  · simp [A, M, mf]
  intro Q hQE hQm
  have hlt : Fintype.card Q < Fintype.card ballot := by
    rw [Fintype.card_coe, Fintype.card_coe, hm]; exact hQm
  obtain ⟨d, hd0, hdker, hdb⟩ := Kern.small (R := Q) (C := ballot)
    (fun H B => Trade.I B.val (aa B) (RR B) H.val)
    (fun H B => Trade.unit (hgood B) H.val) hlt
  have hdb' : ∀ B, (d B).natAbs ≤ mf := by
    intro B
    have h1 := hdb B
    rw [Fintype.card_coe] at h1
    have h2 : (Q.card.factorial : ℤ) ≤ (m.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h3 : ((d B).natAbs : ℤ) = |d B| := Int.natCast_natAbs (d B)
    have : ((d B).natAbs : ℤ) ≤ (mf : ℤ) := by rw [h3]; exact h1.trans h2
    exact_mod_cast this
  let ρ : (σ : Slot) → (σ.1.val → Bool) := fun σ =>
    if σ.2.1.val < (d σ.1).natAbs ∧ Trade.sgn σ.2.2 ≠ (d σ.1).sign then
      Trade.flip (x0 σ.1) σ.2.2 else σ.2.2
  let fset : Slot → Finset (Fin K) := fun σ => Trade.tset σ.1.val (aa σ.1) (RR σ.1) (ρ σ)
  have fcard : ∀ σ, (fset σ).card = k := fun σ => tcard σ.1 (ρ σ)
  let F := lift fset
  have hF := liftBank fset fcard
  have hdiffN : ∀ S, (Coef.N F A S : ℤ) - Coef.N G A S =
      ∑ B : ballot, d B * Trade.I B.val (aa B) (RR B) S := by
    intro S
    rw [liftN, liftN, ← sum_sub_distrib, Fintype.sum_sigma]
    apply sum_congr rfl
    intro B _
    rw [Fintype.sum_prod_type]
    have per : ∀ c : Fin mf,
        ∑ τ : B.val → Bool, ((if S ⊆ fset ⟨B, (c, τ)⟩ then (1 : ℤ) else 0) -
          (if S ⊆ gset ⟨B, (c, τ)⟩ then (1 : ℤ) else 0)) =
        if c.val < (d B).natAbs then (d B).sign * Trade.I B.val (aa B) (RR B) S else 0 := by
      intro c
      by_cases hc : c.val < (d B).natAbs
      · rw [if_pos hc, sum_sub_distrib]
        have hσ : (d B).sign = 1 ∨ (d B).sign = -1 := by
          have : d B ≠ 0 := by intro h; rw [h] at hc; simp at hc
          rcases lt_or_gt_of_ne this with h | h
          · right; exact Int.sign_eq_neg_one_of_neg h
          · left; exact Int.sign_eq_one_of_pos h
        have := Trade.flipdiff (x0 B)
          (fun τ => if S ⊆ Trade.tset B.val (aa B) (RR B) τ then (1 : ℤ) else 0) _ hσ
        simp only [fset, gset, ρ, hc, true_and]
        exact this
      · rw [if_neg hc]
        simp only [fset, gset, ρ, hc, false_and, if_false, sub_self, sum_const_zero]
    rw [sum_congr rfl (fun c _ => per c), sumFin mf _ _ (hdb' B), ← mul_assoc]
    congr 1
    rw [mul_comm]
    exact Int.sign_mul_natAbs (d B)
  have lowEq : ∀ S : Finset (Fin K), S.card < r → Coef.N F A S = Coef.N G A S := by
    intro S hS
    have := hdiffN S
    rw [sum_eq_zero (fun B _ => by rw [Trade.low (hgood B) S (by rw [hBr B]; exact hS), mul_zero])]
      at this
    omega
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro H hH
    have d1 := sc F G hF hG H (by omega) (fun S hS => lowEq S (by omega))
    rw [lowEq H hH, sub_self, mul_zero] at d1
    omega
  · intro H hH
    have hc := (hE H).mp (hQE hH)
    have d1 := sc F G hF hG H (by omega) (fun S hS => lowEq S (by omega))
    have k0 := hdker ⟨H, hH⟩
    have : (Coef.N F A H : ℤ) - Coef.N G A H = 0 := by
      rw [hdiffN H, ← k0]
      apply sum_congr rfl
      intro B _
      ring
    rw [this, mul_zero] at d1
    omega
  · intro hall
    have nz : ∃ B : ballot, d B ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (funext h)
    let Bs := (univ : Finset ballot).filter (fun B => d B ≠ 0)
    have Bsne : Bs.Nonempty := by
      obtain ⟨B, hB⟩ := nz; exact ⟨B, by simp [Bs, hB]⟩
    obtain ⟨Bm, hBm, hmax⟩ := exists_max_image Bs (fun B : ballot => ∑ y ∈ B.val, y.val) Bsne
    have hdBm : d Bm ≠ 0 := by simpa [Bs] using hBm
    have delta : (Coef.N F A Bm.val : ℤ) - Coef.N G A Bm.val = d Bm := by
      rw [hdiffN, sum_eq_single Bm]
      · rw [Trade.diag (hgood Bm), mul_one]
      · intro B _ hB
        by_cases hdB : d B = 0
        · rw [hdB, zero_mul]
        · by_cases hI : Trade.I B.val (aa B) (RR B) Bm.val = 0
          · rw [hI, mul_zero]
          · exfalso
            rcases Trade.tri (hgood B) Bm.val (by rw [hBr Bm, hBr B]) hI with h | h
            · exact hB (Subtype.ext h).symm
            · have := hmax B (by simp [Bs, hdB])
              omega
      · simp
    have hc : Bm.val.card = r := hBr Bm
    have d1 := sc F G hF hG Bm.val (by omega) (fun S hS => lowEq S (by omega))
    rw [delta] at d1
    have eq := hall Bm.val ((hE _).mpr hc)
    have bne := Coef.beta_top_ne k Bm.val.card (by omega)
    rw [eq, sub_self] at d1
    rcases mul_eq_zero.mp d1.symm with h | h
    · exact bne h
    · exact hdBm h

end PEqualNP.Outside.L_meta_60452.Core3

namespace PEqualNP.Outside.L_meta_60452.Main

open Finset
open PEqualNP.Outside.L_meta_60452 PEqualNP.Outside.L_meta_60452.Loss

theorem scoreBridge (n : ℕ) (b : Fin n) (P K : ℕ) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x})
    (lo hi : Fin P → Finset (Fin n)) (hlo : ∀ j, lo j = (row j).val)
    (hhi : ∀ j, hi j = insert b (lo j))
    (block : Finset (Fin P) → Finset (Finset (Fin n)))
    (hblock : ∀ c x, x ∈ block c ↔ (∃ j ∈ c, lo j = x) ∨ (∃ j, j ∉ c ∧ hi j = x))
    (valid : ℕ → (Finset (Fin n) → ℕ) → Prop)
    (hvalid : ∀ (w : Finset (Fin n) → ℕ) (T : ℕ), (∀ u : Finset (Fin n), b ∉ u →
      w u + w (insert b u) = T) → ∀ D, 1 ≤ D → (valid D w ↔ D ≤ pairsAt w b))
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K))
    (C : Fin K → Finset (Fin P)) (w : Finset (Fin n) → ℕ)
    (instw : ∀ x : Finset (Fin n), DecidablePred (fun i : Fin K => i ∉ H ∧ x ∈ block (C i)))
    (hw : ∀ x, w x = (@Finset.filter _ (fun i => i ∉ H ∧ x ∈ block (C i)) (instw x) univ).card)
    (hC : ∀ i j, j ∈ C i ↔ i ∈ F j)
    (inst : DecidablePred (fun d => valid d w)) :
    (@Finset.filter ℕ (fun d => valid d w) inst (Icc 1 (K * P))).card =
      ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card := by
  have loInj : Function.Injective lo := by
    intro j j' h
    rw [hlo, hlo] at h
    exact row.injective (Subtype.ext h)
  have bnot : ∀ j, b ∉ lo j := fun j => by rw [hlo]; exact (row j).property
  have bin : ∀ j, b ∈ hi j := fun j => by rw [hhi]; exact mem_insert_self _ _
  have memLo : ∀ c j, lo j ∈ block c ↔ j ∈ c := by
    intro c j
    rw [hblock]
    constructor
    · rintro (⟨j', hj', e⟩ | ⟨j', _, e⟩)
      · rwa [← loInj e]
      · exact absurd (e ▸ bin j') (bnot j)
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  have hiInj : ∀ j j', hi j = hi j' → j = j' := by
    intro j j' h
    rw [hhi, hhi] at h
    have := congrArg (fun z => z.erase b) h
    simp only [erase_insert (bnot j), erase_insert (bnot j')] at this
    exact loInj this
  have memHi : ∀ c j, hi j ∈ block c ↔ j ∉ c := by
    intro c j
    rw [hblock]
    constructor
    · rintro (⟨j', _, e⟩ | ⟨j', hj', e⟩)
      · exact absurd (e ▸ bin j) (bnot j')
      · rwa [← hiInj _ _ e]
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  have wlo : ∀ j, w (lo j) = (F j \ H).card := by
    intro j
    rw [hw]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, memLo, hC, mem_sdiff]
    tauto
  have whi : ∀ j, w (hi j) = (univ \ (H ∪ F j)).card := by
    intro j
    rw [hw]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, memHi, hC, mem_sdiff, mem_union, not_or]
  have sumpair : ∀ j, (F j \ H).card + (univ \ (H ∪ F j)).card = (univ \ H).card := by
    intro j
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
      tauto
    · rw [disjoint_left]
      intro i h1 h2
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at h1 h2
      exact h2.2 h1.1
  have lowsImg : lows b = univ.image lo := by
    ext u
    rw [lowMem]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hu
      obtain ⟨j, hj⟩ := row.surjective ⟨u, hu⟩
      exact ⟨j, by rw [hlo, hj]⟩
    · rintro ⟨j, rfl⟩; exact bnot j
  have hT : ∀ u : Finset (Fin n), b ∉ u → w u + w (insert b u) = (univ \ H).card := by
    intro u hu
    obtain ⟨j, hj⟩ := row.surjective ⟨u, hu⟩
    have e : lo j = u := by rw [hlo, hj]
    subst e
    rw [← hhi, wlo, whi, sumpair]
  have key := hvalid w _ hT
  have pairsEq : pairsAt w b = ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card := by
    unfold pairsAt
    rw [lowsImg, sum_image (fun j _ j' _ h => loInj h)]
    apply sum_congr rfl
    intro j _
    rw [← hhi, wlo, whi]
  have bound : pairsAt w b ≤ K * P := by
    rw [pairsEq]
    calc ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card ≤ ∑ _j : Fin P, K := by
          apply sum_le_sum
          intro j _
          have := card_le_univ (F j \ H)
          rw [Fintype.card_fin] at this
          exact (min_le_left _ _).trans this
      _ = K * P := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have e : @Finset.filter ℕ (fun d => valid d w) inst (Icc 1 (K * P)) = Icc 1 (pairsAt w b) := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, (key d h1).mp h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, (key d h1).mpr h2⟩
  rw [e, Nat.card_Icc, pairsEq]
  omega

end PEqualNP.Outside.L_meta_60452.Main

open Finset

theorem PEqualNP.Outside.L_meta_60452 :
∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 1 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let m := Nat.choose K r - Nat.choose K (r-1)
        let ballot := E.filter (fun H => ∀ i : Fin K, 2*(H.filter (fun j => j ≤ i)).card ≤ i.val+1)
        let agrees := fun (F G : Fin P → Finset (Fin K)) (Q : Finset (Finset (Fin K))) =>
          ∀ H ∈ Q, score F H = score G H
        ballot.card = m ∧
        (∀ (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)),
          bank A F → bank A G → before F G → agrees F G ballot → agrees F G E) ∧
        (2^r*m*Nat.factorial m ≤ P →
          ∃ (A : Finset (Fin P)) (G : Fin P → Finset (Fin K)),
            A.card = 2^r*m*Nat.factorial m ∧ bank A G ∧
            ∀ Q : Finset (Finset (Fin K)), Q ⊆ E → Q.card < m →
              ∃ F : Fin P → Finset (Fin K), bank A F ∧ before F G ∧ agrees F G Q ∧ ¬ agrees F G E) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k r hr1 hrk K E bank score before m
    ballot agrees
  have hvalid : ∀ (w : Finset (Fin n) → ℕ) (T : ℕ), (∀ u : Finset (Fin n), b ∉ u →
      w u + w (insert b u) = T) → ∀ D, 1 ≤ D → (valid D w ↔ D ≤ PEqualNP.Outside.L_meta_60452.Loss.pairsAt w b) :=
    fun w T hT D hD => PEqualNP.Outside.L_meta_60452.Crit.valid_iff n b w T hT D hD
  have hscore : ∀ (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)),
      score F H = ∑ j, min (F j \ H).card (univ \ (H ∪ F j)).card := by
    intro F H
    exact PEqualNP.Outside.L_meta_60452.Main.scoreBridge n b P K row lo hi (fun _ => rfl) (fun j => by simp only [hi]; congr!) block
      (fun c x => by simp [block]) valid hvalid F H _ _ _ (by intro x; rfl) (by intro i j; simp) _
  have hE : ∀ H, H ∈ E ↔ H.card = r := by intro H; simp [E]
  have hbal : ∀ H, H ∈ ballot ↔ H.card = r ∧ PEqualNP.Outside.L_meta_60452.Core.BalF H := by
    intro H; simp [ballot, E, PEqualNP.Outside.L_meta_60452.Core.BalF]
    intro _
    constructor <;> intro h i <;> convert h i using 3 <;> (ext x; simp)
  have hm := PEqualNP.Outside.L_meta_60452.Core2.ballot_card k r rfl hr1 hrk ballot hbal
  refine ⟨hm, ?_, ?_⟩
  · intro A F G hF hG hbef hag
    exact PEqualNP.Outside.L_meta_60452.Core2.claim2 k r rfl hr1 hrk score hscore E ballot hE hbal A F G hF hG hbef hag
  · intro hP
    exact PEqualNP.Outside.L_meta_60452.Core3.claim3 k r rfl hr1 hrk score hscore E ballot hE hbal m hm hP
