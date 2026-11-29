import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_699

open Finset

theorem arith1 (cf cg s d k a b p q n1 n2 n3 n4 m1 m2 : ℕ)
    (hk : cf + n3 + n4 = cg + n1 + n2) (h1 : n1 ≤ k * a) (h2 : n2 ≤ k * b) (h3 : m1 ≤ d * b)
    (h4 : m2 ≤ d * a) (h5 : n3 + m1 = b * p) (h6 : n4 + m2 = a * q) (hp : p + a = s)
    (hq : q + b = s) : cf + s * (a + b) ≤ cg + (d + k) * (a + b) + 2 * a * b := by
  have e : s * (a + b) = b * (p + a) + a * (q + b) := by rw [hp, hq]; ring
  rw [e]
  linarith

theorem arith_max (cf cg s d k a b : ℕ) (hsd : 2 * (d + k) ≤ s) (ht : a + b ≤ s)
    (h : cf + s * (a + b) ≤ cg + (d + k) * (a + b) + 2 * a * b) : cf ≤ cg := by
  have H2 : 2 * (d + k) * (a + b) ≤ s * (a + b) := Nat.mul_le_mul_right _ hsd
  have H3 : (a + b) * (a + b) ≤ s * (a + b) := Nat.mul_le_mul_right _ ht
  have H4 : 4 * a * b ≤ (a + b) * (a + b) := by
    have : ((4 * a * b : ℕ) : ℤ) ≤ (((a + b) * (a + b) : ℕ) : ℤ) := by
      push_cast
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast this
  linarith

theorem arith_tie (s d k a b p q n1 n2 m1 m2 : ℕ) (hsd : 2 * (d + k) ≤ s) (ht : a + b ≤ s)
    (h0 : 0 < a + b) (hp : p + a = s) (hq : q + b = s) (h : b * p + a * q = n1 + n2 + m1 + m2)
    (h1 : n1 ≤ k * a) (h2 : n2 ≤ k * b) (h3 : m1 ≤ d * b) (h4 : m2 ≤ d * a) :
    s = 2 * (d + k) ∧ a = d + k ∧ b = d + k ∧ n1 = k * a ∧ n2 = k * b ∧ m1 = d * b ∧
      m2 = d * a := by
  have e : s * (a + b) = b * (p + a) + a * (q + b) := by rw [hp, hq]; ring
  have H : s * (a + b) ≤ (d + k) * (a + b) + 2 * a * b := by rw [e]; linarith
  have H2 : 2 * (d + k) * (a + b) ≤ s * (a + b) := Nat.mul_le_mul_right _ hsd
  have H3 : (a + b) * (a + b) ≤ s * (a + b) := Nat.mul_le_mul_right _ ht
  have H4 : 4 * a * b ≤ (a + b) * (a + b) := by
    have : ((4 * a * b : ℕ) : ℤ) ≤ (((a + b) * (a + b) : ℕ) : ℤ) := by
      push_cast
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast this
  have E1 : 2 * (d + k) * (a + b) = s * (a + b) := le_antisymm H2 (by linarith)
  have E3 : (a + b) * (a + b) = s * (a + b) := le_antisymm H3 (by linarith)
  have E2 : 4 * a * b = (a + b) * (a + b) := le_antisymm H4 (by linarith)
  have r1 : 2 * (d + k) = s := Nat.eq_of_mul_eq_mul_right h0 E1
  have r2 : a + b = s := Nat.eq_of_mul_eq_mul_right h0 E3
  have r3 : a = b := by
    have : ((a : ℤ) - b) ^ 2 = 0 := by
      have : ((4 * a * b : ℕ) : ℤ) = (((a + b) * (a + b) : ℕ) : ℤ) := by rw [E2]
      push_cast at this
      linear_combination (-1 : ℤ) * this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  have ra : a = d + k := by omega
  have rb : b = d + k := by omega
  have rp : p = d + k := by omega
  have rq : q = d + k := by omega
  have tot : b * p + a * q = k * a + k * b + d * b + d * a := by
    rw [rp, rq, ra, rb]; ring
  refine ⟨r1.symm, ra, rb, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem P1 (n s x y : ℕ) (hV : n = 2 * s) (h : y = s) (hu : n = y + x) : x = s := by omega

theorem P2 (x y k : ℕ) (h : x + y ≤ k) (hy : y = k) : x = 0 := by omega

theorem P3 (x y k : ℕ) (h : x + y ≤ k) : y ≤ k := by omega

theorem P4 (s a b p q : ℕ) (hp : p + a = s) (hq : q + b = s) (h : ¬ a + b ≤ s) :
    p + q ≤ s := by omega

theorem P5 (c x3 x4 x1 x2 m1 m2 y1 y2 : ℕ) (hk : c + x3 + x4 = c + x1 + x2)
    (h5 : x3 + m1 = y1) (h6 : x4 + m2 = y2) : y1 + y2 = x1 + x2 + m1 + m2 := by omega

theorem P6 (a b : ℕ) (h : a + b = 0) : a = 0 ∧ b = 0 := by omega

theorem P7 (s d k p a : ℕ) (hp : p + a = s) (ha : a = d + k) (hs : s = 2 * (d + k)) :
    p = d + k := by omega

theorem P8 (s d k p q a b : ℕ) (h7 : p + a = s) (h8 : q + b = s) (ra : a = d + k)
    (rb : b = d + k) (r1 : s = 2 * (d + k)) : p + q ≤ s := by omega

theorem P9 (s d k p a : ℕ) (hp : p + a = s) (h : p = d + k) (hs : s = 2 * (d + k)) :
    a = d + k := by omega

theorem P10 (s d k a b : ℕ) (ra : a = d + k) (rb : b = d + k) (r1 : s = 2 * (d + k)) :
    a + b ≤ s := by omega

theorem P11 (d k : ℕ) : d + k + (d + k) = 2 * (d + k) := by omega

theorem P12 (x y d k : ℕ) (h1 : x = 0) (h2 : y + d = d + k) : x + y ≤ k := by omega

theorem P12b (x y d k : ℕ) (h1 : y = 0) (h2 : x + d = d + k) : x + y ≤ k := by omega

theorem P13 (x y d k : ℕ) (h1 : k + x = d + k) (h2 : y = 0) : x + y ≤ d := by omega

theorem P13b (x y d k : ℕ) (h1 : k + y = d + k) (h2 : x = 0) : x + y ≤ d := by omega

theorem P14 (x d k : ℕ) (hk : 0 < k) (h : x + d = d + k) : 0 < x := by omega

theorem P15 (d k : ℕ) (hk : 0 < k) : 0 < d + k := by omega

theorem P16 : ∀ a b c d : Bool,
    cond a (cond b (3 : Fin 4) 2) (cond b 1 0) = cond c (cond d 3 2) (cond d 1 0) →
      a = c ∧ b = d := by decide

theorem P17a : ∀ a b p q : Fin 3, a ≠ b → p ≠ a → p ≠ b → q ≠ a → q ≠ b → p = q := by
  decide

theorem P17 (a b p q : Fin 3) (h1 : a ≠ b) (h2 : p ≠ a) (h3 : p ≠ b) (h4 : q ≠ a) (h5 : q ≠ b)
    (h6 : p ≠ q) : False := h6 (P17a a b p q h1 h2 h3 h4 h5)

variable {V : Type} [Fintype V] [inst : ∀ P : Prop, Decidable P]

def deg (E : V → V → Bool) (u : V) (Y : Finset V) : ℕ :=
  (Y.filter (fun v => E u v = true)).card

def non (E : V → V → Bool) (u : V) (Y : Finset V) : ℕ :=
  (Y.filter (fun v => E u v = false)).card

def NN (E : V → V → Bool) (X Y : Finset V) : ℕ := ∑ u ∈ X, deg E u Y

def MM (E : V → V → Bool) (X Y : Finset V) : ℕ := ∑ u ∈ X, non E u Y

def Gf (g : V → Bool) (x : Bool) : Finset V := univ.filter (fun v => g v = x)

def C (g f : V → Bool) (x y : Bool) : Finset V := univ.filter (fun v => g v = x ∧ f v = y)

def Cut (E : V → V → Bool) (f : V → Bool) : ℕ :=
  ((univ.product univ).filter (fun e : V × V =>
    f e.1 = false ∧ f e.2 = true ∧ E e.1 e.2 = true)).card

def Valid (E : V → V → Bool) (s d k : ℕ) (f : V → Bool) : Prop :=
  (univ.filter (fun v => f v = false)).card = s ∧
    ∀ v, (univ.filter (fun u => f u = f v ∧ E v u = true)).card ≤ k ∧
      (univ.filter (fun u => f u ≠ f v ∧ E v u = false)).card ≤ d

theorem deg_add_non (E : V → V → Bool) (u : V) (Y : Finset V) :
    deg E u Y + non E u Y = Y.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Y) (fun v => E u v = true)]
  unfold deg non
  congr 2
  apply Finset.filter_congr
  intro v _
  simp

theorem NN_add_MM (E : V → V → Bool) (X Y : Finset V) :
    NN E X Y + MM E X Y = X.card * Y.card := by
  unfold NN MM
  rw [← Finset.sum_add_distrib]
  simp [deg_add_non]

theorem NN_le (E : V → V → Bool) (X Y : Finset V) (c : ℕ) (h : ∀ u ∈ X, deg E u Y ≤ c) :
    NN E X Y ≤ c * X.card := by
  unfold NN
  calc ∑ u ∈ X, deg E u Y ≤ ∑ _u ∈ X, c := Finset.sum_le_sum h
    _ = c * X.card := by simp [mul_comm]

theorem MM_le (E : V → V → Bool) (X Y : Finset V) (c : ℕ) (h : ∀ u ∈ X, non E u Y ≤ c) :
    MM E X Y ≤ c * X.card := by
  unfold MM
  calc ∑ u ∈ X, non E u Y ≤ ∑ _u ∈ X, c := Finset.sum_le_sum h
    _ = c * X.card := by simp [mul_comm]

theorem NN_comm (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (X Y : Finset V) :
    NN E X Y = NN E Y X := by
  unfold NN deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [hs]

theorem deg_union (E : V → V → Bool) (u : V) (Y Z : Finset V) (h : Disjoint Y Z) :
    deg E u (Y ∪ Z) = deg E u Y + deg E u Z := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

theorem non_union (E : V → V → Bool) (u : V) (Y Z : Finset V) (h : Disjoint Y Z) :
    non E u (Y ∪ Z) = non E u Y + non E u Z := by
  unfold non
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

theorem NN_union_left (E : V → V → Bool) (X X' Y : Finset V) (h : Disjoint X X') :
    NN E (X ∪ X') Y = NN E X Y + NN E X' Y := by
  unfold NN
  rw [Finset.sum_union h]

theorem NN_union_right (E : V → V → Bool) (X Y Y' : Finset V) (h : Disjoint Y Y') :
    NN E X (Y ∪ Y') = NN E X Y + NN E X Y' := by
  unfold NN
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  exact deg_union E u Y Y' h

theorem C_disj (g f : V → Bool) (x y x' y' : Bool) (h : x ≠ x' ∨ y ≠ y') :
    Disjoint (C g f x y) (C g f x' y') := by
  unfold C
  rw [Finset.disjoint_filter]
  intro v _ hv hv'
  rcases h with h | h
  · exact h (hv.1.symm.trans hv'.1)
  · exact h (hv.2.symm.trans hv'.2)

theorem Gf_split_g (g f : V → Bool) (x : Bool) :
    Gf g x = C g f x false ∪ C g f x true := by
  ext v
  unfold Gf C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases f v <;> simp

theorem Gf_split_f (g f : V → Bool) (y : Bool) :
    Gf f y = C g f false y ∪ C g f true y := by
  ext v
  unfold Gf C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases g v <;> simp

theorem Cut_eq (E : V → V → Bool) (f : V → Bool) :
    Cut E f = NN E (Gf f false) (Gf f true) := by
  unfold Cut NN deg Gf
  rw [Finset.card_filter, Finset.sum_filter]
  rw [show (univ.product univ : Finset (V × V)) = univ ×ˢ univ from rfl, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.filter_filter, Finset.card_filter]
  by_cases hu : f u = false
  · simp only [hu, true_and, ite_true]
    exact Finset.sum_congr rfl (fun x _ => by congr)
  · simp [hu]


theorem mem_C (g f : V → Bool) (x y : Bool) (v : V) :
    v ∈ C g f x y ↔ g v = x ∧ f v = y := by
  unfold C
  simp

theorem deg_Gf (E : V → V → Bool) (g : V → Bool) (u : V) (x : Bool) :
    deg E u (Gf g x) = (univ.filter (fun w => g w = x ∧ E u w = true)).card := by
  unfold deg Gf
  congr 1
  ext w
  simp

theorem non_Gf (E : V → V → Bool) (g : V → Bool) (u : V) (x : Bool) :
    non E u (Gf g x) = (univ.filter (fun w => g w = x ∧ E u w = false)).card := by
  unfold non Gf
  congr 1
  ext w
  simp

theorem valid_vertex (E : V → V → Bool) (s d k : ℕ) (g : V → Bool) (h : Valid E s d k g)
    (u : V) : deg E u (Gf g (g u)) ≤ k ∧ non E u (Gf g (!g u)) ≤ d := by
  obtain ⟨_, h2⟩ := h
  obtain ⟨h3, h4⟩ := h2 u
  refine ⟨?_, ?_⟩
  · rw [deg_Gf]
    exact h3
  · rw [non_Gf]
    calc _ = (univ.filter (fun w => g w ≠ g u ∧ E u w = false)).card := by
          congr 1
          apply Finset.filter_congr
          intro w _
          cases g w <;> cases g u <;> simp
      _ ≤ d := h4

theorem card_Gf_true (g : V → Bool) (s : ℕ) (hV : (univ : Finset V).card = 2 * s)
    (h : (Gf g false).card = s) : (Gf g true).card = s := by
  have hu : Gf g false ∪ Gf g true = univ := by
    ext v
    unfold Gf
    cases g v <;> simp
  have hd : Disjoint (Gf g false) (Gf g true) := by
    unfold Gf
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have := Finset.card_union_of_disjoint hd
  rw [hu] at this
  exact P1 _ _ _ _ hV h this

theorem deg_mono (E : V → V → Bool) (u : V) (Y Z : Finset V) (h : Y ⊆ Z) :
    deg E u Y ≤ deg E u Z :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem non_mono (E : V → V → Bool) (u : V) (Y Z : Finset V) (h : Y ⊆ Z) :
    non E u Y ≤ non E u Z :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem key (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (g f : V → Bool) :
    Cut E f + NN E (C g f true false) (C g f false false) +
      NN E (C g f false true) (C g f true true) =
    Cut E g + NN E (C g f false true) (C g f false false) +
      NN E (C g f true false) (C g f true true) := by
  have d1 : Disjoint (C g f false false) (C g f true false) := C_disj g f _ _ _ _ (by simp)
  have d2 : Disjoint (C g f false true) (C g f true true) := C_disj g f _ _ _ _ (by simp)
  have d3 : Disjoint (C g f false false) (C g f false true) := C_disj g f _ _ _ _ (by simp)
  have d4 : Disjoint (C g f true false) (C g f true true) := C_disj g f _ _ _ _ (by simp)
  rw [Cut_eq, Cut_eq, Gf_split_f g f false, Gf_split_f g f true, Gf_split_g g f false,
    Gf_split_g g f true]
  rw [NN_union_left _ _ _ _ d1, NN_union_left _ _ _ _ d3, NN_union_right _ _ _ _ d2,
    NN_union_right _ _ _ _ d2, NN_union_right _ _ _ _ d4, NN_union_right _ _ _ _ d4]
  have c1 := NN_comm E hs (C g f false false) (C g f false true)
  have c2 := NN_comm E hs (C g f true false) (C g f false true)
  have c3 := NN_comm E hs (C g f true false) (C g f false false)
  rw [c1, c2, c3]
  ring

theorem ineq (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ) (g f : V → Bool)
    (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s) :
    Cut E f + NN E (C g f true false) (C g f false false) +
      NN E (C g f false true) (C g f true true) =
    Cut E g + NN E (C g f false true) (C g f false false) +
      NN E (C g f true false) (C g f true true) ∧
    NN E (C g f false true) (C g f false false) ≤ k * (C g f false true).card ∧
    NN E (C g f true false) (C g f true true) ≤ k * (C g f true false).card ∧
    MM E (C g f true false) (C g f false false) ≤ d * (C g f true false).card ∧
    MM E (C g f false true) (C g f true true) ≤ d * (C g f false true).card ∧
    NN E (C g f true false) (C g f false false) + MM E (C g f true false) (C g f false false) =
      (C g f true false).card * (C g f false false).card ∧
    NN E (C g f false true) (C g f true true) + MM E (C g f false true) (C g f true true) =
      (C g f false true).card * (C g f true true).card ∧
    (C g f false false).card + (C g f false true).card = s ∧
    (C g f true true).card + (C g f true false).card = s := by
  have d3 : Disjoint (C g f false false) (C g f false true) := C_disj g f _ _ _ _ (by simp)
  have d4 : Disjoint (C g f true false) (C g f true true) := C_disj g f _ _ _ _ (by simp)
  have hF : (Gf g false).card = s := hv.1
  have hT : (Gf g true).card = s := card_Gf_true g s hV hF
  refine ⟨key E hs g f, ?_, ?_, ?_, ?_, NN_add_MM _ _ _, NN_add_MM _ _ _, ?_, ?_⟩
  · apply NN_le
    intro u hu
    have hg := ((mem_C _ _ _ _ _).1 hu).1
    have := (valid_vertex E s d k g hv u).1
    rw [hg, Gf_split_g g f false] at this
    exact le_trans (deg_mono _ _ _ _ Finset.subset_union_left) this
  · apply NN_le
    intro u hu
    have hg := ((mem_C _ _ _ _ _).1 hu).1
    have := (valid_vertex E s d k g hv u).1
    rw [hg, Gf_split_g g f true] at this
    exact le_trans (deg_mono _ _ _ _ Finset.subset_union_right) this
  · apply MM_le
    intro u hu
    have hg := ((mem_C _ _ _ _ _).1 hu).1
    have := (valid_vertex E s d k g hv u).2
    rw [hg, Bool.not_true, Gf_split_g g f false] at this
    exact le_trans (non_mono _ _ _ _ Finset.subset_union_left) this
  · apply MM_le
    intro u hu
    have hg := ((mem_C _ _ _ _ _).1 hu).1
    have := (valid_vertex E s d k g hv u).2
    rw [hg, Bool.not_false, Gf_split_g g f true] at this
    exact le_trans (non_mono _ _ _ _ Finset.subset_union_right) this
  · rw [Gf_split_g g f false, Finset.card_union_of_disjoint d3] at hF
    exact hF
  · rw [Gf_split_g g f true, Finset.card_union_of_disjoint d4, Nat.add_comm] at hT
    exact hT


theorem tight_vertex (E : V → V → Bool) (X Y1 Y2 Z1 Z2 : Finset V) (k d : ℕ)
    (hY : Disjoint Y1 Y2) (hZ : Disjoint Z1 Z2)
    (h1 : ∀ u ∈ X, deg E u (Y1 ∪ Y2) ≤ k) (h2 : ∀ u ∈ X, non E u (Z1 ∪ Z2) ≤ d)
    (s1 : NN E X Y2 = k * X.card) (s2 : MM E X Z2 = d * X.card) :
    ∀ u ∈ X, deg E u Y1 = 0 ∧ deg E u Y2 = k ∧ non E u Z1 = 0 ∧ non E u Z2 = d := by
  have hd : ∀ u ∈ X, deg E u Y2 ≤ k := fun u hu => by
    have := h1 u hu
    rw [deg_union _ _ _ _ hY] at this
    exact P3 _ _ _ this
  have hn : ∀ u ∈ X, non E u Z2 ≤ d := fun u hu => by
    have := h2 u hu
    rw [non_union _ _ _ _ hZ] at this
    exact P3 _ _ _ this
  have ed : ∀ u ∈ X, deg E u Y2 = k := by
    refine (Finset.sum_eq_sum_iff_of_le hd).1 ?_
    unfold NN at s1
    rw [s1, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have en : ∀ u ∈ X, non E u Z2 = d := by
    refine (Finset.sum_eq_sum_iff_of_le hn).1 ?_
    unfold MM at s2
    rw [s2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  intro u hu
  have a1 := h1 u hu
  rw [deg_union _ _ _ _ hY] at a1
  have a2 := h2 u hu
  rw [non_union _ _ _ _ hZ] at a2
  exact ⟨P2 _ _ _ a1 (ed u hu), ed u hu, P2 _ _ _ a2 (en u hu), en u hu⟩

theorem C_neg (g f : V → Bool) (x y : Bool) : C g (fun v => !f v) x y = C g f x (!y) := by
  ext v
  rw [mem_C, mem_C]
  cases f v <;> cases y <;> simp

theorem Gf_neg (f : V → Bool) (x : Bool) : Gf (fun v => !f v) x = Gf f (!x) := by
  ext v
  unfold Gf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases f v <;> cases x <;> simp

theorem Cut_neg (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (f : V → Bool) :
    Cut E (fun v => !f v) = Cut E f := by
  rw [Cut_eq, Cut_eq, Gf_neg, Gf_neg, Bool.not_false, Bool.not_true, NN_comm E hs]

theorem eq_of_cards (g f : V → Bool) (ha : (C g f false true).card = 0)
    (hb : (C g f true false).card = 0) : f = g := by
  funext v
  have h1 := Finset.card_eq_zero.1 ha
  have h2 := Finset.card_eq_zero.1 hb
  cases hg : g v <;> cases hf : f v
  · rfl
  · exfalso
    have : v ∈ C g f false true := (mem_C _ _ _ _ _).2 ⟨hg, hf⟩
    rw [h1] at this
    simp at this
  · exfalso
    have : v ∈ C g f true false := (mem_C _ _ _ _ _).2 ⟨hg, hf⟩
    rw [h2] at this
    simp at this
  · rfl

theorem clause1_gen (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ)
    (g f : V → Bool) (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s) :
    Cut E f + s * ((C g f false true).card + (C g f true false).card) ≤
      Cut E g + (d + k) * ((C g f false true).card + (C g f true false).card) +
        2 * (C g f false true).card * (C g f true false).card := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ineq E hs s d k g f hv hV
  exact arith1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8

theorem max_gen (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ)
    (g f : V → Bool) (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s)
    (hsd : 2 * (d + k) ≤ s) : Cut E f ≤ Cut E g := by
  obtain ⟨-, -, -, -, -, -, -, h7, h8⟩ := ineq E hs s d k g f hv hV
  by_cases hab : (C g f false true).card + (C g f true false).card ≤ s
  · exact arith_max _ _ _ _ _ _ _ hsd hab (clause1_gen E hs s d k g f hv hV)
  · have h := clause1_gen E hs s d k g (fun v => !f v) hv hV
    rw [C_neg, C_neg, Bool.not_true, Bool.not_false, Cut_neg E hs] at h
    exact arith_max _ _ _ _ _ _ _ hsd (P4 _ _ _ _ _ h7 h8 hab) h

def Facts (E : V → V → Bool) (k d : ℕ) (g f : V → Bool) (u : V) : Prop :=
  deg E u (C g f (g u) (f u)) = 0 ∧ deg E u (C g f (g u) (!f u)) = k ∧
    non E u (C g f (!g u) (!f u)) = 0 ∧ non E u (C g f (!g u) (f u)) = d

theorem tie_core (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ)
    (g f : V → Bool) (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s)
    (hsd : 2 * (d + k) ≤ s) (heq : Cut E f = Cut E g)
    (ht : (C g f false true).card + (C g f true false).card ≤ s)
    (h0 : 0 < (C g f false true).card + (C g f true false).card) :
    s = 2 * (d + k) ∧ (C g f false true).card = d + k ∧ (C g f true false).card = d + k ∧
      ∀ u, g u ≠ f u → Facts E k d g f u := by
  obtain ⟨hk, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ineq E hs s d k g f hv hV
  rw [heq] at hk
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := arith_tie _ _ _ _ _ _ _ _ _ _ _ hsd ht h0 h7 h8
    (P5 _ _ _ _ _ _ _ _ _ hk h5 h6) h1 h2 h3 h4
  refine ⟨r1, r2, r3, ?_⟩
  intro u hu
  have dPA : Disjoint (C g f false false) (C g f false true) := C_disj g f _ _ _ _ (by simp)
  have dBQ : Disjoint (C g f true false) (C g f true true) := C_disj g f _ _ _ _ (by simp)
  cases hgu : g u <;> cases hfu : f u
  · exact absurd (hgu.trans hfu.symm) hu
  · have hA : u ∈ C g f false true := (mem_C _ _ _ _ _).2 ⟨hgu, hfu⟩
    have T := tight_vertex E (C g f false true) (C g f false true) (C g f false false)
      (C g f true false) (C g f true true) k d dPA.symm dBQ
      (fun w hw => by
        have := (valid_vertex E s d k g hv w).1
        rw [((mem_C _ _ _ _ _).1 hw).1, Gf_split_g g f false, Finset.union_comm] at this
        exact this)
      (fun w hw => by
        have := (valid_vertex E s d k g hv w).2
        rw [((mem_C _ _ _ _ _).1 hw).1, Bool.not_false, Gf_split_g g f true] at this
        exact this) r4 r7 u hA
    unfold Facts
    rw [hgu, hfu]
    simpa using T
  · have hB : u ∈ C g f true false := (mem_C _ _ _ _ _).2 ⟨hgu, hfu⟩
    have T := tight_vertex E (C g f true false) (C g f true false) (C g f true true)
      (C g f false true) (C g f false false) k d dBQ dPA.symm
      (fun w hw => by
        have := (valid_vertex E s d k g hv w).1
        rw [((mem_C _ _ _ _ _).1 hw).1, Gf_split_g g f true] at this
        exact this)
      (fun w hw => by
        have := (valid_vertex E s d k g hv w).2
        rw [((mem_C _ _ _ _ _).1 hw).1, Bool.not_true, Gf_split_g g f false,
          Finset.union_comm] at this
        exact this) r5 r6 u hB
    unfold Facts
    rw [hgu, hfu]
    simpa using T
  · exact absurd (hgu.trans hfu.symm) hu

theorem facts_neg (E : V → V → Bool) (k d : ℕ) (g f : V → Bool) (u : V)
    (h : Facts E k d g (fun v => !f v) u) : Facts E k d g f u := by
  unfold Facts at h ⊢
  simp only [C_neg, Bool.not_not] at h
  exact h

theorem tie_full (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ)
    (g f : V → Bool) (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s)
    (hsd : 2 * (d + k) ≤ s) (heq : Cut E f = Cut E g) (hne1 : f ≠ g)
    (hne2 : f ≠ fun v => !g v) :
    s = 2 * (d + k) ∧ (∀ x y, (C g f x y).card = d + k) ∧ ∀ u, Facts E k d g f u := by
  obtain ⟨-, -, -, -, -, -, -, h7, h8⟩ := ineq E hs s d k g f hv hV
  have heq' : Cut E (fun v => !f v) = Cut E g := (Cut_neg E hs f).trans heq
  have ha' : (C g (fun v => !f v) false true).card = (C g f false false).card := by
    rw [C_neg, Bool.not_true]
  have hb' : (C g (fun v => !f v) true false).card = (C g f true true).card := by
    rw [C_neg, Bool.not_false]
  have nz : (C g f false true).card + (C g f true false).card ≠ 0 := by
    intro h
    exact hne1 (eq_of_cards g f (P6 _ _ h).1 (P6 _ _ h).2)
  have nz' : (C g f false false).card + (C g f true true).card ≠ 0 := by
    intro h
    apply hne2
    have := eq_of_cards g (fun v => !f v) (by rw [ha']; exact (P6 _ _ h).1)
      (by rw [hb']; exact (P6 _ _ h).2)
    funext v
    have hv := congrFun this v
    rw [← hv, Bool.not_not]
  have fin : s = 2 * (d + k) → (C g f false true).card = d + k →
      (C g f true false).card = d + k → (∀ u, g u ≠ f u → Facts E k d g f u) →
      (∀ u, g u ≠ !f u → Facts E k d g (fun v => !f v) u) →
      s = 2 * (d + k) ∧ (∀ x y, (C g f x y).card = d + k) ∧ ∀ u, Facts E k d g f u := by
    intro r1 r2 r3 F1 F2
    refine ⟨r1, ?_, ?_⟩
    · intro x y
      cases x <;> cases y
      · exact P7 _ _ _ _ _ h7 r2 r1
      · exact r2
      · exact r3
      · exact P7 _ _ _ _ _ h8 r3 r1
    · intro u
      by_cases hu : g u = f u
      · exact facts_neg E k d g f u (F2 u (by simp [hu]))
      · exact F1 u hu
  by_cases hab : (C g f false true).card + (C g f true false).card ≤ s
  · obtain ⟨r1, r2, r3, F1⟩ := tie_core E hs s d k g f hv hV hsd heq hab (Nat.pos_of_ne_zero nz)
    obtain ⟨-, -, -, F2⟩ := tie_core E hs s d k g (fun v => !f v) hv hV hsd heq'
      (by rw [ha', hb']; exact P8 _ _ _ _ _ _ _ h7 h8 r2 r3 r1)
      (by rw [ha', hb']; exact Nat.pos_of_ne_zero nz')
    exact fin r1 r2 r3 F1 F2
  · obtain ⟨r1, r2, r3, F2⟩ := tie_core E hs s d k g (fun v => !f v) hv hV hsd heq'
      (by rw [ha', hb']; exact P4 _ _ _ _ _ h7 h8 hab)
      (by rw [ha', hb']; exact Nat.pos_of_ne_zero nz')
    rw [ha'] at r2
    rw [hb'] at r3
    have ra : (C g f false true).card = d + k := P9 _ _ _ _ _ h7 r2 r1
    have rb : (C g f true false).card = d + k := P9 _ _ _ _ _ h8 r3 r1
    obtain ⟨-, -, -, F1⟩ := tie_core E hs s d k g f hv hV hsd heq (P10 _ _ _ _ _ ra rb r1)
      (Nat.pos_of_ne_zero nz)
    exact fin r1 ra rb F1 F2

theorem valid_neg (E : V → V → Bool) (s d k : ℕ) (g : V → Bool) (hv : Valid E s d k g)
    (hV : (univ : Finset V).card = 2 * s) : Valid E s d k (fun v => !g v) := by
  obtain ⟨h1, h2⟩ := hv
  refine ⟨?_, fun v => ?_⟩
  · have := card_Gf_true g s hV h1
    unfold Gf at this
    rw [← this]
    congr 1
    ext w
    simp
  · obtain ⟨h3, h4⟩ := h2 v
    constructor
    · calc _ = (univ.filter (fun u => g u = g v ∧ E v u = true)).card := by
            congr 1
            ext w
            simp
        _ ≤ k := h3
    · calc _ = (univ.filter (fun u => g u ≠ g v ∧ E v u = false)).card := by
            congr 1
            ext w
            simp
        _ ≤ d := h4

theorem valid_of_facts (E : V → V → Bool) (s d k : ℕ) (g f : V → Bool)
    (hs2 : s = 2 * (d + k)) (hc : ∀ x y, (C g f x y).card = d + k)
    (F : ∀ u, Facts E k d g f u) : Valid E s d k f := by
  refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · show (Gf f false).card = s
    rw [Gf_split_f g f false, Finset.card_union_of_disjoint (C_disj g f _ _ _ _ (by simp)),
      hc, hc, hs2]
    exact P11 d k
  · rw [← deg_Gf E f v (f v), Gf_split_f g f (f v),
      deg_union _ _ _ _ (C_disj g f _ _ _ _ (by simp))]
    obtain ⟨F1, F2, F3, F4⟩ := F v
    have e4 := deg_add_non E v (C g f (!g v) (f v))
    rw [hc, F4] at e4
    cases hg : g v
    · rw [hg] at F1 e4
      rw [Bool.not_false] at e4
      exact P12 _ _ _ _ F1 e4
    · rw [hg] at F1 e4
      rw [Bool.not_true] at e4
      exact P12b _ _ _ _ F1 e4
  · have : (univ.filter (fun u => f u ≠ f v ∧ E v u = false)).card = non E v (Gf f (!f v)) := by
      rw [non_Gf]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f w <;> cases f v <;> simp
    rw [this, Gf_split_f g f (!f v), non_union _ _ _ _ (C_disj g f _ _ _ _ (by simp))]
    obtain ⟨F1, F2, F3, F4⟩ := F v
    have e2 := deg_add_non E v (C g f (g v) (!f v))
    rw [hc, F2] at e2
    cases hg : g v
    · rw [hg] at e2 F3
      rw [Bool.not_false] at F3
      exact P13 _ _ _ _ e2 F3
    · rw [hg] at e2 F3
      rw [Bool.not_true] at F3
      exact P13b _ _ _ _ e2 F3

theorem valid_iff (E : V → V → Bool) (hs : ∀ u v, E u v = E v u) (s d k : ℕ)
    (g f : V → Bool) (hv : Valid E s d k g) (hV : (univ : Finset V).card = 2 * s)
    (hsd : 2 * (d + k) ≤ s) : (Cut E f = Cut E g ↔ Valid E s d k f) := by
  constructor
  · intro heq
    by_cases h1 : f = g
    · rw [h1]
      exact hv
    by_cases h2 : f = fun v => !g v
    · rw [h2]
      exact valid_neg E s d k g hv hV
    obtain ⟨r1, r2, r3⟩ := tie_full E hs s d k g f hv hV hsd heq h1 h2
    exact valid_of_facts E s d k g f r1 r2 r3
  · intro hf
    exact le_antisymm (max_gen E hs s d k g f hv hV hsd) (max_gen E hs s d k f g hf hV hsd)

theorem allnbr (E : V → V → Bool) (k d : ℕ) (g f : V → Bool) (hk : 0 < k)
    (hc : ∀ x y, (C g f x y).card = d + k) (F : ∀ u, Facts E k d g f u) (u : V) (x y : Bool)
    (hxy : x ≠ g u ∨ y ≠ f u) : ∃ v, g v = x ∧ f v = y ∧ E u v = true := by
  obtain ⟨F1, F2, F3, F4⟩ := F u
  have pos : ∀ Y, 0 < deg E u Y → ∃ v ∈ Y, E u v = true := by
    intro Y h
    unfold deg at h
    obtain ⟨v, hv⟩ := Finset.card_pos.1 h
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2⟩
  have get : ∀ x' y', x' = x → y' = y → (∃ v ∈ C g f x' y', E u v = true) →
      ∃ v, g v = x ∧ f v = y ∧ E u v = true := by
    rintro x' y' rfl rfl ⟨v, hv, he⟩
    exact ⟨v, ((mem_C _ _ _ _ _).1 hv).1, ((mem_C _ _ _ _ _).1 hv).2, he⟩
  by_cases hx : x = g u
  · have hy : y = !f u := by
      rcases hxy with h | h
      · exact absurd hx h
      · revert h
        cases y <;> cases f u <;> simp
    exact get _ _ hx.symm hy.symm (pos _ (by rw [F2]; exact hk))
  · have hx' : x = !g u := by
      revert hx
      cases x <;> cases g u <;> simp
    by_cases hy : y = f u
    · have e := deg_add_non E u (C g f (!g u) (f u))
      rw [hc, F4] at e
      exact get _ _ hx'.symm hy.symm (pos _ (P14 _ _ _ hk e))
    · have hy' : y = !f u := by
        revert hy
        cases y <;> cases f u <;> simp
      obtain ⟨v, hv⟩ := Finset.card_pos.1
        (show 0 < (C g f (!g u) (!f u)).card by rw [hc]; exact P15 _ _ hk)
      refine get _ _ hx'.symm hy'.symm ⟨v, hv, ?_⟩
      unfold non at F3
      have h0 := Finset.card_eq_zero.1 F3
      cases he : E u v
      · exfalso
        have : v ∈ (C g f (!g u) (!f u)).filter (fun w => E u w = false) :=
          Finset.mem_filter.2 ⟨hv, he⟩
        rw [h0] at this
        simp at this
      · rfl

theorem color4 (E : V → V → Bool) (k d : ℕ) (g f : V → Bool) (F : ∀ u, Facts E k d g f u) :
    ∃ c : V → Fin 4, ∀ u v, E u v = true → c u ≠ c v := by
  refine ⟨fun v => cond (g v) (cond (f v) 3 2) (cond (f v) 1 0), ?_⟩
  intro u v he hcv
  obtain ⟨hg, hf⟩ := P16 _ _ _ _ hcv
  obtain ⟨F1, -, -, -⟩ := F u
  unfold deg at F1
  have h0 := Finset.card_eq_zero.1 F1
  have : v ∈ (C g f (g u) (f u)).filter (fun w => E u w = true) :=
    Finset.mem_filter.2 ⟨(mem_C _ _ _ _ _).2 ⟨hg.symm, hf.symm⟩, he⟩
  rw [h0] at this
  simp at this

theorem mono3 (c : V → Fin 3) (S T : V → Prop) (hS : ∃ v, S v) (hT : ∃ v, T v)
    (hST : ∀ v w, S v → T w → c v ≠ c w) :
    (∃ α, ∀ v, S v → c v = α) ∨ (∃ β, ∀ w, T w → c w = β) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨x0, hx0⟩ := hS
  obtain ⟨y0, hy0⟩ := hT
  obtain ⟨x1, hx1, hne1⟩ := h1 (c x0)
  obtain ⟨y1, hy1, hne2⟩ := h2 (c y0)
  exact P17 (c x0) (c x1) (c y0) (c y1) (Ne.symm hne1) (hST x0 y0 hx0 hy0).symm
    (hST x1 y0 hx1 hy0).symm (hST x0 y1 hx0 hy1).symm (hST x1 y1 hx1 hy1).symm (Ne.symm hne2)

theorem finish3 (c : V → Fin 3) (E : V → V → Bool) (g f : V → Bool)
    (hp : ∀ u v, E u v = true → c u ≠ c v)
    (nb : ∀ u x y, (x ≠ g u ∨ y ≠ f u) → ∃ v, g v = x ∧ f v = y ∧ E u v = true)
    (ne : ∀ x y, ∃ v, g v = x ∧ f v = y)
    (x1 y1 x2 y2 x3 y3 x4 y4 : Bool) (α β : Fin 3)
    (hX : ∀ v, g v = x1 → f v = y1 → c v = α) (hY : ∀ v, g v = x2 → f v = y2 → c v = β)
    (d12 : x2 ≠ x1 ∨ y2 ≠ y1) (d31 : x1 ≠ x3 ∨ y1 ≠ y3) (d32 : x2 ≠ x3 ∨ y2 ≠ y3)
    (d34 : x4 ≠ x3 ∨ y4 ≠ y3) (d41 : x1 ≠ x4 ∨ y1 ≠ y4) (d42 : x2 ≠ x4 ∨ y2 ≠ y4) :
    False := by
  obtain ⟨v1, hv1g, hv1f⟩ := ne x1 y1
  obtain ⟨w1, hw1g, hw1f, hE1⟩ := nb v1 x2 y2 (by rw [hv1g, hv1f]; exact d12)
  have hab : α ≠ β := by
    rw [← hX v1 hv1g hv1f, ← hY w1 hw1g hw1f]
    exact hp _ _ hE1
  obtain ⟨x', hx'g, hx'f⟩ := ne x3 y3
  obtain ⟨y', hy'g, hy'f, hE⟩ := nb x' x4 y4 (by rw [hx'g, hx'f]; exact d34)
  obtain ⟨p1, hp1g, hp1f, hE2⟩ := nb x' x1 y1 (by rw [hx'g, hx'f]; exact d31)
  obtain ⟨p2, hp2g, hp2f, hE3⟩ := nb x' x2 y2 (by rw [hx'g, hx'f]; exact d32)
  obtain ⟨p3, hp3g, hp3f, hE4⟩ := nb y' x1 y1 (by rw [hy'g, hy'f]; exact d41)
  obtain ⟨p4, hp4g, hp4f, hE5⟩ := nb y' x2 y2 (by rw [hy'g, hy'f]; exact d42)
  have c1 : c x' ≠ α := by rw [← hX p1 hp1g hp1f]; exact hp _ _ hE2
  have c2 : c x' ≠ β := by rw [← hY p2 hp2g hp2f]; exact hp _ _ hE3
  have c3 : c y' ≠ α := by rw [← hX p3 hp3g hp3f]; exact hp _ _ hE4
  have c4 : c y' ≠ β := by rw [← hY p4 hp4g hp4f]; exact hp _ _ hE5
  exact P17 α β (c x') (c y') hab c1 c2 c3 c4 (hp _ _ hE)

theorem no3 (E : V → V → Bool) (k d : ℕ) (g f : V → Bool) (hk : 0 < k)
    (hc : ∀ x y, (C g f x y).card = d + k) (F : ∀ u, Facts E k d g f u) (c : V → Fin 3)
    (hp : ∀ u v, E u v = true → c u ≠ c v) : False := by
  have nb := allnbr E k d g f hk hc F
  have ne : ∀ x y, ∃ v, g v = x ∧ f v = y := by
    intro x y
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (C g f x y).card by rw [hc]; exact P15 _ _ hk)
    exact ⟨v, ((mem_C _ _ _ _ _).1 hv).1, ((mem_C _ _ _ _ _).1 hv).2⟩
  have comp : ∀ u v, g v = !g u → f v = !f u → E u v = true := by
    intro u v hg hf
    obtain ⟨-, -, F3, -⟩ := F u
    unfold non at F3
    have h0 := Finset.card_eq_zero.1 F3
    cases he : E u v
    · exfalso
      have : v ∈ (C g f (!g u) (!f u)).filter (fun w => E u w = false) :=
        Finset.mem_filter.2 ⟨(mem_C _ _ _ _ _).2 ⟨hg, hf⟩, he⟩
      rw [h0] at this
      simp at this
    · rfl
  have m1 := mono3 c (fun v => g v = false ∧ f v = false) (fun v => g v = true ∧ f v = true)
    (ne _ _) (ne _ _) (fun v w hv hw => hp v w
      (comp v w (by rw [hv.1, hw.1]; rfl) (by rw [hv.2, hw.2]; rfl)))
  have m2 := mono3 c (fun v => g v = false ∧ f v = true) (fun v => g v = true ∧ f v = false)
    (ne _ _) (ne _ _) (fun v w hv hw => hp v w
      (comp v w (by rw [hv.1, hw.1]; rfl) (by rw [hv.2, hw.2]; rfl)))
  rcases m1 with ⟨α, hα⟩ | ⟨α, hα⟩ <;> rcases m2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
  · exact finish3 c E g f hp nb ne false false false true true true true false α β
      (fun v h1 h2 => hα v ⟨h1, h2⟩) (fun v h1 h2 => hβ v ⟨h1, h2⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact finish3 c E g f hp nb ne false false true false true true false true α β
      (fun v h1 h2 => hα v ⟨h1, h2⟩) (fun v h1 h2 => hβ v ⟨h1, h2⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact finish3 c E g f hp nb ne true true false true false false true false α β
      (fun v h1 h2 => hα v ⟨h1, h2⟩) (fun v h1 h2 => hβ v ⟨h1, h2⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact finish3 c E g f hp nb ne true true true false false false false true α β
      (fun v h1 h2 => hα v ⟨h1, h2⟩) (fun v h1 h2 => hβ v ⟨h1, h2⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem idx_card (s : ℕ) (f : Bool × Fin s → Bool) (x y : Bool) :
    (univ.filter (fun i : Fin s => f (x, i) = y)).card = (C Prod.fst f x y).card := by
  apply Finset.card_nbij' (fun i => (x, i)) (fun v => v.2)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    rw [Finset.mem_coe, mem_C]
    exact ⟨rfl, hi.2⟩
  · intro v hv
    rw [Finset.mem_coe, mem_C] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hv.1]
    exact hv.2
  · intro i _
    rfl
  · intro v hv
    rw [Finset.mem_coe, mem_C] at hv
    exact Prod.ext hv.1.symm rfl

end PEqualNP.Outside.L_pcx_699

theorem PEqualNP.Outside.L_pcx_699 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s d k : ℕ, 0 < s → 2*(d+k) ≤ s →
  let V := Bool × Fin s
  ∀ E : V → V → Bool, (∀ v, E v v = false) → (∀ u v, E u v = E v u) →
    let all : Finset V := Finset.univ
    let indices : Finset (Fin s) := Finset.univ
    let shore : V → Bool := Prod.fst
    let valid := fun (f : V → Bool) =>
      (all.filter (fun v => f v = false)).card = s ∧
      ∀ v, (all.filter (fun u => f u = f v ∧ E v u = true)).card ≤ k ∧
        (all.filter (fun u => f u ≠ f v ∧ E v u = false)).card ≤ d
    let cut := fun (f : V → Bool) =>
      ((all.product all).filter (fun e =>
        f e.1 = false ∧ f e.2 = true ∧ E e.1 e.2 = true)).card
    let proper := fun (q : ℕ) (c : V → Fin q) =>
      ∀ u v, E u v = true → c u ≠ c v
    valid shore →
    (∀ f : V → Bool,
      let a := (indices.filter (fun i => f (false,i) = true)).card
      let b := (indices.filter (fun i => f (true,i) = false)).card
      a+b ≤ s → cut f + s*(a+b) ≤ cut shore + (d+k)*(a+b)+2*a*b) ∧
    (∀ f : V → Bool, cut f ≤ cut shore ∧ (cut f = cut shore ↔ valid f)) ∧
    ∀ f : V → Bool, cut f = cut shore → f ≠ shore → f ≠ (fun v => !(shore v)) →
      s = 2*(d+k) ∧
      (∀ u v : Bool, (all.filter (fun x => shore x = u ∧ f x = v)).card = d+k) ∧
      (0 < k → (∃ c : V → Fin 4, proper 4 c) ∧ ¬ ∃ c : V → Fin 3, proper 3 c)) := by
  intro s d k _ hsd V E _ hsym all indices shore valid cut proper hv
  let inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hV : (Finset.univ : Finset (Bool × Fin s)).card = 2 * s := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro f a b _
    have ha : a = (L_pcx_699.C shore f false true).card := L_pcx_699.idx_card s f false true
    have hb : b = (L_pcx_699.C shore f true false).card := L_pcx_699.idx_card s f true false
    rw [ha, hb]
    exact L_pcx_699.clause1_gen E hsym s d k shore f hv hV
  · intro f
    exact ⟨L_pcx_699.max_gen E hsym s d k shore f hv hV hsd,
      L_pcx_699.valid_iff E hsym s d k shore f hv hV hsd⟩
  · intro f heq hne1 hne2
    obtain ⟨r1, r2, r3⟩ := L_pcx_699.tie_full E hsym s d k shore f hv hV hsd heq hne1 hne2
    exact ⟨r1, r2, fun hk => ⟨L_pcx_699.color4 E k d shore f r3,
      fun ⟨c, hc⟩ => L_pcx_699.no3 E k d shore f hk r2 r3 c hc⟩⟩
