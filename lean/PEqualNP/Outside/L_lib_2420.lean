import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2420_aux

def cube3 (n : ℕ) (z : Fin n → ℤ) : Prop := ∀ i, (z i).natAbs ≤ 1

def total3 (n : ℕ) (z : Fin n → ℤ) : ℤ := ∑ i : Fin n, z i

def single3 (n : ℕ) (A : (Fin n → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ), ∀ z, A z ↔
      ∃ H : Fin N → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i, z i = shift i + H (dst i) - H (src i)

def arc3 (k : ℕ) (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) => ((order.symm i).val + 2 * k - start.val) % (2 * k) < k)

def cycArc (n : ℕ) (order : Fin n ≃ Fin n) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n =>
    ((order.symm i).val + n - a.val) % n < (b.val + n - a.val) % n)

def cycLen (n : ℕ) (a b : Fin n) : ℕ := (b.val + n - a.val) % n

lemma mod_sub_add_cancel (n a b : ℕ) (ha : a < n) (hb : b < n) :
    (a + (b + n - a) % n) % n = b := by
  by_cases h : a ≤ b
  · have hm : (b + n - a) % n = b - a := by
      rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · have hm : (b + n - a) % n = b + n - a := Nat.mod_eq_of_lt (by omega)
    rw [hm, show a + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

def rotEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun := fun r => ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun := fun r => ⟨(r.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv := fun r => Fin.ext (by
    dsimp only
    have hr := r.isLt
    by_cases h : r.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show r.val + 1 + n - 1 = r.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have h1 : r.val + 1 = n := by omega
      rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv := fun r => Fin.ext (by
    dsimp only
    have hr := r.isLt
    by_cases h : r.val = 0
    · have h1 : (r.val + n - 1) % n = n - 1 := by rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self, h]
    · have h1 : (r.val + n - 1) % n = r.val - 1 := by
        rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr])

lemma mod_add_sub_cancel (n a t : ℕ) (ha : a < n) (ht : t < n) :
    ((a + t) % n + n - a) % n = t := by
  by_cases h : a + t < n
  · rw [Nat.mod_eq_of_lt h, show a + t + n - a = t + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have h1 : (a + t) % n = a + t - n := by
      have h2 : a + t = a + t - n + n := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + t - n + n - a = t by omega, Nat.mod_eq_of_lt ht]

lemma cycArc_card (n : ℕ) (hn : 0 < n) (order : Fin n ≃ Fin n) (a b : Fin n) :
    (cycArc n order a b).card = cycLen n a b := by
  let L := cycLen n a b
  have hL : L < n := Nat.mod_lt _ hn
  have hbij : (cycArc n order a b).card = (Finset.range L).card := by
    refine Finset.card_bij (fun i _ => ((order.symm i).val + n - a.val) % n) ?_ ?_ ?_
    · intro i hi
      simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i1 _ i2 _ heq
      have h1 : (order.symm i1).val < n := (order.symm i1).isLt
      have h2 : (order.symm i2).val < n := (order.symm i2).isLt
      have ha : a.val < n := a.isLt
      have hval : (order.symm i1).val = (order.symm i2).val := by
        have hm1 : ((order.symm i1).val + n - a.val) % n =
            if a.val ≤ (order.symm i1).val then (order.symm i1).val - a.val else (order.symm i1).val + n - a.val := by
          split_ifs with h
          · rw [show (order.symm i1).val + n - a.val = ((order.symm i1).val - a.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have hm2 : ((order.symm i2).val + n - a.val) % n =
            if a.val ≤ (order.symm i2).val then (order.symm i2).val - a.val else (order.symm i2).val + n - a.val := by
          split_ifs with h
          · rw [show (order.symm i2).val + n - a.val = ((order.symm i2).val - a.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at heq
        split_ifs at heq <;> omega
      exact order.symm.injective (Fin.ext hval)
    · intro t ht
      rw [Finset.mem_range] at ht
      let idx : Fin n := ⟨(a.val + t) % n, Nat.mod_lt _ hn⟩
      refine ⟨order idx, ?_, ?_⟩
      · simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rw [show idx.val = (a.val + t) % n from rfl, mod_add_sub_cancel n a.val t a.isLt (lt_trans ht hL)]
        exact ht
      · simp only [Equiv.symm_apply_apply]
        rw [show idx.val = (a.val + t) % n from rfl, mod_add_sub_cancel n a.val t a.isLt (lt_trans ht hL)]
  rw [hbij, Finset.card_range]

lemma sum_cycArc_eq (n : ℕ) (hn : 0 < n) (order : Fin n ≃ Fin n)
    (P : Fin n → ℤ) (z : Fin n → ℤ)
    (hstep : ∀ r : Fin n, P ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ - P r = z (order r))
    (a b : Fin n) :
    ∑ i ∈ cycArc n order a b, z i = P b - P a := by
  let L := cycLen n a b
  have hL : L < n := Nat.mod_lt _ hn
  have htele : ∀ m ≤ L,
      ∑ t ∈ Finset.range m, z (order ⟨(a.val + t) % n, Nat.mod_lt _ hn⟩) =
        P ⟨(a.val + m) % n, Nat.mod_lt _ hn⟩ - P a := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      have : (⟨a.val % n, Nat.mod_lt _ hn⟩ : Fin n) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [this, sub_self]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hm)]
      have hs := hstep ⟨(a.val + m) % n, Nat.mod_lt _ hn⟩
      have hmod : ((a.val + m) % n + 1) % n = (a.val + (m + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin : (⟨((a.val + m) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(a.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hfin] at hs
      linarith
  have hsum_eq : ∑ i ∈ cycArc n order a b, z i =
      ∑ t ∈ Finset.range L, z (order ⟨(a.val + t) % n, Nat.mod_lt _ hn⟩) := by
    refine Finset.sum_bij (fun i _ => ((order.symm i).val + n - a.val) % n) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i1 _ i2 _ heq
      have h1 : (order.symm i1).val < n := (order.symm i1).isLt
      have h2 : (order.symm i2).val < n := (order.symm i2).isLt
      have ha : a.val < n := a.isLt
      have hm1 : ((order.symm i1).val + n - a.val) % n =
          if a.val ≤ (order.symm i1).val then (order.symm i1).val - a.val else (order.symm i1).val + n - a.val := by
        split_ifs with h
        · rw [show (order.symm i1).val + n - a.val = ((order.symm i1).val - a.val) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hm2 : ((order.symm i2).val + n - a.val) % n =
          if a.val ≤ (order.symm i2).val then (order.symm i2).val - a.val else (order.symm i2).val + n - a.val := by
        split_ifs with h
        · rw [show (order.symm i2).val + n - a.val = ((order.symm i2).val - a.val) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2] at heq
      exact order.symm.injective (Fin.ext (by split_ifs at heq <;> omega))
    · intro t ht
      rw [Finset.mem_range] at ht
      let idx : Fin n := ⟨(a.val + t) % n, Nat.mod_lt _ hn⟩
      refine ⟨order idx, ?_, ?_⟩
      · simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rw [show idx.val = (a.val + t) % n from rfl, mod_add_sub_cancel n a.val t a.isLt (lt_trans ht hL)]
        exact ht
      · simp only [Equiv.symm_apply_apply]
        rw [show idx.val = (a.val + t) % n from rfl, mod_add_sub_cancel n a.val t a.isLt (lt_trans ht hL)]
    · intro i _
      have h1 : (order.symm i).val < n := (order.symm i).isLt
      have ha : a.val < n := a.isLt
      have hback : (a.val + ((order.symm i).val + n - a.val) % n) % n = (order.symm i).val := by
        by_cases h : a.val ≤ (order.symm i).val
        · have hm : ((order.symm i).val + n - a.val) % n = (order.symm i).val - a.val := by
            rw [show (order.symm i).val + n - a.val = ((order.symm i).val - a.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, show a.val + ((order.symm i).val - a.val) = (order.symm i).val by omega, Nat.mod_eq_of_lt h1]
        · have hm : ((order.symm i).val + n - a.val) % n = (order.symm i).val + n - a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hm, show a.val + ((order.symm i).val + n - a.val) = (order.symm i).val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      have hfin : (⟨(a.val + ((order.symm i).val + n - a.val) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = order.symm i :=
        Fin.ext hback
      rw [hfin, Equiv.apply_symm_apply]
  rw [hsum_eq, htele L le_rfl]
  have hb_eq : (⟨(a.val + L) % n, Nat.mod_lt _ hn⟩ : Fin n) = b := by
    apply Fin.ext
    dsimp only [L, cycLen]
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    by_cases h : a.val ≤ b.val
    · have hm : (b.val + n - a.val) % n = b.val - a.val := by
        rw [show b.val + n - a.val = (b.val - a.val) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
    · have hm : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
      rw [hm, show a.val + (b.val + n - a.val) = b.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  rw [hb_eq]

def optMin (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

def optAdd (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

def optLe (a b : Option ℤ) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

lemma optLe_refl (a : Option ℤ) : optLe a a := by
  cases a <;> simp [optLe]

lemma optLe_trans {a b c : Option ℤ} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢; omega

lemma optMin_le_left (a b : Option ℤ) : optLe (optMin a b) a := by
  cases a <;> cases b <;> simp [optMin, optLe]

lemma optMin_le_right (a b : Option ℤ) : optLe (optMin a b) b := by
  cases a <;> cases b <;> simp [optMin, optLe]

lemma le_optMin {x a b : Option ℤ} (h1 : optLe x a) (h2 : optLe x b) : optLe x (optMin a b) := by
  cases x <;> cases a <;> cases b <;> simp [optMin, optLe] at h1 h2 ⊢ <;> omega

lemma optAdd_mono_left {a b c : Option ℤ} (h : optLe a b) : optLe (optAdd a c) (optAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [optAdd, optLe] at h ⊢; omega

def finMin {N : ℕ} (f : Fin N → Option ℤ) : Option ℤ :=
  (List.finRange N).foldl (fun acc v => optMin acc (f v)) none

lemma finMin_le {N : ℕ} (f : Fin N → Option ℤ) (v : Fin N) : optLe (finMin f) (f v) := by
  have hgen : ∀ (L : List (Fin N)) (acc : Option ℤ),
      optLe (L.foldl (fun a w => optMin a (f w)) acc) acc ∧
      ∀ w ∈ L, optLe (L.foldl (fun a u => optMin a (f u)) acc) (f w) := by
    intro L
    induction L with
    | nil => intro acc; exact ⟨optLe_refl _, fun _ h => by simp at h⟩
    | cons x tl ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (optMin acc (f x))
      refine ⟨optLe_trans h1 (optMin_le_left _ _), fun w hw => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | htl
      · exact optLe_trans h1 (optMin_le_right _ _)
      · exact h2 w htl
  exact (hgen (List.finRange N) none).2 v (List.mem_finRange v)

lemma le_finMin {N : ℕ} (f : Fin N → Option ℤ) (x : Option ℤ) (h : ∀ v, optLe x (f v)) :
    optLe x (finMin f) := by
  have hgen : ∀ (L : List (Fin N)) (acc : Option ℤ),
      optLe x acc → (∀ w ∈ L, optLe x (f w)) →
      optLe x (L.foldl (fun a w => optMin a (f w)) acc) := by
    intro L
    induction L with
    | nil => intro acc hacc _; exact hacc
    | cons y tl ih =>
      intro acc hacc hall
      exact ih (optMin acc (f y)) (le_optMin hacc (hall y (by simp)))
        (fun w hw => hall w (by simp [hw]))
  exact hgen (List.finRange N) none (by simp [optLe]) (fun w _ => h w)

lemma finMin_attained {N : ℕ} (f : Fin N → Option ℤ) (d : ℤ) (hd : finMin f = some d) :
    ∃ v : Fin N, f v = some d := by
  have hgen : ∀ (L : List (Fin N)) (acc : Option ℤ) (d : ℤ),
      L.foldl (fun a w => optMin a (f w)) acc = some d →
      acc = some d ∨ ∃ w ∈ L, f w = some d := by
    intro L
    induction L with
    | nil => intro acc d h; exact Or.inl h
    | cons y tl ih =>
      intro acc d h
      rcases ih (optMin acc (f y)) d h with hopt | ⟨w, hw, hfw⟩
      · cases hacc : acc with
        | none =>
          rw [hacc] at hopt
          right; exact ⟨y, by simp, hopt⟩
        | some a =>
          cases hfy : f y with
          | none =>
            rw [hacc, hfy] at hopt
            left; exact hopt
          | some b =>
            rw [hacc, hfy] at hopt
            simp only [optMin, Option.some.injEq] at hopt
            by_cases hle : a ≤ b
            · left; rw [min_eq_left hle] at hopt; rw [hopt]
            · right; rw [min_eq_right (le_of_not_ge hle)] at hopt; exact ⟨y, by simp, by rw [hfy, hopt]⟩
      · right; exact ⟨w, by simp [hw], hfw⟩
  rcases hgen (List.finRange N) none d hd with hnone | ⟨v, _, hfv⟩
  · simp at hnone
  · exact ⟨v, hfv⟩

def spStep {N : ℕ} (w : Fin N → Fin N → Option ℤ) (dist : Fin N → Fin N → Option ℤ) :
    Fin N → Fin N → Option ℤ :=
  fun u v => optMin (dist u v) (finMin (fun x => optAdd (dist u x) (w x v)))

def spDist {N : ℕ} (w : Fin N → Fin N → Option ℤ) : ℕ → Fin N → Fin N → Option ℤ
  | 0, u, v => if u = v then some 0 else none
  | m + 1, u, v => spStep w (spDist w m) u v

lemma spDist_antitone {N : ℕ} (w : Fin N → Fin N → Option ℤ) (m : ℕ) (u v : Fin N) :
    optLe (spDist w (m + 1) u v) (spDist w m u v) :=
  optMin_le_left _ _

lemma spDist_antitone_le {N : ℕ} (w : Fin N → Fin N → Option ℤ) {m1 m2 : ℕ} (h : m1 ≤ m2) (u v : Fin N) :
    optLe (spDist w m2 u v) (spDist w m1 u v) := by
  induction h with
  | refl => exact optLe_refl _
  | step _ ih => exact optLe_trans (spDist_antitone w _ u v) ih

lemma spDist_self_le {N : ℕ} (w : Fin N → Fin N → Option ℤ) (m : ℕ) (u : Fin N) :
    optLe (spDist w m u u) (some 0) := by
  have h0 : spDist w 0 u u = some 0 := by simp [spDist]
  rw [← h0]
  exact spDist_antitone_le w (Nat.zero_le m) u u

lemma spDist_nonneg {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (m : ℕ) (u v : Fin N) :
    optLe (some 0) (spDist w m u v) := by
  induction m generalizing u v with
  | zero =>
    dsimp only [spDist]
    split_ifs <;> simp [optLe]
  | succ m ih =>
    refine le_optMin (ih u v) (le_finMin _ _ fun x => ?_)
    have h1 := ih u x
    cases hd : spDist w m u x with
    | none => simp [optAdd, optLe]
    | some d =>
      rw [hd] at h1
      cases hwx : w x v with
      | none => simp [optAdd, optLe]
      | some c =>
        have hc := hw x v c hwx
        simp only [optAdd, optLe] at h1 ⊢
        omega

lemma spDist_self_eq {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (m : ℕ) (u : Fin N) :
    spDist w m u u = some 0 := by
  have h1 := spDist_self_le w m u
  have h2 := spDist_nonneg w hw m u u
  cases h : spDist w m u u with
  | none => rw [h] at h1; simp [optLe] at h1
  | some d => rw [h] at h1 h2; simp [optLe] at h1 h2; congr; omega

lemma spDist_step_le {N : ℕ} (w : Fin N → Fin N → Option ℤ) (m : ℕ) (u x v : Fin N) :
    optLe (spDist w (m + 1) u v) (optAdd (spDist w m u x) (w x v)) :=
  optLe_trans (optMin_le_right _ _) (finMin_le _ x)

lemma spDist_le_of_pot {N : ℕ} (w : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ)
    (hH : ∀ u v c, w u v = some c → H v - H u ≤ c) (m : ℕ) (u v : Fin N) :
    optLe (some (H v - H u)) (spDist w m u v) := by
  induction m generalizing u v with
  | zero =>
    dsimp only [spDist]
    split_ifs with h
    · subst h; simp [optLe]
    · simp [optLe]
  | succ m ih =>
    refine le_optMin (ih u v) (le_finMin _ _ fun x => ?_)
    have h1 := ih u x
    cases hd : spDist w m u x with
    | none => simp [optAdd, optLe]
    | some d =>
      rw [hd] at h1
      cases hwx : w x v with
      | none => simp [optAdd, optLe]
      | some c =>
        have hc := hH x v c hwx
        simp only [optAdd, optLe] at h1 ⊢
        omega

lemma spDist_walk {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (m : ℕ) (u v : Fin N) (d : ℤ)
    (hd : spDist w m u v = some d) :
    ∃ (len : ℕ) (f : Fin (len + 1) → Fin N),
      len ≤ m ∧ f 0 = u ∧ f ⟨len, Nat.lt_succ_self len⟩ = v ∧
      (∀ i : Fin len, ∃ c, w (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = some c) ∧
      ∃ cs : Fin len → ℤ,
        (∀ i, w (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = some (cs i)) ∧
        (∑ i : Fin len, cs i) = d := by
  induction m generalizing u v d with
  | zero =>
    dsimp only [spDist] at hd
    by_cases h : u = v
    · subst h; simp only [ite_true, Option.some.injEq] at hd; subst hd
      exact ⟨0, fun _ => u, le_rfl, rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    · simp [h] at hd
  | succ m ih =>
    have hcases : spDist w m u v = some d ∨
        ∃ x d0 c, spDist w m u x = some d0 ∧ w x v = some c ∧ d0 + c = d := by
      dsimp only [spDist, spStep] at hd
      cases hm : spDist w m u v with
      | none =>
        rw [hm] at hd
        obtain ⟨x, hx⟩ := finMin_attained _ d hd
        cases hdx : spDist w m u x with
        | none => rw [hdx] at hx; simp [optAdd] at hx
        | some d0 =>
          cases hwx : w x v with
          | none => rw [hdx, hwx] at hx; simp [optAdd] at hx
          | some c =>
            rw [hdx, hwx] at hx; simp only [optAdd, Option.some.injEq] at hx
            exact Or.inr ⟨x, d0, c, hdx, hwx, hx⟩
      | some dm =>
        cases hf : finMin (fun x => optAdd (spDist w m u x) (w x v)) with
        | none =>
          rw [hm, hf] at hd; simp only [optMin, Option.some.injEq] at hd
          exact Or.inl (by rw [hd])
        | some df =>
          rw [hm, hf] at hd; simp only [optMin, Option.some.injEq] at hd
          by_cases hle : dm ≤ df
          · rw [min_eq_left hle] at hd; exact Or.inl (by rw [hd])
          · rw [min_eq_right (le_of_not_ge hle)] at hd
            obtain ⟨x, hx⟩ := finMin_attained _ d (by rw [hf, hd])
            cases hdx : spDist w m u x with
            | none => rw [hdx] at hx; simp [optAdd] at hx
            | some d0 =>
              cases hwx : w x v with
              | none => rw [hdx, hwx] at hx; simp [optAdd] at hx
              | some c =>
                rw [hdx, hwx] at hx; simp only [optAdd, Option.some.injEq] at hx
                exact Or.inr ⟨x, d0, c, hdx, hwx, hx⟩
    rcases hcases with hprev | ⟨x, d0, c, hdx, hwx, hsum⟩
    · obtain ⟨len, f, hlen, hf0, hfv, hex, cs, hcs, hcsum⟩ := ih u v d hprev
      exact ⟨len, f, Nat.le_succ_of_le hlen, hf0, hfv, hex, cs, hcs, hcsum⟩
    · obtain ⟨len, f, hlen, hf0, hfx, _, cs, hcs, hcsum⟩ := ih u x d0 hdx
      let f' : Fin (len + 1 + 1) → Fin N := fun i =>
        if hi : i.val ≤ len then f ⟨i.val, Nat.lt_succ_of_le hi⟩ else v
      let cs' : Fin (len + 1) → ℤ := fun i =>
        if hi : i.val < len then cs ⟨i.val, hi⟩ else c
      refine ⟨len + 1, f', Nat.succ_le_succ hlen, ?_, ?_, ?_, cs', ?_, ?_⟩
      · simp only [f', Fin.val_zero, Nat.zero_le, dite_true]; exact hf0
      · dsimp only [f']; rw [dif_neg (by omega)]
      · intro i
        by_cases hi : i.val < len
        · refine ⟨cs ⟨i.val, hi⟩, ?_⟩
          dsimp only [f']
          rw [dif_pos (le_of_lt hi), dif_pos (Nat.succ_le_of_lt hi)]
          exact hcs ⟨i.val, hi⟩
        · have heq : i.val = len := by omega
          refine ⟨c, ?_⟩
          dsimp only [f']
          rw [dif_pos (by omega), dif_neg (by omega)]
          have : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (len + 1)) = ⟨len, Nat.lt_succ_self len⟩ := Fin.ext heq
          rw [this, hfx]; exact hwx
      · intro i
        by_cases hi : i.val < len
        · dsimp only [f', cs']
          rw [dif_pos (le_of_lt hi), dif_pos (Nat.succ_le_of_lt hi), dif_pos hi]
          exact hcs ⟨i.val, hi⟩
        · have heq : i.val = len := by omega
          dsimp only [f', cs']
          rw [dif_pos (by omega), dif_neg (by omega), dif_neg hi]
          have : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (len + 1)) = ⟨len, Nat.lt_succ_self len⟩ := Fin.ext heq
          rw [this, hfx]; exact hwx
      · rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin len, cs' i.castSucc = ∑ i : Fin len, cs i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [cs', Fin.val_castSucc, i.isLt, dite_true]
        have h2 : cs' (Fin.last len) = c := by
          dsimp only [cs']; rw [dif_neg (by simp)]
        rw [h1, h2, hcsum, hsum]

lemma spDist_le_walk {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (len : ℕ) (f : Fin (len + 1) → Fin N) (cs : Fin len → ℤ)
    (hcs : ∀ i : Fin len, w (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = some (cs i)) :
    optLe (spDist w len (f 0) (f ⟨len, Nat.lt_succ_self len⟩)) (some (∑ i : Fin len, cs i)) := by
  induction len with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact spDist_self_le w 0 (f 0)
  | succ len ih =>
    let f0 : Fin (len + 1) → Fin N := fun i => f ⟨i.val, by omega⟩
    let cs0 : Fin len → ℤ := fun i => cs ⟨i.val, by omega⟩
    have hih := ih f0 cs0 (fun i => hcs ⟨i.val, by omega⟩)
    have hlast := hcs ⟨len, Nat.lt_succ_self len⟩
    have hstep := spDist_step_le w len (f 0) (f ⟨len, by omega⟩) (f ⟨len + 1, Nat.lt_succ_self _⟩)
    have hmono : optLe (optAdd (spDist w len (f 0) (f ⟨len, by omega⟩)) (w (f ⟨len, by omega⟩) (f ⟨len + 1, Nat.lt_succ_self _⟩)))
        (optAdd (some (∑ i : Fin len, cs0 i)) (some (cs ⟨len, Nat.lt_succ_self len⟩))) := by
      rw [hlast]
      exact optAdd_mono_left hih
    have hsum : ∑ i : Fin (len + 1), cs i = (∑ i : Fin len, cs0 i) + cs ⟨len, Nat.lt_succ_self len⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [hsum]
    exact optLe_trans hstep hmono

lemma spDist_stable {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (u v : Fin N) :
    spDist w (N + 1) u v = spDist w N u v := by
  have h1 := spDist_antitone w N u v
  have h2 : optLe (spDist w N u v) (spDist w (N + 1) u v) := by
    cases hd : spDist w (N + 1) u v with
    | none => simp [optLe]
    | some d =>
      obtain ⟨len, f, hlen, hf0, hfv, _, cs, hcs, hcsum⟩ := spDist_walk w hw (N + 1) u v d hd
      by_cases hleN : len ≤ N
      · have hw1 := spDist_le_walk w len f cs hcs
        rw [hf0, hfv, hcsum] at hw1
        exact optLe_trans (spDist_antitone_le w hleN u v) hw1
      · have hlen_eq : len = N + 1 := by omega
        subst hlen_eq
        have hnotinj : ¬Function.Injective f := by
          intro hinj
          have hcard := Fintype.card_le_of_injective f hinj
          simp at hcard
        unfold Function.Injective at hnotinj
        push_neg at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        have hlt_or : a.val < b.val ∨ b.val < a.val := by
          have : a.val ≠ b.val := fun h => hne (Fin.ext h)
          omega
        obtain ⟨p, q, hpq_lt, hpq_eq⟩ : ∃ p q : Fin (N + 2), p.val < q.val ∧ f p = f q := by
          rcases hlt_or with h | h
          · exact ⟨a, b, h, hab⟩
          · exact ⟨b, a, h, hab.symm⟩
        let len' := (N + 1) - (q.val - p.val)
        have hlen'_le : len' ≤ N := by dsimp only [len']; omega
        let f' : Fin (len' + 1) → Fin N := fun i =>
          if hi : i.val ≤ p.val then f ⟨i.val, by omega⟩ else f ⟨i.val + (q.val - p.val), by dsimp only [len'] at *; omega⟩
        let cs' : Fin len' → ℤ := fun i =>
          if hi : i.val < p.val then cs ⟨i.val, by omega⟩ else cs ⟨i.val + (q.val - p.val), by dsimp only [len'] at *; omega⟩
        have hf'0 : f' 0 = u := by
          simp only [f', Fin.val_zero, Nat.zero_le, dite_true]; exact hf0
        have hf'v : f' ⟨len', Nat.lt_succ_self len'⟩ = v := by
          dsimp only [f']
          by_cases h : len' ≤ p.val
          · have hq : q.val = N + 1 := by dsimp only [len'] at h; omega
            have hp : p.val = len' := by dsimp only [len'] at h; omega
            rw [dif_pos h]
            have h1 : (⟨len', by omega⟩ : Fin (N + 2)) = p := Fin.ext hp.symm
            have h2 : q = ⟨N + 1, Nat.lt_succ_self _⟩ := Fin.ext hq
            rw [h1, hpq_eq, h2]; exact hfv
          · rw [dif_neg h]
            have : (⟨len' + (q.val - p.val), by dsimp only [len'] at *; omega⟩ : Fin (N + 2)) = ⟨N + 1, Nat.lt_succ_self _⟩ :=
              Fin.ext (by dsimp only [len']; omega)
            rw [this]; exact hfv
        have hcs' : ∀ i : Fin len', w (f' ⟨i.val, by omega⟩) (f' ⟨i.val + 1, by omega⟩) = some (cs' i) := by
          intro i
          have hilt : i.val < len' := i.isLt
          have hqlt : q.val < N + 2 := q.isLt
          dsimp only [f', cs']
          by_cases h1 : i.val < p.val
          · rw [dif_pos (le_of_lt h1), dif_pos (Nat.succ_le_of_lt h1), dif_pos h1]
            exact hcs ⟨i.val, by omega⟩
          · by_cases h2 : i.val = p.val
            · rw [dif_pos (le_of_eq h2), dif_neg (by omega), dif_neg h1]
              have hp1 : (⟨i.val, by omega⟩ : Fin (N + 2)) = p := Fin.ext h2
              have hq1 : (⟨i.val + 1 + (q.val - p.val), by dsimp only [len'] at hilt ⊢; omega⟩ : Fin (N + 2)) = ⟨q.val + 1, by dsimp only [len'] at hilt; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hq0 : (⟨i.val + (q.val - p.val), by dsimp only [len'] at hilt ⊢; omega⟩ : Fin (N + 1)) = ⟨q.val, by dsimp only [len'] at hilt; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hp1, hpq_eq, hq1, hq0]
              exact hcs ⟨q.val, by dsimp only [len'] at hilt; omega⟩
            · rw [dif_neg (by omega), dif_neg (by omega), dif_neg h1]
              have : i.val + 1 + (q.val - p.val) = i.val + (q.val - p.val) + 1 := by omega
              have hq1 : (⟨i.val + 1 + (q.val - p.val), by dsimp only [len'] at hilt ⊢; omega⟩ : Fin (N + 2)) =
                  ⟨(i.val + (q.val - p.val)) + 1, by dsimp only [len'] at hilt ⊢; omega⟩ := Fin.ext this
              rw [hq1]
              exact hcs ⟨i.val + (q.val - p.val), by dsimp only [len'] at hilt ⊢; omega⟩
        have hsum_le : ∑ i : Fin len', cs' i ≤ ∑ i : Fin (N + 1), cs i := by
          let emb : Fin len' → Fin (N + 1) := fun i =>
            if hi : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + (q.val - p.val), by dsimp only [len'] at *; omega⟩
          have hemb_inj : Function.Injective emb := by
            intro i1 i2 heq
            have hval := congrArg Fin.val heq
            dsimp only [emb] at hval
            split_ifs at hval with h1 h2 h2
            · exact Fin.ext hval
            · dsimp only at hval; omega
            · dsimp only at hval; omega
            · dsimp only at hval; exact Fin.ext (by omega)
          have h1 : ∑ i : Fin len', cs' i = ∑ i ∈ Finset.univ.image emb, cs i := by
            rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [cs', emb]; split_ifs <;> rfl
          rw [h1]
          refine Finset.sum_le_univ_sum_of_nonneg fun i => hw _ _ _ (hcs i)
        have hwk := spDist_le_walk w len' f' cs' hcs'
        rw [hf'0, hf'v] at hwk
        exact optLe_trans (spDist_antitone_le w hlen'_le u v)
          (optLe_trans hwk (by rw [← hcsum]; exact hsum_le))
  cases ha : spDist w (N + 1) u v with
  | none =>
    cases hb : spDist w N u v with
    | none => rfl
    | some b => rw [ha, hb] at h1; simp [optLe] at h1
  | some a =>
    cases hb : spDist w N u v with
    | none => rw [ha, hb] at h2; simp [optLe] at h2
    | some b => rw [ha, hb] at h1 h2; simp [optLe] at h1 h2; congr; omega

lemma spDist_tri {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (u x v : Fin N) :
    optLe (spDist w N u v) (optAdd (spDist w N u x) (w x v)) := by
  rw [← spDist_stable w hw u v]
  exact spDist_step_le w N u x v

lemma spDist_tri_dist {N : ℕ} (w : Fin N → Fin N → Option ℤ)
    (hw : ∀ u v c, w u v = some c → 0 ≤ c) (u x v : Fin N) :
    optLe (spDist w N u v) (optAdd (spDist w N u x) (spDist w N x v)) := by
  cases h1 : spDist w N u x with
  | none => simp [optAdd, optLe]
  | some d1 =>
    cases h2 : spDist w N x v with
    | none => simp [optAdd, optLe]
    | some d2 =>
      obtain ⟨l1, f1, _, h10, h1x, _, c1, hc1, hs1⟩ := spDist_walk w hw N u x d1 h1
      obtain ⟨l2, f2, _, h2x, h2v, _, c2, hc2, hs2⟩ := spDist_walk w hw N x v d2 h2
      let f : Fin (l1 + l2 + 1) → Fin N := fun i =>
        if hi : i.val ≤ l1 then f1 ⟨i.val, Nat.lt_succ_of_le hi⟩ else f2 ⟨i.val - l1, by omega⟩
      let cs : Fin (l1 + l2) → ℤ := fun i =>
        if hi : i.val < l1 then c1 ⟨i.val, hi⟩ else c2 ⟨i.val - l1, by omega⟩
      have hcs : ∀ i : Fin (l1 + l2), w (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = some (cs i) := by
        intro i
        have hilt := i.isLt
        dsimp only [f, cs]
        by_cases hlt : i.val < l1
        · rw [dif_pos (le_of_lt hlt), dif_pos (Nat.succ_le_of_lt hlt), dif_pos hlt]; exact hc1 ⟨i.val, hlt⟩
        · by_cases heq : i.val = l1
          · rw [dif_pos (le_of_eq heq), dif_neg (by omega), dif_neg hlt]
            have hf1' : (⟨i.val, Nat.lt_succ_of_le (le_of_eq heq)⟩ : Fin (l1 + 1)) = ⟨l1, Nat.lt_succ_self l1⟩ := Fin.ext heq
            have hf2' : (⟨i.val + 1 - l1, by omega⟩ : Fin (l2 + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hc2' : (⟨i.val - l1, by omega⟩ : Fin l2) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hf1', h1x, ← h2x, hf2', hc2']
            exact hc2 ⟨0, by omega⟩
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg hlt]
            have hsub : i.val + 1 - l1 = (i.val - l1) + 1 := by omega
            have hf2' : (⟨i.val + 1 - l1, by omega⟩ : Fin (l2 + 1)) = ⟨(i.val - l1) + 1, by omega⟩ := Fin.ext hsub
            rw [hf2']
            exact hc2 ⟨i.val - l1, by omega⟩
      have hf0 : f 0 = u := by simp only [f, Fin.val_zero, Nat.zero_le, dite_true]; exact h10
      have hfv : f ⟨l1 + l2, Nat.lt_succ_self _⟩ = v := by
        dsimp only [f]
        by_cases hl2 : l2 = 0
        · subst hl2; rw [dif_pos (by omega)]
          have : (⟨l1 + 0, by omega⟩ : Fin (l1 + 1)) = ⟨l1, Nat.lt_succ_self l1⟩ := Fin.ext (by dsimp only; omega)
          rw [this, h1x, ← h2x]; exact h2v
        · rw [dif_neg (by omega)]
          have : (⟨l1 + l2 - l1, by omega⟩ : Fin (l2 + 1)) = ⟨l2, Nat.lt_succ_self l2⟩ := Fin.ext (by dsimp only; omega)
          rw [this]; exact h2v
      have hsum : ∑ i : Fin (l1 + l2), cs i = d1 + d2 := by
        rw [← hs1, ← hs2]
        have hsplit : ∑ i : Fin (l1 + l2), cs i =
            (∑ i : Fin l1, cs ⟨i.val, by omega⟩) + (∑ i : Fin l2, cs ⟨l1 + i.val, by omega⟩) := by
          exact Fin.sum_univ_add cs
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [cs]; rw [dif_pos i.isLt]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hilt2 := i.isLt
          dsimp only [cs]; rw [dif_neg (by omega)]
          congr 1; ext; simp
      have hwk := spDist_le_walk w (l1 + l2) f cs hcs
      rw [hf0, hfv, hsum] at hwk
      have hstab : ∀ m y, spDist w (N + m) u y = spDist w N u y := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ihm =>
          intro y
          have hstep_eq : spDist w (N + m + 1) u y = spStep w (spDist w (N + m)) u y := rfl
          have hfun : spDist w (N + m) u = spDist w N u := funext ihm
          have hstepN : spStep w (spDist w (N + m)) u y = spStep w (spDist w N) u y := by
            dsimp only [spStep]; rw [ihm]
            congr 1; congr 1; funext z; rw [ihm z]
          rw [show N + (m + 1) = N + m + 1 by omega, hstep_eq, hstepN]
          exact spDist_stable w hw u y
      have hle_big : optLe (spDist w N u v) (spDist w (l1 + l2) u v) := by
        by_cases h : l1 + l2 ≤ N
        · exact spDist_antitone_le w h u v
        · have : l1 + l2 = N + (l1 + l2 - N) := by omega
          rw [this, hstab]
          exact optLe_refl _
      exact optLe_trans hle_big hwk

open Classical in
lemma single_cyclic_order (n : ℕ) (hn : 2 ≤ n) (A : (Fin n → ℤ) → Prop)
    (hsingle : single3 n A)
    (htot : ∀ z, cube3 n z → A z → total3 n z = 0)
    (hzero : A 0)
    (hdip : ∀ u v : Fin n, u ≠ v → A (fun i => if i = u then 1 else if i = v then -1 else 0)) :
    ∃ (order : Fin n ≃ Fin n) (D : Fin n → Fin n → ℤ),
      (∀ z, cube3 n z → total3 n z = 0 →
        (A z ↔ ∀ a b : Fin n, ∑ i ∈ cycArc n order a b, z i ≤ D a b)) := by
  obtain ⟨N, bound, src, dst, shift, hA⟩ := hsingle
  obtain ⟨H0, hH0b, hH0z⟩ := (hA 0).mp hzero
  have hshift : ∀ i, shift i = H0 (src i) - H0 (dst i) := by
    intro i; have := hH0z i; simp at this; linarith
  let w0 : Fin N → Fin N → Option ℤ := fun u v =>
    match bound u v with
    | none => none
    | some c => some (c - (H0 v - H0 u))
  let wBox : Fin N → Fin N → Option ℤ := fun u v =>
    if (∃ i : Fin n, (src i = u ∧ dst i = v) ∨ (dst i = u ∧ src i = v)) then some 1 else none
  let w : Fin N → Fin N → Option ℤ := fun u v => optMin (w0 u v) (wBox u v)
  have hw_nonneg : ∀ u v c, w u v = some c → 0 ≤ c := by
    intro u v c hc
    have h1 : optLe (w u v) (w0 u v) := optMin_le_left _ _
    have h2 : optLe (w u v) (wBox u v) := optMin_le_right _ _
    dsimp only [w] at hc
    cases hw0 : w0 u v with
    | none =>
      rw [hw0] at hc
      dsimp only [wBox] at hc
      split_ifs at hc
      · simp only [optMin, Option.some.injEq] at hc; omega
      · simp [optMin] at hc
    | some c0 =>
      have hc0 : 0 ≤ c0 := by
        dsimp only [w0] at hw0
        cases hbu : bound u v with
        | none => rw [hbu] at hw0; simp at hw0
        | some cb =>
          rw [hbu] at hw0; simp only [Option.some.injEq] at hw0
          have := hH0b u v cb hbu; omega
      cases hwb : wBox u v with
      | none =>
        rw [hw0, hwb] at hc; simp only [optMin, Option.some.injEq] at hc; omega
      | some cb =>
        have hcb : 0 ≤ cb := by
          dsimp only [wBox] at hwb
          by_cases hex : ∃ i : Fin n, (src i = u ∧ dst i = v) ∨ (dst i = u ∧ src i = v)
          · rw [if_pos hex] at hwb; simp only [Option.some.injEq] at hwb; omega
          · rw [if_neg hex] at hwb; simp at hwb
        rw [hw0, hwb] at hc; simp only [optMin, Option.some.injEq] at hc
        linarith [min_le_left c0 cb, min_le_right c0 cb, le_min hc0 hcb]
  have hcube_A_iff : ∀ z, (cube3 n z ∧ A z) ↔
      ∃ H : Fin N → ℤ, (∀ u v c, w u v = some c → H v - H u ≤ c) ∧
        ∀ i, z i = H (dst i) - H (src i) := by
    intro z
    constructor
    · rintro ⟨hc, hz⟩
      obtain ⟨H, hHb, hHz⟩ := (hA z).mp hz
      refine ⟨fun u => H u - H0 u, ?_, ?_⟩
      · intro u v c hc_eq
        dsimp only [w] at hc_eq
        have h0_ok : ∀ c0, w0 u v = some c0 → (H v - H0 v) - (H u - H0 u) ≤ c0 := by
          intro c0 hc0
          dsimp only [w0] at hc0
          cases hbu : bound u v with
          | none => rw [hbu] at hc0; simp at hc0
          | some cb =>
            rw [hbu] at hc0; simp only [Option.some.injEq] at hc0
            have := hHb u v cb hbu; omega
        have hb_ok : ∀ cb, wBox u v = some cb → (H v - H0 v) - (H u - H0 u) ≤ cb := by
          intro cb hcb
          dsimp only [wBox] at hcb
          by_cases hex : ∃ i : Fin n, (src i = u ∧ dst i = v) ∨ (dst i = u ∧ src i = v)
          · rw [if_pos hex] at hcb; simp only [Option.some.injEq] at hcb
            rcases hex with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have hi := hHz i; have hs := hshift i; have hci := hc i; omega
            · have hi := hHz i; have hs := hshift i; have hci := hc i; omega
          · rw [if_neg hex] at hcb; simp at hcb
        cases hw0 : w0 u v with
        | none =>
          rw [hw0] at hc_eq; exact hb_ok c hc_eq
        | some c0 =>
          cases hwb : wBox u v with
          | none => rw [hw0, hwb] at hc_eq; simp only [optMin, Option.some.injEq] at hc_eq; exact h0_ok c (by rw [hw0, hc_eq])
          | some cb =>
            rw [hw0, hwb] at hc_eq; simp only [optMin, Option.some.injEq] at hc_eq
            have h1 := h0_ok c0 hw0
            have h2 := hb_ok cb hwb
            rw [← hc_eq]; exact le_min h1 h2
      · intro i
        dsimp only
        have hi := hHz i; have hs := hshift i; omega
    · rintro ⟨H, hHw, hHz⟩
      have hcube : cube3 n z := by
        intro i
        have h1 : optLe (w (src i) (dst i)) (some 1) := by
          refine optLe_trans (optMin_le_right _ _) ?_
          dsimp only [wBox]; rw [if_pos ⟨i, Or.inl ⟨rfl, rfl⟩⟩]; exact optLe_refl _
        have h2 : optLe (w (dst i) (src i)) (some 1) := by
          refine optLe_trans (optMin_le_right _ _) ?_
          dsimp only [wBox]; rw [if_pos ⟨i, Or.inr ⟨rfl, rfl⟩⟩]; exact optLe_refl _
        cases ha : w (src i) (dst i) with
        | none => rw [ha] at h1; simp [optLe] at h1
        | some ca =>
          cases hb : w (dst i) (src i) with
          | none => rw [hb] at h2; simp [optLe] at h2
          | some cb =>
            rw [ha] at h1; rw [hb] at h2; simp [optLe] at h1 h2
            have ha' := hHw _ _ ca ha
            have hb' := hHw _ _ cb hb
            have hi := hHz i
            omega
      refine ⟨hcube, (hA z).mpr ⟨fun u => H u + H0 u, ?_, ?_⟩⟩
      · intro u v c hbu
        have h0 : w0 u v = some (c - (H0 v - H0 u)) := by dsimp only [w0]; rw [hbu]
        have hle : optLe (w u v) (w0 u v) := optMin_le_left _ _
        cases hwv : w u v with
        | none => rw [hwv, h0] at hle; simp [optLe] at hle
        | some cw =>
          rw [hwv, h0] at hle; simp [optLe] at hle
          have := hHw u v cw hwv; dsimp only; omega
      · intro i
        dsimp only
        have hi := hHz i; have hs := hshift i; omega
  let dist : Fin N → Fin N → Option ℤ := spDist w N
  let le0 (u v : Fin N) : Prop := dist u v = some 0
  have hle0_refl : ∀ u, le0 u u := fun u => spDist_self_eq w hw_nonneg N u
  have hle0_trans : ∀ u v x, le0 u v → le0 v x → le0 u x := by
    intro u v x h1 h2
    have ht := spDist_tri_dist w hw_nonneg u v x
    have hnn := spDist_nonneg w hw_nonneg N u x
    dsimp only [le0, dist] at h1 h2 ⊢
    rw [h1, h2] at ht
    cases h : spDist w N u x with
    | none => rw [h] at ht; simp [optAdd, optLe] at ht
    | some d => rw [h] at ht hnn; simp [optAdd, optLe] at ht hnn; congr; omega
  have hzero_pot : ∀ (U : Finset (Fin N)),
      (∀ u v, w u v = some 0 → v ∈ U → u ∈ U) →
      (Finset.univ.filter (fun i : Fin n => dst i ∈ U)).card =
      (Finset.univ.filter (fun i : Fin n => src i ∈ U)).card := by
    intro U hU
    let H : Fin N → ℤ := fun v => if v ∈ U then 1 else 0
    have hHw : ∀ u v c, w u v = some c → H v - H u ≤ c := by
      intro u v c hwc
      have hc0 := hw_nonneg u v c hwc
      dsimp only [H]
      split_ifs with hv hu
      · omega
      · by_cases hc : c = 0
        · subst hc; exact absurd (hU u v hwc hv) hu
        · omega
      · omega
      · omega
    obtain ⟨hc, hAz⟩ := (hcube_A_iff (fun i => H (dst i) - H (src i))).mpr ⟨H, hHw, fun _ => rfl⟩
    have h0 := htot _ hc hAz
    dsimp only [total3] at h0
    rw [Finset.sum_sub_distrib] at h0
    have h1 : ∑ i : Fin n, H (dst i) = ((Finset.univ.filter (fun i : Fin n => dst i ∈ U)).card : ℤ) := by
      dsimp only [H]; simp [Finset.sum_boole]
    have h2 : ∑ i : Fin n, H (src i) = ((Finset.univ.filter (fun i : Fin n => src i ∈ U)).card : ℤ) := by
      dsimp only [H]; simp [Finset.sum_boole]
    rw [h1, h2] at h0
    omega
  let scc (u : Fin N) : Finset (Fin N) := Finset.univ.filter (fun v => le0 u v ∧ le0 v u)
  have hscc_eq_iff : ∀ u v, scc u = scc v ↔ le0 u v ∧ le0 v u := by
    intro u v
    constructor
    · intro h
      have hu : u ∈ scc v := by rw [← h]; simp [scc, hle0_refl]
      simp only [scc, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨hu.2, hu.1⟩
    · rintro ⟨h1, h2⟩
      ext x
      simp only [scc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, b⟩ => ⟨hle0_trans _ _ _ h2 a, hle0_trans _ _ _ b h1⟩,
             fun ⟨a, b⟩ => ⟨hle0_trans _ _ _ h1 a, hle0_trans _ _ _ b h2⟩⟩
  have hscc_bal : ∀ u : Fin N,
      (Finset.univ.filter (fun i : Fin n => dst i ∈ scc u)).card =
      (Finset.univ.filter (fun i : Fin n => src i ∈ scc u)).card := by
    intro u
    let U1 : Finset (Fin N) := Finset.univ.filter (fun v => le0 v u)
    let U2 : Finset (Fin N) := Finset.univ.filter (fun v => le0 v u ∧ ¬le0 u v)
    have hcl1 : ∀ x y, w x y = some 0 → y ∈ U1 → x ∈ U1 := by
      intro x y hxy hy
      simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hstep : le0 x y := by
        have h1 := spDist_tri w hw_nonneg x x y
        rw [spDist_self_eq w hw_nonneg N x, hxy] at h1
        have hnn := spDist_nonneg w hw_nonneg N x y
        cases hd : spDist w N x y with
        | none => rw [hd] at h1; simp [optAdd, optLe] at h1
        | some d => rw [hd] at h1 hnn; simp [optAdd, optLe] at h1 hnn; dsimp only [le0, dist]; rw [hd]; congr; omega
      exact hle0_trans x y u hstep hy
    have hcl2 : ∀ x y, w x y = some 0 → y ∈ U2 → x ∈ U2 := by
      intro x y hxy hy
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hstep : le0 x y := by
        have h1 := spDist_tri w hw_nonneg x x y
        rw [spDist_self_eq w hw_nonneg N x, hxy] at h1
        have hnn := spDist_nonneg w hw_nonneg N x y
        cases hd : spDist w N x y with
        | none => rw [hd] at h1; simp [optAdd, optLe] at h1
        | some d => rw [hd] at h1 hnn; simp [optAdd, optLe] at h1 hnn; dsimp only [le0, dist]; rw [hd]; congr; omega
      exact ⟨hle0_trans x y u hstep hy.1, fun hux => hy.2 (hle0_trans u x y hux hstep)⟩
    have hb1 := hzero_pot U1 hcl1
    have hb2 := hzero_pot U2 hcl2
    have hpart : ∀ f : Fin n → Fin N,
        (Finset.univ.filter (fun i : Fin n => f i ∈ U1)).card =
        (Finset.univ.filter (fun i : Fin n => f i ∈ U2)).card +
        (Finset.univ.filter (fun i : Fin n => f i ∈ scc u)).card := by
      intro f
      have hunion : Finset.univ.filter (fun i : Fin n => f i ∈ U1) =
          Finset.univ.filter (fun i : Fin n => f i ∈ U2) ∪
          Finset.univ.filter (fun i : Fin n => f i ∈ scc u) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, U1, U2, scc]
        tauto
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => f i ∈ U2))
          (Finset.univ.filter (fun i : Fin n => f i ∈ scc u)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U2, scc] at h1 h2
        exact h1.2 h2.1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hd1 := hpart dst
    have hs1 := hpart src
    omega
  have hH_const_scc : ∀ (H : Fin N → ℤ), (∀ u v c, w u v = some c → H v - H u ≤ c) →
      ∀ u v, scc u = scc v → H u = H v := by
    intro H hH u v hEq
    obtain ⟨h1, h2⟩ := (hscc_eq_iff u v).mp hEq
    have ha := spDist_le_of_pot w H hH N u v
    have hb := spDist_le_of_pot w H hH N v u
    dsimp only [le0, dist] at h1 h2
    rw [h1] at ha; rw [h2] at hb
    simp [optLe] at ha hb
    omega
  have hno_proper_cycle : ∀ (M : Finset (Fin n)), M.Nonempty → M ≠ Finset.univ →
      ¬(∀ H : Fin N → ℤ, (∀ u v c, w u v = some c → H v - H u ≤ c) →
        ∑ i ∈ M, (H (dst i) - H (src i)) = 0) := by
    intro M hMne hMproper hzeroM
    obtain ⟨u, huM⟩ := hMne
    have hcomp : (Finset.univ \ M).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hMproper
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this; exact Finset.notMem_empty x this
    obtain ⟨v, hv⟩ := hcomp
    have hvM : v ∉ M := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := fun h => hvM (h ▸ huM)
    have hdipA := hdip u v huv
    have hdipC : cube3 n (fun i => if i = u then 1 else if i = v then -1 else 0) := by
      intro i; dsimp only; split_ifs <;> simp
    obtain ⟨H, hHw, hHz⟩ := (hcube_A_iff _).mp ⟨hdipC, hdipA⟩
    have hsum0 := hzeroM H hHw
    have hsum1 : ∑ i ∈ M, (H (dst i) - H (src i)) = 1 := by
      have h1 : ∀ i ∈ M, H (dst i) - H (src i) = if i = u then 1 else 0 := by
        intro i hi
        rw [← hHz i]
        by_cases hiu : i = u
        · simp [hiu]
        · have hiv : i ≠ v := fun h => hvM (h ▸ hi)
          simp [hiu, hiv]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' M u, if_pos huM]
    omega
  have hsrc_ne_dst : ∀ i : Fin n, scc (src i) ≠ scc (dst i) := by
    intro i heq
    apply hno_proper_cycle {i} (Finset.singleton_nonempty i)
    · intro hfull
      have hcard := congrArg Finset.card hfull
      simp at hcard; omega
    · intro H hH
      simp only [Finset.sum_singleton]
      have := hH_const_scc H hH (src i) (dst i) heq
      omega
  have hex_next : ∀ i : Fin n, ∃ j : Fin n, scc (src j) = scc (dst i) := by
    intro i
    have hbal := hscc_bal (dst i)
    have hpos : 0 < (Finset.univ.filter (fun k : Fin n => dst k ∈ scc (dst i))).card :=
      Finset.card_pos.mpr ⟨i, by simp [scc, hle0_refl]⟩
    rw [hbal] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j, (hscc_eq_iff (src j) (dst i)).mpr ?_⟩
    simp only [scc, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨hj.2, hj.1⟩
  let nxt : Fin n → Fin n := fun i => (hex_next i).choose
  have hnxt : ∀ i : Fin n, scc (src (nxt i)) = scc (dst i) := fun i => (hex_next i).choose_spec
  let walk : ℕ → Fin n := fun m => Nat.rec (⟨0, by omega⟩ : Fin n) (fun _ cur => nxt cur) m
  have hwalk_succ : ∀ m, walk (m + 1) = nxt (walk m) := fun _ => rfl
  have hwalk_repeat : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ scc (src (walk a)) = scc (src (walk b)) := by
    by_contra hnone
    push_neg at hnone
    have hwalk_inj : Function.Injective (fun t : Fin (n + 1) => walk t.val) := by
      intro t1 t2 heq
      dsimp only at heq
      by_contra hne
      have hlt : t1.val < t2.val ∨ t2.val < t1.val := by
        have : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
        omega
      rcases hlt with h | h
      · exact hnone t1.val t2.val h (Nat.le_of_lt_succ t2.isLt) (by rw [heq])
      · exact hnone t2.val t1.val h (Nat.le_of_lt_succ t1.isLt) (by rw [heq])
    have hcard := Fintype.card_le_of_injective (fun t : Fin (n + 1) => walk t.val) hwalk_inj
    simp at hcard
  have hex_min_cyc : ∃ (a len : ℕ), 0 < len ∧ len ≤ n ∧
      scc (src (walk a)) = scc (src (walk (a + len))) ∧
      ∀ p q : Fin len, p ≠ q → scc (src (walk (a + p.val))) ≠ scc (src (walk (a + q.val))) := by
    let P (len : ℕ) : Prop := 0 < len ∧ ∃ a : ℕ, scc (src (walk a)) = scc (src (walk (a + len)))
    have hexP : ∃ len, P len := by
      obtain ⟨a, b, hab, _, heq⟩ := hwalk_repeat
      exact ⟨b - a, by omega, a, by rw [Nat.add_sub_of_le (le_of_lt hab)]; exact heq⟩
    let len := Nat.find hexP
    obtain ⟨hlen_pos, a, ha_eq⟩ := Nat.find_spec hexP
    have hlen_le : len ≤ n := by
      obtain ⟨a0, b0, hab0, hb0, heq0⟩ := hwalk_repeat
      have h1 : len ≤ b0 - a0 := Nat.find_min' hexP ⟨by omega, a0, by rw [Nat.add_sub_of_le (le_of_lt hab0)]; exact heq0⟩
      omega
    refine ⟨a, len, hlen_pos, hlen_le, ha_eq, ?_⟩
    intro p q hne heq
    have hlt : p.val < q.val ∨ q.val < p.val := by
      have : p.val ≠ q.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt with h | h
    · have hbad : P (q.val - p.val) := ⟨by omega, a + p.val, by
        rw [show a + p.val + (q.val - p.val) = a + q.val by omega]; exact heq⟩
      exact absurd hbad (Nat.find_min hexP (by omega))
    · have hbad : P (p.val - q.val) := ⟨by omega, a + q.val, by
        rw [show a + q.val + (p.val - q.val) = a + p.val by omega]; exact heq.symm⟩
      exact absurd hbad (Nat.find_min hexP (by omega))
  obtain ⟨a0, len, hlen_pos, hlen_le, hcyc_close, hcyc_dist⟩ := hex_min_cyc
  have hwalk_dist : Function.Injective (fun p : Fin len => walk (a0 + p.val)) := by
    intro p q heq
    dsimp only at heq
    by_contra hne
    exact hcyc_dist p q hne (by rw [heq])
  let M : Finset (Fin n) := Finset.univ.image (fun p : Fin len => walk (a0 + p.val))
  have hM_tele : ∀ H : Fin N → ℤ, (∀ u v c, w u v = some c → H v - H u ≤ c) →
      ∑ i ∈ M, (H (dst i) - H (src i)) = 0 := by
    intro H hH
    rw [Finset.sum_image (fun x _ y _ h => hwalk_dist h)]
    have hstep : ∀ m, ∑ t ∈ Finset.range m, (H (dst (walk (a0 + t))) - H (src (walk (a0 + t)))) =
        H (src (walk (a0 + m))) - H (src (walk a0)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have heq1 : H (dst (walk (a0 + m))) = H (src (walk (a0 + (m + 1)))) := by
          apply hH_const_scc H hH
          rw [show a0 + (m + 1) = (a0 + m) + 1 by omega, hwalk_succ]
          exact (hnxt _).symm
        linarith
    have hfin_eq : ∑ p : Fin len, (H (dst (walk (a0 + p.val))) - H (src (walk (a0 + p.val)))) =
        ∑ t ∈ Finset.range len, (H (dst (walk (a0 + t))) - H (src (walk (a0 + t)))) :=
      Fin.sum_univ_eq_sum_range (fun t => H (dst (walk (a0 + t))) - H (src (walk (a0 + t)))) len
    rw [hfin_eq, hstep len]
    have hclose := hH_const_scc H hH _ _ hcyc_close
    linarith
  have hM_full : M = Finset.univ := by
    by_contra hne
    exact hno_proper_cycle M (Finset.image_nonempty.mpr ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩) hne hM_tele
  have hlen_eq : len = n := by
    have h1 := congrArg Finset.card hM_full
    rw [Finset.card_image_of_injective _ hwalk_dist] at h1
    simp at h1; exact h1
  subst len
  let orderFun : Fin n → Fin n := fun p => walk (a0 + p.val)
  have horder_bij : Function.Bijective orderFun :=
    (Fintype.bijective_iff_injective_and_card orderFun).mpr ⟨hwalk_dist, rfl⟩
  let order : Fin n ≃ Fin n := Equiv.ofBijective orderFun horder_bij
  have horder_scc : ∀ r : Fin n,
      scc (dst (order r)) = scc (src (order ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
    intro r
    change scc (dst (walk (a0 + r.val))) = scc (src (walk (a0 + (r.val + 1) % n)))
    by_cases hlast : r.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast, show a0 + (r.val + 1) = (a0 + r.val) + 1 by omega, hwalk_succ]
      exact (hnxt _).symm
    · have hr : r.val + 1 = n := by omega
      rw [hr, Nat.mod_self, Nat.add_zero, hcyc_close, show a0 + n = (a0 + r.val) + 1 by omega, hwalk_succ]
      exact (hnxt _).symm
  let vtx : Fin n → Fin N := fun r => src (order r)
  have hvtx_reach : ∀ a b : Fin n, ∃ d : ℤ, dist (vtx a) (vtx b) = some d := by
    have hstep1 : ∀ r : Fin n, ∃ d : ℤ, dist (vtx r) (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = some d := by
      intro r
      have h1 : optLe (dist (src (order r)) (dst (order r))) (some 1) := by
        have htri := spDist_tri w hw_nonneg (src (order r)) (src (order r)) (dst (order r))
        rw [spDist_self_eq w hw_nonneg N (src (order r))] at htri
        have hwb : optLe (w (src (order r)) (dst (order r))) (some 1) := by
          refine optLe_trans (optMin_le_right _ _) ?_
          dsimp only [wBox]; rw [if_pos ⟨order r, Or.inl ⟨rfl, rfl⟩⟩]; exact optLe_refl _
        cases hwx : w (src (order r)) (dst (order r)) with
        | none => rw [hwx] at hwb; simp [optLe] at hwb
        | some cw =>
          rw [hwx] at htri hwb; simp [optAdd, optLe] at htri hwb
          exact optLe_trans htri (by simp [optLe]; exact hwb)
      have h2 : le0 (dst (order r)) (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
        ((hscc_eq_iff _ _).mp (horder_scc r)).1
      have ht := spDist_tri_dist w hw_nonneg (vtx r) (dst (order r)) (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
      dsimp only [le0, dist] at h1 h2 ht
      rw [h2] at ht
      cases hsd : spDist w N (vtx r) (dst (order r)) with
      | none => rw [hsd] at h1; simp [optLe] at h1
      | some d0 =>
        rw [hsd] at ht
        cases hres : spDist w N (vtx r) (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) with
        | none => rw [hres] at ht; simp [optAdd, optLe] at ht
        | some d => exact ⟨d, hres⟩
    have hreach_m : ∀ (a : Fin n) (m : ℕ), ∃ d : ℤ, dist (vtx a) (vtx ⟨(a.val + m) % n, Nat.mod_lt _ (by omega)⟩) = some d := by
      intro a m
      induction m with
      | zero =>
        have : (⟨(a.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
        rw [this]; exact ⟨0, spDist_self_eq w hw_nonneg N _⟩
      | succ m ihm =>
        obtain ⟨d1, hd1⟩ := ihm
        obtain ⟨d2, hd2⟩ := hstep1 ⟨(a.val + m) % n, Nat.mod_lt _ (by omega)⟩
        have hmod : ((a.val + m) % n + 1) % n = (a.val + (m + 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hfin : (⟨((a.val + m) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(a.val + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [hfin] at hd2
        have ht := spDist_tri_dist w hw_nonneg (vtx a) (vtx ⟨(a.val + m) % n, Nat.mod_lt _ (by omega)⟩)
          (vtx ⟨(a.val + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩)
        dsimp only [dist] at hd1 hd2 ht
        rw [hd1, hd2] at ht
        cases hres : spDist w N (vtx a) (vtx ⟨(a.val + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩) with
        | none => rw [hres] at ht; simp [optAdd, optLe] at ht
        | some d => exact ⟨d, hres⟩
    intro a b
    obtain ⟨d, hd⟩ := hreach_m a (cycLen n a b)
    have hb_eq : (⟨(a.val + cycLen n a b) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b :=
      Fin.ext (mod_sub_add_cancel n a.val b.val a.isLt b.isLt)
    rw [hb_eq] at hd
    exact ⟨d, hd⟩
  let D : Fin n → Fin n → ℤ := fun a b => (hvtx_reach a b).choose
  have hD_eq : ∀ a b, dist (vtx a) (vtx b) = some (D a b) := fun a b => (hvtx_reach a b).choose_spec
  refine ⟨order, D, fun z hcube htotz => ?_⟩
  constructor
  · intro hAz a b
    obtain ⟨H, hHw, hHz⟩ := (hcube_A_iff z).mp ⟨hcube, hAz⟩
    have hstepP : ∀ r : Fin n, H (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) - H (vtx r) = z (order r) := by
      intro r
      have h1 := hH_const_scc H hHw _ _ (horder_scc r)
      have h2 := hHz (order r)
      dsimp only [vtx]; linarith
    rw [sum_cycArc_eq n (by omega) order (fun r => H (vtx r)) z hstepP a b]
    have hle := spDist_le_of_pot w H hHw N (vtx a) (vtx b)
    have hdeq := hD_eq a b
    dsimp only [dist] at hdeq
    rw [hdeq] at hle
    exact hle
  · intro hcond
    let zExt : ℕ → ℤ := fun t => if ht : t < n then z (order ⟨t, ht⟩) else 0
    let P : Fin n → ℤ := fun r => ∑ t ∈ Finset.range r.val, zExt t
    have hPstep : ∀ r : Fin n, P ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - P r = z (order r) := by
      intro r
      by_cases hlast : r.val + 1 < n
      · dsimp only [P]
        rw [Nat.mod_eq_of_lt hlast, Finset.sum_range_succ]
        dsimp only [zExt]; rw [dif_pos r.isLt]; ring
      · have hr : r.val + 1 = n := by omega
        dsimp only [P]
        rw [hr, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
        have htot_ord : ∑ t ∈ Finset.range n, zExt t = 0 := by
          have h1 : ∑ t ∈ Finset.range n, zExt t = ∑ t : Fin n, z (order t) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [zExt]; rw [dif_pos t.isLt]
          rw [h1, Fintype.sum_equiv order (fun t => z (order t)) z (fun _ => rfl)]
          exact htotz
        rw [← hr, Finset.sum_range_succ] at htot_ord
        have hz_r : zExt r.val = z (order r) := by dsimp only [zExt]; rw [dif_pos r.isLt]
        rw [hz_r] at htot_ord
        linarith
    have hPdiff : ∀ a b : Fin n, P b - P a ≤ D a b := by
      intro a b
      rw [← sum_cycArc_eq n (by omega) order P z hPstep a b]
      exact hcond a b
    let cand (u : Fin N) : Option ℤ := finMin (fun a : Fin n => optAdd (some (P a)) (dist (vtx a) u))
    let Mbig : ℤ := (∑ a : Fin n, (P a).natAbs : ℤ) +
        (∑ a : Fin n, ∑ u : Fin N, match dist (vtx a) u with | none => 0 | some d => d.natAbs : ℤ) + 1
    let H : Fin N → ℤ := fun u => match cand u with | some val => val | none => Mbig
    have hcand_vtx : ∀ b : Fin n, cand (vtx b) = some (P b) := by
      intro b
      have hle1 : optLe (cand (vtx b)) (some (P b)) := by
        have := finMin_le (fun a : Fin n => optAdd (some (P a)) (dist (vtx a) (vtx b))) b
        dsimp only [dist] at this
        rw [spDist_self_eq w hw_nonneg N (vtx b)] at this
        simpa [cand, optAdd] using this
      have hle2 : optLe (some (P b)) (cand (vtx b)) := by
        refine le_finMin _ _ fun a => ?_
        rw [hD_eq a b]
        simp only [optAdd, optLe]
        have := hPdiff a b; omega
      cases hc : cand (vtx b) with
      | none => rw [hc] at hle1; simp [optLe] at hle1
      | some val => rw [hc] at hle1 hle2; simp [optLe] at hle1 hle2; congr; omega
    have hcand_le_Mbig : ∀ u val, cand u = some val → val ≤ Mbig := by
      intro u val hval
      obtain ⟨a, ha⟩ := finMin_attained _ val hval
      cases hd : dist (vtx a) u with
      | none => rw [hd] at ha; simp [optAdd] at ha
      | some d =>
        rw [hd] at ha; simp only [optAdd, Option.some.injEq] at ha
        have h1 : P a ≤ (∑ x : Fin n, (P x).natAbs : ℤ) := by
          have hleN : (P a).natAbs ≤ ∑ x : Fin n, (P x).natAbs :=
            Finset.single_le_sum (f := fun x : Fin n => (P x).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          have hleZ : ((P a).natAbs : ℤ) ≤ ((∑ x : Fin n, (P x).natAbs : ℕ) : ℤ) := by exact_mod_cast hleN
          have hsumZ : ((∑ x : Fin n, (P x).natAbs : ℕ) : ℤ) = ∑ x : Fin n, ((P x).natAbs : ℤ) := by push_cast; rfl
          rw [hsumZ] at hleZ
          omega
        have h2 : d ≤ (∑ x : Fin n, ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs : ℤ) := by
          have ha_le : (match dist (vtx a) u with | none => 0 | some d' => d'.natAbs) ≤
              ∑ y : Fin N, match dist (vtx a) y with | none => 0 | some d' => d'.natAbs :=
            Finset.single_le_sum (f := fun y : Fin N => match dist (vtx a) y with | none => 0 | some d' => d'.natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          have hb_le : (∑ y : Fin N, match dist (vtx a) y with | none => 0 | some d' => d'.natAbs) ≤
              ∑ x : Fin n, ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs :=
            Finset.single_le_sum (f := fun x : Fin n => ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          rw [hd] at ha_le
          have hleN : d.natAbs ≤ ∑ x : Fin n, ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs :=
            le_trans ha_le hb_le
          have hleZ : (d.natAbs : ℤ) ≤ ((∑ x : Fin n, ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs : ℕ) : ℤ) := by
            exact_mod_cast hleN
          have hsumZ : ((∑ x : Fin n, ∑ y : Fin N, match dist (vtx x) y with | none => 0 | some d' => d'.natAbs : ℕ) : ℤ) =
              ∑ x : Fin n, ∑ y : Fin N, ((match dist (vtx x) y with | none => 0 | some d' => d'.natAbs : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hsumZ] at hleZ
          have hmatch : ∀ x y, ((match dist (vtx x) y with | none => 0 | some d' => d'.natAbs : ℕ) : ℤ) =
              match dist (vtx x) y with | none => (0 : ℤ) | some d' => (d'.natAbs : ℤ) := by
            intro x y; cases dist (vtx x) y <;> rfl
          simp only [hmatch] at hleZ
          omega
        dsimp only [Mbig]; omega
    have hHw : ∀ u v c, w u v = some c → H v - H u ≤ c := by
      intro u v c hwc
      have hc0 := hw_nonneg u v c hwc
      cases hcu : cand u with
      | none =>
        cases hcv : cand v with
        | none => dsimp only [H]; rw [hcu, hcv]; dsimp only; omega
        | some val_v =>
          have hle := hcand_le_Mbig v val_v hcv
          dsimp only [H]; rw [hcu, hcv]; dsimp only; omega
      | some val_u =>
        obtain ⟨a, ha⟩ := finMin_attained _ val_u hcu
        cases hdu : dist (vtx a) u with
        | none => rw [hdu] at ha; simp [optAdd] at ha
        | some du =>
          rw [hdu] at ha; simp only [optAdd, Option.some.injEq] at ha
          have htri := spDist_tri w hw_nonneg (vtx a) u v
          dsimp only [dist] at hdu
          rw [hdu, hwc] at htri
          have hle_v : optLe (cand v) (optAdd (some (P a)) (dist (vtx a) v)) :=
            finMin_le (fun x : Fin n => optAdd (some (P x)) (dist (vtx x) v)) a
          cases hdv : dist (vtx a) v with
          | none =>
            have hdv' : spDist w N (vtx a) v = none := hdv
            rw [hdv'] at htri; simp [optAdd, optLe] at htri
          | some dv =>
            have hdv' : spDist w N (vtx a) v = some dv := hdv
            rw [hdv'] at htri
            rw [hdv] at hle_v
            simp only [optAdd, optLe] at htri
            cases hcv : cand v with
            | none => rw [hcv] at hle_v; simp [optAdd, optLe] at hle_v
            | some val_v =>
              rw [hcv] at hle_v; simp only [optAdd, optLe] at hle_v
              dsimp only [H]; rw [hcu, hcv]; dsimp only; omega
    have hHz : ∀ i : Fin n, z i = H (dst i) - H (src i) := by
      intro i
      let r := order.symm i
      have hi : order r = i := Equiv.apply_symm_apply order i
      rw [← hi]
      have h1 : H (dst (order r)) = H (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
        hH_const_scc H hHw _ _ (horder_scc r)
      have h2 : H (vtx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = P ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [H]; rw [hcand_vtx]
      have h3 : H (src (order r)) = P r := by
        change H (vtx r) = P r; dsimp only [H]; rw [hcand_vtx]
      rw [h1, h2, h3, hPstep r]
    exact ((hcube_A_iff z).mpr ⟨H, hHw, hHz⟩).2

open Classical in
lemma main_proof_2420 (k q : ℕ) (hk : 2 ≤ k) (hq : 0 < q)
    (B : Finset (Finset (Fin (2 * k)))) (hB : ∀ S ∈ B, S.card = k) :
    ((∃ A : Fin q → (Fin (2 * k) → ℤ) → Prop, (∀ j, single3 (2 * k) (A j)) ∧
       (∀ j z, cube3 (2 * k) z → A j z → total3 (2 * k) z = 0) ∧
       (∀ z, (cube3 (2 * k) z ∧ total3 (2 * k) z = 0 ∧
         ∀ S ∈ B, z ≠ (fun i => if i ∈ S then (1 : ℤ) else -1)) ↔ ∀ j, A j z)) ↔
      ∃ orders : Fin q → (Fin (2 * k) ≃ Fin (2 * k)), ∀ S ∈ B, ∃ j t, arc3 k (orders j) t = S) := by
  let good : (Fin (2 * k) → ℤ) → Prop := fun z =>
    cube3 (2 * k) z ∧ total3 (2 * k) z = 0 ∧ ∀ S ∈ B, z ≠ (fun i => if i ∈ S then (1 : ℤ) else -1)
  have h2k : 2 ≤ 2 * k := by omega
  have h2k_pos : 0 < 2 * k := by omega
  constructor
  · rintro ⟨A, hsing, htot, hgood⟩
    have hzero_good : good 0 := by
      refine ⟨fun _ => by simp, by simp [total3], fun S _ heq => ?_⟩
      have h0 := congrFun heq ⟨0, h2k_pos⟩
      split_ifs at h0 <;> simp at h0
    have hdip_good : ∀ u v : Fin (2 * k), u ≠ v → good (fun i => if i = u then 1 else if i = v then -1 else 0) := by
      intro u v huv
      refine ⟨fun i => by dsimp only; split_ifs <;> simp, ?_, fun S _ heq => ?_⟩
      · dsimp only [total3]
        have h1 : ∑ i : Fin (2 * k), (if i = u then (1 : ℤ) else if i = v then -1 else 0) =
            (∑ i : Fin (2 * k), if i = u then (1 : ℤ) else 0) + ∑ i : Fin (2 * k), if i = v then (-1 : ℤ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : i = u
          · subst h1; simp [huv]
          · by_cases h2 : i = v
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [h1]; simp
      · have hex0 : ∃ w : Fin (2 * k), w ≠ u ∧ w ≠ v := by
          have hcard : (Finset.univ \ ({u, v} : Finset (Fin (2 * k)))).card ≥ 2 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have : ({u, v} : Finset (Fin (2 * k))).card ≤ 2 := Finset.card_le_two
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ ({u, v} : Finset (Fin (2 * k)))).card by omega)
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hw
          exact ⟨w, hw.1, hw.2⟩
        obtain ⟨w, hwu, hwv⟩ := hex0
        have hw := congrFun heq w
        rw [if_neg hwu, if_neg hwv] at hw
        split_ifs at hw <;> omega
    have hall_ord : ∀ j : Fin q, ∃ (order : Fin (2 * k) ≃ Fin (2 * k)) (D : Fin (2 * k) → Fin (2 * k) → ℤ),
        ∀ z, cube3 (2 * k) z → total3 (2 * k) z = 0 →
          (A j z ↔ ∀ a b : Fin (2 * k), ∑ i ∈ cycArc (2 * k) order a b, z i ≤ D a b) := fun j =>
      single_cyclic_order (2 * k) h2k (A j) (hsing j) (htot j)
        ((hgood 0).mp hzero_good j) (fun u v huv => (hgood _).mp (hdip_good u v huv) j)
    let orders : Fin q → (Fin (2 * k) ≃ Fin (2 * k)) := fun j => (hall_ord j).choose
    refine ⟨orders, fun S hSB => ?_⟩
    let zS : Fin (2 * k) → ℤ := fun i => if i ∈ S then (1 : ℤ) else -1
    have hcubeS : cube3 (2 * k) zS := fun i => by dsimp only [zS]; split_ifs <;> simp
    have htotS : total3 (2 * k) zS = 0 := by
      dsimp only [total3, zS]
      have h1 : ∀ i : Fin (2 * k), (if i ∈ S then (1 : ℤ) else -1) = (if i ∈ S then 2 else 0) - 1 := by
        intro i; split_ifs <;> omega
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hB S hSB]
      simp; ring
    have hnotgood : ¬good zS := fun hg => hg.2.2 S hSB rfl
    have hnotall : ¬∀ j : Fin q, A j zS := fun hall => hnotgood ((hgood zS).mpr hall)
    push_neg at hnotall
    obtain ⟨j, hjnot⟩ := hnotall
    obtain ⟨D, hD⟩ := (hall_ord j).choose_spec
    have hnotD : ¬∀ a b : Fin (2 * k), ∑ i ∈ cycArc (2 * k) (orders j) a b, zS i ≤ D a b :=
      fun h => hjnot ((hD zS hcubeS htotS).mpr h)
    push_neg at hnotD
    obtain ⟨a, b, hlt⟩ := hnotD
    let J := cycArc (2 * k) (orders j) a b
    let m := J.card
    have hm_le : m ≤ 2 * k := by
      calc m = J.card := rfl
        _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_le_univ J
        _ = 2 * k := by simp
    let r := min (min m (2 * k - m)) (k - 1)
    have hr_m : r ≤ J.card := by dsimp only [r, m]; omega
    have hr_c : r ≤ (Finset.univ \ J).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      dsimp only [r, m]; omega
    obtain ⟨Ps, hPs_sub, hPs_card⟩ := Finset.exists_subset_card_eq hr_m
    obtain ⟨Ns, hNs_sub, hNs_card⟩ := Finset.exists_subset_card_eq hr_c
    have hdisj_PN : Disjoint Ps Ns := by
      rw [Finset.disjoint_left]; intro x hxP hxN
      exact (Finset.mem_sdiff.mp (hNs_sub hxN)).2 (hPs_sub hxP)
    let zSafe : Fin (2 * k) → ℤ := fun i => if i ∈ Ps then 1 else if i ∈ Ns then -1 else 0
    have hcubeSafe : cube3 (2 * k) zSafe := fun i => by dsimp only [zSafe]; split_ifs <;> simp
    have htotSafe : total3 (2 * k) zSafe = 0 := by
      dsimp only [total3, zSafe]
      have h1 : ∀ i : Fin (2 * k), (if i ∈ Ps then (1 : ℤ) else if i ∈ Ns then -1 else 0) =
          (if i ∈ Ps then (1 : ℤ) else 0) + (if i ∈ Ns then (-1 : ℤ) else 0) := by
        intro i
        by_cases hp : i ∈ Ps
        · have hn : i ∉ Ns := Finset.disjoint_left.mp hdisj_PN hp
          simp [hp, hn]
        · by_cases hn : i ∈ Ns
          · simp [hp, hn]
          · simp [hp, hn]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        hPs_card, hNs_card]
      simp
    have hgoodSafe : good zSafe := by
      refine ⟨hcubeSafe, htotSafe, fun S' _ heq => ?_⟩
      have hcard_un : (Ps ∪ Ns).card = 2 * r := by
        rw [Finset.card_union_of_disjoint hdisj_PN, hPs_card, hNs_card]; omega
      have hrem : 0 < (Finset.univ \ (Ps ∪ Ns)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_un]
        dsimp only [r]; omega
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hrem
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hw0
      have h0 := congrFun heq w0
      dsimp only [zSafe] at h0
      rw [if_neg hw0.1, if_neg hw0.2] at h0
      split_ifs at h0 <;> omega
    have hSafeD : ∑ i ∈ J, zSafe i ≤ D a b :=
      ((hD zSafe hcubeSafe htotSafe).mp ((hgood zSafe).mp hgoodSafe j)) a b
    have hSafe_val : ∑ i ∈ J, zSafe i = (r : ℤ) := by
      have h1 : ∀ i ∈ J, zSafe i = if i ∈ Ps then (1 : ℤ) else 0 := by
        intro i hiJ
        dsimp only [zSafe]
        by_cases hp : i ∈ Ps
        · simp [hp]
        · have hn : i ∉ Ns := fun h => (Finset.mem_sdiff.mp (hNs_sub h)).2 hiJ
          simp [hp, hn]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hPs_sub,
          Finset.sum_const, hPs_card]
      simp
    have hS_le_m : ∑ i ∈ J, zS i ≤ (m : ℤ) := by
      calc ∑ i ∈ J, zS i ≤ ∑ _i ∈ J, (1 : ℤ) := Finset.sum_le_sum fun i _ => by dsimp only [zS]; split_ifs <;> omega
        _ = (m : ℤ) := by simp [m]
    have hS_le_c : ∑ i ∈ J, zS i ≤ ((2 * k - m : ℕ) : ℤ) := by
      have hcomp : ∑ i ∈ J, zS i + ∑ i ∈ Finset.univ \ J, zS i = 0 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ J)]; exact htotS
      have hcomp_ge : -((Finset.univ \ J).card : ℤ) ≤ ∑ i ∈ Finset.univ \ J, zS i := by
        calc -((Finset.univ \ J).card : ℤ) = ∑ _i ∈ Finset.univ \ J, (-1 : ℤ) := by simp
          _ ≤ ∑ i ∈ Finset.univ \ J, zS i := Finset.sum_le_sum fun i _ => by dsimp only [zS]; split_ifs <;> omega
      have hccard : (Finset.univ \ J).card = 2 * k - m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hccard] at hcomp_ge
      omega
    have hm_eq_k : m = k := by
      have hlt_r : (r : ℤ) < ∑ i ∈ J, zS i := by rw [← hSafe_val]; exact lt_of_le_of_lt hSafeD hlt
      dsimp only [r] at hlt_r
      omega
    have hS_eq_k : ∑ i ∈ J, zS i = (k : ℤ) := by
      have hlt_r : (r : ℤ) < ∑ i ∈ J, zS i := by rw [← hSafe_val]; exact lt_of_le_of_lt hSafeD hlt
      dsimp only [r] at hlt_r
      omega
    have hJ_sub_S : J ⊆ S := by
      intro x hxJ
      by_contra hxnot
      have hstrict : ∑ i ∈ J, zS i < ∑ _i ∈ J, (1 : ℤ) :=
        Finset.sum_lt_sum (fun i _ => by dsimp only [zS]; split_ifs <;> omega)
          ⟨x, hxJ, by dsimp only [zS]; simp [hxnot]⟩
      simp [m, hm_eq_k] at hstrict
      omega
    have hJ_eq_S : J = S := Finset.eq_of_subset_of_card_le hJ_sub_S (by rw [hB S hSB]; exact le_of_eq hm_eq_k.symm)
    have hJ_eq_arc : J = arc3 k (orders j) a := by
      have hlen_k : cycLen (2 * k) a b = k := by
        rw [← cycArc_card (2 * k) h2k_pos (orders j) a b]; exact hm_eq_k
      dsimp only [J, cycArc, arc3]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show (b.val + 2 * k - a.val) % (2 * k) = k from hlen_k]
    exact ⟨j, a, hJ_eq_arc.symm.trans hJ_eq_S⟩
  · rintro ⟨orders, hcov⟩
    let mkBound (j : Fin q) (u v : Fin (2 * k)) : Option ℤ :=
      if v.val = (u.val + 1) % (2 * k) ∨ u.val = (v.val + 1) % (2 * k) then some 1
      else if v.val = (u.val + k) % (2 * k) ∧ arc3 k (orders j) u ∈ B then some ((k : ℤ) - 1)
      else none
    let A (j : Fin q) (z : Fin (2 * k) → ℤ) : Prop :=
      ∃ H : Fin (2 * k) → ℤ, (∀ u v c, mkBound j u v = some c → H v - H u ≤ c) ∧
        ∀ i : Fin (2 * k), z i = 0 + H ⟨((orders j).symm i).val + 1 |> (· % (2 * k)), Nat.mod_lt _ h2k_pos⟩ - H ((orders j).symm i)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro j
      refine ⟨2 * k, mkBound j, fun i => (orders j).symm i,
        fun i => ⟨(((orders j).symm i).val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩,
        fun _ => 0, fun z => Iff.rfl⟩
    · intro j z _ ⟨H, _, hHz⟩
      dsimp only [total3]
      rw [← Fintype.sum_equiv (orders j) (fun r => z (orders j r)) z (fun _ => rfl)]
      have h1 : ∀ r : Fin (2 * k), z (orders j r) = H (rotEquiv (2 * k) h2k_pos r) - H r := by
        intro r; have := hHz (orders j r); simp only [Equiv.symm_apply_apply, zero_add] at this; exact this
      simp only [h1, Finset.sum_sub_distrib]
      have hsum_rot : ∑ r : Fin (2 * k), H (rotEquiv (2 * k) h2k_pos r) = ∑ r : Fin (2 * k), H r :=
        Fintype.sum_equiv (rotEquiv (2 * k) h2k_pos) (fun r => H (rotEquiv (2 * k) h2k_pos r)) H (fun _ => rfl)
      rw [hsum_rot, sub_self]
    · intro z
      constructor
      · rintro ⟨hcube, htotz, hnotB⟩ j
        dsimp only [cube3] at hcube
        let zExt : ℕ → ℤ := fun t => if ht : t < 2 * k then z (orders j ⟨t, ht⟩) else 0
        let P : Fin (2 * k) → ℤ := fun r => ∑ t ∈ Finset.range r.val, zExt t
        have hPstep : ∀ r : Fin (2 * k), P ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩ - P r = z (orders j r) := by
          intro r
          by_cases hlast : r.val + 1 < 2 * k
          · dsimp only [P]; rw [Nat.mod_eq_of_lt hlast, Finset.sum_range_succ]
            dsimp only [zExt]; rw [dif_pos r.isLt]; ring
          · have hr : r.val + 1 = 2 * k := by omega
            dsimp only [P]; rw [hr, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
            have htot_ord : ∑ t ∈ Finset.range (2 * k), zExt t = 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              have h1 : ∑ t : Fin (2 * k), zExt t.val = ∑ t : Fin (2 * k), z (orders j t) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                dsimp only [zExt]; rw [dif_pos t.isLt]
              rw [h1, Fintype.sum_equiv (orders j) (fun t => z (orders j t)) z (fun _ => rfl)]
              exact htotz
            rw [← hr, Finset.sum_range_succ] at htot_ord
            have hz_r : zExt r.val = z (orders j r) := by dsimp only [zExt]; rw [dif_pos r.isLt]
            rw [hz_r] at htot_ord; linarith
        refine ⟨P, ?_, ?_⟩
        · intro u v c hbc
          dsimp only [mkBound] at hbc
          split_ifs at hbc with h1 h2
          · simp only [Option.some.injEq] at hbc; subst hbc
            rcases h1 with hv | hu
            · have hfv : v = ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩ := Fin.ext hv
              rw [hfv, hPstep u]; have := hcube (orders j u); omega
            · have hfu : u = ⟨(v.val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩ := Fin.ext hu
              rw [hfu]; have := hPstep v; have := hcube (orders j v); omega
          · simp only [Option.some.injEq] at hbc; subst hbc
            have hlen_k : cycLen (2 * k) u v = k := by
              dsimp only [cycLen]; rw [h2.1]
              exact mod_add_sub_cancel (2 * k) u.val k u.isLt (by omega)
            have harc_eq : cycArc (2 * k) (orders j) u v = arc3 k (orders j) u := by
              dsimp only [cycArc, arc3]; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [show (v.val + 2 * k - u.val) % (2 * k) = k from hlen_k]
            rw [← sum_cycArc_eq (2 * k) h2k_pos (orders j) P z hPstep u v, harc_eq]
            have hcard_arc : (arc3 k (orders j) u).card = k := by
              rw [← harc_eq, cycArc_card (2 * k) h2k_pos (orders j) u v, hlen_k]
            have hle_k : ∑ i ∈ arc3 k (orders j) u, z i ≤ (k : ℤ) := by
              calc ∑ i ∈ arc3 k (orders j) u, z i ≤ ∑ _i ∈ arc3 k (orders j) u, (1 : ℤ) :=
                    Finset.sum_le_sum fun i _ => by have := hcube i; omega
                _ = (k : ℤ) := by simp [hcard_arc]
            by_contra hgt
            have heq_k : ∑ i ∈ arc3 k (orders j) u, z i = (k : ℤ) := by omega
            have hpos_on : ∀ i ∈ arc3 k (orders j) u, z i = 1 := by
              intro i hi
              by_contra hne1
              have hlt1 : z i < 1 := by have := hcube i; omega
              have hstrict : ∑ x ∈ arc3 k (orders j) u, z x < ∑ _x ∈ arc3 k (orders j) u, (1 : ℤ) :=
                Finset.sum_lt_sum (fun x _ => by have := hcube x; omega) ⟨i, hi, hlt1⟩
              simp [hcard_arc] at hstrict; omega
            have hcomp_sum : ∑ i ∈ Finset.univ \ arc3 k (orders j) u, z i = -(k : ℤ) := by
              have := Finset.sum_sdiff (Finset.subset_univ (arc3 k (orders j) u)) (f := z)
              rw [heq_k] at this; dsimp only [total3] at htotz; omega
            have hcomp_card : (Finset.univ \ arc3 k (orders j) u).card = k := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_arc]; omega
            have hneg_off : ∀ i ∉ arc3 k (orders j) u, z i = -1 := by
              intro i hi
              have hmem : i ∈ Finset.univ \ arc3 k (orders j) u := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
              by_contra hne1
              have hgt1 : (-1 : ℤ) < z i := by have := hcube i; omega
              have hstrict : ∑ _x ∈ Finset.univ \ arc3 k (orders j) u, (-1 : ℤ) <
                  ∑ x ∈ Finset.univ \ arc3 k (orders j) u, z x :=
                Finset.sum_lt_sum (fun x _ => by have := hcube x; omega) ⟨i, hmem, hgt1⟩
              simp only [Finset.sum_const, hcomp_card, nsmul_eq_mul, mul_neg, mul_one] at hstrict
              omega
            apply hnotB (arc3 k (orders j) u) h2.2
            funext i
            by_cases hi : i ∈ arc3 k (orders j) u
            · simp [hi, hpos_on i hi]
            · simp [hi, hneg_off i hi]
        · intro i
          have h := hPstep ((orders j).symm i)
          simp only [Equiv.apply_symm_apply] at h
          linarith
      · intro hall
        let j0 : Fin q := ⟨0, hq⟩
        obtain ⟨H0, hH0b, hH0z⟩ := hall j0
        have hcube : cube3 (2 * k) z := by
          intro i
          let u := (orders j0).symm i
          let v : Fin (2 * k) := ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩
          have hb1 : mkBound j0 u v = some 1 := by dsimp only [mkBound]; rw [if_pos (Or.inl rfl)]
          have hb2 : mkBound j0 v u = some 1 := by dsimp only [mkBound]; rw [if_pos (Or.inr rfl)]
          have h1 := hH0b u v 1 hb1
          have h2 := hH0b v u 1 hb2
          have hz := hH0z i
          dsimp only [u, v] at h1 h2
          dsimp only at hz
          omega
        have htotz : total3 (2 * k) z = 0 := by
          dsimp only [total3]
          rw [← Fintype.sum_equiv (orders j0) (fun r => z (orders j0 r)) z (fun _ => rfl)]
          have h1 : ∀ r : Fin (2 * k), z (orders j0 r) = H0 (rotEquiv (2 * k) h2k_pos r) - H0 r := by
            intro r; have := hH0z (orders j0 r); simp only [Equiv.symm_apply_apply, zero_add] at this; exact this
          simp only [h1, Finset.sum_sub_distrib]
          have hsum_rot : ∑ r : Fin (2 * k), H0 (rotEquiv (2 * k) h2k_pos r) = ∑ r : Fin (2 * k), H0 r :=
            Fintype.sum_equiv (rotEquiv (2 * k) h2k_pos) (fun r => H0 (rotEquiv (2 * k) h2k_pos r)) H0 (fun _ => rfl)
          rw [hsum_rot, sub_self]
        refine ⟨hcube, htotz, fun S hSB heq => ?_⟩
        obtain ⟨j, u, huS⟩ := hcov S hSB
        obtain ⟨H, hHb, hHz⟩ := hall j
        let v : Fin (2 * k) := ⟨(u.val + k) % (2 * k), Nat.mod_lt _ h2k_pos⟩
        have hv_val : v.val = if u.val + k < 2 * k then u.val + k else u.val + k - 2 * k := by
          dsimp only [v]
          have hu := u.isLt
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have h2 : u.val + k = u.val + k - 2 * k + 2 * k := by omega
            conv_lhs => rw [h2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hnot_adj : ¬(v.val = (u.val + 1) % (2 * k) ∨ u.val = (v.val + 1) % (2 * k)) := by
          have hu := u.isLt
          have hu1 : (u.val + 1) % (2 * k) = if u.val + 1 < 2 * k then u.val + 1 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : u.val + 1 = 2 * k := by omega
              rw [this, Nat.mod_self]
          have hv1 : (v.val + 1) % (2 * k) = if v.val + 1 < 2 * k then v.val + 1 else 0 := by
            have hv := v.isLt
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : v.val + 1 = 2 * k := by omega
              rw [this, Nat.mod_self]
          rw [hu1, hv1]
          rintro (h | h) <;> (rw [hv_val] at h; split_ifs at h <;> omega)
        have hbc : mkBound j u v = some ((k : ℤ) - 1) := by
          dsimp only [mkBound]
          rw [if_neg hnot_adj, if_pos ⟨rfl, by rw [huS]; exact hSB⟩]
        have hle := hHb u v ((k : ℤ) - 1) hbc
        have hstepH : ∀ r : Fin (2 * k), H ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ h2k_pos⟩ - H r = z (orders j r) := by
          intro r; have := hHz (orders j r); simp only [Equiv.symm_apply_apply, zero_add] at this; linarith
        have hlen_k : cycLen (2 * k) u v = k := by
          dsimp only [cycLen, v]
          exact mod_add_sub_cancel (2 * k) u.val k u.isLt (by omega)
        have harc_eq : cycArc (2 * k) (orders j) u v = S := by
          rw [← huS]; dsimp only [cycArc, arc3]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (v.val + 2 * k - u.val) % (2 * k) = k from hlen_k]
        have hsum_k : ∑ i ∈ S, z i = (k : ℤ) := by
          rw [heq]
          have : ∀ i ∈ S, (if i ∈ S then (1 : ℤ) else -1) = 1 := fun i hi => if_pos hi
          rw [Finset.sum_congr rfl this, Finset.sum_const, hB S hSB]; simp
        have htele := sum_cycArc_eq (2 * k) h2k_pos (orders j) H z hstepH u v
        rw [harc_eq, hsum_k] at htele
        omega


lemma ite_dec_eq {α : Type*} (P : Prop) (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_lib_2420_aux

theorem PEqualNP.Outside.L_lib_2420 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k q : ℕ, 2 ≤ k → 0 < q →
  let I := Fin (2*k)
  let W := I → ℤ
  let cube := fun (z : W) => ∀ i, (z i).natAbs ≤ 1
  let total := fun (z : W) => ∑ i, z i
  let single := fun (A : W → Prop) =>
    ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : I → Fin N) (shift : I → ℤ), ∀ z, A z ↔
        ∃ H : Fin N → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i, z i = shift i + H (dst i) - H (src i)
  let arc := fun (order : I ≃ I) (start : I) =>
    Finset.univ.filter (fun i : I =>
      ((order.symm i).val + 2*k - start.val) % (2*k) < k)
  ∀ B : Finset (Finset I), (∀ S ∈ B, S.card = k) →
    let good := fun (z : W) => cube z ∧ total z = 0 ∧
      ∀ S ∈ B, z ≠ (fun i => if i ∈ S then (1 : ℤ) else -1)
    ((∃ A : Fin q → W → Prop, (∀ j, single (A j)) ∧
       (∀ j z, cube z → A j z → total z = 0) ∧
       (∀ z, good z ↔ ∀ j, A j z)) ↔
      ∃ orders : Fin q → (I ≃ I), ∀ S ∈ B, ∃ j t, arc (orders j) t = S)) := by
  intro k q hk hq I W cube total single arc B hB good
  have hmain := PEqualNP.Outside.L_lib_2420_aux.main_proof_2420 k q hk hq B hB
  have hgood_eq : good = (fun z => PEqualNP.Outside.L_lib_2420_aux.cube3 (2 * k) z ∧
      PEqualNP.Outside.L_lib_2420_aux.total3 (2 * k) z = 0 ∧
      ∀ S ∈ B, z ≠ (fun i => if i ∈ S then (1 : ℤ) else -1)) := by
    funext z
    dsimp only [good, cube, total, PEqualNP.Outside.L_lib_2420_aux.cube3, PEqualNP.Outside.L_lib_2420_aux.total3]
    congr 1; congr 1
    apply propext
    refine forall_congr' fun S => imp_congr_right fun _ => ?_
    have hfn : (fun i : Fin (2 * k) => @ite ℤ (i ∈ S) (Classical.propDecidable _) 1 (-1)) =
        (fun i : Fin (2 * k) => @ite ℤ (i ∈ S) inferInstance 1 (-1)) := by
      funext i; exact PEqualNP.Outside.L_lib_2420_aux.ite_dec_eq _ _ _ _ _
    rw [hfn]
  have harc_eq : arc = PEqualNP.Outside.L_lib_2420_aux.arc3 k := by
    funext order start
    ext i
    dsimp only [arc, PEqualNP.Outside.L_lib_2420_aux.arc3]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hgood_eq, harc_eq]
  exact hmain
