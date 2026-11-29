import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_2125.Run

variable {I Ain Aout St : Type*} {b n : ℕ}

def idx (j : Fin b × Fin n) : ℕ := (finProdFinEquiv j).val

def slot (k : ℕ) (hk : k < b * n) : Fin b × Fin n := finProdFinEquiv.symm ⟨k, hk⟩

theorem idx_eq (j : Fin b × Fin n) : idx j = j.2.val + n * j.1.val := by
  simp [idx, finProdFinEquiv]

theorem idx_lt (j : Fin b × Fin n) : idx j < b * n := (finProdFinEquiv j).isLt

theorem idx_slot (k : ℕ) (hk : k < b * n) : idx (slot k hk) = k := by
  unfold idx slot; rw [Equiv.apply_symm_apply]

theorem slot_idx (j : Fin b × Fin n) : slot (idx j) (idx_lt j) = j := by
  unfold slot
  have : (⟨idx j, idx_lt j⟩ : Fin (b * n)) = finProdFinEquiv j := Fin.ext rfl
  rw [this, Equiv.symm_apply_apply]

theorem idx_inj {j j' : Fin b × Fin n} (h : idx j = idx j') : j = j' :=
  finProdFinEquiv.injective (Fin.ext h)

theorem round_lt {h j : Fin b × Fin n} : h.1 < j.1 ↔ idx h < n * j.1.val := by
  rw [idx_eq]
  have := h.2.isLt
  constructor
  · intro hl
    have : h.1.val + 1 ≤ j.1.val := hl
    nlinarith
  · intro hl
    by_contra hc
    push Not at hc
    have : j.1.val ≤ h.1.val := hc
    nlinarith

theorem round_le (j : Fin b × Fin n) : n * j.1.val ≤ idx j := by
  rw [idx_eq]; omega

def upd (step : I → Ain → St → Aout × St) (j : Fin b × Fin n) (oi : Option I) (ov : Option Ain)
    (p : (Fin b × Fin n → Option Aout) × St) : (Fin b × Fin n → Option Aout) × St :=
  match oi, ov with
  | some i, some v => (Function.update p.1 j (some (step i v p.2).1), (step i v p.2).2)
  | _, _ => p

def run (F : (Fin b × Fin n → Option Aout) → (Fin b × Fin n → Option I))
    (step : I → Ain → St → Aout × St) (σ0 : St) (t : Fin b × Fin n → Option Ain) :
    ℕ → (Fin b × Fin n → Option Aout) × St
  | 0 => (fun _ => none, σ0)
  | k + 1 =>
    if hk : k < b * n then
      upd step (slot k hk) (F (run F step σ0 t k).1 (slot k hk)) (t (slot k hk)) (run F step σ0 t k)
    else run F step σ0 t k

section

variable (F : (Fin b × Fin n → Option Aout) → (Fin b × Fin n → Option I))
  (step : I → Ain → St → Aout × St) (σ0 : St)

theorem upd_other (j j' : Fin b × Fin n) (hne : j' ≠ j) (oi : Option I) (ov : Option Ain)
    (p : (Fin b × Fin n → Option Aout) × St) : (upd step j oi ov p).1 j' = p.1 j' := by
  unfold upd
  split
  · simp [Function.update_of_ne hne]
  · rfl

theorem none_above (t : Fin b × Fin n → Option Ain) :
    ∀ k, ∀ j : Fin b × Fin n, k ≤ idx j → (run F step σ0 t k).1 j = none := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    simp only [run]
    split_ifs with hk
    · rw [upd_other step _ _ (fun e => by rw [e, idx_slot] at hj; omega)]
      exact ih j (by omega)
    · exact ih j (by omega)

theorem stable (t : Fin b × Fin n → Option Ain) (k : ℕ) :
    ∀ d, ∀ j : Fin b × Fin n, idx j < k → (run F step σ0 t (k + d)).1 j = (run F step σ0 t k).1 j := by
  intro d
  induction d with
  | zero => intro j _; rfl
  | succ d ih =>
    intro j hj
    rw [show k + (d + 1) = (k + d) + 1 by omega]
    simp only [run]
    split_ifs with hk
    · rw [upd_other step _ _ (fun e => by rw [e, idx_slot] at hj; omega)]
      exact ih j hj
    · exact ih j hj

theorem dep (t t' : Fin b × Fin n → Option Ain) :
    ∀ k, (∀ j : Fin b × Fin n, idx j < k → t j = t' j) →
      run F step σ0 t k = run F step σ0 t' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have e := ih (fun j hj => h j (by omega))
    by_cases hk : k < b * n
    · simp only [run, dif_pos hk]
      rw [e, h (slot k hk) (by rw [idx_slot]; omega)]
    · simp only [run, dif_neg hk]
      exact e

def trans (t : Fin b × Fin n → Option Ain) : Fin b × Fin n → Option Aout :=
  (run F step σ0 t (b * n)).1

theorem trans_eq (t : Fin b × Fin n → Option Ain) (k : ℕ) (hk : k ≤ b * n)
    (j : Fin b × Fin n) (hj : idx j < k) : trans F step σ0 t j = (run F step σ0 t k).1 j := by
  unfold trans
  have := stable F step σ0 t k (b * n - k) j hj
  rw [show k + (b * n - k) = b * n by omega] at this
  exact this

variable (hF : ∀ (j : Fin b × Fin n) (s s' : Fin b × Fin n → Option Aout),
  (∀ h : Fin b × Fin n, h.1 < j.1 → s h = s' h) → F s j = F s' j)

include hF in
theorem F_run (t : Fin b × Fin n → Option Ain) (k : ℕ) (hk : k < b * n) :
    F (run F step σ0 t k).1 (slot k hk) = F (trans F step σ0 t) (slot k hk) := by
  apply hF
  intro h hh
  have := round_lt.mp hh
  have le := round_le (slot k hk)
  rw [idx_slot] at le
  exact (trans_eq F step σ0 t k (le_of_lt hk) h (by omega)).symm

include hF in
theorem adaptive (j : Fin b × Fin n) (s s' : Fin b × Fin n → Option Ain)
    (h : ∀ h : Fin b × Fin n, h.1 < j.1 → s h = s' h) :
    F (trans F step σ0 s) j = F (trans F step σ0 s') j := by
  have hk : n * j.1.val ≤ b * n := by
    have := idx_lt j; have := round_le j; omega
  have e1 : F (trans F step σ0 s) j = F (run F step σ0 s (n * j.1.val)).1 j := by
    apply hF; intro h hh
    exact trans_eq F step σ0 s _ hk h (round_lt.mp hh)
  have e2 : F (trans F step σ0 s') j = F (run F step σ0 s' (n * j.1.val)).1 j := by
    apply hF; intro h hh
    exact trans_eq F step σ0 s' _ hk h (round_lt.mp hh)
  rw [e1, e2, dep F step σ0 s s' _ (fun h' hh' => h h' (round_lt.mpr hh'))]

include hF in
theorem run_succ (t : Fin b × Fin n → Option Ain) (k : ℕ) (hk : k < b * n) :
    run F step σ0 t (k + 1) = upd step (slot k hk) (F (trans F step σ0 t) (slot k hk))
      (t (slot k hk)) (run F step σ0 t k) := by
  simp only [run, dif_pos hk]
  rw [F_run F step σ0 hF t k hk]

include hF in

theorem trans_at (t : Fin b × Fin n → Option Ain) (j : Fin b × Fin n) :
    trans F step σ0 t j = match F (trans F step σ0 t) j, t j with
      | some i, some v => some (step i v (run F step σ0 t (idx j)).2).1
      | _, _ => none := by
  have hk := idx_lt j
  rw [trans_eq F step σ0 t (idx j + 1) (by omega) j (by omega), run_succ F step σ0 hF t _ hk,
    slot_idx]
  have hnone := none_above F step σ0 t (idx j) j le_rfl
  unfold upd
  split
  · simp
  · exact hnone

end

end PEqualNP.Outside.L_lib_2125.Run

namespace PEqualNP.Outside.L_lib_2125.Game

open Finset PEqualNP.Outside.L_lib_2125.Run

def Play (b n : ℕ) {I A X : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (allow : (Fin b × Fin n → Option I) → Prop) (z : ℕ) (promise : (I → A) → Prop)
    (paid : (I → A) → ℕ) (errors : ℕ) (target : (I → A) → X) : Prop :=
  ∃ (f : (Fin b × Fin n → Option A) → (Fin b × Fin n → Option I))
    (decode : (Fin b × Fin n → Option A) → X),
    (∀ t, allow (f t)) ∧
    (∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option A,
      (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → f s j = f t j) ∧
    ∀ x : I → A, promise x → ∀ t : Fin b × Fin n → Option A,
      (∀ j, f t j = none → t j = none) →
      ((univ : Finset (Fin b × Fin n)).filter (fun j => (f t j).isSome ∧ (t j).isNone)).card ≤ z →
      paid x + ((univ : Finset (Fin b × Fin n)).filter (fun j => (t j).isSome ∧
        ∃ i, f t j = some i ∧ t j ≠ some (x i))).card ≤ errors →
      decode t = target x

section

variable {m a : ℕ} (c : Fin m → Fin a → ℕ) (top runner : Fin m → Fin a)

def past (x : Fin m → Fin a) : ℕ := ∑ i, ((∑ v, c i v) - c i (x i))

def gap (i : Fin m) : ℕ := c i (top i) - c i (runner i)

def paid2 (x : Fin m → Bool) : ℕ := ∑ i, if x i then gap c top runner i else 0

def promise2 (x : Fin m → Bool) : Prop := ((univ : Finset (Fin m)).filter (fun i => x i = true)).card ≤ 1

def target2 (x : Fin m → Bool) : Bool := decide (∃ i, x i = true)

variable (hyp : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i))

include hyp in
theorem past_mark (x : Fin m → Bool) :
    past c (fun i => if x i then runner i else top i) = past c top + paid2 c top runner x := by
  unfold past paid2 gap
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h1 := (hyp i).2.1 (runner i)
  have h2 : c i (top i) ≤ ∑ v, c i v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  by_cases hx : x i
  · simp only [hx, if_true]; omega
  · simp [hx]

def bitStep (i : Fin m) (bit : Bool) (_ : Unit) : Fin a × Unit :=
  (if bit then runner i else top i, ())

variable {b n e z : ℕ} (allow : (Fin b × Fin n → Option (Fin m)) → Prop)

include hyp in
theorem necessity (hpast : past c top ≤ e)
    (h : Play b n allow z (fun _ => True) (past c) e (fun x => x)) :
    Play b n allow z (promise2 (m := m)) (paid2 c top runner) (e - past c top) (target2 (m := m)) := by
  obtain ⟨f1, d1, hal, had, hco⟩ := h
  have key : ∀ (t : Fin b × Fin n → Option Bool) (j : Fin b × Fin n),
      (f1 (trans f1 (bitStep top runner) () t) j = none →
        trans f1 (bitStep top runner) () t j = none) ∧
      (t j = none → trans f1 (bitStep top runner) () t j = none) ∧
      (∀ i v, f1 (trans f1 (bitStep top runner) () t) j = some i → t j = some v →
        trans f1 (bitStep top runner) () t j = some (if v then runner i else top i)) := by
    intro t j
    have h := trans_at f1 (bitStep top runner) () had t j
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun i v h1 h2 => ?_⟩
    · rw [h1] at h; exact h
    · rw [h1] at h
      rcases hh : f1 (trans f1 (bitStep top runner) () t) j with _ | i <;> rw [hh] at h <;> exact h
    · rw [h1, h2] at h; simpa [bitStep] using h
  refine ⟨fun t => f1 (trans f1 (bitStep top runner) () t),
    fun t => decide (d1 (trans f1 (bitStep top runner) () t) ≠ top), fun t => hal _,
    fun j s t hst => adaptive f1 (bitStep top runner) () had j s t hst, ?_⟩
  intro x hx t hnone hz hbud
  dsimp only at hnone hz hbud ⊢
  have hw := hco (fun i => if x i then runner i else top i) trivial
    (trans f1 (bitStep top runner) () t) (fun j hj => (key t j).1 hj) ?_ ?_
  · simp only [target2]
    rw [hw]
    congr 1
    apply propext
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      funext i
      simp [hall i]
    · rintro ⟨i, hi⟩ heq
      have := congrFun heq i
      simp only [hi, if_true] at this
      exact (hyp i).1 this.symm
  · convert hz using 2
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rcases hf : f1 (trans f1 (bitStep top runner) () t) j with _ | i
    · simp
    · rcases ht : t j with _ | v
      · simp [(key t j).2.1 ht]
      · simp [(key t j).2.2 i v hf ht]
  · have e1 := past_mark c top runner hyp x
    have e2 : ((univ : Finset (Fin b × Fin n)).filter (fun j =>
        (trans f1 (bitStep top runner) () t j).isSome ∧
        ∃ i, f1 (trans f1 (bitStep top runner) () t) j = some i ∧
          trans f1 (bitStep top runner) () t j ≠ some (if x i then runner i else top i))).card =
        ((univ : Finset (Fin b × Fin n)).filter (fun j => (t j).isSome ∧
        ∃ i, f1 (trans f1 (bitStep top runner) () t) j = some i ∧ t j ≠ some (x i))).card := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      rcases hf : f1 (trans f1 (bitStep top runner) () t) j with _ | i
      · simp [(key t j).1 hf]
      · rcases ht : t j with _ | v
        · simp [(key t j).2.1 ht]
        · rw [(key t j).2.2 i v hf ht]
          simp only [Option.isSome_some, true_and, Option.some.injEq, exists_eq_left', ne_eq]
          have hne := (hyp i).1
          cases v <;> cases x i <;> simp [hne, Ne.symm hne]
    rw [e1, add_assoc]
    have hb2 := Nat.add_le_add_left hbud (past c top)
    rw [Nat.add_sub_cancel' hpast] at hb2
    convert hb2 using 3
    convert e2 using 2
    all_goals (ext j; simp only [mem_filter])

end

end PEqualNP.Outside.L_lib_2125.Game

namespace PEqualNP.Outside.L_lib_2125.Suff

open Finset PEqualNP.Outside.L_lib_2125.Run PEqualNP.Outside.L_lib_2125.Game

variable {m a b n : ℕ}

def cstep (i : Fin m) (v : Fin a) (σ : Fin m → Fin a × ℕ) : Bool × (Fin m → Fin a × ℕ) :=
  if (σ i).2 = 0 then (false, Function.update σ i (v, 1))
  else if v = (σ i).1 then (false, Function.update σ i ((σ i).1, (σ i).2 + 1))
  else (true, Function.update σ i ((σ i).1, (σ i).2 - 1))

def cnt (P : Fin b × Fin n → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  ((univ : Finset (Fin b × Fin n)).filter (fun j => idx j < k ∧ P j)).card

theorem cnt_succ (P : Fin b × Fin n → Prop) [DecidablePred P] (k : ℕ) (hk : k < b * n) :
    cnt P (k + 1) = cnt P k + if P (slot k hk) then 1 else 0 := by
  unfold cnt
  have e : (univ : Finset (Fin b × Fin n)).filter (fun j => idx j < k + 1 ∧ P j) =
      (univ.filter (fun j => idx j < k ∧ P j)) ∪
        (if P (slot k hk) then {slot k hk} else ∅) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hj : idx j < k
      · exact Or.inl ⟨hj, h2⟩
      · right
        have hjs : j = slot k hk := by apply idx_inj; rw [idx_slot]; omega
        subst hjs
        simp [h2]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with hp
        · rw [mem_singleton] at h; subst h; exact ⟨by rw [idx_slot]; omega, hp⟩
        · simp at h
  rw [e, card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [disjoint_left]
    intro j h1 h2
    split_ifs at h2
    · rw [mem_singleton] at h2; subst h2
      simp only [mem_filter, idx_slot] at h1; omega
    · simp at h2

theorem cnt_all (P : Fin b × Fin n → Prop) [DecidablePred P] :
    cnt P (b * n) = ((univ : Finset (Fin b × Fin n)).filter P).card := by
  unfold cnt
  congr 1
  ext j
  simp [idx_lt j]

theorem cs_other (i k : Fin m) (v : Fin a) (σ : Fin m → Fin a × ℕ) (h : k ≠ i) :
    (cstep i v σ).2 k = σ k := by
  unfold cstep
  split_ifs <;> simp [Function.update_of_ne h]

theorem cs_zero (i : Fin m) (v : Fin a) (σ : Fin m → Fin a × ℕ) (h : (σ i).2 = 0) :
    cstep i v σ = (false, Function.update σ i (v, 1)) := by
  unfold cstep; rw [if_pos h]

theorem cs_push (i : Fin m) (v : Fin a) (σ : Fin m → Fin a × ℕ) (h : (σ i).2 ≠ 0)
    (hv : v = (σ i).1) : cstep i v σ = (false, Function.update σ i ((σ i).1, (σ i).2 + 1)) := by
  unfold cstep; rw [if_neg h, if_pos hv]

theorem cs_cancel (i : Fin m) (v : Fin a) (σ : Fin m → Fin a × ℕ) (h : (σ i).2 ≠ 0)
    (hv : v ≠ (σ i).1) : cstep i v σ = (true, Function.update σ i ((σ i).1, (σ i).2 - 1)) := by
  unfold cstep; rw [if_neg h, if_neg hv]

theorem upd_none (step : Fin m → Fin a → (Fin m → Fin a × ℕ) → Bool × (Fin m → Fin a × ℕ))
    (j : Fin b × Fin n) (ov : Option (Fin a)) (p : (Fin b × Fin n → Option Bool) × (Fin m → Fin a × ℕ)) :
    upd step j none ov p = p := rfl

theorem upd_some_none (step : Fin m → Fin a → (Fin m → Fin a × ℕ) → Bool × (Fin m → Fin a × ℕ))
    (j : Fin b × Fin n) (i : Fin m) (p : (Fin b × Fin n → Option Bool) × (Fin m → Fin a × ℕ)) :
    upd step j (some i) none p = p := rfl

theorem upd_some (step : Fin m → Fin a → (Fin m → Fin a × ℕ) → Bool × (Fin m → Fin a × ℕ))
    (j : Fin b × Fin n) (i : Fin m) (v : Fin a)
    (p : (Fin b × Fin n → Option Bool) × (Fin m → Fin a × ℕ)) :
    (upd step j (some i) (some v) p).2 = (step i v p.2).2 := rfl

section

variable (c : Fin m → Fin a → ℕ) (top runner : Fin m → Fin a)

def σ0 : Fin m → Fin a × ℕ := fun i => (top i, gap c top runner i)

variable (f2 : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option (Fin m)))
  (had : ∀ (j : Fin b × Fin n) (s s' : Fin b × Fin n → Option Bool),
    (∀ h : Fin b × Fin n, h.1 < j.1 → s h = s' h) → f2 s j = f2 s' j)
  (t : Fin b × Fin n → Option (Fin a)) (x : Fin m → Fin a)

def Inv (k : ℕ) : Prop :=
  ∀ i : Fin m,
    ((run f2 cstep (σ0 c top runner) t k).2 i).2 +
        cnt (fun j => f2 (trans f2 cstep (σ0 c top runner) t) j = some i ∧
          trans f2 cstep (σ0 c top runner) t j = some true) k =
      gap c top runner i + cnt (fun j => f2 (trans f2 cstep (σ0 c top runner) t) j = some i ∧
          trans f2 cstep (σ0 c top runner) t j = some false) k ∧
    cnt (fun j => f2 (trans f2 cstep (σ0 c top runner) t) j = some i ∧
          trans f2 cstep (σ0 c top runner) t j = some true) k +
        (if ((run f2 cstep (σ0 c top runner) t k).2 i).1 = x i then 0
          else ((run f2 cstep (σ0 c top runner) t k).2 i).2) ≤
      cnt (fun j => f2 (trans f2 cstep (σ0 c top runner) t) j = some i ∧
          ∃ v, t j = some v ∧ v ≠ x i) k +
        (if top i = x i then 0 else gap c top runner i)

include had in
theorem inv_all : ∀ k, k ≤ b * n → Inv c top runner f2 t x k := by
  intro k
  induction k with
  | zero =>
    intro _ i
    have c0 : ∀ (P : Fin b × Fin n → Prop) [DecidablePred P], cnt P 0 = 0 := by
      intro P _; simp [cnt]
    refine ⟨?_, ?_⟩ <;> simp [run, σ0, c0]
    by_cases h : top i = x i <;> simp [h]
  | succ k ih =>
    intro hk i
    have hk' : k < b * n := by omega
    obtain ⟨I1, I2⟩ := ih (by omega) i
    set T2 := trans f2 cstep (σ0 c top runner) t with hT2
    set σ := (run f2 cstep (σ0 c top runner) t k).2 with hσ
    have hrun := run_succ f2 cstep (σ0 c top runner) had t k hk'
    have hat := trans_at f2 cstep (σ0 c top runner) had t (slot k hk')
    rw [idx_slot, ← hT2, ← hσ] at hat
    rw [← hT2] at hrun
    refine ⟨?_, ?_⟩ <;> rw [hrun, cnt_succ _ k hk', cnt_succ _ k hk'] <;>
      try rw [cnt_succ _ k hk']
    all_goals
      rcases hG : f2 T2 (slot k hk') with _ | i'
      · rw [hG] at hat
        simp only [upd_none, reduceCtorEq, false_and, if_false, add_zero]
        first | exact I1 | exact I2
      · rcases ht : t (slot k hk') with _ | v
        · rw [hG, ht] at hat
          simp only [upd_some_none, hat, reduceCtorEq, and_false, false_and, if_false, add_zero,
            exists_false]
          first | exact I1 | exact I2
        · rw [hG, ht] at hat
          rw [upd_some, ← hσ, hat]
          by_cases hii : i' = i
          · subst hii
            simp only [true_and, Option.some.injEq, exists_eq_left']
            by_cases h0 : (σ i').2 = 0
            · rw [cs_zero i' v σ h0]
              simp only [Function.update_self, Bool.false_eq_true, if_false, if_true, add_zero]
              rw [h0] at I1 I2
              split_ifs at I2 ⊢ <;> omega
            · by_cases hvL : v = (σ i').1
              · rw [cs_push i' v σ h0 hvL]
                simp only [Function.update_self, Bool.false_eq_true, if_false, if_true, add_zero]
                try rw [← hvL] at I2
                try rw [← hvL]
                split_ifs at I2 ⊢ <;> omega
              · rw [cs_cancel i' v σ h0 hvL]
                simp only [Function.update_self, Bool.true_eq_false, if_false, if_true, add_zero]
                split_ifs at I2 ⊢ with ha hb hc <;> try omega
                all_goals exfalso
                all_goals simp_all
          · have hne : (some i' : Option (Fin m)) ≠ some i := by simp [hii]
            simp only [hne, false_and, if_false, add_zero]
            rw [cs_other i' i v σ (Ne.symm hii)]
            first | exact I1 | exact I2

end

end PEqualNP.Outside.L_lib_2125.Suff

namespace PEqualNP.Outside.L_lib_2125.Suff2

open Finset PEqualNP.Outside.L_lib_2125.Run PEqualNP.Outside.L_lib_2125.Game
  PEqualNP.Outside.L_lib_2125.Suff

variable {m a b n e z : ℕ} (c : Fin m → Fin a → ℕ) (top runner : Fin m → Fin a)
  (hyp : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
    ∀ v, v ≠ top i → c i v ≤ c i (runner i))

include hyp in
theorem past_gap (x : Fin m → Fin a) :
    past c top + ∑ i, (if top i = x i then 0 else gap c top runner i) ≤ past c x := by
  unfold past
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h1 := (hyp i).2.1 (runner i)
  have h2 : c i (top i) ≤ ∑ v, c i v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  unfold gap
  by_cases hx : top i = x i
  · rw [if_pos hx, hx]; omega
  · rw [if_neg hx]
    have h3 := (hyp i).2.2 (x i) (Ne.symm hx)
    omega

theorem card_split {J : Type*} [Fintype J] [DecidableEq J] (G : J → Option (Fin m))
    (Q : Fin m → J → Prop) [∀ i, DecidablePred (Q i)] (hQ : ∀ i j, Q i j → G j = some i)
    (R : J → Prop) [DecidablePred R] (hR : ∀ j, R j ↔ ∃ i, Q i j) :
    ((univ : Finset J).filter R).card = ∑ i, ((univ : Finset J).filter (Q i)).card := by
  rw [← card_biUnion]
  · congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hR]
  · intro i _ i' _ hne
    rw [Function.onFun, disjoint_left]
    intro j h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    have := (hQ i j h1).symm.trans (hQ i' j h2)
    exact hne (Option.some.inj this)

variable (allow : (Fin b × Fin n → Option (Fin m)) → Prop)

set_option maxHeartbeats 1000000 in
include hyp in
theorem sufficiency (hpast : past c top ≤ e)
    (h : Play b n allow z (promise2 (m := m)) (paid2 c top runner) (e - past c top)
      (target2 (m := m))) :
    Play b n allow z (fun _ => True) (past c) e (fun x => x) := by
  obtain ⟨f2, d2, hal, had, hco⟩ := h
  refine ⟨fun t => f2 (trans f2 cstep (σ0 c top runner) t),
    fun t i => ((run f2 cstep (σ0 c top runner) t (b * n)).2 i).1, fun t => hal _,
    fun j s t hst => adaptive f2 cstep (σ0 c top runner) had j s t hst, ?_⟩
  intro x _ t hnone hz hbud
  dsimp only at hnone hz hbud ⊢
  have key : ∀ j : Fin b × Fin n,
      (f2 (trans f2 cstep (σ0 c top runner) t) j = none →
        trans f2 cstep (σ0 c top runner) t j = none) ∧
      (t j = none → trans f2 cstep (σ0 c top runner) t j = none) ∧
      (∀ i v, f2 (trans f2 cstep (σ0 c top runner) t) j = some i → t j = some v →
        trans f2 cstep (σ0 c top runner) t j =
          some (cstep i v (run f2 cstep (σ0 c top runner) t (idx j)).2).1) := by
    intro j
    have h := trans_at f2 cstep (σ0 c top runner) had t j
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun i v h1 h2 => ?_⟩
    · rw [h1] at h; exact h
    · rw [h1] at h
      rcases hh : f2 (trans f2 cstep (σ0 c top runner) t) j with _ | i <;> rw [hh] at h <;> exact h
    · rw [h1, h2] at h; exact h
  have inv := inv_all c top runner f2 had t x (b * n) le_rfl
  unfold Suff.Inv at inv
  simp only [cnt_all] at inv
  set S := (run f2 cstep (σ0 c top runner) t (b * n)).2 with hS
  set T2 := trans f2 cstep (σ0 c top runner) t with hT2
  have hnone2 : ∀ j, f2 T2 j = none → T2 j = none := fun j hj => (key j).1 hj
  have hz2 : ((univ : Finset (Fin b × Fin n)).filter
      (fun j => (f2 T2 j).isSome ∧ (T2 j).isNone)).card ≤ z := by
    convert hz using 2
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rcases hg : f2 T2 j with _ | i
    · simp
    · rcases ht : t j with _ | v
      · simp [(key j).2.1 ht]
      · simp [(key j).2.2 i v hg ht]
  have I1 := fun i => (inv i).1
  have I2 := fun i => (inv i).2
  have lies1 : ((univ : Finset (Fin b × Fin n)).filter (fun j => (t j).isSome ∧
      ∃ i, f2 T2 j = some i ∧ t j ≠ some (x i))).card =
      ∑ i, ((univ : Finset (Fin b × Fin n)).filter
        (fun j => f2 T2 j = some i ∧ ∃ v, t j = some v ∧ v ≠ x i)).card := by
    apply card_split (f2 T2) (fun i j => f2 T2 j = some i ∧ ∃ v, t j = some v ∧ v ≠ x i)
      (fun i j h => h.1)
    intro j
    constructor
    · rintro ⟨hs, i, hi, hne⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨i, hi, v, hv, fun e => hne (by rw [hv, e])⟩
    · rintro ⟨i, hi, v, hv, hne⟩
      exact ⟨by rw [hv]; rfl, i, hi, by rw [hv]; simpa using hne⟩
  have pg := past_gap c top runner hyp x
  have hbud' : past c x + ∑ i, ((univ : Finset (Fin b × Fin n)).filter
        (fun j => f2 T2 j = some i ∧ ∃ v, t j = some v ∧ v ≠ x i)).card ≤ e := by
    rw [← lies1]
    convert hbud using 3
    ext j
    simp only [mem_filter]
    exact Iff.rfl
  have budget : ∑ i, (((univ : Finset (Fin b × Fin n)).filter
        (fun j => f2 T2 j = some i ∧ ∃ v, t j = some v ∧ v ≠ x i)).card +
        (if top i = x i then 0 else gap c top runner i)) ≤ e - past c top := by
    rw [sum_add_distrib]
    omega
  have zero_ok : d2 T2 = false := by
    have := hco (fun _ => false) (by simp [promise2]) T2 hnone2 hz2 ?_
    · simpa [target2] using this
    · have l0 : ((univ : Finset (Fin b × Fin n)).filter (fun j => (T2 j).isSome ∧
          ∃ i, f2 T2 j = some i ∧ T2 j ≠ some ((fun _ => false) i))).card =
          ∑ i, ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some i ∧ T2 j = some true)).card := by
        apply card_split (f2 T2) (fun i j => f2 T2 j = some i ∧ T2 j = some true) (fun i j h => h.1)
        intro j
        constructor
        · rintro ⟨hs, i, hi, hne⟩
          refine ⟨i, hi, ?_⟩
          rcases hv : T2 j with _ | v
          · rw [hv] at hs; simp at hs
          · rw [hv] at hne; cases v <;> simp_all
        · rintro ⟨i, hi, hv⟩
          exact ⟨by rw [hv]; rfl, i, hi, by rw [hv]; simp⟩
      have p0 : paid2 c top runner (fun _ => false) = 0 := by simp [paid2]
      rw [p0, zero_add]
      have le0 : ∑ i, ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some i ∧ T2 j = some true)).card ≤ e - past c top :=
        le_trans (sum_le_sum (fun i _ => by have := I2 i; omega)) budget
      convert le0 using 1
      convert l0 using 2
      ext j
      simp only [mem_filter]
  funext i0
  by_contra hne
  have mark_ok : d2 T2 = true := by
    have := hco (fun k => decide (k = i0)) ?_ T2 hnone2 hz2 ?_
    · simp only [target2] at this
      rw [this]
      simp
    · simp only [promise2, decide_eq_true_eq]
      rw [show (univ : Finset (Fin m)).filter (fun k => k = i0) = {i0} by ext; simp]
      simp
    · have l1 : ((univ : Finset (Fin b × Fin n)).filter (fun j => (T2 j).isSome ∧
          ∃ k, f2 T2 j = some k ∧ T2 j ≠ some ((fun k => decide (k = i0)) k))).card =
          ∑ k, (if k = i0 then ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some k ∧ T2 j = some false)).card
            else ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some k ∧ T2 j = some true)).card) := by
        rw [card_split (f2 T2) (fun k j => f2 T2 j = some k ∧ T2 j = some (decide (k ≠ i0)))
          (fun k j h => h.1)]
        · apply sum_congr rfl
          intro k _
          by_cases hk : k = i0
          · subst hk
            rw [if_pos rfl]
            congr 1; ext j; simp only [mem_filter, ne_eq, not_true_eq_false, decide_false]
          · rw [if_neg hk]
            congr 1; ext j; simp only [mem_filter, ne_eq, hk, not_false_eq_true, decide_true]
        · intro j
          constructor
          · rintro ⟨hs, k, hk, hne'⟩
            refine ⟨k, hk, ?_⟩
            rcases hv : T2 j with _ | v
            · rw [hv] at hs; simp at hs
            · rw [hv] at hne'
              try rw [hv]
              simp only [ne_eq, Option.some.injEq] at hne' ⊢
              by_cases hki : k = i0
              · simp only [hki, decide_true, not_true_eq_false, decide_false] at hne' ⊢
                cases v
                · rfl
                · exact absurd rfl hne'
              · simp only [hki, decide_false, not_false_eq_true, decide_true] at hne' ⊢
                cases v
                · exact absurd rfl hne'
                · rfl
          · rintro ⟨k, hk, hv⟩
            refine ⟨by rw [hv]; rfl, k, hk, ?_⟩
            rw [hv]; by_cases hki : k = i0 <;> simp [hki]
      have p1 : paid2 c top runner (fun k => decide (k = i0)) = gap c top runner i0 := by
        simp [paid2]
      rw [p1]
      have split1 := add_sum_erase (univ : Finset (Fin m)) (fun k => if k = i0 then
        ((univ : Finset (Fin b × Fin n)).filter (fun j => f2 T2 j = some k ∧ T2 j = some false)).card
        else ((univ : Finset (Fin b × Fin n)).filter
          (fun j => f2 T2 j = some k ∧ T2 j = some true)).card) (mem_univ i0)
      have split2 := add_sum_erase (univ : Finset (Fin m)) (fun k =>
        ((univ : Finset (Fin b × Fin n)).filter
          (fun j => f2 T2 j = some k ∧ ∃ v, t j = some v ∧ v ≠ x k)).card +
        (if top k = x k then 0 else gap c top runner k)) (mem_univ i0)
      have rest : ∑ k ∈ univ.erase i0, (if k = i0 then
          ((univ : Finset (Fin b × Fin n)).filter (fun j => f2 T2 j = some k ∧ T2 j = some false)).card
          else ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some k ∧ T2 j = some true)).card) ≤
          ∑ k ∈ univ.erase i0, (((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some k ∧ ∃ v, t j = some v ∧ v ≠ x k)).card +
            (if top k = x k then 0 else gap c top runner k)) := by
        apply sum_le_sum
        intro k hk
        rw [if_neg (ne_of_mem_erase hk)]
        have := I2 k; omega
      simp only [if_true] at split1
      have h1 := I1 i0
      have h2 := I2 i0
      rw [if_neg hne] at h2
      have hfinal : gap c top runner i0 + ∑ k, (if k = i0 then
          ((univ : Finset (Fin b × Fin n)).filter (fun j => f2 T2 j = some k ∧ T2 j = some false)).card
          else ((univ : Finset (Fin b × Fin n)).filter
            (fun j => f2 T2 j = some k ∧ T2 j = some true)).card) ≤ e - past c top := by
        omega
      convert hfinal using 2
      convert l1 using 2
      ext j
      simp only [mem_filter]
  rw [zero_ok] at mark_ok
  exact Bool.false_ne_true mark_ok

end PEqualNP.Outside.L_lib_2125.Suff2

theorem PEqualNP.Outside.L_lib_2125 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a b n e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let V := Fin a
let Word := I → V
∀ (c : I → V → Nat) (top runner : Word),
(∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
past top ≤ e →
let E := e-past top
let gap := fun i => c i (top i)-c i (runner i)
let J := Fin b × Fin n
let Plan := J → Option I
∀ allow : Plan → Prop,
let play := fun (A X : Type) (promise : (I → A) → Prop) (paid : (I → A) → Nat) (errors : Nat) (target : (I → A) → X) =>
  let Trace := J → Option A
  ∃ (f : Trace → Plan) (decode : Trace → X),
    (∀ t, allow (f t)) ∧
    (∀ j : J, ∀ s t : Trace, (∀ h : J, h.1 < j.1 → s h = t h) → f s j = f t j) ∧
    ∀ x : I → A, promise x → ∀ t : Trace,
      (∀ j, f t j = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f t j).isSome ∧ (t j).isNone)).card ≤ z →
      paid x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f t j = some i ∧ t j ≠ some (x i))).card ≤ errors →
      decode t = target x
(play V Word (fun _ => True) past e (fun x => x)) ↔
play Bool Bool (fun x => ((Finset.univ : Finset I).filter (fun i => x i = true)).card ≤ 1)
  (fun x => Finset.univ.sum (fun i : I => if x i then gap i else 0)) E
  (fun x => decide (∃ i, x i = true)) := by
  intro m a b n e z hm ha I V Word c top runner hyp past hpast E gap J Plan allow play
  have bridge : ∀ (A X : Type) [DecidableEq A] (p : (I → A) → Prop) (pd : (I → A) → ℕ) (er : ℕ)
      (tg : (I → A) → X), play A X p pd er tg ↔
        PEqualNP.Outside.L_lib_2125.Game.Play b n allow z p pd er tg := by
    intro A X _ p pd er tg
    constructor
    · rintro ⟨f, d, h1, h2, h3⟩
      refine ⟨f, d, h1, h2, fun x hx t ht hz hb => h3 x hx t ht ?_ ?_⟩
      · convert hz using 2
        ext j; simp only [Finset.mem_filter]
      · convert hb using 3
        ext j; simp only [Finset.mem_filter]
    · rintro ⟨f, d, h1, h2, h3⟩
      refine ⟨f, d, h1, h2, fun x hx t ht hz hb => h3 x hx t ht ?_ ?_⟩
      · convert hz using 2
        ext j; simp only [Finset.mem_filter]
      · convert hb using 3
        ext j; simp only [Finset.mem_filter]
  rw [bridge, bridge]
  have hpast' : PEqualNP.Outside.L_lib_2125.Game.past c top ≤ e := hpast
  constructor
  · intro h
    have := PEqualNP.Outside.L_lib_2125.Game.necessity c top runner hyp allow hpast' h
    convert this using 2
    all_goals first
      | rfl
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.promise2
         constructor <;> intro hh <;> convert hh using 2 <;> ext i <;> simp only [Finset.mem_filter])
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.paid2 PEqualNP.Outside.L_lib_2125.Game.gap
         apply Finset.sum_congr rfl; intro i _; by_cases hx : x i = true <;> simp [hx] <;> rfl)
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.target2
         exact decide_eq_decide.mpr Iff.rfl)
  · intro h
    refine PEqualNP.Outside.L_lib_2125.Suff2.sufficiency c top runner hyp allow hpast' ?_
    convert h using 2
    all_goals first
      | rfl
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.promise2
         constructor <;> intro hh <;> convert hh using 2 <;> ext i <;> simp only [Finset.mem_filter])
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.paid2 PEqualNP.Outside.L_lib_2125.Game.gap
         apply Finset.sum_congr rfl; intro i _; by_cases hx : x i = true <;> simp [hx] <;> rfl)
      | (rename_i x; unfold PEqualNP.Outside.L_lib_2125.Game.target2
         exact decide_eq_decide.mpr Iff.rfl)
