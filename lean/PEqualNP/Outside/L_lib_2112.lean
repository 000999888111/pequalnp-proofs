import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2112

noncomputable def cnt {α : Type} [Fintype α] (Q : α → Prop) : ℕ :=
  (@Finset.filter α Q (fun _ => Classical.propDecidable _) Finset.univ).card

theorem cnt_eq_sum {α : Type} [Fintype α] (Q : α → Prop) (F : α → ℕ)
    (h1 : ∀ j, Q j → F j = 1) (h0 : ∀ j, ¬ Q j → F j = 0) : cnt Q = ∑ j, F j := by
  unfold cnt
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Q j
  · rw [h1 j h]; simp [h]
  · rw [h0 j h]; simp [h]

section BM
variable {A : Type} [DecidableEq A]

def bmStep (s : A × ℕ) (c : A) : A × ℕ :=
  if s.2 = 0 then (c, 1) else if c = s.1 then (s.1, s.2 + 1) else (s.1, s.2 - 1)

def bmEmit (s : A × ℕ) (c : A) : Bool := decide (s.2 ≠ 0 ∧ c ≠ s.1)

def st (d : A) (ev : ℕ → Option A) : ℕ → A × ℕ
  | 0 => (d, 0)
  | u + 1 => match ev u with
    | some c => bmStep (st d ev u) c
    | none => st d ev u

theorem st_congr (d : A) (ev ev' : ℕ → Option A) (u : ℕ) (h : ∀ v, v < u → ev v = ev' v) :
    st d ev u = st d ev' u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [st]
    rw [h u (Nat.lt_succ_self u), ih (fun v hv => h v (Nat.lt_succ_of_lt hv))]

def emW (d : A) (ev : ℕ → Option A) (y : Bool) (v : ℕ) : ℕ :=
  match ev v with
  | some c => if bmEmit (st d ev v) c = y then 0 else 1
  | none => 0

def misW (ev : ℕ → Option A) (x : A) (v : ℕ) : ℕ :=
  match ev v with
  | some c => if c = x then 0 else 1
  | none => 0

theorem st_some (d : A) (ev : ℕ → Option A) (u : ℕ) (c : A) (h : ev u = some c) :
    st d ev (u + 1) = bmStep (st d ev u) c := by
  show (match ev u with | some c => bmStep (st d ev u) c | none => st d ev u) = _
  rw [h]

theorem st_none (d : A) (ev : ℕ → Option A) (u : ℕ) (h : ev u = none) :
    st d ev (u + 1) = st d ev u := by
  show (match ev u with | some c => bmStep (st d ev u) c | none => st d ev u) = _
  rw [h]

theorem emW_some (d : A) (ev : ℕ → Option A) (y : Bool) (u : ℕ) (c : A) (h : ev u = some c) :
    emW d ev y u = if bmEmit (st d ev u) c = y then 0 else 1 := by
  unfold emW; rw [h]

theorem emW_none (d : A) (ev : ℕ → Option A) (y : Bool) (u : ℕ) (h : ev u = none) :
    emW d ev y u = 0 := by
  unfold emW; rw [h]

theorem misW_some (ev : ℕ → Option A) (x : A) (u : ℕ) (c : A) (h : ev u = some c) :
    misW ev x u = if c = x then 0 else 1 := by
  unfold misW; rw [h]

theorem misW_none (ev : ℕ → Option A) (x : A) (u : ℕ) (h : ev u = none) :
    misW ev x u = 0 := by
  unfold misW; rw [h]

theorem inv (d : A) (ev : ℕ → Option A) (x : A) (u : ℕ) :
    (∑ v ∈ Finset.range u, emW d ev false v) + (if x = (st d ev u).1 then 0 else (st d ev u).2)
      ≤ ∑ v ∈ Finset.range u, misW ev x v
    ∧ (∑ v ∈ Finset.range u, emW d ev true v)
      = (∑ v ∈ Finset.range u, emW d ev false v) + (st d ev u).2 := by
  induction u with
  | zero =>
    refine ⟨?_, ?_⟩
    · show 0 + (if x = d then 0 else 0) ≤ 0
      rw [ite_self]
      exact Nat.le_refl _
    · rfl
  | succ u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    generalize (∑ v ∈ Finset.range u, emW d ev false v) = o at *
    generalize (∑ v ∈ Finset.range u, emW d ev true v) = zz at *
    generalize (∑ v ∈ Finset.range u, misW ev x v) = mm at *
    cases hev : ev u with
    | none =>
      rw [emW_none d ev _ u hev, emW_none d ev _ u hev, misW_none ev x u hev, st_none d ev u hev]
      exact ⟨ih1, ih2⟩
    | some c =>
      rw [emW_some d ev _ u c hev, emW_some d ev _ u c hev, misW_some ev x u c hev,
        st_some d ev u c hev]
      simp only [bmStep, bmEmit]
      generalize st d ev u = s at *
      obtain ⟨sym, bal⟩ := s
      simp only at *
      by_cases hb : bal = 0 <;> by_cases hc : c = sym <;> by_cases hx : x = sym <;>
        by_cases hcx : c = x <;> simp_all <;> first | omega | grind

end BM

def pos (b n : ℕ) (u : ℕ) : Option (Fin b × Fin n) :=
  if h : u < b * n then some (finProdFinEquiv.symm ⟨u, h⟩) else none

def idx (b n : ℕ) (j : Fin b × Fin n) : ℕ := (finProdFinEquiv j).val

theorem idx_of_pos {b n u : ℕ} {j : Fin b × Fin n} (h : pos b n u = some j) : idx b n j = u := by
  unfold pos at h
  split at h
  · injection h with h
    subst h
    simp [idx, Nat.mod_add_div]
  · exact absurd h (by simp)

theorem sum_pos (b n : ℕ) (F : Fin b × Fin n → ℕ) :
    ∑ j, F j = ∑ u ∈ Finset.range (b * n), (match pos b n u with | some j => F j | none => 0) := by
  rw [Finset.sum_range, ← Equiv.sum_comp finProdFinEquiv.symm F]
  apply Finset.sum_congr rfl
  intro u _
  simp [pos, u.isLt]

theorem idx_round {b n : ℕ} {k j : Fin b × Fin n} (h : idx b n k < idx b n j) : k.1 ≤ j.1 := by
  by_contra hc
  have hc' : j.1.val + 1 ≤ k.1.val := by
    have := not_le.mp hc
    exact this
  have h1 : n * (j.1.val + 1) ≤ n * k.1.val := Nat.mul_le_mul_left n hc'
  have h2 : j.2.val < n := j.2.isLt
  simp only [idx, finProdFinEquiv_apply_val] at h
  nlinarith

section EV
variable {A I : Type} [DecidableEq A] [DecidableEq I]

def ev {J : Type} (ps : ℕ → Option J) (P : J → Option I) (t : J → Option A) (i : I) (u : ℕ) :
    Option A :=
  match ps u with
  | some j => if P j = some i then t j else none
  | none => none

theorem ev_sum (b n : ℕ) (P : Fin b × Fin n → Option I) (t : Fin b × Fin n → Option A) (i : I)
    (w : ℕ → A → ℕ) :
    ∑ u ∈ Finset.range (b * n), (match ev (pos b n) P t i u with | some c => w u c | none => 0)
      = ∑ j, (if P j = some i then (match t j with | some c => w (idx b n j) c | none => 0)
          else 0) := by
  rw [sum_pos]
  apply Finset.sum_congr rfl
  intro u _
  unfold ev
  cases hp : pos b n u with
  | none => rfl
  | some j =>
    have := idx_of_pos hp
    subst this
    by_cases hP : P j = some i <;> simp [hP]

def syn {b n : ℕ} (d : A) (P : Fin b × Fin n → Option I) (t : Fin b × Fin n → Option A) :
    Fin b × Fin n → Option Bool := fun j =>
  match P j, t j with
  | some i, some c => some (bmEmit (st d (ev (pos b n) P t i) (idx b n j)) c)
  | _, _ => none

theorem syn_congr {b n : ℕ} (d : A) (P P' : Fin b × Fin n → Option I)
    (t t' : Fin b × Fin n → Option A) (j : Fin b × Fin n)
    (h : ∀ k : Fin b × Fin n, k.1 ≤ j.1 → P k = P' k ∧ t k = t' k) :
    syn d P t j = syn d P' t' j := by
  obtain ⟨hP, ht⟩ := h j le_rfl
  have key : ∀ i, st d (ev (pos b n) P t i) (idx b n j) = st d (ev (pos b n) P' t' i) (idx b n j) := by
    intro i
    apply st_congr
    intro v hv
    unfold ev
    cases hp : pos b n v with
    | none => rfl
    | some k =>
      have := idx_of_pos hp
      obtain ⟨a1, a2⟩ := h k (idx_round (this ▸ hv))
      simp [a1, a2]
  unfold syn
  rw [hP, ht]
  cases P' j with
  | none => rfl
  | some i =>
    cases t' j with
    | none => rfl
    | some c => simp only [key i]

def iter {b n : ℕ} (d : A) (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option I))
    (t : Fin b × Fin n → Option A) : ℕ → (Fin b × Fin n → Option Bool)
  | 0 => fun _ => none
  | r + 1 => syn d (g (iter d g t r)) t

theorem iter_stable {b n : ℕ} (d : A)
    (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option I))
    (h2 : ∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option Bool,
      (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → g s j = g t j)
    (t : Fin b × Fin n → Option A) :
    ∀ r : ℕ, ∀ h : Fin b × Fin n, h.1.val < r → iter d g t (r + 1) h = iter d g t r h := by
  intro r
  induction r with
  | zero => intro h hh; omega
  | succ r ih =>
    intro h hh
    show syn d (g (iter d g t (r + 1))) t h = syn d (g (iter d g t r)) t h
    apply syn_congr
    intro k hk
    refine ⟨h2 k _ _ (fun h' hh' => ih h' ?_), rfl⟩
    have e1 : h'.1.val < k.1.val := hh'
    have e2 : k.1.val ≤ h.1.val := hk
    omega

theorem iter_fix {b n : ℕ} (d : A)
    (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option I))
    (h2 : ∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option Bool,
      (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → g s j = g t j)
    (t : Fin b × Fin n → Option A) :
    iter d g t b = syn d (g (iter d g t b)) t :=
  (funext fun h => iter_stable d g h2 t b h h.1.isLt).symm

theorem iter_local {b n : ℕ} (d : A)
    (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option I))
    (h2 : ∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option Bool,
      (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → g s j = g t j)
    (j : Fin b × Fin n) (t t' : Fin b × Fin n → Option A)
    (ht : ∀ h : Fin b × Fin n, h.1 < j.1 → t h = t' h) :
    ∀ r : ℕ, ∀ h : Fin b × Fin n, h.1 < j.1 → iter d g t r h = iter d g t' r h := by
  intro r
  induction r with
  | zero => intro h hh; rfl
  | succ r ih =>
    intro h hh
    show syn d (g (iter d g t r)) t h = syn d (g (iter d g t' r)) t' h
    apply syn_congr
    intro k hk
    exact ⟨h2 k _ _ (fun h' hh' => ih h' (lt_trans hh' (lt_of_le_of_lt hk hh))),
      ht k (lt_of_le_of_lt hk hh)⟩

theorem err_sum {V : Type} [DecidableEq V] [Fintype I] {b n : ℕ} (P : Fin b × Fin n → Option I)
    (s : Fin b × Fin n → Option V) (y : I → V) :
    cnt (fun j => (s j).isSome ∧ ∃ i, P j = some i ∧ s j ≠ some (y i))
      = ∑ i, ∑ j, (if P j = some i then
          (match s j with | some c => if c = y i then 0 else 1 | none => 0) else 0) := by
  rw [Finset.sum_comm]
  apply cnt_eq_sum
  · rintro j ⟨hsome, i0, hP, hne⟩
    rw [hP]
    cases hs : s j with
    | none => rw [hs] at hsome; simp at hsome
    | some c =>
      rw [hs] at hne
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [if_neg]
      intro h
      exact hne (by rw [h])
  · intro j hQ
    cases hP : P j with
    | none => simp
    | some i0 =>
      cases hs : s j with
      | none => simp
      | some c =>
        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [if_pos]
        by_contra h
        exact hQ ⟨by simp [hs], i0, hP, by rw [hs]; intro h'; exact h (Option.some.inj h')⟩

theorem real_err [Fintype I] {b n : ℕ} (P : Fin b × Fin n → Option I)
    (t : Fin b × Fin n → Option A) (x : I → A) :
    cnt (fun j => (t j).isSome ∧ ∃ i, P j = some i ∧ t j ≠ some (x i))
      = ∑ i, ∑ u ∈ Finset.range (b * n), misW (ev (pos b n) P t i) (x i) u := by
  rw [err_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (ev_sum b n P t i (fun _ c => if c = x i then 0 else 1)).symm

theorem syn_none {b n : ℕ} (d : A) (P : Fin b × Fin n → Option I)
    (t : Fin b × Fin n → Option A) (j : Fin b × Fin n) (h : P j = none) : syn d P t j = none := by
  unfold syn
  rw [h]

theorem syn_some {b n : ℕ} (d : A) (P : Fin b × Fin n → Option I)
    (t : Fin b × Fin n → Option A) (j : Fin b × Fin n) (i : I) (h : P j = some i) :
    syn d P t j = (match t j with
      | some c => some (bmEmit (st d (ev (pos b n) P t i) (idx b n j)) c)
      | none => none) := by
  unfold syn
  rw [h]
  cases t j <;> rfl

theorem syn_err [Fintype I] {b n : ℕ} (d : A) (P : Fin b × Fin n → Option I)
    (t : Fin b × Fin n → Option A) (y : I → Bool) :
    cnt (fun j => (syn d P t j).isSome ∧ ∃ i, P j = some i ∧ syn d P t j ≠ some (y i))
      = ∑ i, ∑ u ∈ Finset.range (b * n), emW d (ev (pos b n) P t i) (y i) u := by
  rw [err_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ u ∈ Finset.range (b * n), emW d (ev (pos b n) P t i) (y i) u) = _ from
    ev_sum b n P t i (fun u c => if bmEmit (st d (ev (pos b n) P t i) u) c = y i then 0 else 1)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hP : P j = some i
  · rw [if_pos hP, if_pos hP, syn_some d P t j i hP]
    cases t j <;> rfl
  · rw [if_neg hP, if_neg hP]

end EV

theorem core {m a b n e z : ℕ} (d : Fin a)
    (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option (Fin m)))
    (dec : (Fin b × Fin n → Option Bool) → Bool)
    (h3 : ∀ x : Fin m → Bool, cnt (fun i => x i = true) ≤ 1 →
      ∀ t : Fin b × Fin n → Option Bool,
      (∀ j, g t j = none → t j = none) →
      cnt (fun j => (g t j).isSome ∧ (t j).isNone) ≤ z →
      cnt (fun j => (t j).isSome ∧ ∃ i, g t j = some i ∧ t j ≠ some (x i)) ≤ e →
      dec t = @decide (∃ i, x i = true) (Classical.propDecidable _))
    (P : Fin b × Fin n → Option (Fin m)) (t : Fin b × Fin n → Option (Fin a))
    (T : Fin b × Fin n → Option Bool) (hP : g T = P) (hT : T = syn d P t)
    (x : Fin m → Fin a)
    (hz : cnt (fun j => (P j).isSome ∧ (t j).isNone) ≤ z)
    (he : cnt (fun j => (t j).isSome ∧ ∃ i, P j = some i ∧ t j ≠ some (x i)) ≤ e) :
    (fun i => (st d (ev (pos b n) P t i) (b * n)).1) = x := by
  subst hT
  have hnone : ∀ j, g (syn d P t) j = none → syn d P t j = none := by
    intro j hj
    rw [hP] at hj
    exact syn_none d P t j hj
  have hz' : cnt (fun j => (g (syn d P t) j).isSome ∧ (syn d P t j).isNone) ≤ z := by
    rw [hP]
    refine le_of_eq_of_le (congrArg cnt (funext fun j => ?_)) hz
    cases hPj : P j with
    | none => simp
    | some i =>
      rw [syn_some d P t j i hPj]
      cases t j <;> rfl
  rw [real_err] at he
  have hsyn : ∀ y : Fin m → Bool,
      (∑ i, ∑ u ∈ Finset.range (b * n), emW d (ev (pos b n) P t i) (y i) u ≤ e) →
      cnt (fun i => y i = true) ≤ 1 →
      dec (syn d P t) = @decide (∃ i, y i = true) (Classical.propDecidable _) := by
    intro y hy hprom
    refine h3 y hprom (syn d P t) hnone hz' ?_
    rw [hP, syn_err]
    exact hy
  have h0 := hsyn (fun _ => false)
    (le_trans (Finset.sum_le_sum fun i _ =>
      le_trans (Nat.le_add_right _ _) (inv d _ (x i) (b * n)).1) he)
    (by rw [cnt_eq_sum _ (fun _ => 0)] <;> simp)
  funext i0
  show (st d (ev (pos b n) P t i0) (b * n)).1 = x i0
  by_contra hne
  have h1 := hsyn (fun i => decide (i = i0))
    (le_trans (Finset.sum_le_sum fun i _ => ?_) he) ?_
  · simp at h0 h1
    rw [h0] at h1
    exact absurd h1 (by simp)
  · by_cases hi : i = i0
    · subst hi
      simp only [decide_true]
      have key := inv d (ev (pos b n) P t i) (x i) (b * n)
      rw [key.2]
      have k1 := key.1
      rw [if_neg (fun h => hne h.symm)] at k1
      exact k1
    · simp only [hi, decide_false]
      exact le_trans (Nat.le_add_right _ _) (inv d _ (x i) (b * n)).1
  · rw [cnt_eq_sum _ (fun i => if i = i0 then 1 else 0)]
    · simp
    · intro j hj; simpa using hj
    · intro j hj; simpa using hj

theorem hard (m a b n e z : ℕ) (ha : 2 ≤ a)
    (allow : (Fin b × Fin n → Option (Fin m)) → Prop)
    (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option (Fin m)))
    (dec : (Fin b × Fin n → Option Bool) → Bool)
    (h1 : ∀ t, allow (g t))
    (h2 : ∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option Bool,
      (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → g s j = g t j)
    (h3 : ∀ x : Fin m → Bool, cnt (fun i => x i = true) ≤ 1 →
      ∀ t : Fin b × Fin n → Option Bool,
      (∀ j, g t j = none → t j = none) →
      cnt (fun j => (g t j).isSome ∧ (t j).isNone) ≤ z →
      cnt (fun j => (t j).isSome ∧ ∃ i, g t j = some i ∧ t j ≠ some (x i)) ≤ e →
      dec t = @decide (∃ i, x i = true) (Classical.propDecidable _)) :
    ∃ (f : (Fin b × Fin n → Option (Fin a)) → (Fin b × Fin n → Option (Fin m)))
      (decode : (Fin b × Fin n → Option (Fin a)) → (Fin m → Fin a)),
      (∀ t, allow (f t)) ∧
      (∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option (Fin a),
        (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → f s j = f t j) ∧
      ∀ x : Fin m → Fin a, True → ∀ t : Fin b × Fin n → Option (Fin a),
        (∀ j, f t j = none → t j = none) →
        cnt (fun j => (f t j).isSome ∧ (t j).isNone) ≤ z →
        cnt (fun j => (t j).isSome ∧ ∃ i, f t j = some i ∧ t j ≠ some (x i)) ≤ e →
        decode t = x := by
  have d : Fin a := ⟨0, by omega⟩
  refine ⟨fun t => g (iter d g t b),
    fun t i => (st d (ev (pos b n) (g (iter d g t b)) t i) (b * n)).1, fun t => h1 _, ?_, ?_⟩
  · intro j s t hst
    exact h2 j _ _ (fun h hh => iter_local d g h2 j s t hst b h hh)
  · intro x _ t _ hz he
    exact core d g dec h3 (g (iter d g t b)) t (iter d g t b) rfl (iter_fix d g h2 t) x hz he

def enc (a : ℕ) (ha : 2 ≤ a) (v : Bool) : Fin a :=
  if v = true then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem enc_inj (a : ℕ) (ha : 2 ≤ a) (v w : Bool) (h : enc a ha v = enc a ha w) : v = w := by
  cases v <;> cases w <;> simp [enc, Fin.ext_iff] at h ⊢

theorem easy (m a b n e z : ℕ) (ha : 2 ≤ a)
    (allow : (Fin b × Fin n → Option (Fin m)) → Prop)
    (f : (Fin b × Fin n → Option (Fin a)) → (Fin b × Fin n → Option (Fin m)))
    (decode : (Fin b × Fin n → Option (Fin a)) → (Fin m → Fin a))
    (h1 : ∀ t, allow (f t))
    (h2 : ∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option (Fin a),
        (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → f s j = f t j)
    (h3 : ∀ x : Fin m → Fin a, True → ∀ t : Fin b × Fin n → Option (Fin a),
        (∀ j, f t j = none → t j = none) →
        cnt (fun j => (f t j).isSome ∧ (t j).isNone) ≤ z →
        cnt (fun j => (t j).isSome ∧ ∃ i, f t j = some i ∧ t j ≠ some (x i)) ≤ e →
        decode t = x) :
    ∃ (g : (Fin b × Fin n → Option Bool) → (Fin b × Fin n → Option (Fin m)))
      (dec : (Fin b × Fin n → Option Bool) → Bool),
      (∀ t, allow (g t)) ∧
      (∀ j : Fin b × Fin n, ∀ s t : Fin b × Fin n → Option Bool,
        (∀ h : Fin b × Fin n, h.1 < j.1 → s h = t h) → g s j = g t j) ∧
      ∀ x : Fin m → Bool, cnt (fun i => x i = true) ≤ 1 →
      ∀ t : Fin b × Fin n → Option Bool,
      (∀ j, g t j = none → t j = none) →
      cnt (fun j => (g t j).isSome ∧ (t j).isNone) ≤ z →
      cnt (fun j => (t j).isSome ∧ ∃ i, g t j = some i ∧ t j ≠ some (x i)) ≤ e →
      dec t = @decide (∃ i, x i = true) (Classical.propDecidable _) := by
  refine ⟨fun t => f (fun j => (t j).map (enc a ha)),
    fun t => decide (∃ i, decode (fun j => (t j).map (enc a ha)) i = enc a ha true),
    fun t => h1 _, ?_, ?_⟩
  · intro j s t hst
    exact h2 j _ _ (fun h hh => by simp only [hst h hh])
  · intro x _ t hnone hz he
    have key := h3 (fun i => enc a ha (x i)) trivial (fun j => (t j).map (enc a ha))
      (fun j hj => by simp only [hnone j hj, Option.map_none])
      (le_of_eq_of_le (congrArg cnt (funext fun j => by simp)) hz)
      (le_of_eq_of_le (congrArg cnt (funext fun j => by
        cases htj : t j with
        | none => simp
        | some c =>
          simp only [Option.map_some, Option.isSome_some, ne_eq, Option.some.injEq, true_and]
          apply propext
          constructor
          · rintro ⟨i, hi, hne⟩
            exact ⟨i, hi, fun h => hne (by rw [h])⟩
          · rintro ⟨i, hi, hne⟩
            exact ⟨i, hi, fun h => hne (enc_inj a ha _ _ h)⟩)) he)
    show decide _ = _
    rw [key]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, enc_inj a ha _ _ hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by show enc a ha (x i) = _; rw [hi]⟩

end PEqualNP.Outside.L_lib_2112

theorem PEqualNP.Outside.L_lib_2112 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a b n e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let J := Fin b × Fin n
let Plan := J → Option I
∀ allow : Plan → Prop,
let play := fun (V X : Type) (promise : (I → V) → Prop) (target : (I → V) → X) =>
  let Trace := J → Option V
  ∃ (f : Trace → Plan) (decode : Trace → X),
    (∀ t, allow (f t)) ∧
    (∀ j : J, ∀ s t : Trace, (∀ h : J, h.1 < j.1 → s h = t h) → f s j = f t j) ∧
    ∀ x : I → V, promise x → ∀ t : Trace,
      (∀ j, f t j = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f t j).isSome ∧ (t j).isNone)).card ≤ z →
      ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f t j = some i ∧ t j ≠ some (x i))).card ≤ e →
      decode t = target x
(play (Fin a) (I → Fin a) (fun _ => True) (fun x => x)) ↔
play Bool Bool (fun x => ((Finset.univ : Finset I).filter (fun i => x i = true)).card ≤ 1)
  (fun x => decide (∃ i, x i = true))) := by
  intro m a b n e z _ ha I J Plan allow play
  constructor
  · rintro ⟨f, decode, h1, h2, h3⟩
    exact PEqualNP.Outside.L_lib_2112.easy m a b n e z ha allow f decode h1 h2 h3
  · rintro ⟨g, dec, h1, h2, h3⟩
    exact PEqualNP.Outside.L_lib_2112.hard m a b n e z ha allow g dec h1 h2 h3
