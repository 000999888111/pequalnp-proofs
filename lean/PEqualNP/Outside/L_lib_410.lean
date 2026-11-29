import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_410

lemma bx1 : ∀ a b c : Bool, (xor a b = c) ↔ (a = xor b c) := by decide
lemma bx2 : ∀ a c : Bool, xor (!a) c = !(xor a c) := by decide
lemma bx3 : ∀ X t : Bool, xor X (xor t true) = !(xor X t) := by decide
lemma bx4 : ∀ X t : Bool, xor X (xor t false) = xor X t := by decide
lemma bx5 : ∀ a b : Bool, xor (!a) (!b) = xor a b := by decide
lemma bx6 : ∀ a b : Bool, xor a b = false → a = b := by decide
lemma bx7 : ∀ a b : Bool, xor a b = true → ¬ (a = b) := by decide
lemma bx8 : ∀ a : Bool, ¬ (a = true) → a = false := by decide
lemma bx9 : ∀ x v : Bool, ¬ (x = v) → (!x) = v := by decide
lemma bx10 : ∀ a b : Bool, ¬ (a = b) → a = !b := by decide
lemma bx11 : ∀ a : Bool, (!a) ≠ a := by decide

def zb (b : Bool) : ZMod 2 := if b then 1 else 0

lemma zb_xor : ∀ a b : Bool, zb (xor a b) = zb a + zb b := by decide
lemma zb_ne : ∀ a b : Bool, a ≠ b → zb a + zb b = 1 := by decide
lemma zb_false : zb false = 0 := rfl
lemma zb_true : zb true = 1 := rfl
lemma zz : ∀ u : ZMod 2, u + u = 0 := by decide
lemma zadd1 : ∀ u : ZMod 2, u + 1 ≠ u := by decide

lemma fold_zb : ∀ (L : List Bool) (b : Bool), zb (L.foldl xor b) = zb b + (L.map zb).sum := by
  intro L
  induction L with
  | nil => intro b; simp
  | cons a L ih =>
    intro b
    rw [List.foldl_cons, ih, zb_xor, List.map_cons, List.sum_cons, add_assoc]

lemma sign_zb (m : ℕ) (edge : Fin m → Bool → Bool) :
    zb ((List.ofFn (fun label : Fin m => edge label false)).foldl xor false)
      = Finset.univ.sum (fun j : Fin m => zb (edge j false)) := by
  rw [fold_zb, List.map_ofFn, List.sum_ofFn, zb_false, zero_add] <;> rfl

def nx (m : ℕ) (hm : 0 < m) (index : Fin m) : Fin m := ⟨(index.val + 1) % m, Nat.mod_lt _ hm⟩

def inc (m : ℕ) (hm : 0 < m) (twist : Bool) (ports : Fin m → Bool) (node : Fin m) : Bool :=
  xor (ports (nx m hm node)) (if node.val + 1 = m then twist else false)

def wt (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j : Fin m) : ℕ :=
  if s j = edge j (inc m hm twist s j) then (1 : ℕ)
  else if allow j (inc m hm twist s j) then 2 else 0

def Wt (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) : ℕ :=
  Finset.univ.prod (fun j : Fin m => wt m hm edge allow twist s j)

def tot (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool) : ℕ :=
  Finset.univ.sum (fun s : Fin m → Bool => Wt m hm edge allow twist s)

def en (m : ℕ) (allow : Fin m → Bool → Bool) : ℕ :=
  (Finset.univ.filter (fun q : Fin m × Bool => allow q.1 q.2 = true)).card

def Mv (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool) (s : Fin m → Bool)
    (j : Fin m) : Bool :=
  xor (s j) (edge j (inc m hm twist s j))

def Et (m : ℕ) (edge : Fin m → Bool → Bool) (twist : Bool) (t : Fin m → Bool) (i : ℕ)
    (b : Bool) : Bool :=
  if h : i < m then xor (edge ⟨i, h⟩ (xor b (if i + 1 = m then twist else false))) (t ⟨i, h⟩)
  else b

def SolE (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (s : Fin m → Bool) : Prop :=
  ∀ j : Fin m, s j = E j.val (s (nx m hm j))

def Hc (E : ℕ → Bool → Bool) (m : ℕ) (v : Bool) : ℕ → Bool
  | 0 => E (m - 1) v
  | k + 1 => E (m - 2 - k) (Hc E m v k)

def sN (m : ℕ) (s : Fin m → Bool) (i : ℕ) : Bool := if h : i < m then s ⟨i, h⟩ else false

def cmp (m : ℕ) (s : Fin m → Bool) : Fin m → Bool := fun j => !(s j)

def flipL (m : ℕ) (t : Fin m → Bool) (j : Fin m) : Bool := xor (t j) (decide (j.val + 1 = m))

lemma Mv_iff (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (s t : Fin m → Bool) :
    Mv m hm edge twist s = t ↔ SolE m hm (Et m edge twist t) s := by
  unfold SolE
  rw [funext_iff]
  refine forall_congr' (fun j => ?_)
  unfold Et
  rw [dif_pos j.isLt]
  exact bx1 (s j) (edge j (inc m hm twist s j)) (t j)

lemma sN_val (m : ℕ) (s : Fin m → Bool) (j : Fin m) : sN m s j.val = s j :=
  dif_pos j.isLt

lemma sol_nat (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (s : Fin m → Bool)
    (hs : SolE m hm E s) (i : ℕ) (hi : i < m) :
    sN m s i = E i (sN m s ((i + 1) % m)) :=
  (sN_val m s ⟨i, hi⟩).trans ((hs ⟨i, hi⟩).trans
    (congrArg (E i) (sN_val m s (nx m hm ⟨i, hi⟩)).symm))

lemma chainA (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (s : Fin m → Bool)
    (hs : SolE m hm E s) : ∀ k, k < m → sN m s (m - 1 - k) = Hc E m (sN m s 0) k := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := sol_nat m hm E s hs (m - 1) (by omega)
    have e : (m - 1 + 1) % m = 0 := by
      rw [Nat.sub_add_cancel hm]
      exact Nat.mod_self m
    rw [e] at h
    exact h
  | succ k ih =>
    intro hk
    have h := sol_nat m hm E s hs (m - 1 - (k + 1)) (by omega)
    have e : (m - 1 - (k + 1) + 1) % m = m - 1 - k := by
      have e' : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
      rw [e']
      exact Nat.mod_eq_of_lt (by omega)
    rw [e, ih (by omega)] at h
    have e2 : m - 1 - (k + 1) = m - 2 - k := by omega
    exact h.trans (congrArg (fun i => E i (Hc E m (sN m s 0) k)) e2)

lemma chainB (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (v : Bool)
    (hv : Hc E m v (m - 1) = v) :
    ∃ s : Fin m → Bool, SolE m hm E s ∧ s ⟨0, hm⟩ = v := by
  refine ⟨fun j => Hc E m v (m - 1 - j.val), fun j => ?_, hv⟩
  show Hc E m v (m - 1 - j.val) = E j.val (Hc E m v (m - 1 - (j.val + 1) % m))
  have hj := j.isLt
  by_cases hlast : j.val + 1 = m
  · have e1 : (j.val + 1) % m = 0 := by
      rw [hlast]
      exact Nat.mod_self m
    have e2 : m - 1 - j.val = 0 := by omega
    have e3 : j.val = m - 1 := by omega
    rw [e1, e2, Nat.sub_zero, hv, e3] <;> rfl
  · have hlt : j.val + 1 < m := by omega
    have e1 : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hlt
    have e2 : m - 1 - j.val = (m - 1 - (j.val + 1)) + 1 := by omega
    have e3 : m - 2 - (m - 1 - (j.val + 1)) = j.val := by omega
    rw [e1, e2]
    show E (m - 2 - (m - 1 - (j.val + 1))) (Hc E m v (m - 1 - (j.val + 1))) = _
    rw [e3]

lemma sol_fix (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (s : Fin m → Bool)
    (hs : SolE m hm E s) : Hc E m (s ⟨0, hm⟩) (m - 1) = s ⟨0, hm⟩ := by
  have h := chainA m hm E s hs (m - 1) (by omega)
  have e : m - 1 - (m - 1) = 0 := by omega
  rw [e] at h
  have h0 : sN m s 0 = s ⟨0, hm⟩ := sN_val m s ⟨0, hm⟩
  rw [h0] at h
  exact h.symm

lemma sol_unique (m : ℕ) (hm : 0 < m) (E : ℕ → Bool → Bool) (s s' : Fin m → Bool)
    (hs : SolE m hm E s) (hs' : SolE m hm E s') (h0 : s ⟨0, hm⟩ = s' ⟨0, hm⟩) : s = s' := by
  funext j
  have hj := j.isLt
  have a := chainA m hm E s hs (m - 1 - j.val) (by omega)
  have b := chainA m hm E s' hs' (m - 1 - j.val) (by omega)
  have e : m - 1 - (m - 1 - j.val) = j.val := by omega
  have a0 : sN m s 0 = s ⟨0, hm⟩ := sN_val m s ⟨0, hm⟩
  have b0 : sN m s' 0 = s' ⟨0, hm⟩ := sN_val m s' ⟨0, hm⟩
  rw [e, sN_val, a0] at a
  rw [e, sN_val, b0] at b
  rw [a, b, h0]

lemma edge_not (m : ℕ) (edge : Fin m → Bool → Bool) (hb : ∀ j, edge j false ≠ edge j true)
    (j : Fin m) (b : Bool) : edge j (!b) = !(edge j b) := by
  have h := hb j
  cases b
  · show edge j true = !(edge j false)
    cases h1 : edge j false <;> cases h2 : edge j true <;> simp_all
  · show edge j false = !(edge j true)
    cases h1 : edge j false <;> cases h2 : edge j true <;> simp_all

lemma edge_aff (m : ℕ) (edge : Fin m → Bool → Bool) (hb : ∀ j, edge j false ≠ edge j true)
    (j : Fin m) (b : Bool) : edge j b = xor b (edge j false) := by
  have h := hb j
  cases b
  · show edge j false = xor false (edge j false)
    cases edge j false <;> rfl
  · show edge j true = xor true (edge j false)
    cases h1 : edge j false <;> cases h2 : edge j true <;> simp_all

lemma Et_not (m : ℕ) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (t : Fin m → Bool) (i : ℕ) (b : Bool) :
    Et m edge twist t i (!b) = !(Et m edge twist t i b) := by
  unfold Et
  by_cases h : i < m
  · rw [dif_pos h, dif_pos h, bx2, edge_not m edge hb, bx2]
  · rw [dif_neg h, dif_neg h]

lemma Et_flip (m : ℕ) (edge : Fin m → Bool → Bool) (twist : Bool) (t : Fin m → Bool) (i : ℕ)
    (b : Bool) :
    Et m edge twist (flipL m t) i b
      = if i + 1 = m then !(Et m edge twist t i b) else Et m edge twist t i b := by
  unfold Et
  by_cases h : i < m
  · rw [dif_pos h, dif_pos h]
    show xor (edge ⟨i, h⟩ (xor b (if i + 1 = m then twist else false)))
        (xor (t ⟨i, h⟩) (decide (i + 1 = m)))
      = if i + 1 = m then !(xor (edge ⟨i, h⟩ (xor b (if i + 1 = m then twist else false)))
          (t ⟨i, h⟩))
        else xor (edge ⟨i, h⟩ (xor b (if i + 1 = m then twist else false))) (t ⟨i, h⟩)
    generalize edge ⟨i, h⟩ (xor b (if i + 1 = m then twist else false)) = X
    by_cases h1 : i + 1 = m
    · rw [if_pos h1, decide_eq_true h1]
      exact bx3 _ _
    · rw [if_neg h1, decide_eq_false h1]
      exact bx4 _ _
  · rw [dif_neg h, dif_neg h, if_neg (show ¬ (i + 1 = m) by omega)]

lemma Hc_flip (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (t : Fin m → Bool) (v : Bool) :
    ∀ k, k < m → Hc (Et m edge twist (flipL m t)) m v k = !(Hc (Et m edge twist t) m v k) := by
  intro k
  induction k with
  | zero =>
    intro _
    show Et m edge twist (flipL m t) (m - 1) v = !(Et m edge twist t (m - 1) v)
    rw [Et_flip, if_pos (Nat.sub_add_cancel hm)]
  | succ k ih =>
    intro hk
    show Et m edge twist (flipL m t) (m - 2 - k) (Hc (Et m edge twist (flipL m t)) m v k)
      = !(Et m edge twist t (m - 2 - k) (Hc (Et m edge twist t) m v k))
    rw [ih (by omega), Et_flip, if_neg (show ¬ (m - 2 - k + 1 = m) by omega),
      Et_not m edge twist hb]

lemma nx_inj (m : ℕ) (hm : 0 < m) : Function.Injective (nx m hm) := by
  intro i j h
  have h' : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases a : i.val + 1 = m <;> by_cases b : j.val + 1 = m
  · omega
  · rw [a, Nat.mod_self, Nat.mod_eq_of_lt (show j.val + 1 < m by omega)] at h'
    omega
  · rw [b, Nat.mod_self, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)] at h'
    omega
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < m by omega),
      Nat.mod_eq_of_lt (show j.val + 1 < m by omega)] at h'
    omega

lemma nx_bij (m : ℕ) (hm : 0 < m) : Function.Bijective (nx m hm) :=
  ⟨nx_inj m hm, Finite.injective_iff_surjective.mp (nx_inj m hm)⟩

lemma sum_last (m : ℕ) (hm : 0 < m) (c : ZMod 2) :
    (Finset.univ.sum fun j : Fin m => if j.val + 1 = m then c else 0) = c := by
  have hc : ∀ j : Fin m, (if j.val + 1 = m then c else 0)
      = if j = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) then c else 0 := by
    intro j
    have hj := j.isLt
    by_cases h : j.val + 1 = m
    · rw [if_pos h, if_pos (Fin.ext (by show j.val = m - 1; omega))]
    · rw [if_neg h, if_neg (fun e => h (by rw [e]; show m - 1 + 1 = m; omega))]
  rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma par_M (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (s : Fin m → Bool) :
    (Finset.univ.sum fun j : Fin m => zb (Mv m hm edge twist s j))
      = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) := by
  have hterm : ∀ j : Fin m, zb (Mv m hm edge twist s j)
      = zb (s j) + zb (s (nx m hm j)) + (if j.val + 1 = m then zb twist else 0)
        + zb (edge j false) := by
    intro j
    unfold Mv inc
    rw [edge_aff m edge hb, zb_xor, zb_xor, zb_xor]
    by_cases h : j.val + 1 = m
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, zb_false]
      ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have h1 : (Finset.univ.sum fun j : Fin m => zb (s (nx m hm j)))
      = Finset.univ.sum fun j : Fin m => zb (s j) :=
    Function.Bijective.sum_comp (nx_bij m hm) (fun j => zb (s j))
  rw [h1, sum_last m hm (zb twist), zz, zero_add]

lemma par_of (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (s t : Fin m → Bool)
    (h : Mv m hm edge twist s = t) :
    (Finset.univ.sum fun j : Fin m => zb (t j))
      = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) := by
  subst h
  exact par_M m hm edge twist hb s

lemma fix_of_par (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (t : Fin m → Bool)
    (hpar : (Finset.univ.sum fun j : Fin m => zb (t j))
      = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false))) :
    ∀ v, Hc (Et m edge twist t) m v (m - 1) = v := by
  intro v
  by_contra hne
  have hfl := Hc_flip m hm edge twist hb t v (m - 1) (by omega)
  have hv : Hc (Et m edge twist (flipL m t)) m v (m - 1) = v := by
    rw [hfl]
    exact bx9 _ _ hne
  obtain ⟨s, hs, -⟩ := chainB m hm (Et m edge twist (flipL m t)) v hv
  have hM := (Mv_iff m hm edge twist s (flipL m t)).mpr hs
  have hp := par_of m hm edge twist hb s (flipL m t) hM
  have hsum : (Finset.univ.sum fun j : Fin m => zb (flipL m t j))
      = (Finset.univ.sum fun j : Fin m => zb (t j)) + 1 := by
    have hterm : ∀ j : Fin m, zb (flipL m t j)
        = zb (t j) + (if j.val + 1 = m then (1 : ZMod 2) else 0) := by
      intro j
      unfold flipL
      rw [zb_xor]
      by_cases h : j.val + 1 = m
      · rw [if_pos h, decide_eq_true h, zb_true]
      · rw [if_neg h, decide_eq_false h, zb_false]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, sum_last m hm 1]
  rw [hsum, hpar] at hp
  exact zadd1 _ hp

lemma inc_cmp (m : ℕ) (hm : 0 < m) (twist : Bool) (s : Fin m → Bool) (j : Fin m) :
    inc m hm twist (cmp m s) j = !(inc m hm twist s j) := by
  show xor (!(s (nx m hm j))) (if j.val + 1 = m then twist else false)
    = !(xor (s (nx m hm j)) (if j.val + 1 = m then twist else false))
  exact bx2 _ _

lemma Mv_cmp (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (s : Fin m → Bool) :
    Mv m hm edge twist (cmp m s) = Mv m hm edge twist s := by
  funext j
  show xor (!(s j)) (edge j (inc m hm twist (cmp m s) j)) = xor (s j) (edge j (inc m hm twist s j))
  rw [inc_cmp, edge_not m edge hb, bx5]

lemma cmp_ne (m : ℕ) (hm : 0 < m) (s : Fin m → Bool) : cmp m s ≠ s :=
  fun h => bx11 (s ⟨0, hm⟩) (congrFun h ⟨0, hm⟩)

lemma fiber (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true) (t : Fin m → Bool)
    (hpar : (Finset.univ.sum fun j : Fin m => zb (t j))
      = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false))) :
    ∃ s : Fin m → Bool, Mv m hm edge twist s = t ∧ Mv m hm edge twist (cmp m s) = t ∧
      ∀ s' : Fin m → Bool, Mv m hm edge twist s' = t → (s' = s ∨ s' = cmp m s) := by
  have hfix := fix_of_par m hm edge twist hb t hpar
  obtain ⟨s, hs, -⟩ := chainB m hm (Et m edge twist t) false (hfix false)
  have h1 : Mv m hm edge twist s = t := (Mv_iff m hm edge twist s t).mpr hs
  have h2 : Mv m hm edge twist (cmp m s) = t := by
    rw [Mv_cmp m hm edge twist hb s]
    exact h1
  refine ⟨s, h1, h2, fun s' hs' => ?_⟩
  have hs'' := (Mv_iff m hm edge twist s' t).mp hs'
  by_cases h0 : s' ⟨0, hm⟩ = s ⟨0, hm⟩
  · left
    exact sol_unique m hm _ s' s hs'' hs h0
  · right
    exact sol_unique m hm _ s' (cmp m s) hs'' ((Mv_iff m hm edge twist (cmp m s) t).mp h2)
      (bx10 _ _ h0)

lemma wt_ok (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j : Fin m) (h : Mv m hm edge twist s j = false) :
    wt m hm edge allow twist s j = 1 := by
  unfold wt
  rw [if_pos (bx6 (s j) (edge j (inc m hm twist s j)) h)]

lemma wt_bad (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j : Fin m) (h : Mv m hm edge twist s j = true) :
    wt m hm edge allow twist s j = if allow j (inc m hm twist s j) then 2 else 0 := by
  unfold wt
  rw [if_neg (bx7 (s j) (edge j (inc m hm twist s j)) h)]

lemma wt_bad_dvd (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j : Fin m) (h : Mv m hm edge twist s j = true) :
    2 ∣ wt m hm edge allow twist s j := by
  rw [wt_bad m hm edge allow twist s j h]
  split_ifs <;> simp

lemma W_one (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (h : ∀ j, Mv m hm edge twist s j = false) :
    Wt m hm edge allow twist s = 1 :=
  Finset.prod_eq_one (fun j _ => wt_ok m hm edge allow twist s j (h j))

lemma W_dvd4 (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j1 j2 : Fin m) (hne : j1 ≠ j2)
    (h1 : Mv m hm edge twist s j1 = true) (h2 : Mv m hm edge twist s j2 = true) :
    4 ∣ Wt m hm edge allow twist s := by
  have hsub := Finset.prod_dvd_prod_of_subset ({j1, j2} : Finset (Fin m)) Finset.univ
    (fun j => wt m hm edge allow twist s j) (Finset.subset_univ _)
  rw [Finset.prod_pair hne] at hsub
  exact (mul_dvd_mul (wt_bad_dvd m hm edge allow twist s j1 h1)
    (wt_bad_dvd m hm edge allow twist s j2 h2)).trans hsub

lemma W_dvd8 (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j1 j2 j3 : Fin m) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (h1 : Mv m hm edge twist s j1 = true) (h2 : Mv m hm edge twist s j2 = true)
    (h3 : Mv m hm edge twist s j3 = true) :
    8 ∣ Wt m hm edge allow twist s := by
  have hsub := Finset.prod_dvd_prod_of_subset ({j1, j2, j3} : Finset (Fin m)) Finset.univ
    (fun j => wt m hm edge allow twist s j) (Finset.subset_univ _)
  have hni : j1 ∉ ({j2, j3} : Finset (Fin m)) := by simp [h12, h13]
  rw [Finset.prod_insert hni, Finset.prod_pair h23] at hsub
  exact (mul_dvd_mul (wt_bad_dvd m hm edge allow twist s j1 h1)
    (mul_dvd_mul (wt_bad_dvd m hm edge allow twist s j2 h2)
      (wt_bad_dvd m hm edge allow twist s j3 h3))).trans hsub

lemma W_single (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) (j : Fin m) (h : ∀ i, Mv m hm edge twist s i = decide (i = j)) :
    Wt m hm edge allow twist s = if allow j (inc m hm twist s j) then 2 else 0 := by
  unfold Wt
  rw [Finset.prod_eq_single j]
  · exact wt_bad m hm edge allow twist s j (by rw [h j]; exact decide_eq_true rfl)
  · intro i _ hij
    exact wt_ok m hm edge allow twist s i (by rw [h i]; exact decide_eq_false hij)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma mis_card (m : ℕ) (hm : 0 < m) (edge : Fin m → Bool → Bool) (twist : Bool)
    (s : Fin m → Bool) :
    (((Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card : ℕ) : ZMod 2)
      = Finset.univ.sum (fun j : Fin m => zb (Mv m hm edge twist s j)) := by
  rw [Finset.natCast_card_filter] <;> rfl

lemma Hc_const (E : ℕ → Bool → Bool) (m j0 : ℕ) (hj0 : j0 < m)
    (hc : ∀ b b', E j0 b = E j0 b') :
    ∀ (v v' : Bool) (k : ℕ), m - 1 - j0 ≤ k → k < m → Hc E m v k = Hc E m v' k := by
  intro v v' k
  induction k with
  | zero =>
    intro h1 _
    have e : m - 1 = j0 := by omega
    show E (m - 1) v = E (m - 1) v'
    rw [e]
    exact hc v v'
  | succ k ih =>
    intro h1 h2
    show E (m - 2 - k) (Hc E m v k) = E (m - 2 - k) (Hc E m v' k)
    by_cases hk : m - 1 - j0 ≤ k
    · rw [ih hk (by omega)]
    · have e : m - 2 - k = j0 := by omega
      rw [e]
      exact hc _ _

lemma Et_const (m : ℕ) (edge : Fin m → Bool → Bool) (twist : Bool) (j0 : Fin m)
    (h : edge j0 false = edge j0 true) (t : Fin m → Bool) (b b' : Bool) :
    Et m edge twist t j0.val b = Et m edge twist t j0.val b' := by
  have hc : ∀ x y : Bool, edge j0 x = edge j0 y := by
    intro x y
    cases x <;> cases y <;> simp [h]
  unfold Et
  rw [dif_pos j0.isLt, dif_pos j0.isLt]
  exact congrArg (fun x => xor x (t j0)) (hc _ _)

lemma tot_split (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool) :
    ∃ K : ℕ, tot m hm edge allow twist
      = (Finset.univ.filter
          (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false)).card + 2 * K := by
  have hd : 2 ∣ Finset.sum (Finset.univ.filter
      (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false))ᶜ
      (fun s => Wt m hm edge allow twist s) := by
    refine Finset.dvd_sum (fun s hs => ?_)
    have hne : Mv m hm edge twist s ≠ fun _ => false :=
      fun h => (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    obtain ⟨j, hj⟩ : ∃ j, Mv m hm edge twist s j = true := by
      by_contra hcon
      exact hne (funext (fun j => bx8 _ (fun h => hcon ⟨j, h⟩)))
    exact (wt_bad_dvd m hm edge allow twist s j hj).trans
      (Finset.dvd_prod_of_mem (fun j => wt m hm edge allow twist s j) (Finset.mem_univ j))
  obtain ⟨K, hK⟩ := hd
  refine ⟨K, ?_⟩
  unfold tot
  rw [← Finset.sum_add_sum_compl (Finset.univ.filter
    (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false)), hK]
  congr 1
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl (fun s hs => W_one m hm edge allow twist s
    (fun j => congrFun (Finset.mem_filter.mp hs).2 j))

theorem part1 (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool) :
    tot m hm edge allow twist % 2 = 1 ↔ ∃ j, edge j false = edge j true := by
  obtain ⟨K, hK⟩ := tot_split m hm edge allow twist
  constructor
  · intro hodd
    by_contra hcon
    have hb : ∀ j, edge j false ≠ edge j true := fun j h => hcon ⟨j, h⟩
    by_cases hp : zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) = 0
    · have hpar0 : (Finset.univ.sum fun j : Fin m => zb ((fun _ => false : Fin m → Bool) j))
          = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) := by
        rw [hp]
        exact Finset.sum_eq_zero (fun j _ => zb_false)
      obtain ⟨s0, h0, h0c, hall⟩ := fiber m hm edge twist hb (fun _ => false) hpar0
      have hF : Finset.univ.filter
          (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false)
          = {s0, cmp m s0} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · exact hall s
        · rintro (h | h)
          · rw [h]; exact h0
          · rw [h]; exact h0c
      rw [hF, Finset.card_pair (cmp_ne m hm s0).symm] at hK
      omega
    · have hF : Finset.univ.filter
          (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun s _ h => hp ?_)
        have hpo := par_of m hm edge twist hb s (fun _ => false) h
        rw [← hpo]
        exact Finset.sum_eq_zero (fun j _ => zb_false)
      rw [hF, Finset.card_empty] at hK
      omega
  · rintro ⟨j0, hj0⟩
    have hG : ∀ v v' : Bool, Hc (Et m edge twist (fun _ => false)) m v (m - 1)
        = Hc (Et m edge twist (fun _ => false)) m v' (m - 1) := fun v v' =>
      Hc_const (Et m edge twist (fun _ => false)) m j0.val j0.isLt
        (Et_const m edge twist j0 hj0 (fun _ => false)) v v' (m - 1) (by omega) (by omega)
    obtain ⟨ss, hss, hss0⟩ := chainB m hm (Et m edge twist (fun _ => false))
      (Hc (Et m edge twist (fun _ => false)) m false (m - 1)) (hG _ _)
    have hF : Finset.univ.filter
        (fun s : Fin m → Bool => Mv m hm edge twist s = fun _ => false) = {ss} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hsol := (Mv_iff m hm edge twist s (fun _ => false)).mp h
        have hf := sol_fix m hm _ s hsol
        have h00 : s ⟨0, hm⟩ = ss ⟨0, hm⟩ := by
          rw [hss0]
          exact hf.symm.trans (hG _ _)
        exact sol_unique m hm _ s ss hsol hss h00
      · intro h
        rw [h]
        exact (Mv_iff m hm edge twist ss (fun _ => false)).mpr hss
    rw [hF, Finset.card_singleton] at hK
    omega

theorem caseA (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true)
    (hts : zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) = 0) :
    tot m hm edge allow twist % 4 = 2 := by
  have hpar0 : (Finset.univ.sum fun j : Fin m => zb ((fun _ => false : Fin m → Bool) j))
      = zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) := by
    rw [hts]
    exact Finset.sum_eq_zero (fun j _ => zb_false)
  obtain ⟨s0, h0, h0c, hall⟩ := fiber m hm edge twist hb (fun _ => false) hpar0
  have e1 : Wt m hm edge allow twist s0 = 1 :=
    W_one m hm edge allow twist s0 (fun j => congrFun h0 j)
  have e2 : Wt m hm edge allow twist (cmp m s0) = 1 :=
    W_one m hm edge allow twist (cmp m s0) (fun j => congrFun h0c j)
  have hd : 4 ∣ Finset.sum ({s0, cmp m s0} : Finset (Fin m → Bool))ᶜ
      (fun s => Wt m hm edge allow twist s) := by
    refine Finset.dvd_sum (fun s hs => ?_)
    have hns := Finset.mem_compl.mp hs
    have hne : Mv m hm edge twist s ≠ fun _ => false := by
      intro h
      apply hns
      rcases hall s h with h' | h'
      · rw [h']
        exact Finset.mem_insert_self _ _
      · rw [h']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hc := mis_card m hm edge twist s
    rw [par_M m hm edge twist hb s, hts] at hc
    have heven := ZMod.natCast_eq_zero_iff_even.mp hc
    obtain ⟨j, hj⟩ : ∃ j, Mv m hm edge twist s j = true := by
      by_contra hcon
      exact hne (funext (fun j => bx8 _ (fun h => hcon ⟨j, h⟩)))
    have hpos : 0 < (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have h2 : 1 < (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card := by
      obtain ⟨r, hr⟩ := heven
      omega
    obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.mp h2
    exact W_dvd4 m hm edge allow twist s a b hab (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb').2
  obtain ⟨k, hk⟩ := hd
  unfold tot
  rw [← Finset.sum_add_sum_compl ({s0, cmp m s0} : Finset (Fin m → Bool)),
    Finset.sum_pair (cmp_ne m hm s0).symm, e1, e2, hk]
  omega

theorem caseB (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool)
    (hb : ∀ j, edge j false ≠ edge j true)
    (hts : zb twist + Finset.univ.sum (fun j : Fin m => zb (edge j false)) = 1) :
    (0 < tot m hm edge allow twist ↔ 0 < en m allow) ∧
      tot m hm edge allow twist % 8 = (2 * en m allow) % 8 := by
  have hodd : ∀ s : Fin m → Bool,
      Odd (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card := by
    intro s
    apply ZMod.natCast_eq_one_iff_odd.mp
    rw [mis_card, par_M m hm edge twist hb s, hts]
  have hfib : ∀ j : Fin m, ∃ sj : Fin m → Bool,
      Mv m hm edge twist sj = (fun i => decide (i = j)) ∧
      Mv m hm edge twist (cmp m sj) = (fun i => decide (i = j)) ∧
      ∀ s' : Fin m → Bool, Mv m hm edge twist s' = (fun i => decide (i = j)) →
        (s' = sj ∨ s' = cmp m sj) := by
    intro j
    refine fiber m hm edge twist hb (fun i => decide (i = j)) ?_
    rw [hts, Finset.sum_eq_single j]
    · rw [decide_eq_true rfl, zb_true]
    · intro i _ hij
      rw [decide_eq_false hij, zb_false]
    · intro h
      exact absurd (Finset.mem_univ j) h
  choose sj hsj hsjc hsjall using hfib
  have hdec : ∀ s : Fin m → Bool, ∃ k : ℕ, Wt m hm edge allow twist s
      = (Finset.univ.sum fun j : Fin m =>
          if Mv m hm edge twist s = (fun i => decide (i = j)) then Wt m hm edge allow twist s
          else 0) + 8 * k := by
    intro s
    by_cases hex : ∃ j : Fin m, Mv m hm edge twist s = fun i => decide (i = j)
    · obtain ⟨j, hj⟩ := hex
      refine ⟨0, ?_⟩
      rw [Finset.sum_eq_single j]
      · rw [if_pos hj, Nat.mul_zero, Nat.add_zero]
      · intro j' _ hne
        refine if_neg (fun h' => hne ?_)
        have e := congrFun (hj.symm.trans h') j'
        have h3 : decide (j' = j) = true := e.trans (decide_eq_true rfl)
        exact of_decide_eq_true h3
      · intro h
        exact absurd (Finset.mem_univ j) h
    · have hz : (Finset.univ.sum fun j : Fin m =>
          if Mv m hm edge twist s = (fun i => decide (i = j)) then Wt m hm edge allow twist s
          else 0) = 0 := Finset.sum_eq_zero (fun j _ => if_neg (fun h => hex ⟨j, h⟩))
      have ho := hodd s
      have hne1 : (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card
          ≠ 1 := by
        intro h1
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        apply hex
        refine ⟨j, funext (fun i => ?_)⟩
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)
            ↔ i = j := by
          rw [hj]
          exact Finset.mem_singleton
        rw [Finset.mem_filter] at hmem
        by_cases hij : i = j
        · rw [decide_eq_true hij]
          exact (hmem.mpr hij).2
        · rw [decide_eq_false hij]
          exact bx8 _ (fun h => hij (hmem.mp ⟨Finset.mem_univ i, h⟩))
      have h3 : 2 < (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card := by
        obtain ⟨r, hr⟩ := ho
        omega
      obtain ⟨a, ha, b, hb', c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      obtain ⟨k, hk⟩ := W_dvd8 m hm edge allow twist s a b c hab hac hbc
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb').2 (Finset.mem_filter.mp hc).2
      exact ⟨k, by rw [hz, zero_add]; exact hk⟩
  choose kf hkf using hdec
  have hj : ∀ j : Fin m, (Finset.univ.sum fun s : Fin m → Bool =>
      if Mv m hm edge twist s = (fun i => decide (i = j)) then Wt m hm edge allow twist s else 0)
      = 2 * ((if allow j true then 1 else 0) + (if allow j false then 1 else 0)) := by
    intro j
    rw [← Finset.sum_filter]
    have hF : Finset.univ.filter
        (fun s : Fin m → Bool => Mv m hm edge twist s = fun i => decide (i = j))
        = {sj j, cmp m (sj j)} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · exact hsjall j s
      · rintro (h | h)
        · rw [h]; exact hsj j
        · rw [h]; exact hsjc j
    rw [hF, Finset.sum_pair (cmp_ne m hm (sj j)).symm,
      W_single m hm edge allow twist (sj j) j (fun i => congrFun (hsj j) i),
      W_single m hm edge allow twist (cmp m (sj j)) j (fun i => congrFun (hsjc j) i), inc_cmp]
    cases inc m hm twist (sj j) j <;> simp only [Bool.not_false, Bool.not_true] <;>
      cases allow j true <;> cases allow j false <;> rfl
  have hen : (Finset.univ.sum fun j : Fin m =>
      ((if allow j true then 1 else 0) + (if allow j false then 1 else 0) : ℕ)) = en m allow := by
    unfold en
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_bool] <;> rfl
  have htot : tot m hm edge allow twist
      = 2 * en m allow + 8 * Finset.univ.sum (fun s : Fin m → Bool => kf s) := by
    unfold tot
    rw [Finset.sum_congr rfl (fun s _ => hkf s), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm, Finset.sum_congr rfl (fun j _ => hj j), ← Finset.mul_sum, hen]
  refine ⟨⟨fun hpos => ?_, fun hen' => by rw [htot]; omega⟩, by rw [htot]; omega⟩
  by_contra hen0
  have hen1 : en m allow = 0 := by omega
  have hall : ∀ (j : Fin m) (b : Bool), allow j b = false := by
    intro j b
    unfold en at hen1
    have hemp := Finset.card_eq_zero.mp hen1
    have hnot := Finset.filter_eq_empty_iff.mp hemp (Finset.mem_univ (j, b))
    exact bx8 _ hnot
  have hz : tot m hm edge allow twist = 0 := by
    unfold tot
    refine Finset.sum_eq_zero (fun s _ => ?_)
    obtain ⟨r, hr⟩ := hodd s
    have hpos' : 0 < (Finset.univ.filter (fun j : Fin m => Mv m hm edge twist s j = true)).card := by
      omega
    obtain ⟨j, hj'⟩ := Finset.card_pos.mp hpos'
    unfold Wt
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [wt_bad m hm edge allow twist s j (Finset.mem_filter.mp hj').2, hall] <;> rfl
  omega

theorem core (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool) :
    (tot m hm edge allow twist % 2 = 1 ↔ ∃ j, edge j false = edge j true) ∧
    ((∀ j, edge j false ≠ edge j true) →
      (twist = (List.ofFn (fun label : Fin m => edge label false)).foldl xor false →
        tot m hm edge allow twist % 4 = 2) ∧
      (twist ≠ (List.ofFn (fun label : Fin m => edge label false)).foldl xor false →
        (0 < tot m hm edge allow twist ↔ 0 < en m allow) ∧
          tot m hm edge allow twist % 8 = (2 * en m allow) % 8)) := by
  refine ⟨part1 m hm edge allow twist, fun hb =>
    ⟨fun ht => caseA m hm edge allow twist hb ?_, fun ht => caseB m hm edge allow twist hb ?_⟩⟩
  · rw [← sign_zb, ← ht]
    exact zz _
  · rw [← sign_zb]
    exact zb_ne _ _ ht

theorem main : ∀ (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool),
  let next := fun (index : Fin m) => (⟨(index.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m)
  let incoming := fun (ports : Fin m → Bool) (node : Fin m) =>
    xor (ports (next node)) (if node.val + 1 = m then twist else false)
  let total := Finset.univ.sum (fun s : Fin m → Bool =>
    Finset.univ.prod (fun j : Fin m =>
      if s j = edge j (incoming s j) then (1 : ℕ)
      else if allow j (incoming s j) then 2 else 0))
  let sign := (List.ofFn (fun label : Fin m => edge label false)).foldl xor false
  let enabled := (Finset.univ.filter (fun q : Fin m × Bool => allow q.1 q.2 = true)).card
  (total % 2 = 1 ↔ ∃ j, edge j false = edge j true) ∧
    ((∀ j, edge j false ≠ edge j true) →
      (twist = sign → total % 4 = 2) ∧
      (twist ≠ sign → (0 < total ↔ 0 < enabled) ∧ total % 8 = (2 * enabled) % 8)) := by
  intro m hm edge allow twist next incoming total sign enabled
  exact core m hm edge allow twist

end PEqualNP.Outside.L_lib_410

theorem PEqualNP.Outside.L_lib_410 : ∀ (m : ℕ) (hm : 0 < m) (edge allow : Fin m → Bool → Bool) (twist : Bool),
  let next := fun (index : Fin m) => (⟨(index.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m)
  let incoming := fun (ports : Fin m → Bool) (node : Fin m) =>
    xor (ports (next node)) (if node.val + 1 = m then twist else false)
  let total := Finset.univ.sum (fun s : Fin m → Bool =>
    Finset.univ.prod (fun j : Fin m =>
      if s j = edge j (incoming s j) then (1 : ℕ)
      else if allow j (incoming s j) then 2 else 0))
  let sign := (List.ofFn (fun label : Fin m => edge label false)).foldl xor false
  let enabled := (Finset.univ.filter (fun q : Fin m × Bool => allow q.1 q.2 = true)).card
  (total % 2 = 1 ↔ ∃ j, edge j false = edge j true) ∧
    ((∀ j, edge j false ≠ edge j true) →
      (twist = sign → total % 4 = 2) ∧
      (twist ≠ sign → (0 < total ↔ 0 < enabled) ∧ total % 8 = (2 * enabled) % 8)) :=
  PEqualNP.Outside.L_lib_410.main
