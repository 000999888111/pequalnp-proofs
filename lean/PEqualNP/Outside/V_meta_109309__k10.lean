import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109309__k10

-- Adapted from 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/Outside/V_meta_77063__k8.lean.
-- Port only the lower bound for its five-variable core, and name the local section.
namespace CoreZero

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fromWords (ws : List Nat) : Nat := ws.foldr (fun w a => w + (a <<< 60)) 0

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section CircuitReach
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end CircuitReach

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [(fromWords [768614336404564650,768614336404564650,768614336404564650,768614336404564650,43690]),
   (fromWords [922337203685477580,922337203685477580,922337203685477580,922337203685477580,52428]),
   (fromWords [67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,61680]),
   (fromWords [1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,65280]),
   (fromWords [1152640033925038080,1148417973697904655,1080865010063769855,17591917613055,65535]),
   (fromWords [1152921500311879680,1152921435887370255,1152920405095219455,1152903912420806655,65535]),
   (fromWords [0,1152921504606846960,255,1152921504606842880,65535]),
   (fromWords [0,0,1152921504606846720,1152921504606846975,65535])]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := (fromWords [1066377333483276424,921136271236565134,903122284502878446,614898496763891436,61132])
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := (fromWords [1066500753931958472,923110998415477903,934717919365482750,1120428654565560300,65228])
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := (fromWords [1076073248192264392,1076270906580372623,1079433440790104318,1130033988145811438,65262])
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 18), (9, 11), (9, 25), (10, 11), (10, 26), (16, 18), (17, 19), (17, 25), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 2, 2, 9, 9, 10, 10, 16, 17, 17, 24, 24]
def r2sG : List Nat := [3, 3, 18, 11, 25, 11, 26, 18, 19, 25, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11034175279619, 18734799979282]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (fromWords [168430090,0,0,0,13245881253888,0,0,0,1080880403243335680,0,0,0,0,61680])
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => (fromWords [793,0,0,0,6684672,0,0,0,13709535608832,0,0,0,1116892707587883008])
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (fromWords [1851,0,0,0,166658048,0,0,0,15908558864384,0,0,0,1140536605631578112])
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((fromWords [187647121205930,3002353939294880,48037663028718080,768602608459489280]), 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 6), (2, 18), (4, 6), (4, 12), (5, 7), (5, 13), (8, 12), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (16, 18), (17, 19), (17, 25), (20, 22), (20, 28), (21, 23), (21, 29), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [1, 2, 2, 2, 4, 4, 5, 5, 8, 9, 9, 9, 10, 10, 10, 16, 17, 17, 20, 20, 21, 21, 24, 24, 24]
def r2sG : List Nat := [3, 3, 6, 18, 6, 12, 7, 13, 12, 11, 13, 25, 11, 14, 26, 18, 19, 25, 22, 28, 23, 29, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [11034175279619, 11085714426886, 11085462373126, 2289621932291, 11085463225106, 26427102724889]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => (fromWords [84815133316054891,649326664207140020,234])
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (fromWords [1431655765,0,0,0,225179981316096,0,0,0,67818907993374720,15,0,0,1080863910568919040,1044495,0,0,0,68718428160,0,0,0,3002399750881280,0,0,0,923234350198161408,255,0,0,229683580995895296,3355443])
  | 0, 1 => 0xff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => (fromWords [393297651443114245,17739306034])
  | 6, 0, 0 => 0x432155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => (fromWords [30208318,0,0,0,1879965696,0,0,0,16889529394790400,0,0,0,1080863910568919040,7175,0,0,0,536346624,0,0,0,3508653785088,0,0,0,866926298155450368,1,0,0,1085367510196289536,130959])
  | 0, 1 => 0x3f80ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (fromWords [26009916,0,0,0,644016439296,0,0,0,88987822542815232,0,0,0,1125899906842624000,7847,0,0,0,536641664,0,0,0,7910997360640,0,0,0,1152921435887370240,1,0,0,720575940379279360,92685])
  | 0, 1 => 0x15805f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => (fromWords [692403918966503437,36964336853])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((fromWords [187647121205930,3002353939294880,48037663028718080,768602608459489280]), 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit
def pt5 (r : Nat) : Fin 5 → Bool := fun i => r.testBit i.val
theorem roots_31_bits : ∀ r : Fin 32, roots_31.map (·.testBit r.val) = List.ofFn (pt5 r.val) := by decide +kernel
theorem dom_31_lt : ∀ r : Fin 32, dom_31.testBit r.val = true := by decide +kernel
theorem lower_to_circuit5 (f : (Fin 5 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 32, T.testBit r.val = f (pt5 r.val))
    (hncT : ¬ IsConst dom_31 T)
    (hlow : Lower dom_31 roots_31 T lb) :
    ∀ t : ℕ, HasCircuitSize 5 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_31, Avail mask256 roots_31 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_31 hfan 0 roots_31 roots_31 rfl hsup0
  set out := (execN C.gates roots_31).getD C.output 0
  have hout : out &&& dom_31 = T &&& dom_31 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 32
    · rw [dom_31_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_31 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_31_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_31).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_31)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt5 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_31.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_31 < 2 ^ 32 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_31).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_31 &&& mask256 = dom_31 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_31 = T &&& dom_31 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_31, hd63, hout]
  have hnc_m : ¬ IsConst dom_31 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_31 roots_31 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_31, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_31 roots_31 0 roots_31 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core_lower : ∀ t, HasCircuitSize 5 (fun x : Fin 5 → Bool => (4274845896 : ℕ).testBit (tableIndex x)) t → 7 ≤ t :=
  lower_to_circuit5 _ goal_31 7 (by decide +kernel) (by unfold IsConst; decide) low_31

end CoreZero

-- Adapted from 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/Outside/V_meta_70753__k7.lean.
-- Port only the four-input lower bound, including its original certificate.
namespace CoreOne
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 5 (rowFun 4 fn) rows

def c_Kw : List Nat := [
0x12e629c1d23dc0003db4d00003da0000000000000000004cf23c3712660003211f020f1210003d91ef3d82e500029b23b16412f00037036f1d13200001d00fb12008300036e36d4463d744519702a03605f0db09800e00601110807500500800f,
0x13e34491654483e20003e129e0490560ed0bb0000004d63e03df0ec3de00029d3271770dc13002c4d54d44473743263253243234d34d24d13dd0003733222690ba0000000000000000003722112e72680000000000000000000002671b3210000,
0x14dd0000000004dc0000003e600014d13d44d44c0000000000000000004db00044b3280d426c06326b0004da37823e26a1f10000000004d910944a4d83770000000000000000000000004d70000001170a53760003e53750dd23d08d29f0003e4,
0x10df32b06b26e0004e52421d62ea4500cc44f3e800019937c1780de08a08e0a614f0004e437b2e932a37a26d1224e300044e1d509919814e1671d401e0003792121b41f21662a12412e80003e74e24e14e04df4de0002a03291d324023f01b000,
0x14ec10a1184540000004eb0000000000000000000000000002a51683ef0fd37d06e2a40003ee00026f2a31f30cd08f3ed4534ea4e93ec32c1313eb4e84e70000000000000000000000000000000003ea1b54e64520fc0d50000003e94512a219a,
0x10000002ed2a92741d838100045513300000000027309c17a03819b33133032f03400038037f0fe0ac07a32e1792142131b60003f10002ec1d72722712a82a700024337e1320ce2a62eb32d03d0000000000000000003f04ee0000000004ed270,
0x13361f43f23353830ef00000000000000000000000000000000000000000000000000017c4f109d00000019e1d90000003344571500bc45607206f17b05819d0000002ee3332ab0ee3324f00ff0000000002444ef19c0572aa039060048275382,
0x10bd3f406400000000006c0000000000004f60000000000004f50000000000002762ac1233f30e01340000000000000000000000004f40000000000000000004f31694580ad33809a4f20c800000038400021513e0001003370f00a7000000000,
0x12af01333d0172f00e221821745e45d0000002ef0d633c0c900017f0000000002ae0000000003f502624501645c09017e0000000002ad00045b38504333b0591b80b345a1251241511b700033a4fb0612773390e14fa4f94f84f700021645917d,
0x14610670002f20002b10000000000000000000000000000000000000000000000000000004600314ff02d00012600000000000000000038700033e01f45f0194fe0930000002190000000003860c03f60bf4fd0be4fc0002b00000000002f1000,
0x10000000005040000000000000000003f70620000325032b20000000000000000000000000000000000000000000000000000000000004620a834002550208b50100000000000000033f00038904150002b00015200000000000000000038810b,
0x11b92f300000038e50d21b00000050c38d50b50a0005095083f946700000000038c00027a3f846634327900046550750600000034200034104a38b07b46416a00000000000000027800019f01c46303e38a07f00000000021a000000000000505,
0x10002f600000007c0943fe3fd3441275170f127c1f521d21c27b00051651551451300051251151050f0000000000000000002f538f0000000000000000000000001800002f450e0004683fc3fb0000003fa000000000000000000000000000000,
0x10000000000000001023451f75212485200002b410151f18139351e0001f63ff2f80000000000000000000000000000000000c151d00024739200000039108411951c1db51b00015327d51a2465195180000f30700e30f22f73900001da2b3000,
0x12ba0d021e1fa24a46a0003953942fb4000000002b900000003c1bb09e2b80000000000a90000f41f91ba2b727f2fa2b62f90001a02b552752652552400034605c00052346927e0000000000000000000000000cf0002491f8000000000522000,
0x14061a139818452c1830000004050d152b21f52a1dc39700000013f3964044031560000000000000000000000000000000000000000aa0001555290002812bc0000002bb0952fd0d71824022805280001fb3483472fc40115446c46b000135035,
0x118539b0000000001360000441bc0e522339a40922222124c24b0003001a234a2ff39940846e4070002bd04f2fe0e400000000022000000052f00000000000000000000010c46d1de3491dd28252e52d000000000000000000000000000000076,
0x100000000000000005040d11c0001fd00000053653500000024d0270000b440c1bd34c0002be00000010d1fc39e00047153453353200000000011b01a39d05d34b1a416b1a353147000015740b40a00039c46f00000053000000004211a065000,
0x10000000000911fe24f53b2bf00047241230330200000053a00000000000000000000000000005e1bf1be00024e3a041100039f53900034d04500010300030100053800000000015841028300040f00040e537000000000000000000000000000,
0x10000000000000005420000001594792240003a300054100000000000054000016c3a22504154140000000004784774764750001c00d24741ff0003a153f53e53d53c0001860334130ca0001a5000000000140000000473000000000000000000,
0x10000000000000000000003a654e3a500054d00000000000000000000000054c1df00028400047a00000000000054b00000016d54a3a40000000000000000005490000000005480ae5472c10004160005465455440000000001875432c0000000,
0x10000000000000000000005560000000000000000000000000000000002265552c35540000000000000000000000000005531e00002c200055200000000000000000000022555147b00055000000000054f000000000000000000000000000000,
0x10e615a48000010f00030528500001d16e41900000000000041800055b1e100030400047f00055a00000000000000055910e00020000000000000000000000047e00000041700055800000000000000000000000000034e55747d47c000000000,
0x141e3ab00000041d0000000000000000000000000000000000000000002530000001a620248100000010425200056055f30600022841c2c52270000003aa3a900055e55d0e725141b55c3a82860000d841a2c42010000003a734f000000000188,
0x14850513512c90003af0002c80000001e222a3ae0002295675665651c10000000000000000000000000003ad1890000003073ac4840005640000000000000000000000000000001a80000001a720348356341f2c72c6000562482561000350287,
0x100000056d56c00056b0e809f15d00056a2cd28942518c4882cc4240800af3522cb0003b117022c4230003b018b1c418a1c322b15c1a90690662ca48700042230925528800048625416f5690c20f60680f51c24214200850d311d15b000568308,
0x14270c402e57200000000000000000000057135448b00000007d0c33b500048a0000000000000000005700000003b422e56f30c09b04620400042628a30b0001c53530004890d90b53b330a00056e22d1aa3b2000000000000000000000000000,
0x12d03b90b70b62071e60003561e51432580004280a01e400005a1e314218d04b04749028d0002cf2061c730e00048f22f0c600028c0370240f730d3b83550773b72570cb2055753b61c601857448e0002560150c52ce00014128b57311048d48c,
0x10da13712957a0005790000000000000000000000002d118e20849407308625c42a3bb25b0000000ab57825a4931110b05773ba0003581442302590004920000000000000000000000000004293570005760a10961280000001c830f00007e491,
0x11901cc1cb43102302057e2d500049825d13818f4301e757d1ac0004970280220741ab1ca2d415e57c3bd03f08810528e0f914542f00049642e2313591c92d30f82d20000b13bc11e42d08705b42c00000057b00000000000000031042b000495,
0x100031408c04c0a231349b3120000000793bf1ce00006a05300035b0000002090b21cd43231100000000000000000000000000058300000000007804e07158258116049a00005235a1e93be03a0305802d600057f15f0921e829028f112499000,
0x13600000001ad10635f00000000014758b00019112a35e0000000ea00000035d3c013935c0c70e91cf4330000a425e1ea49d04003b00000000058a00000000058958800049c0000000a30541462d82d7000000000000000000000587586585584,
0x10004a300000023212c4a20000000000000000000000000000000000004a10000003c119358c0000004a00000002d90000000002911af0004340000001eb12b3150000003610000001ae00000000011311f00049f00000019214849e000000000,
0x15913630000005900000000001b11494380000001710000000002331b000000000058f00000000043758e0004360000004a53c33c200000000000000000000000000058d0000004a400000031720a36200000043500000031600000000025f292,
0x10000000000000005a10000000000000000000000000000000000005a000000000000000000000059f00000000000000000059e00000000000000059d59c00000000000059b59a5990000000000005985970000000000005964a6595594593592,
0x15ac0210030070004395ab00a0020095aa01209701000400c2600000815a90005a80000000000000005a70000000000000000005a60000000000000005a50000000000000000000005a40000000000000005a30000000000000000000005a2000,
0x14ae4ad43b4ac4ab43a4aa4a91742db20c2352da1140000000000000004a84a75b923420b26217313b1720555b83c45b70895b60145b50290b813a26106d0eb02f1b236514a08200b1ec5b436400100d5b35b25b10000005b05af5ae5ad000000,
0x100043c3c94ba5c65c55c45c320d2dc2972962952944b94b84b74b64b55c25c15c05bf5be5bd5bc4b45bb5ba0000000000000000000004b33194b24b14b04af1943c83c73c63c517536823836723726331813c366293000000000000000000236,
0x131a26414b0000000000000b95d716104d1ed00000000000000000000000000020e43d4bb5d65d55d45d35d25d15d05cf0000000000005ce5cd0000000000000000000000000000005cc5cb5ca0005c95c80005c7000000000000000000000000,
0x10000000000000000002e00000000000000000000005e15e05df3d15de0005dd3d05dc0003cf0000002df4c13ce5db11514c3cd1761953cc0000001ee3cb5da4c043e3ca31b0005d929a5d84bf4be4bd4bc0002de2992652392dd298000000369,
0x10000000000000000000000000000000000000000000000000000000000000000000000000004c244031c0000000000000000000005e200000000000000000000000000000000000043f3d2000000000000000000000000000000000000000000,
0x15ea5e90000000000000000000000000000000000000000000001070000000000000000000005e85e736a2e13d35e60000000005e50000000005e40005e3000000000000000000000000000000000000000000000000000000000000000000000,
0x10000000005ed4c60000000000000000000000000000000000000000000000000002e223a1620000000000000000000005ec0004c54c40000000000000000000000000000000000000000000000001961160000000000000000000005eb0004c3,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d44c736b441000000000000000,
0x10000000000005ef0000000000000000000000000000000000000000000000000000000004430000000000000000000000004c90004425ee0004c8000000000000000000000000000000000000000000000000000000000000000000000000000,
0x10000000000000000000000000000000000000002e33d531f0000000000000000000000000000005f20000000000004ca5f100000000000000000000000000000000000000000000000000000031e31d0000000000000000000000005f0000444,
0x136c4cd4cc0000000000000000000000004cb2e40000000000000000000000000000000000000000000000000000000000000000000000000001630fa12e12d0000000000000000000000000000005f3000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ce3d6,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_P : List Nat := [
0x15b09b75f30000df58a5a89b75f30007aa57b5917a25903ce16d7a55920060804040d27a75938de00c03c09643a3b67a95949140000725aa47057b7ab4a594a3630a85ab4a658a9805b30de5af79b59579d59779f5997a159a7ad59c0009b75f3,
0x157b0004b85995a07aa57b0004b759859f7aa57b0004b359759e7aa57b0004b059659d7aa57b0004af59559b7aa57b0004ac5945987aa57b0004ab5935967aa57b0004a94a54a57aa57b0004a75925b29b75f30003735915b19b75f300022f590,
0x12290132270288de00c91400094a3634a75920df58a22f5904c259e4a94a59b75f300098136357b5a77aa57b0004c459f5a67aa57b0004c259e5a57aa57b0004c059d5a47aa57b0004bf59c5a37aa57b0004bc59b5a27aa57b0004bb59a5a17aa,
0x15ca2235c873954a73254122d3c322b0882290132270288de00c91400094a36336357b22f5904a75920df58a4b05964ab5939b75f300098136553f1465eb1b60e010721e0da0db2320dd1ac2255c92235c72215c674b47d73053f22d3c322b088,
0x121f31a5ea1460e01070dd1ea0db1122255cb73654873554322d3c322b0882290132270288de00c91400094a36336357b36553f22f5904a75920df58a4af5954ac5949b75f30009813675410da22115021f31a5ea1460e01070db2900dd191225,
0x121f31a5ea1460e01070dd2310db11273e54e73554436844436754136553f36357b36b5b422702836d5b52290138de00c36f5b622b0889140003715b722d3c394a36322f5904a75920df58a4b75984ac5943735910009815430da2231232213c9,
0x12603350ea8de00c91400033b53f00094b71644444436f43c36d4ba36b5d53695d43675d33655d23635d122c5d63735919b75f39815430003705415ae98154300033b53f5ad9815430001f73c35ac9815430000a93630da22512422343d2213c9,
0x153f1f73c300091533233032e32c1ee1ec1ea1e80aa4440971ef1781ed2131eb2121e91b55b40f80a40740a73bf7164441f102e1f306c8de00c1f51399140001f73c30a936300094b48e4710aa53b19633353e33153d32f53c32d53b3390b7337,
0x10010009144074052c118403a5230352c75262c55252c35242c15230006aa2ca2c853d19633943b3373c832d24a32f24b33122033322133b53f9815430006f93341f50aa53c43b3381961f40973350ea1f102e3372601f306c8de00c98154333b,
0x103d00818700100091440d4052c52c22c018403a5250eb17e00554d2c917d14a03e0070393071834a91812da68d21b03d0081870010009144094052c32c018403a52425354a02b03e00717c0050393071834a818120b17f2d968d27a03d008187,
0x11f553c3350ea1f102e2c900a1851eb03d0081870012cb00991544433322133122032f24b32d24a1ef1781ed2131eb2121e91b51f73c30008df6f95d25c55bd5b95b75b50aa52616418000555135117f26317d14a03e00703930718343968d21c,
0x13074230604143f14040ab0006ab68c5d25c55b52c42c22c01f318618403c53c1081820055593b218131917f26317d14a03e00703930768d1f42c60352c55252c35242c152303b2556aa53d4230604143f140c2aa4082734061794040ab1f2097,
0x100094a3011bd03f4dd0051834e01814df17f4de17d4dd0005661861845440292fd4b12fb4b02f94af2f74ae1bc04c3011a12ff2fe30302000094a9146e14223ec36c3362281f253e1081820055593b218131917f26317d14a03e00703b255039,
0x15414a94a500047222a22822422222021e0e14df44d4060f458122e68e07b43c1193d019a6fa1aa5b61c900054b4733392c91f11bd0a507503943b19633943b3354b93335c53315c432f5c332d5c233b53f9815430003361f50aa4de1750744b2,
0x16a25214505393e44f370e5865ca58500055f4873392c91f11bd0a507503954001944109f6fe0225841984760ad40a0167341125f011e3705414ac5940003392291bd0db0a50754e054036a5d93d017d2260da73147822d3f45ec35f22f590370,
0x100200e00510e3d103700700b8df00a4c259e3705410005b652e5152c92291f10dd0a50390085120e600805451812e14601014d23314b17214917114f0030008de3d528b4f305e29151528f51428d51328b5120006742924ea4ea41a56f595578,
0x12200e151400518337318132517f32417d3235484841852354041b703f3cd5ea1460e01070dd17060703d18700191500c8df00a0db2324a75920df58a4c259e00074a4202c922903951317074b10d60703d48d03a4210c35d10636a905b3eb1c0,
0x154848418700191500c8df00a0004052c90395214de1f40973372221f30ab1e91b51eb2121ed2131ef1781f73c30006f95b54041f00aa51524f36e1ed43a33a22a0da72f3a122d38421f1b65ea14622f5903705414a7592000470228226224222,
0x12c54ac2c343a2c14ab2cb0090009142c81855390352c90f02c74ad2c54ac2c343a2c14ab3ce44618400568d56718337318132517f32417d3231870012cb00991509603d0d200054940403948423518400503f41f18337318132517f32417d323,
0x129117f66348066b48200200e00534e28d13a5261b251e3705161d01480101474ab0090e614b23a14f00329300f28b4f38df0800005193eb3e23da3d53d23d014c0064ac00e0031c000510e52f0b95140820003eb3d01470080064ab0352c74ad,
0x100200e00901c28b1715261b251e37051344529300f8df08000716d0003e23da3ce14900454800e0053a800901c51a1ee51336c14a01000341914916314712e5194ac14f0038df08000716d0003eb3e23da3d63d53d23d03ce14c4ad05e28f1b8,
0x136c3362281f20744ae0293014b22ff3182fd4b12fb4b02f94af2f74ae30302000094a1bd0744821070dd3c20db11e0e11466020315f10165eb1b70df58a4bf59c4ac5944a759200041d40a40422948005e28f1b829117f66348066b48228d13a,
0x12c22c04b014c18200556135318131917f26317d14a00041d2c42c22c018618403f3070352c71f42c521c2c321b2c127a2c952168c3070004052ca0394af0040710d906f04a6da10b6c903430004c1bd48207300694b00000091445244141d40a,
0x15ea0420e14c00df58a4c459f4a759200045843b22b0754b222a03a52369238f00091440a4074052c11844b100518132517f32417d32354811c1834aa03a00703f30768d1f42c603503d0081870010394af2cb00918553900091441d4052c82c4,
0x11cb7011fb6fe11a4432064401e35864e458537b0a936300047947640d40a3391bd0aa07554e0da21f2192212182270e12252172232166061af5f41ae5f011e22f5904c259e4b05964ac5940003d422c22a2280db54a1070db1480dd129609049,
0x140a3393011be0aa07556f4de3373c89815430001f50aa5670740a528f0a71cb7011fb6fe11a4432064401e35860cb58508d1b600d1bd54e1b32972f74691b52dc2f92490a93630006c847947640d40a3391be1ba1b80aa0754e40740a528f0a7,
0x128f7102d71b32972f746a1b52dc2f946b1b92642fd4000006cb4894793391be1bc0a50754e40740a528f0a71cb7011fb6fe11a4432064401e35861d55850dd3d62fb3d52b92fe2981ba4e440c3476c90341b92642fd4000a93630006cb479476,
0x141640a2c857b00517f1f018314c18113c55a30a56135317d14a03e0072c14b103b2551855396aa53d1870010394af2cb00991509603d18900042241d41640a4074052c85782fb3d71d52fe2981ba00d1b711758720659730f4421fb4521fd700,
0x136817f26317d14a03e0070390c45665441870019150960006ab4222c62c42c22c018403c03a58500517d01a17f1f018304818105556428a55a30a54e1c303e0070390c456654403b2551855396aa53d1870012cb00991509603d189000422420,
0x121444111a7173bf5d313871525d5d11e95c71cd6ff1cb0a60740a54e41f204c1bd2dd30156f1b92641b52dc1b32972fd4002f946b2f746a91509603d1890a93630006cb48e48c48948247947640a36c3393362281be0aa075586005181319183,
0x13e303e2351845852c50f12c75192c351803b48c2c127d6aa19f6920f26941526a83452c857b40c2aa5bc57e7011fb4432065861d53d62fb3ec1d63ea0cd3d40dd2fe2981ba00d1b708d59c42e59a2d15841e34591bf42306045718542117c417,
0x100d1b303c1b506a1b908959a2d158830e5841e345718544524c44111a71525d7033596ff1cb0a60740a528e5bd2aa40d3511bb2985503e32ff3461b72382fb1531bd1750a93630006ca48c47a4794763d73391f31be1850aa07503f400351550,
0x14853e33391f31bb1850aa07503f50705e29150828f50700065d29228c28a51800e0053a800341951a1ee51923a0003d63d514b00800646b05e2912f428f38e66f30600400e00341b28d13a51d20e00700b29300f0008de3e63d928a14900846a,
0x10093cb1bd17528b4f30a93630009148de6ca48c48547a4794763d53391f31be1850aa07503f51905e29117f28d2f328f38c66b1a665f3a90003e23d629228a0055080740a73130a53125c945770d1be4193b344f2d055c44a5921670a9363000,
0x13393362c92281be1850aa0754000740a53bd0a73595be14f70224c40e28844430e5533745891993d922766121a28c51865c0d700200e0055083e35071ba00d1b93d31b536a1b34403011fa40c2ca5513e23d74001b72382fb15300700b29300f,
0x13e118105518304800055154f18618446900d1b92641bb2981b52dc1b32972fd3982ff2b92f92492f74696e11a16c903430004c1f35193d429d54e1c31bd17503e23591509603d1891b72382fb1538df00a0006ca48c48547a47947642240a36c,
0x155146918304818105554e1c31bd17518700191509603d1890a93630006ca48c47a47547340a36c3362281840aa07503f56f0740a71e90a51c95d017c5b717942028a40725356501a54a02b0a936300048c4731f317d0aa03f50700517f44717d,
0x106a1bb0dd1bd37b1b908959a2d158830e5841e345718544524c44111a71525d7033596ff1cb00048c47a47640a3d43391be1b60a707557e0740a71e80a51e65be14f5b927340e2884092c955308c54c0eb17e00517d5071f204c3011fa40c2ca,
0x15154521fd5cc2d66fc42f6f828d6fa1aa70c3125b81e65b40f87102d70a40740a757e3d50f26931a854e0ec54c0eb4054af2cb00991509603d1890a936300048c48948547a47647547347140a3392c91be1b617f0aa07503959100d1b303c1b5,
0x158537b1870014054af2cb00991509603d1890a936300048147947647347140a3392c91bd18417e0aa0750394e34e31bc00d4082871b301d1b506d1bb26f6901d91b910958348f58122e5932d03e63f23d238059730f43e40a43c11944e1be1f0,
0x14734714043391be1bc1b60aa0a507543b0051831081811645593b15514224154e917d02b69c1f569415258f57654b43b3de3823d633144a40f1f05155c43105bc28e7084315b40f80a40740a71cb6f80436fe11a43a0764401e340d54e57f211,
0x13630006ca48e48c48948548147a47947647547347142240a36c3393362c92280aa0754e900d1b301d1b506d1bb26f1b910958122e5932d03e63f259730f43c11944e1be1f05154521fd5cc2d66f828d6fa1aa70c3125b40f87102d7000489485,
0x142e59a2d158830e5841e34591bf45718544524c44111a7173bf71525d7033596ff1cb0a60740a543b1bd4e317f5913ed19f6ab0c44054af03800703f56f03b0145665441854001bf00294b53b1870012cb00991509603d1891b72382fb1530a9,
0x142340a3391f41be1b60a707543b0070390c403f56f56654403b2551855396aa53d2c94e91870012cb00991509603d1890006ca48e48c48948548147a47947647547347142240a36c3393362280aa07540000d1bb1d61b303c1b506a1b908959c,
0x10006ca48c47a47547342340d40a4073ed3d63d036c3362c92280aa0750384e90175663e603e2350009144233ed2c91854e30971f12a91f30601ef3361ed17a1eb2741e93813d457e5d31385c71cd5bf1e85bb1ca1f73c300048e48c48247a476,
0x122e43c1196fa1aa1f73c30006f96ca5cd5bd5b558648e48c47a47547342340a36c3393362281f01be1b81b40aa0a507554e0051810db18344817f0ec17d0ba54a0c15503b054f15b03a00703f56f1854e368f09369527c18700191509603d189,
0x15392c94e93ec1d659c42e3d10983d71d54591bf1ba00d71735b1bd3780394af41c2ab40c2aa4061795d20604045151f20971f55671870012cb00991509603d1891b72382fb1531eb32e1ed32f1ef3305b61c91e91b557f35443a1bb1b301d581,
0x12c34a92c14a82cb0090009142c818303e4b100518314c18116417f0ec17d0ba5610c255122b54f15b18700191509603d18900041c40c40a18403b42e0051811731834392c44b017f0ec17d0ba2c32f654f15b69322a03a0072c14b103f56f185,
0x114d3da14b1ee1491d052341d51b2c45172c30003df3d73d314e1460094a905e28f46529150b28d50a28b50965830465e55d0003d73d12920034a800e00528500918700341751812e5140825133d60003d43d13cf1470064390352c74aa2c5439,
0x17102d70a40740a743b4224001b72382fb1536cb5861f55671bf00294b53b0a936300048e48c48948548248147a47947647547347140a36c3393362280aa0754e946429005e65641828f20a51336c29300f0008de3cf28c28a14b0080054aa010,
0x11bb09829300f14f00300700b3de3823d63313d23803ce32d3d019a8df02e1f054e1b301d1b506d1b910958122e5872065932d059730f43c1194421fb44e1be4521fd5cc2d65c43105bc28e6f828d6fa1aa70028f70c3125b81e65b40f85b61c9,
0x14451473d600051314e14c14a40005e2914a728f4a628d5b828b23329300f0008de14d00837b05e2914a728f4a614c01014b4aa28d3f828b46614916365d3a751928500400e0094a90034a81474393d52a95bb4306fe11a4401e358537b1bc00d,
0x143b14d37b28b4180008de3cf0080054643a73d54f365c4660008de28b00541840051241814b26165750514f0030008de3cf28d14c00544505e29146428f50665641851340014b4aa14f00329300f14d37b0008de3cf28c28a00800543b010149,
0x13630004814763d73d31f11460aa0094454a91470b800846428b4183de3823d63313d23803ce32d5c43105bc28e5b81e65b40f80a40740a71385d23383ec3ae14f0036744ea29300f8df02e0a936300048e4814794754711f10aa00543b44528c,
0x10100a607414d36f0a51e65162005b93803d344514b1ee51b2c414f0038df02e0a936300048147a4764753d71f11460aa0093822a95bb1ca3d42500a607451929a0a531014c0105c53821491d03df4a95172c314f0038df02e14b1ee51b2c40a9,
0x11463800a936300048c48147a4794764754731f10aa0093822503d52a951923a5bb1ca14a0100a607414d3d81493d70a528e51a2265bd3313d738214f0038df02e0a936300048147a4794764751f11460aa0093802513d945551d20e5bf1e8148,
0x11f10aa44501014b4d11494d000053014e14c1463d60740a71380a50f85d23385b532d3ec2c73cf4175303dc5133d66744ea29300f8df02e0a936300048e4711f11470aa0033800740a71e90a51c95d03f35b719a3ea2293d118752f0b9514082,
0x147547347136c3392922281460aa0a50750083314a83d63313d019a5bc28e5b61c90a40740a71385d23383ec2c75303d614738014d37b00200e00938200543b6744ea29300f14f00300700b8df02e0a936300048e48c48147a479476475473471,
0x111944640c4421fb44e1be1e91b51ef3301ed32f1eb32e4521fd6f828d6fa1aa70458170028f70c3125b40f85b61c97102d71f55671bf00294b53b1f144500700b14f00314d37b8df25f9815431f73c300048e48c48948548248147d47a479476,
0x107538054814801000550814b46b28b4f33d40dd5841e344111a6ff4305ba19b3cf1b33e31673db1b43d71d540a4e91ba00d1b301d1b506d33720c1b91091b71171bd37857f35458122e58b4285872065932d01f209759730f40451543a1bb43c,
0x12551855396aa53d2cb00900091442241d40d4094074052c83824e940b19b33720c1f20971ef3361ed17a1eb2741e93815c71cd5bf1e85bb1ca1f55671f14459815431f73c300048e48c48948548248147a47947647547347136c3392280aa0a7,
0x12f52c11262c52456aa19f68d27b6912b268f09369527c2c838242306003d0081870010394af2cb0090009148de6ca5d25c55b548c48547a47947641d40d4094074053ed3d63d53d23d03ce3391f31be0aa07543b4b02c55252c35242c152303b,
0x14a759200022d22a0e107530700517d29e1831d218123f17f23e5532cb56548b03a00703f3072c32f52c11262c52451854e36912b268f09369527c03d00818700100091442342041d40e3ed3d63d23d02c903838251903e00718453c03b2552c3,
0x147038436f43c36d4ba5ea1465ec35f5ee49e5f13605f24335f549f5f64a05fa4a25fd4345fe4a36024356074376093629815431f73c30a93639b75f34c459f4c259e4bf59c4bb59a4b85994b75984b35974b05964af5954ac5944ab5934a94a5,
0x15bc28e6fc42f6f828d6fa1aa70028f70c3127084315b81e65b40f85b61c97102d70a40740a73801f14453381601bf0021f556794b53b2293ca0ab2de48f34148d2774883f648446148333e48038747c45f47b3864783854772f04742ee4723f4,
0x140c2aa40827340617933720c1b91091b711758348f1bd37857f35458122e5872069154445932d01f209759730f43e40a40451543a1bb43c1194421fb33353244e1be3315361e91b51ef3301ed32f1eb32e4521fd32f30232d3015cc2d65c4310,
0x100200e3d40dd59b0cd00510e5841e33eb4ab28b0545303dc51408244111a1463316744ea6ff43029300f00700b5ba19b3cf1b33d32e83d10983d71d50091948df0810394af40a4e91ba00d6cb4e41b301d2cb00918700103d0081b506d41c2ab,
0x159e4af5954a94a54a75920002270e130f4b02c151a2c55222c34686974876a948c03a00703f0175665441855392c93824222765d243b40f14f5bf3bd70224c44430e5891993d922742117c66121a5d149c28c5187141853ec2c765c0d74562d1,
0x115021f1b66093626024355fd4345f13605ec35f5ea14622f5904c459f4bf59c4b85994ac5944a94a54a759200022a0e107531200e0034a829300f0073ad0054643d64fb3d017d0095da8df0283eb3893ce4595ea1465ec35f5f24336074374c2,
0x13803d614d4d200053014e14633146400400e00700b0008de3cf00800230754456701418523503a0072c85780394af2cb00918700103d00841c50240b33c03f3cd4174ff40645b42338a4041b79150132280da22730f22d307225124223123221,
0x14774703d41f20aa38200d1b91651b72a01b52401b32e757e07643b0431bd4e06f91040a40740a70873381965b40fd33720c3352db33329633129532f29432d2931bf00294b0009150130a936333b53f9815430004704052291f31ba0db0aa075,
0x11ef05f1ed0475d003a5be02f5ba01f4760ad73411247a1de73829048c10d74a2321f73c33705414c259e4b05964ac5940001f41f21f00db0a53d601f5bb0380a40741f00970a70871ef1781ed2131eb2121e91b51f55670a93631f73c30005b5,
0x10750093820971e90331ef0ee1ed0fe1eb1325b70215c50b15bd0915b91370a60740a53d61f10795b53821f33801f55674760ad7341121f73c30a93633705414ac5940004804784744724704053d43cf2291ba0db0aa0754300971e906b1eb057,
0x13d13cf2290db0750024440e85d30e00a40741f00970a70871ef1781ed2131eb2121e91b51f55670a93631f73c30005b548f4703ec1f20aa43b0971f319b1ef1781ed2131eb2121e91b55bb1115b415d1f51141f13cc1f73c300047747040b0ab,
0x10825151871bb1940083074760ad7341124821df74025e48a41674843648e1e074c1b040a0165f011e41602a5fc2911bf00294b00091501314f00333b53f9815431f73c30a93634b85994ac5943705414c459f4c059d0008de488478472470405,
0x147244c04433819671258970a07832f4b35cf4f45c70a61ea09733347133141132d1351e90331ef0df1ed0fe3353993370e47110a26fb0275b70215cd0535bd0916f903e0a60740a53d61f10795b543b1f33801f55670ab3823ed050530331147,
0x10331ef0df1ed1335c904b5b70215cd0530a60740a53d61f55671f73c30a93630004884844721f21f00db0aa32300518337318132517f32417d32300054918618446400d1b52401b73ef1bd3ed1b91f21b33ec57e07659942b59125a43b043454,
0x170a0696f91040a40740a70215b40795b60373354b83334b73314b632f4b532d4b44821df74025e48a4167484361bf00294b00091501333b53f0a93639815433705414c059d4b85990004724704053d13cf2291f10db0aa0753240971eb0c71e9,
0x13244760ad7341120a936333b53f9815433705414ac5940004884844724704053d53d13cf2290db0aa07532500d1b52401b73ef1bb26e1b91f21b33ec57e07659942b59125a43b04345447244c0441bd4e03381963e00ff3370e45c6052712588,
0x103d0080394af2cb0099150131f73c33705414bf59c4bb59a4c459f4ac5940004724704074052c92291841830db0753240196fe02244109f0a40745841770a70873381961ba3805b40fd33720c3352db33329633129532f29432d2931f23231f1,
0x15b415d1f51140aa32548934d4852257473c17433616020315fe0243d406f3d009341c0c24180456921c268e0c156014c55c0d354f04854b1764760ad73411240a0165f011e3ce27b68c11c54946403a00703f01756654418700142207a608148,
0x14af5954c459f0004724704052c92291490db0750093805445670171853cb00042318603f0093313311473dc00053014e30740014b36c51241700230714d37b14f0030008de3cf0083730971f319b1f12a91ef1781ed2131eb2121e91b55bb111,
0x141c07c40c16f6a40ce6941523e61883d62263d00e552b2e651b3d751511f0032c73ed05053030714f0036744ea29300f8df00a3ce27b68c11c54946418523503a00703f33118700142207a60814803d0080394af2cb0099150133705414bf59c,
0x127b68c11c54946418523503a00703f33118700142207a60814803d0080394af2cb0099150134bf59c3705414bb59a4c459f4ac5944b05964c259e0004724704052c922918214b0db0750093dc44448934d47916c7473c17373146020315f20be,
0x113c48522518000574336117d01a5fe02417f08c56410f41809a55218b6a905b6a01016970833eb1e13e21a73d91033d42503d00e552e32152726651c1ef51923a5150fa42003d6061af40e0185f41ae0ab38240a0165f011e4760ad7341123ce,
0x15934c459f4b85994ac5944c259e0004724704074052c92290db07500941700517d01a18126917f1f056410f55a1c46a905b69f1003eb1e13e12c652e3725242e50004214172c918618418214d03b0093253c160203174634d41c0c2488325560,
0x132514b3dc1493803ce27b68c11c18332454946418523503a00703f3310ab3821bb1944760ad73411242003d6061af40a0165f011e41602a5fc29142207a60814803d0081870010394af2cb00991501314f0038df00a3705414b75984af5954ab,
0x14052c92290db0753804641854460005493ce18632443048122447916c47518673f4a173731473349d5fa0665f20be5ee0c841422c40c16f40830869c1f56941526901d93de3aa3d62263d50e63d22005233d951b2e451812e51731f14601014d,
0x14c459f0005ed5eb2290db07538200e0032c70053ae3ed3e618454456701703e00703b11c54932468d27b3cf3730094175303076744ea29300f14f00300700b8df00a42207a60814803d0081870010394af2cb0099150134c459f000472470407,
0x18df0283ce4590006095eb2273800352c71f42c521c2c321b2c127a68c11c03a00703f0175494645665441855392c93800394af2cb00918700103d00842207a40645b4041b791501360814847116b72f35d47315873135e3705414a94a54a7592,
0x155218b54e1c269708369306f3d91033d50e651c12051812e14601014d1cf14b0fa14911f5140e53d107b2c80352c71f42c521c2c321b68c11c5494642c112600068e40f40b4052ca18618417c14e03b0093dc30753105014f0030083733ec169,
0x13dc0352c900a2c71f42c521c2c321b8de00368c11c14e3dc54946418541717d02b2c112654b06768f0f503a00703f33103d0081870010394af2cb00900091442340f40b4064050092355392c923500091418503e41700517f08c183048181055,
0x11b622d20d0e131222f5904c459f4b05964ac5940df58a4a75923705419b75f30005eb22a0754303733ce27b8df00a2c80352c71f42c521c2c321b2c112668c11c68f0f503a00703f0175494645665440394af0004234064052ca18618403c008,
0x12c70053ae6744ea5303073ed4e329300f14f00300700b2c85398df1eb1843dc0092354070152cb00918700103d0085ed38242207a40e01840a0164041b79150132280da2273806081485f41ae5f011e0da1070dd12922512422312322115021f,
0x10aa3ae00517f08c17d01a1830481810555520ae56402d54e06500042140f40b1861840392c700e0032c70053ae00700b53030714f0036744ea29300f0008de3ec0084463245480843cf37303e4178df1eb18700100091440418500844400e003,
0x129138d28d21a14801066055f14b1ef00051c3e13d929228a14e14c14600545b0971f132d1f30ab1ef1781ed2131eb2121e91b55b415d1f51141f73c30004704043ce0ab0754590740a71370a502f5b81d75bf0710a936300047b4743d83d31f1,
0x11e074c1b01bf00294b00091501347916c7373145f20be0a936333b53f9815433705414af5954c459f4c259e00040d3eb2291f30db0aa07546b0740a704d0a501f5c009c5bb0380a936300047c4773db3d41f10aa4663fb66856128e05e5251d1,
0x174c1b03705414c459f0003392291ba0db0a507547200d1bb1311b92711b72701b52a71b32a659b0f759d1444560324580d11bd4e071403f7160c60a40740a70913381965bc33233720c3352db33329633129532f29432d29348c10d74a23248e,
0x12c144428373829074025e4b85994b059600036f1be1bc1ba1b41b20db07548f16036f2c022b0125f011e7341124ac59400094a4403381f40db48c00d1b92711b72701b52a71b32a659d1444580d11bd4e01bf00294b0009150137160c648e1e0,
0x114445804922a16036f48f1bd1981b50a51b314e58509f44048c33947260814840a0165f011e1bf00294b0009150131f55670ab1115ba01f4760ad7341123705414ac5944c459f0002291ba0db0a50754a600d1b91f21b732a59125a5891c744c,
0x14a616036f3033390d122b4b245914443a07659c2eb57f1f13ec4463cf3730091948df0811ba4a61f55670ab1117160c65ba01f4760ad73411248e1e074c1b094b0009150133705414c459f4ac5940002290db0a507547200d1b92711b727059d,
0x11af22d20d0e13605f011e1bf0021b314e1b50a558509f44048c1f54a622f5903705419b75f34ac5944c259e4b05964c459f4b859900094a33822a0db0754a84463ed2eb0091948df08100059c1bb0754a74de0ab1143373c89815430001f5075,
0x10142260da5665442c857b22907a18541718700103d0084173ed42124240b1984233f003f1759153641bc48f1bb4a759d14459b0f759125a4583034561ff44c2c136e16074025e74a23260814874c1b02232162252172212185f41ae21f219606,
0x14233f01e94cb1f14cd03f1759153641bc00d1bb4a71b92711b727059d14445804922a4a81b50a51b314e58509f44048c1bf0026081481f54a64a759237054198154333b53f1f73c34c459f00094a3380db07548f0c46aa19f0380073ec16903b,
0x15419b75f34ac5944c259e4b059600094b0db4a835d72e16b5ea04247015d43a0765b50ab57f2114054af0aa20c03800733619603b0143352db33329633129532f29432d2935665441f20971854172cb00918700103d0081ef3d51ed36b1eb4cc,
0x12290138de00c2232162252175f011e2212185f41ae21f2196061af22f5904c259e4b05964ac59400091522c22a0db4aa0da2270282290138de00c22b0889140002232162252172212185f41ae21f2196061af22d20d0e13605f011e22f590370,
0x151c3e13d929228a14e14c1460080064d00971f15d71ef4be1ed4bd1eb4bc1e94bb1f32991f73c300033633433233032e32c1f40ab3f000d1bd3f01b92711b72701b52a71b32a600059c4231be1ba4ba19f2c853d0006aa3ed2ca4b00da227028,
0x14b05964ac5944b85999b75f300033622a2281be1bd1ba0db0750394d020e14801051c4d00003e13d929228a14e14c14a14600800641955b00400e65d51800341928d26151923a28b4f329300f0008de3d514b00800645b00e00545b00341b000,
0x10e13125fc2916081482232162252175f011e2212185f41ae21f2196061af48e1e074c1b032d24a32f24b3312203332216f804333848f94b43843a07657f2114054af2cb0099153644bb59a4af5953705414a94a50a936322f5904c459f4c259e,
0x114b45b0a60740a50c67170d145914414d37b59c4ba0090504220c45303070ab3f06aa4b029300f14f00333540800716d28b4f33e01513d80923ec1698df0283ea07e3cf0b23d454a2260da1f54a656654418541703f1751870015eb43022d20d,
0x15f331474222573616c48408b47815e70c05d70010c44e18d4421e55932a458724141942540d3af55d26a5513e117c0051831761810db17f12f54a4204061d45800c543d0416fb02747315873135e00400e5ec08f0031c03d04ab52f0b9146419,
0x14a500091470d7016fd6fb6f942140f3362291f41f20dd03e0394d02c742003d40e01840a0162284d06061af5f41ae5f011e18700118541703f1759153644c259e4b05964ac59400033622a1be1bd1ba0db0750394d15083e308a3d70bd5ff361,
0x11ac47518673319148522574331632d24a32f24b3312203332210a703e47116b72f19040d0be5f312a41102c5f71922c31da2c711869607f17f08c1830dc5520ae1f73c30a93633705414b85994ac5944b35974af5954a75924bb59a4ab5934a9,
0x101f0a40744821df0ab3f07403153355333ea05b8df00a5fd02a3db0c03d71522c80354170b469915c6954222c517355b2695541165501644760ad1800057341ad2c127d17d01a5f10166a80c356402d40b2c71870012cb009185417473158731,
0x159a4b35974af5954ab5934a94a54a759200070d7057016fd6fb48d47740a4043ce0dd0a60754d201c00837b51336d14c4ad3e30ac3d31d73cf0793d10373d40381f00971e90331eb0a61ef05f1ed0475c90a15b918e5b70735b51045c60525ba,
0x11321e906b1f30561ef05f1ed0475c90a15c10705bd1e75b918e5b70735d003a5ba01f0a40748df0800ab45900716d1f54a647116b72f1904731587311ac47518673319147916c7371ea47d3a573b3c04852257433161f73c30a93633705414bb,
0x11e906b1f30561ef05f1ed0475b918e5d003a5ba01f0a40740ab3f03351a41f73c30a93630007156fd48d47747440a3ea33633233032e32c1f40a645901c00837b51336d14c4ad3db09c3e30ac3d31d73d10373d70ed3ea0633d40381f00971eb,
0x17016fd6fb6f948d40a3362290dd0754e00971eb1321f10791e906b1f30561ef05f1ed0475b918e5b51045d003a5ba01f47116b72f1904751867331911f73c33705414ab5934a75920006fd6f948d47740a3cf1f40dd0a54de0971eb1321f1063,
0x11ed4bd1eb4bc1e94bb1f32995d11ce0aa0740a54de3ea4593ce4d24760ad7341ad5f10161f54a64751867331914050585eb12932d24a32f24b3312203332210a703e47116b72f1901f73c30a93633705414ac5944a75924ab59300071570d705,
0x132f24b3312203332210a703e6f804343a07657f2114050585eb12947116b72f1901f73c30a93633705414c259e4a75924bb59a4b75984b35974af5954ab5934a94a50007026976063393362291bd18217e0dd07503e0394bb0971f13f31ef4be,
0x19150136fa04143c0c55811d44070155ed1056fc15643e28c58337a4090c85ef14770010c4421e558724140d0be5f312a70404f44635658b3e941102c5f719270815744a3b958f4e84150665fb12b70c05d44e18d5932a44190245ff20932d24a,
0x12c803568f0f42c111354a02b17c0051810552c50f154e06569206840a4e07141854562d159b37d48c10d42146274a1701f54a647518673319147916c7371ea47d3a573b3c048122473f2314852257433161870012cb0092c31da2c7118185417,
0x11bd0dd0750394bc01c00837b51336d14c4ad3db09c3e30ac3d31d73cf0793d70ed3ea0631f00971ef0ee1ed0fe1eb1321f30bc1e906b5c90a15c51cc5c10705bd1e75b918e5b51045d003a0a40740ab3f033540b3d406f3d107b3d80838df00a,
0x147116b72f1904050585eb1294070155ed1054090c85ef14740d0be5f312a4190245ff20918700194b00069607f17f08c1830dc18541703f2cc5520ae40e0189150133705410a93634ac5944bb59a4af5954ab5934a94a54a75920005f5336229,
0x10a40747341ad0ab2995bb0565f10161f24d040b2c742003d6064bb0a703e70c05d70010c6fc1566fa0417030266f804333816036f24f22b01e44e18d4421e543e28c43c0c543a0764451c75932a458724158337a5811d457f2115883e81f54a6,
0x11053d317e5ef1473db1255f719200716d3cf0b25eb1290055083e308a5ff20928b4f33d70bd5f312a29300f8df0283705414b85994b05964c259e4af5954bb59a4a75924b35974ab5934a94a50003d52ca2271f30dd0a50390084bb01f4760ad,
0x11182c31da69e0d869607f41613d40e0bb5c60525be02f2c905b2c127d4821df47a1de6a80c37403157382d84200bc5fd1515f50925d003a3e134f3d922748c10d6693fa66121a74a17028c51860707e65c0d73eb4ad00200e14d37b3d108f5ed,
0x110722d20d1870012cb00991509603d1890db1127350ad47701f5bb05622f5903705414ac5944bb59a4b75984af5954ab5934a94a54a75920df58a9b75f300070d7016f943b40a1f30e00a536c40014d36d14b36c00051314e4bd0352c51802c7,
0x141703f08414f0035493243d40e18df0283cf0b241916840d3324050fd2260da5c90a15bd1e75b51042290164852252252b047916c2232af2212ad21f2ac47116b22b0425f01ad7433165fb12b7371ea5f312a5ef1475ed10572f1905eb1290dc,
0x116455122b40d3325bd1e747916c7371ea3705414af5954bb59a4a94a500091470d7014773d03391f31840dd0a507503b31231222b4c00000e107536d0051830d318116417f0ec17d0ba55d04555122b54f15b03a0070394bb00901c5134bd185,
0x104154a02b43c0c517c0055811971830d317f0621ba00d55d0451b90fc4191685932d05c90a144e1be1870011bf00294b0004731587311ac4852257433161b314e1b50a51bd19858509f4400196fe02240a0565ba01f1b70cb5872064421fb181,
0x17311ac47518673319147916c7371ea3d108f5ed1053e308a5ff2091b314e1b50a51bd19858509f4400196fe02240a0565ba01f4bb59a4a94a53705414af5954ab5930009147014773392271f31840dd0a507503e03b2d009b5b70734060676fa,
0x117d02b54d25454b0674092a840709b5b918e5b70733011346fc1566fa0416c921d43e28c43c0c52fc26458337958114d1b800d1bb3ee59218d44f05d70d31218116455122b1b70cb40d3325872065bd1e74421fb1870011bf00294b000473158,
0x108000716d4731587311ac47518673319148122473f2313d70bd5f312a1b314e1b50a51bd19858509f4400196fe02240a0565ba01f4af5953705414b75984ab5934a94a50004774043ce3392271f30dd0a50750383124c52c84b118200517f0eb,
0x10733011347081576fc1566fa0416c91f944a3b943e28c43c0c52fa23858f3ea58326c5811661b600d1bb2e91b944f5861e544310c7012d003a00703f08418544403d0082cb00900901c5134bd14f0035493241870011bf00294b00091500c8df,
0x100c8df08000716d47116b72f1903705414a75920004773ce3392271f30dd0a50750382d00352c94c32c51731800052c72f717f0eb2c32f517d02b2c112669d22c54d25469130854b06768f0f54151f34092a840709b1832e15c51cc5b918e5b7,
0x14ac5944bb59a4b75984b35974af5954ab5934a94a54a75920003ce3392271f30dd0a507503831200d1bb1f11b91651b72a057e07643b0436f91045b40fd4043121bd1981b50a51b314e58509f40a0564400195ba01f6fe0221bf00294b000915,
0x11bf00294b00091500c14d37b00901c5134bd14f0038df08000716d47116b72f1904731587311ac47d3a573b3c048122473f2313d108f5ed1053d317e5ef1473d70bd5f312a3db1255f71923df2f15fb12b3e308a5ff2093705414b05964c259e,
0x170203947a1de7382d81bd2421b92a51b72ea1b532c5f509259b0f73d92274200bc45603266121a5d003a71403f28c51848c10d65c0d774a17000200e60707e0055083eb4ad28b4f33d40e15f01ad7350ad4772d029300f03d008549324187001,
0x118111617f0a454b0675591a955509e03a00703f08418544440709b4151f341117b4050fd5b70735c51cc5c10705b51046fa04170815770404f6f804343c0c544a3b944635643a07658119758f32b58b4e557f1f11ba00d1b326d5891c7444026,
0x106c3705414ac5944a75920002271f30dd0a503940005e28d5db28b0542915de28f5dc1460102c20351492df14b3d12c111318541703f0845494844054af2cb00914f00329300f14d37b0009148de2c82c62c417d0390082d000517d02b183108,
0x10a50750394bb0352c32342c12d917e00517d2d01830481810552c906f2c70e22c50f154e06569206840a0565ba01f4760ad7341ad5f10e13d54bb00901c5134bd14f0038df0283cf0b21870015eb12918541703f0845494844054af2cb009915,
0x11f055308c22d20d0e136d1bf00294b0005eb12921f2ac5ed1052212ad5ef1472232af5f312a2252b05fb12b4054af2cb00991506c22740022f5904c059d4b85994b05963705414b75984af5954ab5934a94a54a75929b75f30003ce1f317f0dd,
0x10393ec00d1bb1f11bd2111b52401b73ef1b91f21b33ec57e07659942b59125a43b04245450444c04022a0da22901860458e5fc3155f42d87494167411df7391de48b58748305247b02f5cf4f55c713d5bf0bb41f5704170b440f0ae5634db55b,
0x16061705fc31574b10d7411df48d03f48306930139571503270b0446d21554570f744d25a2fc26459a2a55901f218700118541703f0845494844054af2cb0094150665fb12b4c259e4b85993705414b75980009143392291bc1b917e0dd0a5075,
0x13ef18700118541703f0845494844054af2cb00991506c3705410008de2291f317e0dd0a50390084160ad7341ad47701f5f10165bb0563705414ac59400040a2291f30dd0a53ef4c52c84b118200517d01a18126956402d55a0b442003d41602a,
0x12252b05fb12b4054af2cb00991506c22740022f5904b75984af5954ab5934a94a54a75923705419b75f30003ce1f30dd0a507503942b10d48d03a74a5135d10bc42102d2c82d056501a17c0051830481810552c70e22c50f154e06569206840a,
0x157e07600043a4043cf1be0754bb00d1bb1f11bd2111b91651b72a01b52401b32e757e07643b04222a0da22941617f4bb00901c5134bd14f0038df08000716d22d20d0e136d1bf00294b0005eb12921f2ac5ed1052212ad5ef1472232af5f312a,
0x10ca6de0b00700040754bb0730061bf00230302006f05a00094a59a45744a44243e43a4204043cf4c010d74a17048d03f60701b7150323705414c259e00045633922b0dd0a54be3730091948df0811ba00d1bd2111b91651b72a01b52401b32e7,
0x14ac59437054100058440a30122b1f30dd0a50714c500517d2d01830481810552c906f2c70e22c50f154e06569206818700191500c0008de40b3d418417e0390084bb0292fd1552fb1532f92b82ff1b930104e2f721f6d31436cb1e46c72056c3,
0x118403b4db0ad7341ad4770225f10126ff0193705414ac59400044033922b0dd0a54d20352c32342c12d92c906f2c70e22c50f117e4bb6920682cb00991500c0008de40b3d418403e0390084d01ad5f10127350ad44105947701f6c90345bb056,
0x12fd1556d314344b10a5fb12b2f92b86c720543f0d55ef14730302094b0881f73c33705414ac5944ab5934b75984af5954a94a54a759200058440a22b0dd0a50714de00517d02b18310818111617f0a454b0675591a955509e000414410406186,
0x17341ad3394d25f10124410591f34c53d51776c90343000292ff1931ba00d1b913058f22f1b301d5810231bd4821b51215831c61b70cb5871421bf00207507657f20443b0425eb1292f70a86c503643d0255ed1052fb1536cb1e44430bf5f312a,
0x12f92b86c720543f0d55ef14730302094b0886c30ca43b0425eb1291f73c33705414c259e4a75924ab5934b75984af5954a94a54b35974bf59c4bb59a00022b1810dd0a50714c50971eb12d1e912c1f54ee1f10381ef05f1ed0475ba01f4760ad,
0x118700191500c8df0813cf1b34050f33000292ff1931ba00d1b913058f22f1b301d5810231bd4821b51215831c61b70cb5871421bf00207507657f2042f70a86c503643d0255ed1052fb1536cb1e44430bf5f312a2fd1556d314344b10a5fb12b,
0x156013c54f0553d10983d32e83d71d53db1b458b0953e316759308544f0a75ff2092cb00941d10b6db0d94530616033c214d37b03800703b4db18544400901c5134bd14f00341513e4110a96cf0a04470305f719240703b03d00803f084549324,
0x14443d833822b1f21bb0dd0a54e40971ef1621ed0f91eb12d1f54581f10631f30bc1e906b5d003a48c10d74a1703394be60701b4570b06df04e4210c36a905b59b0cd3eb4ad3d40dd5844de2c80352c72486a53b440b0652c51732c32da2c120b,
0x112a1bf00294b0881f73c33705414c259e4af5954ab5934a75924a94a54b75984bb59a4b35970003d533822b1f20dd0a50714e50971ed0f91e912c1f54561f10711ef06e1eb0575be02f47a1de7382d85f501e94b0881f73c33705414b0596000,
0x108544f0a75ff2093d71d529300f00901c5134bd14f0033cf1b300700b8df0811ba00d1b913058f22f44b10a5fb12b1b301d58102343d0255ed1051bd48207507657f20443b0425eb1291b51215831c643f0d55ef1471b70cb5871424430bf5f3,
0x10f33000292ff1932f70a86c50362fb1536cb1e42fd1556d31432f92b86c72053030206c30ca1814c559b0cd3eb4ad14d37b3d32e83db1b458b0954470305f71923d10985891993d922766121a28c51865c0d700200e00550828b4f33e3167593,
0x10f91eb12d1f54581f10631e906b5d003a48c10d74a17060701b4570b06df04e42102d56501a17c0051830dc17f08c5520ae40e0946cc07d4444e403800703b4db18544441513e4110a96cf0a040703b03d00803f08454932418700191500c405,
0x12fb1536cb1e44430bf5f312a2fd1556d314344b10a5fb12b2f92b86c720543f0d55ef14730302094b0886db0d94530616033c298154333b53f4bf59c4ab5934b75984af5954a94a54a75923705410003d533822b0dd0a50714580971ef1621ed,
0x13361965cd2ab3352db33329633129532f29432d2931f24e548934d7474a441d10b3000292ff1931ba00d1b913058f22f1b301d5810231bd4821b51215831c61b70cb5871421bf00207507657f20443b0425eb1292f70a86c503643d0255ed105,
0x143d0255ed1052fb1536cb1e44430bf5f312a2fd1556d314344b10a5fb12b2f92b86c720543f0d55ef14730302094b0886c30ca43b0425eb1291814c54a75924ab5934b75984af5954a94a54b35974bb59a0003d522b0dd0a50714e420c0ab49b,
0x114f00341513e4110a96cf0a04470305f719240703b03d00803f08454932418700191500c8df0813cf1b34050f33000292ff1931ba00d1b913058f22f1b301d5810231bd4821b51215831c61b70cb5871421bf00207507657f2042f70a86c5036,
0x15540a417e0051834b12c905b2c127d17d01a6a80c356402d42004e6de0b04564be33845859b0cd3eb4ad3d10983d32e83d71d53db1b458b0953e31675930852cb0094190756d707244f0a75ff20914d37b03800703b4db18544400901c5134bd,
0x10366c30ca1bf00230302094b08843b0425eb12943d0255ed10543f0d55ef1474430bf5f312a4470305f719244b10a5fb12b4b75984b35974af5954ab5934a94a54a759200022b0dd0a50714580352c71f62c52466a120369915c2c323455c062,
0x113e4110a940703b18700103d0085134bd30002991500c14f0033cf1b32ff1938df0811ba00d1bd4822fd1551b91301b70cb1b51211b301d0750762fb1532f92b82f70a86d314358f22f5871425831c658102357f2046cf0a06cb1e46c72056c5,
0x11f10e01f54fa0ab0e93353a03390d15d20e87160c633b53f9815431f73c300094a48f4583ec1bb0a54c53733ce1f100919457e0768df08100043a1bb0752b84de40b4d05850dd3d54e403800703b4db03f08418544454932400901c4050f3415,
0x147022b1f50ab32d3733ce32d0093cc0008de5b51f10ab4e420c0ab15d3361965b50ab3352db33329633129532f29432d29398154333b53f0004704043381f34de19633720c33329633129532f29432d2931f20971ef1621ed0f91eb12d1e912c,
0x13c407300630302014f00300094a8de45644c44443b42141740f1bb0744e44e48df02e0005b51f10ab4e51115ba2434760ad4400127341125f011e0da1070dd1290e11ed5ea04236f24f43a37e72f3a15b415d3705414ac5940df58a4a7592000,
0x10008de5eb43b22c22a1f50db0ab4e80101470b914b29b14d32014920e52e2295242c551c2510083733eb1313e126e3d92a13ce1f159b42c5914925893b857e1c506e0040713bb6cc2ba6d44046de2bc3000292ff1932fd3c72fb3c62f93c52f7,
0x12280da5d11ce5c73115bf15f48e1e022738048c10d4821df47a1de74c1b060814874a2326061af74025e5fc2917382905f41ae0730061bf0021bd48207511494b13921f1b622115022312322512422f5903705414c459f4c259e4b85994b0596,
0x122512422312322115072f3a143a37e5b415d22b32d0df58a4a75923705410008de5eb4701f50ab4e900d1b91651b72a01b52401b32e757e1c506e00407123059c4ba1bb4e445933940e01841602a42207a42003d45721544d3834453335d30e9,
0x11de40e01874c1b060814874a2326061af74025e5fc2917382905f41ae0730061bf0021bd48207511494b1393705414c459f4c259e4b85994b05960008de43b2291f50db0ab4e84134041b736c3ca22851422730f0e01070db4e822d3840dd129,
0x124000d1b91651b72a01b52401b32e700057f1be1bc1ba4e400d1b91651b72a01b52401b32e757e1c506e00407123059c4ba1bb4e445933945721544d3834453335d30e95d11ce5c73115bf15f48e1e042207a48c10d42003d4821df41602a47a,
0x191500c4070155ed10541102c5f71924150665fb12b43e2ec5b82d44751867331914422ed5bc2d547916c7371ea44a3355c435a48122473f2313705414c259e4b75984af5954ab5934b35974a94a50008de4043002ff2291f51b30dd0ab071009,
0x16de2fd74a1703ea22960703d52f0b942102d1464a956501a03800703f0843de4023d62fb3d23ff17c00503b4db5494646d23576ca3556c62ce18111518316117f10618544058f4e65873e75834e21bd48207511494b13914f00303d008187001,
0x14150665fb12b43c2725b61ab4731587311ac43e2ec5b82d44751867331914422ed5bc2d547916c7371ea4c259e4b85993705414af5954ab5934a94a54b75984b35970008de4043002ff2291f51b90dd0ab0710092a02155d11ce4563bb48c10d,
0x151518703800703f0845d02155c63833d62fb3d23ff3d02b703b4db54946445611d44c2596ca3556c62ce6c428b1853d359a2a55901f258744f58337958114d1bd48207511494b13914f00303d00818700191500c4070155ed10541102c5f7192,
0x14b35970008de4043002ff2291f51b70dd0ab0710092e70051834b117d01a18126917f1f02c910056402d55a0b469e0d83e12c642003d41602a5242e56061705fc31514c01074b10d7411df14b1ee1491d014708248d1ce48331151b2c45172c3,
0x11bd48207511494b13914f00303d0081870012cb00991500c4070155ed10541102c5f71924150665fb12b43c2725b61ab4731587311ac43e2ec5b82d447518673319144a3355c435a48122473f2314c259e4b05963705414b75984ab5934a94a5,
0x15f42d874b10d14d3da7391de1491d014708248d1ce52341d47b15f5172c351518703800703f0845d02153de4025be3333d23ff3d02b703b4db54946445611d6d23574442cf6c62ce6c428b1832e11854c659a2ea58f3ea58832a58326c581166,
0x122473f2314c259e4ac5943705414b75984af5954a94a54b35970008de43b4042291f51ba0dd0ab3ff1731800052c40352c127d17d01a17f08c2c90832c71182c31da6a80c356402d3d91035520ae69607f42003d51c1ef40e01860617014a010,
0x12f86c225607000406f1c557f4e40730061bf0023030201bd48207511494b13914f00303d0081870012cb00991500c4070155ed10541102c5f71924150665fb12b43c2725b61ab4731587311ac4422ed5bc2d547916c7371ea44a3355c435a481,
0x10845d02153de4023d62fb5ba2433d02b703b4db54946445611d6d23576ca3554401416c428b18536a18323918119559a32c58f4e758744e5840a55811d31b400d1b72e71b92a01b32400083733ce2b62fe0293011f82fd27e2fb2f92f92b52f7,
0x15ea43b2291f50ab24023417e0052c20352c127d17d01a2c906f2c70e22c50f16a80c356402d3d50e669206842003d51816340a0166061701480105f01ad74b10d14d3da14b1ee7350ad14708248d1ce52341d51b2c447711151518703800703f,
0x141506647916c40d0be4751864090c847315840701573f2315fb12b7371ea5f312a7331915ef1477311ac5ed1050dc1070db4e840505807511407300630302094b13914f0030e11463705414b75984af5954ab5934a94a50df58a4a75920008de,
0x13d62e93d23293d01973ce1f158e3575863555822ce58028b57e25607000406f3b56d33956cb3476c73936c51ba6c31f83000292ff1932fd3c72fb3c62f93c52f73c41ba3ff44a3354422ed43e2ec43c2725c435a5bc2d55b82d45b61ab481224,
0x122a1f51bb0dd0ab0712e72154563bb5d11ce6de2bc48c10d42028a74a17056532860707e3705414c259e0003ea3012271f51850dd0ab07103f27b0352c927b2c71f42c521c2c321b2c127a00068d3ce2ca2a00821464a95151870083733de32b,
0x15ed1055134bd14f00303d0081870012cb00991500c22d20d0e11462292403000292ff1930751142f73c42fb3c62fd3c72f93c530302094b1393705414ac59422f5904bb59a4b75984b35974af5954ab5934a94a59b75f34a75920008de5ea43b,
0x14422ed3e308a3df2f13db1253d70bd3d317e3d108f3cf0b243e2ec43c2725c435a5bc2d52260da5b82d45b61ab4812242252b047916c2232af4751862212ad47315821f2ac5ff20973f2315fb12b5f71927371ea5f312a7331915ef1477311ac,
0x118400518310817f0eb17d02b1811645593b254d2c954b25355135103e00703b11c68d2a00394af41439540c3474083934061ba4041f86d23576ca3556c62ce6c428b14d37b6c225658f32b5872e958332958119754932400901c57f1f144a335,
0x12434401415bb1115841774760ad3d454a7341120da1070dd2e722d20d0e11462292403705414ac5940df58a9b75f34a75920008de5ea43b22a1f51bb0ab07127b2434401e25bb1116c81344760ad40a1c37341ad54f29d5f10e13d54ad3ea27b,
0x15f312a5ef1475ed1050dc1070db2e722d20d22f5904b75984af5954ab5934a94a50df58a3705419b75f300022a2282260e02fb0da21f2192212182252172232166061af5f41ae5f011e22f5904c259e4b05964ac59400022c22a2282260db2e7,
0x11053d317e5ef1473d70bd5f312a3db1255f71923e308a5ff2093705414b05964c259e4bb59a4b35974af5954ab5934a94a50008de3d53ce2271f51ba0dd0ab0713354e41bb1f100057f3ce1be1bc2e70da2252b02232af2212ad21f2ac5fb12b,
0x11de1b200d7382d81b92a51b72ea1b532c5f509259b11d3d922745721566121a5d11ce28c51848c10d65c0d774a17000200e60707e0055083eb4ad28b4f31bf0021bd48207511494b13900700b29300f14d37b00901c5134bd14f0033d108f5ed,
0x11f51ba0dd0ab07103f35a00517f0eb17d02b54d2c954b2534083934061ba6c62ce6c428b58337958114d00043f43d3011b918618418218007103f35700d1b92a51b72ea1b314e1b50a500059a5841be1bc1ba3553334442cf5bf15f58826d47a,
0x11c340b1341b50a51b314e6c91e25851414412435bb1114760ad7341ad5f10e13d533543e2ec43c2725b82d45b61ab4751864731587331917311ac1bf0021bd48207511494b13918700191500c3705414ac5944ab5934a94a50008de3ce301227,
0x15b415d22b32d0730061bf0023030201bd48207511494b1393705414c259e4ac5940df58a4a75920008de4701f50ab2ce00517f0eb17d02b54d2c954b2534083934061ba6c62ce6c428b58326c5811661b600d1b935718529d18304818105554e,
0x14760ad74a2327341120da1070dd35a03e00703b11c0394af4041f83000292ff2b62fd27e2fb2f92f92b52f72f86c22561bb27b07000406f1c557f2e768d2a05493243cf0b22262fb2292400e11465eb4e92cb00918700103d00891500c43a37e,
0x113943a37e1f40971f14e51ef1781ed2131eb2121e91b55b415d72f3a13705414ac5940df58a22f5904a75921f73c30004701f20ab27b2fb2290580e11464a75920005ea40522a22624035559b11d5851414572154412435d11ce5bb11148c10d,
0x111e0da1070e13ca2280da22d3840dd12922512422312322115021f1b65ea24036d4134041f83000292fd27e2fb2f92f92b52f72f86c225607000406f1c557f4e42270282ff1491bb0818de2ce1bd4823030201bf00207300622b32d07511494b,
0x138a03f3cd4041b72280da22d2de22730f6093620e01070db35d22b33a22512422312322115021f1b60dd19003d0081870012cb00922f5904c459f0df58a4a759200091472f5eb43a0ab2ce2434401e25bb1116c81344760ad40a0167341125f0,
0x13d92a13d51773ed2eb8df0811ba35559d35859b42c5893b858518c06e0040711e26e02ff6de2bc6cc2ba6c813442207a42003d40e01840a0160006096075f55f14584564444403012291be1bc0740722ec01456654403a0071854170394af423,
0x16aa4b02cb0099151b100045845644c44043d4223ed3eb3e13d53d13011bb0740723352eb1ba4ba59d35806e00407142d6e02ff0004584233ed3011be07407232d0101470b914920e14d29a14b23a52e22951c25151825000844614f0033eb131,
0x100043d28a2271f51ba0db0ab06f00535725354a29c03e4171845852c127d2c73fd2c53fc2c33436a834568e07b2c857b4212bc41740440b1344061ba6df42c6d54926c918c6c430c06e00407123059a13159026e58417759c2eb03d00803b255,
0x15920004713011f50ab2ed5083e308a3d70bd5ff3615f331474222573616c4845834782d55c94f25bd2ed44f3ba4434275932a35873e71b200d1b914d1b71661b51d35803b71bf0021bd48207511494b13929300f8df0284bb59a4af595370541,
0x11b060814874a2326061af74025e5fc2917382905f41ae7341125f011e0da10722d45a0e11465eb2ce9151b10dd19072e16b0733b643b37f5b52d31bf0021bd48207511494b1393705414a94a54c459f4c259e4b85994b05964ac5940df58a4a7,
0x137b00905053030729300f14f00300716d28b4f33ec1693ea07e3e01513d80928df0283cf0b23d454a2262fb2292ec22b01245933945721544d3834453334412435d30e95d11ce5c73115bf15f5bb11148e1e048c10d4821df47a1de4760ad74c,
0x13001bb0743334e32c85390009144233ed1852ec04c22907a36d47e00091474d6094223363001f21bc21535559b11d58514107000406f3571bb33542332d43c2725b61ab47315873135e00400e5ec08f0031c03d04ab52f0b914641914b45b14d,
0x12fb4072f946d2f74066e135806e0040712304593395d30e948e1e03ec16974c1b06081480da1070e130f07511430302094b1393705414c459f0df58a00059d3002271f50dc0ab0723570292ff1932fd3c72fb3c62f93c52f73c430302000094a,
0x118b2c323455b1f055308c17e00518135a17d02b2c112654b06768f0f51870012cb0091854171834b100091441740f40b4062c803e03b37e0e22c60356921c22c51732c32da54f0552cb00900091440b2c82c018103e03b35a0292ff3492fd398,
0x11125f011e3030201bd48222735759c4ba1bb3330751141bf00294b1393012ed0733b643b37f5b52d30dd19072e16b3705414a94a522f5904a75924c459f4c259e4b85994b05964ac5940004714231f50db0ab3830352c51802c711869e1c4696,
0x14072f946d2f74066e135818700142003d41602a40e01840a01603d0d206e0049154aa2280da40524007123022b0124593394412435d30e95bb11122d45a48e1e021f2192212184760ad2252172232165eb35d74c1b06061af5fc2915f41ae734,
0x108218111517f1065151871b200d3d02b71b914d1b71661b51d36c430c5803b743c2725b61ab47315873135e5ec01540637e1834b12c90f068d15a03a0070392c718541703f3313ce01c5134bd00844614f0033ed3498df1492fe0292fd3982fb,
0x10e01070db38322735759c4ba3634743654753674763694770dd1900733b636f41443b37f5b52d372e16b1bf0021bb3333012ed07511494b13922f5904c459f0df58a3705414a75920004714231f50ab2430101492df14b3d114d31b17c005147,
0x10da1070e11465eb2ce91509603d48d4232433012ed1bd4820751143373c894b13943b37f5b52d30dd19072e16b47027b4c459f0df58a4a75929815433705410001f51f20ab2720da22938a22d2de2254bf22343d22b1ed2213c921f31a609362,
0x13ed3380093cc8df02e1f00971ef3361ed17a1eb2741e93815d30e95c73115bf15f5bb11148e1e04821df47a1de4760ad74c1b074025e7382907341121f52721f73c33705414c459f4b85994b05964ac5940001f20db0ab11421574c1b0608148,
0x119619633b53f00033833633433233032e32c0da0da22f59000022c22a22822622422222021e0970971f73c30001f41f21f01ee1ec1ea1e81071070df58a0000e00dc0da0740740a93630000aa0a60a42150808de4460072c80003ec008139446,
0x147a16c16c3705410007364793575493705410007374783395473705410007344770ad0ad3705410007354761861863705410007324752ed54237054100073347415815837054100073047324347837054100073147216b16b37054100072e471,
0x17424853a15543705410007434843935523705410007404831df1df37054100074148222422437054100073e48138455037054100073f4803833a537054100073a47d37f54d37054100073b47c36354b37054100073847b1de1de370541000739,
0x15eb0dd35d35d4a759200072f5eb0db3c455a37054100074c48f1e01e037054100074d48e3c355837054100074a48d10d10d37054100074b48c34d34d3705410007464893b65563705410007474883a5555370541000745486225225370541000,
0x10dd1471474ab5930005ef0dd3c549d4ab5930007335ef0db35f35f4a94a50005ec0e11ac1ac4a94a50007310dd1051054a94a50005ed0dd35e35e4a94a50007315ed0db1461464a75920005ea0e11901904a759200072f0dd1291294a7592000,
0x11ea1ea4af5950007370dd12a12a4af5950005f30dd3143144af5950007375f30db3603604ac5940005f10e11ad1ad4ac5940007345f00dd1121124ac5940007340db11e11e4ac5940005f00db3c649e4ab5930005ee0e11911914ab593000733,
0x14a04b35970005f60e13c03c04b359700073b0dd1921924b35970005f70dd3da58b4b359700073b5f70db3c849f4b05960005f50e12d82d84b05960007385f40dd2902904b05960007380db1ae1ae4b05960005f40db3c74334af5950005f20e1,
0x159a0007435ff0db42c4344b85990005fd0e13153154b85990007405fc0dd25e25e4b85990007400db2912914b85990005fc0db41d4a24b75980005fa0e12312314b759800073f0dd12b12b4b75980005fb0dd4024a14b759800073f5fb0db3ff,
0x159d0006040db4354354bf59c0006020e14464a44bf59c0007470dd3c23c24bf59c0006030dd3c13c14bf59c0007476030db43458c4bc59b0007440db4334a34bb59a0005fe0e13163164bb59a0007430dd2092094bb59a0005ff0dd3613614bb,
0x10006090e145a58f4c459f00074c6080dd1b01b04c459f00074c0db1481484c459f0006080db4374374c259e0006070e11701704c259e00074a6060dd2322324c259e00074a0db1af1af4c259e0006060db4364364c059d0007480db44f58d4c0,
0x11ef4a15bf98154300032f1ef4a05be98154300032d1ef49f5bd9815430003311ed0aa49e5bc98154300032f1ed49d5bb98154300032d1ed4924b398154300032f1eb0aa4785ba98154300032d1eb46d5b998154300032d1e90aa3623624c459f,
0x129429498154300032f1f329329398154300032d1f34b54b89815430003351f10aa4b44b79815430003331f14b34b69815430003311f14a54b598154300032f1f14a44b498154300032d1f14a35c19815430003331ef0aa4a25c0981543000331,
0x15cf9b75f300036d22b4b95ce9b75f300036b22b4b85cd9b75f300036d2290e04b75cc9b75f300036b2294b64b99815430003351f520c20c9815430003371f30aa2db2db9815430003351f32962969815430003331f32952959815430003311f3,
0x160945a0002290e13ca47940f45e36c3ca22809722b20d5f52d822730f00073922c22422222021e0e14e528344533d36e1ed5f52d800073922b0e120d20d3705419b75f300022d0e043c43c9b75f300036f22d4e35d09b75f300036f22b0e04e2,
0x11705fe3165f63c05f21ea5f11ad5ee1915ec1ac0e00740db1141f52720dd1293694773674763654753634745b52d372e19647027b0001f20ab38a01403a0075665441854170394af2cb00918700103d00842338a03f3cd4041b79150135ea190,
0x13394770ad47415847216b74b1ff7422c273a3a47363a37352c07322bf73022345719e44e33f4464fe4423f54412ae43e33b43c24436e1ed22a0972293ca1ef06e1eb0575be49947b1de7394e522d2de2254bf22343d2213c921f31a22730f607,
0x10a71ca0a50f85ba3815b51b50004764711e90aa1144ad14d37b3ea0633e30ac3db09c3d70ed3d40383d31d73d10373cf0790093cc8df02e1f01071ed0471e90335d04325c95845c15825bd57f5ba4985b957d5b757c48d10d48439347c363478,
0x15ee1915f11ad5f21ea5fa2315fd31560717060945a4705142293ca2251242231232211505ea19022730f00022b1f20e12132150a71e80a50f85be17a5b521300047a4711ed0aa2122150a71ca0a50f85ba2745b52120004764711eb0aa1b5215,
0x11e91141f144548f1e048d10d4831df4803834783394770ad47415847216b47b1de74d30374b1ff7412c173e47a7363a37352c07322bf73022373920d45934045719e44d38844a4604423f54412ae43e33b43c24436e1ed1f55670ab38a5ec1ac,
0x12f04742ee4724df22c09722b21347051422512422312322115021f1b62293ca22730f60945a6071705fd3155fa2315f52d85f21ea5f11ad5ee1915ea1901f55670ab38a0001f20e12722150a71cd0a50f85c63365b51781ee1071ed2121eb1b5,
0x108f3ec1693ea07e3e01513d80928df0283d454a2262fb22d43c5f43c75fc41d6064366084370005ec22a2280e00db1142150a71cd0a50f85c63365b51781ee1071f14451ed2121eb1b51e911448f34148d27748333e48038747b386478385477,
0x14ab14d37b00905053030728b4f329300f14f00300700b3d108f3ec1693ea07e3e01513d80923d40e18df0285f03c65f43c75fc41d6064366084370005ec2270db1b541914b45b1474ab14d37b00905053030729300f14f00300700b28b4f33d1,
0x10009148de42342141c41841741440f40b40640421300517d02b18113c17f06218310854b0675610c255d0455591a903a00703f0840392c75493241854443cf37303d0081870010009148de42141c41841440f40b40640400821241914b45b147,
0x103d41602a40e01840a0164050582281145f03c65f43c75fc41d60643660843703d0081870019154aa22d43c0006025fe5fa5ec5ea22a0e00db2120f02c837e68d15a03a0070392c718541703f3313ce01c0082125134bd14f00303d008187001,
0x10974052405494642270282c900a1851eb22321622521722121821f21903d0081870012cb0090009148df6076025fe5fa5f55f15ea22c22a27b37e03a00703f0170392c75665442c900a1851eb8de21340701541d03141902441506642207a420,
0x100633900e0052020032845261b251511f0003e23d114900800633611317c0052c003518113c2c51f717f0622c32472c72f75610c26a507c55d0456a109a69d22c03a0070392c71834b141d03141902441506642003d40e01840a01603f084228,
0x11b71661b51d35861e55800c500044243c40c3d01be07538105e28f38e28d2f32913f966f30666b1a666741c00400e0031c028b05452f0b900700b29300f0008de3eb3e63e23de14700836300e0053ab00328452a2105150fa0003e63d114b008,
0x13372220009148de6ff6fa6f942342141c41841440f40b40433233032e32c3021be1840721f14e41bd2111bb1f100057f4043ce1be3c90292ff2b63011f82fd27e2fb2f92f92b52f72f80006c34043ce30238300d1bd2411b33e71bb1971b914d,
0x13e31013df1f53cf0f03ea05b2c80356a810f2c111356501a17c00518113c2c51f717f0622c32471831082c72f75610c26a507c55d0456a109a5591a969d22c68d15a03a00703f0170392c756654403d0081870012cb00900700b5134bd14f003,
0x141841440f40b40433233032e32c3021be0723cc01014b3391493363d01971ba00d1bd1981b314e1b914d1b71661b51d358509f5800c507400407125657f3c906f3b56c338314736343d04144001943a1bb14d37b3380da00901c3354083e70ce,
0x133032e32c22a0e00db0a73cc3cc41d03141902441506642207a42003d40e01840a0164050580009148de6ff6fa6f96096076025fe5fa5f55f15ea33233032e32c3022291be0721f13cb00844403e4171841f10009148de6ff6fa6f942342141c,
0x13d017d3e72b13e308a3df2f13ea07e3d80923cf0b23d454a2262fb2291f15134bd14f00300700b8df27b6fb0274732437311465ec2129154aa22d43c5f03c65f43c76064366084370730061bf00230302094b4a80006ff6f96025fe5fa5ea332,
0x133833233032e32c0083e705e2913f728f46528d34265830400200e00528528b05451812e00700b29300f0008de3d43d11470083cd00e00530500328451c1ef5150fa0003d83d114b00800627b01014736314d37b14b33914946a00901c28b4f3,
0x13d93e43d53e018400518317618123c17f0ec17d0ba54a16e5532cc54f18a03e00703b11c0394af40e0b340a05c4070644042223360da33540868d2a054932414d37b3cf37300700b14f00303d0081870012cb00991500c0008de7036ff6fa6f9,
0x19146ff6fa45943a3ec36c2281f21bc07403f00943d00517d0ba1831761810db17f12f54f18a54a16e40a05c4070640006ff6fa33718618403f3cb3cb03e41700091418500940800e00528500328451816351511f1480101473cd14b27b3d0326,
0x10ab38a0008de6fa4711f21ef44501014d1cf14b0fa1491631470b85140e55190e628b4f33d11843d41a314f0030008de6ff6fa3350093310040710ca06f1c86c20f36e153e30004c3373cb42333140408407300654946418540818700100094a,
0x122a3cc6fe18f47618673411e5bb05f6034347463b64880535cc0df5ff42c7423a148404b5c80995fb3ff73e3844800b15c40ee3334a23314a132f4a032d49f5eb3c46f83bc0a62150a50f85b517894b4a80da0740dd12972e1960e12721f5567,
0x14042223360da33533103f43d5665441854083ed0500083e72cb00918700103d0085303072291f191500c14f0035f03c65f43c76064360730061bf00230302070205147a16c7381ae5bf06e36d4b945804960843707548f1bd3d53391bb43b042,
0x10df5ff42c7423a148404b5c80995fb3ff73e3844800b15c40ee3334a23314a132f4a032d49f5eb3c40da0740dd1290e127272e1966f83bc0a62150a50f80ab38a5b51780006fa4711f21ef1f101403a0074232350394af40e0b340a05c407064,
0x13dc42201403a00703f3cb5665440394af2cb00918700103d00840e0b340a05c4070644042229152603360da3350ea1851eb8de44570205147a16c7381ae5bf06e3391bb43b04222a3cc6fe18f47618673411e5bb05f6034347463b64880535cc,
0x16d70726d31436c50366c30ca00045244e44a43c43a4053cf30207143d0292f721f3011a12f927f2fd21d2fb1f96de0866e01c86cc0b66c804a0004594574454414223022fe06f3e70352c71f42c521c2c321b2c127a00068d2ca2c83dc235008,
0x15b51785bb05f5c40ee5c80995cc0df32d49f32f4a03314a13334a20ab38a0004711f21ef46500d1b303c1b506a1b90891b708d59a05a5880b55840460004574454411be1bc1ba06f4450292fb2812f91822fd1552f70a82ff1b93010f36db0d9,
0x143b04245601b44401e44001222a3cc6fe18f6034345ff42c5fb3ff1bf0020730064761867463b67423a173e3845eb3c494b4a86064365f43c773411e5f03c66f83bc48805348404b4800b10da0740a62150dd1290a50f872e1961f55670e1272,
0x10b340a05c4070640007036ff6fa42141c41841433718618403e03c1f100d1b71171b506d1b91301b301d59713659308558f22f58102307000406f44543d0255ed1467302434720276fa1f11bb1621bd3d507548f3391bb45306144f0a744b10a,
0x13022f60094741f141d10b41907541513e42004e03d00803f3cb1870019152600007036ff6fa6df6da6d66d23373011843313318df0ea0006ff6fa3350093cc00518113c17f06218310817d02b5610c255d0455591a954b06703a0070392c740e,
0x12602fd1552f91822fb2810007036ff6fa6f86df6da6d66d23373022f61bc1b30084754bd51201c14f0033cf1b98df1492fe0293013311854089152603360da3353cc2fd1552f91822fb2810007036ff6fa6df6da6d66d26c233833233032e32c,
0x14f369607f6920683d44bb03800703b0672c111354a02b14736314d37b14f00300700b17c0053df4033e31a03ea0e33e71dd8df14918111517f1061831612fe02930133103f3cb1854442cb00918700103d00840e0b340a05c4070644050e4915,
0x141c4184143e318414903b4bb21a28c51866022765c0d70003d93d529228a0034770101474ab14946a3ea0e33e71dd00700b14f00314d37b0008de6df6da3d93d02ff28a14a0084760833d946a2c80351480102c31da2c70e22c50f114b45b28b,
0x156014c00091441c3e718303e0394220352c72482c91526a53b46954222c51732c32da56013c5501642cb00900091441c40c3d72c018103e0394bf00517d2df18113c17f0622c91011831085610c255d0456a109a5591a918700191500c0008de,
0x100700b3d81bc3d11843d41a33cf3998df0ea3340da3374750094746fb0274732437311465ec02543c02358001d2fd1552f91822fb2810007036ff6f86df6da6d66d26c233833233032e32c3022f622b1bc1b30db0a70714e60ce6a53b42c84b1,
0x12914673e646a28d13a5261b251e3705161d06694811480103e141914708251510e00400e00347703f08418544441d10b41907541513e42004e4050f33000292ff4765493242cb00918700103d00814b45b28b4f314d37b91500c29300f14f003,
0x117d01a6a80c356402d03800703b4bb40d1fa6cb1e44430bf4110a94093945f33606cf0a06c720573635744703043f0d547815e5f73c85ef35f70047073a37f7322ed3d63a947c07747425c65e38c7041fc6fc39b28e05e3e22023da2013d234e,
0x11f841513e42004e00700b14f00329300f03d0081870012cb00991500c0008de7036ff6fa6f86df6d26c333833233032e32c30127d0352c71f62c52462c91d96a120369915c6912872c323455c0625540a454c0eb17e0051834221814bf2c127d,
0x13022f82f647456652e2683eb29f14801018400514708217d3761831d218123f17f23e51510e55830956514000400e03e00700347703b11c14d37b14b45b28b4f368d2a05493240093cc3d81bc3d11843d41a33cf3993340da3370e40394af404,
0x14714653030201bd48200094a45733822b1f21f01ef1b307407127d01014d37214b3211492e614726752f1e152a1880083733ea0e33e71dd3ce2b62fe02930127d14f0032fd1552fb2810008de7036ff6fa6f86df6da6d26c333833233032e32c,
0x14800b16f903e7020516fe18f4732430a621547a16c4761867311460a53d67381ae73411e0da0740dd35e5ec0256de0b043c0232f729259b03c58001d1f55670e12725bb05f5bf06e5c40ee5c80995cc0df32d49f32f4a03314a13334a20ab38a,
0x100703b11c0394af00068c5484052ca03e03c4743313360da3000293350ea2ff1491851eb8de4746c24e62fb2812f91822fd1556db0d96d70726d314345306144f0a744b10a6034345ff42c5fb3ff7463b67423a173e3846fb02748805348404b,
0x173e38448805348404b4800b15c40ee5c80995cc0df00022b1ef1be1bc1ba1b81b20e00a70714bb11317c0052c003517f08c2c31da1810552c70e22c50f15520ae69607f54e0656920681870012cb0091834b100091440f40b2c818403e039475,
0x17463b64880530a62150a54e60ab38a5cc0df00094a33822b1f21f01ef0714e70740dd4580db3d61f55670ab38a0e127200022b1f21f00a50714e600d1b506d1b711759308559713644f0a74530615ff42c6034340da0740dd12b7463b67423a1,
0x154b06700041c41840618618418203b27d00d1b327d1bb1621f55671bf00245601b6064361b71171b91091b506d59308544f0a75ff42c7423a148404b5c80991bd48207542a5971364530616034340da0740dd12b73e3844800b15c40ee0e1272,
0x155c0625540a42cb0090009144184102c817f03e0394e937f47c07773b3c870404f5f603000044733922b0db0a73b42482c60356a53b42c51732c32da56013c2cb00900091441c2c82c018103e0394e800517f06218113c17d02b55d0455610c2,
0x110b6db0d94530616034347463b64880535cc0df4190756d707244f0a75ff42c0da0740dd12b73e3844800b15c40ee0e12727423a148404b5c80990003012c922b1f21ef1841820a707103b4ea0352c71f62c52466a120369915c2c32342c12d9,
0x11b141513e6d314344b10a5fb3ff0da0740dd12b0e127273e3844800b15c40ee0003012c922b1f21ef18418217e0a70710383f22434720277311466fa0415ec0253384e743c0361f13f26c403b3e70ce40627d6a507c18700194b0009151b141d,
0x13334a20ab38a6f903e4714656fe18f47618673411e5bb05f41513e6d314344b10a5fb3ff0da0740dd12b0e127273e3844800b15c40ee0003012c922b1f21ef18417e0a70710384ee00518144917d37655830903e00703b4ea03d008187001915,
0x13314a132f4a032d49f94b0009151b10ab38a0003012c922b1f21ef17e0a70710383f20da3351a33390433d50f243a0ca6930e23370e46c20f32c636840408403e00703b1a95581081823f254946403d0081870019151b132d49f32f4a03314a1,
0x11eb31d1e931c94b0009151b11f520c1f14b40ab38a1f32960003383353011ee1b74f200e00355c00510e51b2e45140820003d73d01470080064ee4b43340da1f04e733904343a0ca3370e46c20f34044440094081844ee6f903e4714653334a2,
0x13383351ee1b94e63c873a37f0da07447c04d0dd3c55c019d5f60305ee0d51ec10744609543e1c61eb4431e944258a0d458212194b0009151b11f520c0e12720a62150a54e61f14b40ab38a1f329600033833530122b1ee1b50714f41071ed5f1,
0x10740db48c4410596c921d2fc0292fb2360752062ff5f04421421f520c0e12721f329630302058508d5860cb2f73172f926294b00091500c8df0ea0003383353001ed1b70714f51071ed2e21eb3d41e931e1f520c1f14b40ab38a1f329600094a,
0x12fb2360a709107507645347c47935743b24f7473c273712a72f1291f520c0ab38a1f32960730063030205961172f73172f926294b00091500c8df0ea5bc0fe0714f500057e36f3383353001ed1b70dd20616036f3a322b0bf73712a5f33140dc,
0x158508d1f520c0e12721f14b40ab38a1f329607300630302094b00091500c8df0ea00057e3383351ee1b74fb04606e00444048c07548f1f520c07300694b00091500c8df0ea0005843383350db0704fa0292fd1dc2ff4c96db1280a421506e004,
0x15841be1bc1ba1b81b62061dc6db1282fc02906e0042fb2362ff4c90753b90a421544b10a4530610a709122a16047935736f2066033c15fb40273712a0dc0740db4fa0714f55bc0fe1ec1073014f21eb31d1e931c2f92622f731759611758f3ea,
0x120c03d00894b00022d43c0e12721f329658906a59108e54946418700191500c8df0ea5eb35d5ff3616033c121f2ac5ed35e2212ad5ef3c52232af5f33142252b05fb4020005fd5f15bf3383351b51841820dd0a506f3b900d1b50a51b314e000,
0x136b94b00091500c8df0ea1f520c0003383353001ed1b50dd0703ea08369607f2c847503800703b27d40701541d03141902440e01840a01603f0842280974052402270923d940b7033bd5f429047b1de73928336e16022b04044d0af4450b51f5,
0x11ed1b50703b916022b04236f24f43a07607400406f3b95fc25e5f011274122473518648305247701f0a42150a709147935773712a72f1295eb35d0ab38a1f32960730065bb0475bc0fe5be17a5c70ef57f4e41bb0f91bf00218323918536a1bd,
0x106d2f913b0754284460950703b958a0d494b00091500c8df0ea0003383353001ed1b50db3ea16036f28322b01e4450b506e00407548f7381ae5f43c70da0740dd3ea1f520c0e12721f329607300694b00091500c8df0ea58906a000338335300,
0x13d66084376064367402917381ae5f43c75f03c603d0082cb0091f14b40ab38a22d43c0e12721f32963030205b94545c019d5cc13358906a59108e5974532f736518119518323956654418536a1bd36b1f520c18700143e1c658212144e085592,
0x10973e634822717e2fe0293d246e2fb1db2fd1816fc4976da4946d40aa6cc07d5ff42c5ef35f47415845247b44c2c14442837422c27322bf36e16022b0306034345f73c87463b673a37f48805347c04d0a621521f2192212182252172232160a5,
0x11c60703b91f520c0e12721f329694b00091500c8df0ea5821210003383353001ed1b54c911317c0052c003517f0622c32472c90ce2c72482c51f755d0456a109a6a507c03a00703f0170392c742207a42003d41d03141902440e01840a016228,
0x11e60dd1474741587322bf36e16043e1c622b4f41f520c0ab38a94b00091500c8df0ea22d43c0e12721f32965b94545cc1331ef4ef5bc0fe5821215974533004c90003383351ed1b50713b916036f2bf22b0d57331475ef3c50dc0740db3ea43e,
0x148f7381ae5f43c71f520c07300694b00091500c8df0ea0005883383350db07021603141c46c2280976da49422717e45247b6034343d246e7463b621f2192212182252172232166fc4974880535ef35f6064365f43c75f03c60a62150da0740a5,
0x11de40b1347392836c918c4450b506e00407507643b24f44154636e1601f520c07300694b00091500c8df0ea72f1295f01120dc0740db2160e12721f32960007345bf58858557e33833530122a0a507021716036f28322b01e4450b506e004075,
0x10740db2160713b93004c959108e58906a58744e0ab38a0e12721f32960730065bb0475bc0fe5be17a5c70ef57f4e41bb0f91bf0021bd36b94b00091500c8df0ea1f520c0005853383351ed1b52180923d940b2262fb7033bd2290165f429047b,
0x10ec17d0ba5532cc54f18a00040f40b18618418203f21600703b37e03947503d00800091441740f40b4062c818403e20c00406f0af0751e544c0404430bf22a2175fc25e74122473518648305247701f0a42150a709147935773712a5f33140dc,
0x12fb48e3c322903d74c14860843760643603d0082cb00956654418541703f14b18700191506c1f238a00042022a0e00db0ab1605d80aa5671f416000094a36e33822a2190740dd35e0db4365ec02560701b00045643d22b0e021700518123c17f,
0x11600740db1600dd3bd00042022a0e00ab3ea0b23ce2a022624068c4744040ab5b415d47119672f1295eb35d03d0082cb00954946418541703f14b18700191506c1f238a00022a0dd0ab3bd00703b0140390c46aa4b04230603ec1695d30e9226,
0x143d2170db4360e11ed60701b22a16036f1ff74a10d48c4325d10bc4214123362991f238a7150320004563390ab31a09722512422312322115021f31a2293ca22d2de22730f5ea1900e03ea36347d74a10d48c4325d10bc1f238a00042022a0ab,
0x140a3d407406f03e40b0352c75e42c55e32c35e22c93d22c111317c00518111517f1061831611b200d1b513b1bf0021870012cb0091bd48218541700094a9143002f91ba1b81b607406f03e3ea1ab5b71794732434070647311056fb1190dc074,
0x135773712a47d37f73b19248138473f12b4853a17432094893b67473c200071460633722b0dd0aa43200d1b53651b32922f60292f93ea2ff0cf3010342fd21d2fb1f91bb0dd1b90891b708d6c804a5840461bf0023030201bd48200094a914441,
0x10875d00a35b70216fb0276f903e70115e5cd0535c104d5bd0910a62150a503f48c34d74a23245719e1f55670730061bf00294b0881f32db03d00818700191526047119672f12943d0255ed35e4732437311054752ed7331474430bf5f3314479,
0x14db14d37b18541700901c1bd48203f0845134bd07538154932414f0033ea0633e30ac3db09c3d70ed3d31d73d10373cf0798df02e1f010741528241111b1e90334070644050e440d39d1ef0df1eb1d81ed0fe5c904b7092087050775b91375b5,
0x15f331447935773712a47d37f73b19244b10a5fb4024893b67473c200033833722b0dd0aa07138100d1b301d1bb1311b92a51b72ea1b532c58102359b11d07000406f40b4400125f011273518647718f6ff05c40b4d05bb0380380073d54ad03b,
0x11e90331ef0df1eb1d81ed0fe1ba00d5b70215cd0535c104d5bd0911bd4821b91301b70cb1b51210a62150750c51b301d58f22f5871425831c60a54585810231f55671bf00294b0881f32db43d0255ed35e47324373110543f0d55ef3c54430bf,
0x11b90dd0a50724542c742003d40e0180006075f540b22918618403945308606e00445601b0714580006de60722b0dd0a50740723700d700200e65d51800520128d13a51e37000700b29300f28b4f30008de3da3d514900844e2e31f0107300333,
0x108907300694b4381bf45258e1300e11905eb35d00040a3d41f11b90dd0a547b01014b0fa14d4ce1492e65140e51470b851e25252a1880003e63da3d028a14e00946e0b506e00407507644401e07145843b04257f1655890de5eb35d0005f522b,
0x107300694b4381bf45258e1305eb35d32d4a332f4a43314a53334b33354b40ab38a1f30565ba2a93d447b00040a22b1f11b90dd0a547d04606e00407507644001207145843b04222a2fb2290162270e15f011273518647701f5bb03857f165585,
0x12b05fb40222d43c0e11905eb35d2232af5f331422b47d21f2ac5ed35e2212ad5ef3c55ff3615920fc00040a3392261f11b90dd0a50754380224761866ff05c7341123360da5f10123394d244104606e00407507607145843b04257f165585089,
0x102a03f08403b42e5fc25e5493241853d37412243cf0793013954830695b51046d215570b0446f80432fc26444d25a43a07657f1655901f247119672f12918700191509603d18940524041d0316033c140d0be4150661bd2a4419024228097225,
0x102a18700100700b29300f28b4f38df02e41d0316033c140d0be5f33140009144163e23d52c92291f118417e17c0dd0a503e0390081890f26931a82c84e954e0ec91509603d18900041841040a3d517f03e0392ac1f017e3ec55a0b4038007416,
0x133909036f47a45213644a22f58e13059610900094a73e71022a1b90712af05e29151128f51028d50f00067229228a2ad3fa28c51866834f65c0d700200e0055083d74bf2c120b18000518323d55b48869e2b33e00ff5c605248222474025e5fd,
0x191500c8df02e00040b22b1f11b91840dd0a503f3ec18a54e3e003e41700091440b3d51852c741703f0841842c75494844054af1870012cb00900091442140f40b0393953706064326df04e7150c900042033730122b0dd0aa0a50740722b0219,
0x15134bd14f00340e0b33360da32d4a33311a26fe0224761867341125f10123354e61ef06e5be02f32f2bd3394d244104606e00407507657f16543b0425eb35d07145858508933334b70203947a16c7382905f545407300694b088549464187001,
0x100901c3012b07150c93cf0794211403d10375b51045641d25b70736f80e41822166fa3cb40408447119672f1294732437311053030202f73662f92372fb3672fd1746db1285961094530616033c10ab15f3d807100700b28b4f33d40385ba01f,
0x158508933334b7020390ab15f5be02f47a16c7382905f545407300694b0880003cf22b1f11b91840dd0a54520795b51043ce2a06f80e468c47403d0082cb00991500c8df02e0005484704053371f10a503e42e3706df47614b45b2fe029606432,
0x144b10a5fb4026d725b5920fc44f0a75ff3613d807128b4f33d40385ba01f53030714f0038df02e1f32db3360da32d4a33311a26fe0224761867341125f10123354e61ef06e32f2bd3394d244104606e00407507657f16543b0425eb35d071458,
0x15b60376e01c83d00e54580495151cf6081b014c01074d3c314b1ef14916348f43b51d1031470b85190e63ed0505b407900837347119672f1294732437311053030202f73662f92372fb3672fd1746db1285961094530616033c16d325858e130,
0x147a16c7382905f54546722ad29300f28b4f38df02e3d40385ba01f4761867341125f101244104606e00407507657f16543b0425eb35d07300694b08807145858508900030122b1f11b91840dd0a53312bc4202b06df3313000296fb0732ff2fe,
0x15920fc44f0a75ff3610ab15f03f3ec40a47d03d00818700191500c40e0b33360da32d4a33311a26fe0223354e61ef06e32f2bd3394d233334b70203914d37b14b45b3ea22800400e00901c5134bd14f0033cf45200700b0034773d80715be02f,
0x13e646a2c82df14801017c0051474ab18113c17f0621831083d10375610c26a507c55d0455591a95b707303a0076fa1f10393954202b041d10b41907541513e4732437311056db1285961094530616033c16d325858e13044b10a5fb4026d725b,
0x10616033c16d325858e13044b10a5fb4026d725b5920fc44f0a75ff3615be02f47a16c7382905f54545ba01f4761867341125f101244104606e00407507657f16543b0425eb35d07300694b08807145858508900022b1f11b91840dd0a51f10ce,
0x10a533101014736314946a3df4033e31a03e71dd2fe0293013313ea22800400e14b45b14d37b00901c6722ad5134bd00347728b4f329300f14f00300700b3cf4523d40383d80718df02e3030202f73662f92372fb3672fd1746db128596109453,
0x10224761867341123354e61ed2e21e931e33334b32f2bd0ab15f1f54561ef06e1eb0575f10123394d27020395be02f44104647a16c06e00444533d7382900750765f545458508957f16543b0425eb35d07145807300694b08800022b1b91840dd,
0x114d37b8df08100045244e44a3eb3d930128a1bb18314a06f03b0083ec1b357f5743ce2a06c20f368c47400054843a4053012ca1bb06f03e03c1f11d256514018221600042140f40b18618403f1650da3372db32d4b51f21071f11f13311a26fe,
0x132d4b500048444f4191f30aa4493fe69c56d2c835a2c120b55944900091441540b3de18103e03b45201014736314946a3e726f3e31673df3eb59712859325b58f2586da10b6d60756d213e41c0c24180454141a956014c55c0d355810814f003,
0x14b45b603732d13f32f2bd33316a3311a21f03d671403f7020396fe02247618673411e47a16c7381ae48c34d74a1af1f556700047243d4073d11f20db0aa0a54540a10a421570c05d0a704b3380da5c81683372db33529633329533129432f293,
0x10730061bf0021bd48200094a45744544143c33833633232e1ee1ed0aa07447a49e1ec1073300da1e903333518432d1355b70216fb0271eb0571ef06e1f55670ab38a0005bf4723d133833633232e1f21f00a74560da3390413370646fb073335,
0x15ed14644048c07548f94b4a86064365f43c70da0740dd1051eb0571ef06e0e12721f55670ab38a0007315bf36e33833633232e1f21f03b900d1b301d1b53b95810230700041b74fb06f44557f4e43340da1b92e21bb0f933149e32d4921f5567,
0x100400e14641900347714f00314d37b14b45b6722ad28b4f329300f8df0800071590003e13d93d53d000847b02358001d0700041b200d06f4451b731c1b931e1b54421bb12c1e81071ed47a45601b44401e43d0251bd48222a2191bf002073006,
0x10fe5bb0478df0801ec1070071591e903332d1353d14565b70216fb0274732437313b91eb0571ef06e0e12721f55670ab38a32f39e33341000070c5bf36e3383361f21f00a73fa3fa28c51866834f65c0d70003e13d529228a00347d2283eb4ab,
0x14191f20a74940101491b21474ab5272023ea22800400e00347d6722ad14b45b14d37b28b4f33e03000093cc3d41a370a0786fe18f48222447618674029173411e0da0740dd12a3e324d7363573340da47809129300f14f00333149e5c70ef5bc,
0x122b0a75ff42c6084375f43c70da0740dd2097423a14844941eb0571ef06e1f55670ab38a22d43c0e12720005bf44f4191f20a74970da3354b43314a532d4a31f03fa3371bd33905d33341032f39e36f2c270d08b7433930ab38a0005bf48444f,
0x100f0008de3e23d60054943577373604780915f20bd5bc0fe3d65081ec10700400e1f10371e90330090505b702153030747324300347729300f14f00300700b28b4f37311463d017d3ec1693d80923e308a8df0283d454a5ec1142262fb229024,
0x108f5ed35e3d317e5ef3c53db1255f73da29300f14d37b00200e0054943d70bd5f33143e308a5ff36100700b00901c5134bd14f0038df0283cf0b25eb35d0dc0740db3d61f55670ab38a0e12720005bf3d528a2271f21f00a54c950828b418293,
0x15f33148df0283db1255f73da3cf0b25eb35d3e308a5ff3610dc0740db3d61f55670ab38a0e12720005bf28a2271f21f00a54ce1071ed0ef1e906b5c60525d003a48222448c34d74025e74a2325fd15160707e3e147d3eb4ad1eb0571ef06e3d1,
0x128d26152a21014a0101474ab3ea07e60623274b34d48d03a5d106b1e81071ed0475ba01f4761867341125f10e13d54c91eb0571ef06e3d108f5ed35e3e72b16033c129300f14d37b00200e00700b00901c5134bd14f0031495480054943d70bd,
0x103e0394ce01014705414b17228a4ce14954800549414d37b00901c5134bd14f0033db1253d70bd3e308a3cf0b28df0285eb35d5f33145f73da5ff3610dc0740db3d61f55670ab38a0e12720005bf2271f21f00a54c92f429005e66f48328f20a,
0x114917114d23314f0038df25f2932796582781f55670ab38a0e12720005bf2c928b2291f20a503e4ef1d96912872c84e954c0eb91500c3d220000805451731f14601014b17214917114d23314f0038df25f29327965827800041841040828b17f,
0x140d0be5f33141834223e618852b26741d0316033c117f4ce03800703b4db4070155ed35e1854084150665fb40218700103d00891500c41102c5f73da4090c85ef3c54190245ff3610dc0740db3d61f10713d910300805451c12014601014b172,
0x10db3d61f55670ab38a0e12720009142c82291f21f01ee1ea17d0a503e0394f406b5d003a1e810748c34d1ed04774a5135ba01f42102d47618656501a73411217c0055f10161814bf40b0682c138f69306f3d54f33d622651b2e41eb0571ef06e,
0x138a0e12720005bf28b22a2261f20a54f50352c33922c70e22c50f169e0d869206841602a40a0165fc25e5f011274122473518648305247701f5c70ef5bb0471ec1071e906b5d003a48c34d74a23260703d42102d2c111356501a2cb0090dc074,
0x12673d622651b2e454946418540818700191500c1eb0571ef06e5eb35d5ed35e5ef3c55f33145f73da5fb4025ff3616033c10dc0740db3d61f10713d910300805451c12014601014b17214917114d23314f0038df25f2932796582781f55670ab,
0x114b17214917114d23314f00391500c8df25f29327965827800028b2290db0394ce4bf2c120b18000517d4f42c94ef17f4ce18342203800703b4db03f08441506640701540d0be41102c4090c841d0314190244052402282fb03d0083e618852b,
0x108506f0b559216758919907519407300694b00091500c3d910351c1203e21a700805452720f14601014b17214917114d23314f0038df25f29327965827800044e44528b1bb4fa45340a0166064365f43c75f03c6187001185408008054146010,
0x16da1dd1bd3182fe1ec1bb4fa0730061bf00294b00018540891500c3ce01c5134bd3d910351c1203e21a752720f3e618800805452b26714601014b17214917114d23314f0038df25f29327965827800044e44536a3342c828b2261f04fb004071,
0x10740db3c75f501840f14f0e13ca0007025be2291f30aa26400d1b92641b72381b52dc1b32970002fc2fa2f82f61be1bc1ba0754fe00d1b92641b72381b52dc1b329707400406f0b62fd27e0710722fb52b2f952d2f752c6cd0d66c21b96d61a0,
0x10a70210a502247324347618673114673411e0da0740dd35e5b609b5ec01540606703a00703947540e0bb5be2640ab31a6ff01970302603d0080e13ca00091454b45644444040b3392c82291f318403e4ff2150a70510a502f47a16c7382900dc,
0x15040292fd3692ff5e717c00518111517f1061831611870010009143023002fa2f82f62c91bc1b318406f4ff41472e19636e2194704de3394ff22b0125f033c03f08454946418700100094a91454b45644444043a40b4042c82291f3184502215,
0x14042280e106f5083331ba4e43011f857e1c56c23b51bf0021bd48200094a43b40407406f5062150a718f0a501f0006fe5ba4770aa5052647030260ab15d3384de47119672f1290dc0740db3c65f10160e13ca5b50ab0005be44440a4042291f3,
0x143b40406f3bc5050ab15d47618647119673411272f1290dc0740db3c60006fe5f05ba5b40e02ce3bc6f91bb0a62153382190ab2ce36f41422b33a43b5060a50f872e19647051422512422312322115022730f07536d5ea19094b0000009145b4,
0x15092ce5f10126ff01944104a6c90345bb0560005b440a33930122b1f30e006f5060740db4370dd35d6091695ea0b20003ec3cf2270e02114e41bd2111bb2b857e0761bf00294b00091509603d0d200043a40407541435407450657e1c500094a,
0x13012291f21f01bb1840dd06f03e03c50b4e82c120b00091441c2c818103e03950a1071e90331ef0df1eb1d81ed0fe5b70215cd0535c104d5bd0911f55670ab38a47324373110547935773712a47d37f73b1924893b67473c20001f21f00dd0a7,
0x101a17c00518150a17f4e91834b12c92b46aa2cd42207a6081b074d3c348f4c50a42150a750903800703b4db41d03141902441506641102c4070156033c15ff3615fb4025f73da5ed35e18700194b0009150960ab38a4592d259d1d60003ec339,
0x153030718540814f0031f10790083733003338df0813ce2e71ba4e41870011bf0021bd48207541443b3bc94b00091509603d0d21f55670ab38a0005b457f4043392291f20e006f50f03f71503248c34d45708674a2326df04e60703d42102d565,
0x15810f61e903343d0415b70216fb0274732437311466c403b5ec01540620c2c90f068d15a03a0070a621503945341602a47a16c40e01847618640a0160a53d66064365fc41d7381ae5f43c773411e5f03c60da0740dd50b03f0843ed050549464,
0x13225303500081390009144834773ec3393002ff2c81ed1bc1ba1820a706f50b1071eb0571ef05f1ed0475be0515ba5057030266ff0194450b54410465891995850dd3d91033d50e651c12051812e14601014d1cf14b0fa14911f5140e53d1098,
0x100514a01014d2e518111517f1061491631470b85252c61b200d5190e628b4f31b508e3e021e1b90891b708d3d40cf5900af6d41105840466c804a44c04444001970a0786fe18f5c70ef5bb0471870011bf00294b0008df0800072c818540814f,
0x135f44c04473a37f4440267322ed70a07847c04d7020514741375c70a65c01d85bf0575b81321870018df0800072c818540891501314f32253035000813947a16c7381ae4822247402910003ec3392ff2c82291eb1820db0a706f03b5103d117c,
0x11391f55670ab38a1bd48207541443b3bc94b0009150130005b44043ec3392291f20db06f03b5112df17c00514801014d2e518111614b1ef14712017f0eb5252c655509e51d10354d2543e021e41102c3d80d64090c86d41105f73c86cc0b65ef,
0x14b147618673411e47a16c7381ae4822247402911e90335b70214732437311465ec01540637e40e0185f43c703f0845494641854081870012c90f068d15a41602a5fc41d40a0165f03c60a62150a53d61f10793ce01c5134bd14f322530350008,
0x10d61b506a1b90891b708d3d40cf6cc0b65880b55840466c804a4440264400197020516fe18f5bf06e5bb05f1ee1071eb5101ed50b3011f86c21b92fe1ec1bb1b333539957f50f6f91bb36b4b60e13ca1bf0028df0800072c82270b25eb1b7183,
0x15670ab38a0006fa47b4773ec3351f21f01ee1e80a750b3cc3340da6fe18f3334a23314a132f4a05bb05f32d1350006fa4773383361ef0aa0a700939931b14c01017c00514b1ef18111517f1061491631470b851d1031b200d5190e628b4f33d8,
0x10a734b0da33153733334b70a07870205132f4785c70a65bf05700048347b33833633432c1eb0aa0a750f1bc7020513d91035bf05751c1201ea1071460101ed04714d1cf14b0fa14911f5ba5055140e56ff3cc3d118414f3225303500081391f5,
0x100918540891500c8df0800072c80081395f03c65f43c76064360006025f65f23ec3d72290db39916a3320da6fe18f33149e32f49d5bb0471ec1071eb50f33550b1ef3990081391f55670ab38a32d1350006fa48347b4773ec3383361f21f01e8,
0x105d5fe0a700044f33922b0db0a750b1132c003517c00518314c2c724817f0a42c33912c91522c52451811645610c26a507c55509e6990e769516f55122b03a00703f16541d03141102c40d0be03945342003d40e01840a01603d0081870012cb,
0x11f01470a75150726d607507000430004c06f4451bd48207514459c4ba41809a4220140730061bf00294b00056654418540800813918700191500c8df0800072c80006a145945744e4454413ec36c3362281f21ba03b5103a148408b74342c70c,
0x11a73d62263d118728a0b852720f51b2e451408203d00818700118540891500c8df0800072c82272113ce01c5134bd14f32253035000813960643660843736b55974c1480da0740dd5090e12720006025f65f24454414073ec36c3393363341f2,
0x107131900518336818131917f26317d14a0002c62c42c22c018618403f2c800518336818131917f26317d14a03e00703b5102c71f42c521c2c321b0391c12c11266a010168c0f068f0932c84fb1bb4fa44f50b45601b45804922a2fb2293993e2,
0x12dd1bc32294b00000091445744e4464413001ba18106e35035559b0f758509f0740040713191b51951b31150730061bf00294b00000091445744e4464413001bc1ba18106e32200d1b70fb1b90fc58b09559308500044e4461be1bc1ba1b41b2,
0x100d1bd4821b301d1b70fb07518d1b90fc1b506d58102358b0955930851bf00200094a44e44643c1ba0715192434720277311466fa0415ec02500043d33922b0db0a751048207509f1bc4455840461bf00200094a4574454411ba06f322482075,
0x150b4473b445601b44c04044001245804903d0080730061bf00294b0005f03c65fc41d6064366084373d118751408256654418540800805414601014d23314b17214917114f0038df25f29327965827818700100091444533928b22b0db0a751a,
0x100952200d1bd3e81b326d1b51d31b71661b914d00058858140f1be1ba3ed09368e1c12c857b0380074173ed42124240b1984061d403f17503b0141bc3554234ba5800c559b0f759d14459125a58509f07400407151943d51006f3221bb4fa44f,
0x141d60643660843747618673411e0730061bf00230302094b4a803d0081870019154aa22d43c0e11ad5f03c61b51d31b71661b914d70224c00058144543c33928b22a0db0705230f068d15a2c837e40523500091442341740f40b4063cf03e03b,
0x13ed3351bc1bb19703a00703f1653ce01c1854083d91033d11870394ce42207a42003d41602a40e01840a01600805451c12051408222854a2270e136b5451460105134bd3d54f314d23314b17214917114f0038df25f2932796582785f43c75fc,
0x18de2c818417d1462330385ba5051f04fb6ff0192c92e044104a17c0056c91f917f1062fa02918111518316130103b4065220ab31a45705a44f3ba2ff0d62fd1812f927f2f729259b03c5932a36c50f66cc0b61b200d06e0041bd4820751c7588,
0x10e13ca1f55670009147147026cc5ff3d82c82291bc1b30aa03e2790352c73fd2c53fc2c334300068f2ca2c82c02780352c73fd2c53fc68e0c12c32342c12d954b12f2cb0090009144072c817f03e03b25f01014b3d11492df14d31b14f003000,
0x15c904b17c0055ec0150a621517f10618111540620c0a503903a0073012ba4853a148c34d41602a47a16c03945340e01840a01674342c74a1af6064365fc41d7381ae5f43c75f03c60da0744185010dd36103d0081870012cb0091854171834b1,
0x13d82c82291bc1b30db0aa03e3d13912c20356990e72c724841102c6a507c5f73c841d03173a37f60343447c04d7463b65c019d2c55204883231ec1076a030b4732431f10711e906b1f31681ef0991eb0c72c111355d26a7311465be0515d00a3,
0x10055ec0150a62156a109a17f10618111540620c0a503903a0073012ba48c34d41602a47a16c03945340e01840a01674a1af6064365fc41d7381ae5f43c75f03c603d0081870012cb0091854171834b11f55674190245ff2790009147147026cc,
0x135e72f12903d0081870011854171834b10009147142c82290dd0aa03e2790914793575bc0fe7373601ec1075f20be1f309b40c16f5b70216942454732431f10711ef06e1eb0571e906b2c40352c11137311465be0515d00a32c71f62c324717c,
0x10793d10378df02e1f05091f30bc5b70215b50875d00a30a62150a503f48c34d74a23260703d42102d56501a17c00517f4e918150a03800703b4db41d03141902441506641102c4732434070154711966033c15ff3615fb4025f73da7311055ed,
0x11661b914d58001d43b3bc40547468d3dc5494641854171870012cb00903d00845705a59b03c2fb4016cd3b806e0040712cf07300694b00058826d0009144443392c82291ba1b307403e3fc01c5134bd0084ab14623314f00300700b3ea0633cf,
0x12152f93ea17f10618111540620c0a50393012ba2ff2fc48c34d41602a47a16c40e01847618640a0163d83d174a1af5fc41d7381ae5f43c773411e5f03c60da0740dd2791f55670ab31a7150327030263030201834b10e13ca1bd4822f72921b7,
0x15f43c700094a4443380db3d10b828b4f30084ab14623300700b3d40383ea0633d10378df02e1f01071ed0475ba5051f35026ff0195b702144104a4732431ef06e1eb0571e906b6c921d54a02b7311465be0515d00a32fc02917c0055ec0150a6,
0x105a06e0040712cf59b03c58826d07300694b0001834b140547468d3dc5494641854171870012cb00903d0080e13ca0009144442c82291ba1b307403e3fd0da3354b43334b33314a532f4a400033833632c1f10aa28321936f28322b01e7381ae,
0x101e22a21936f1ff74a2323370c960703d42102d56501a17c00532d13f17f4e918150a7142790380070ab38a03b4db1f34de41d03141902441506641102c4070154711966033c15ff3615fb4025f73da5ed35e72f1290dc0740db3d13393fc457,
0x13da5ed35e0dc0740db3d603d0081870012cb0091854171834b10e13ca0009142c82291f41f21f00a503e4aa4f41ef06e1eb0570009145bf2c82291f21f017d0a503e0393fc4f41ef06e1eb0575be02f0a42150a75091f128347a16c7382905f5,
0x105f5fd02a5ba01f4170d847618669f1807341122c40355f10162c71182c31da40b47569607f40e0185f429073916c47b02f5bf3fc2c111317c00517f4e918150a03800703b4db41d03141902441506641102c4070156033c15ff3615fb4025f7,
0x14ce0352c71f62c52462c32f56a109a6990e769130841902441102c4090c85ff42c5f73c85ef35f7423a173a37f7322ed48404b47c04d4741375c80c75c01d85b81320002ca2c82c02291eb0db0a703b3fc0525c70a64822241ea4f474025e1ef,
0x10002ca2c82c02291f41f21f01e80a703b4f40352c72482c33912c52456a507c6990e769516f41d03141102c40d0be6034345f73c85f33607463b673a37f73635748805347c04d4780915cc1335c019d5bc0fe0002ca2c82c02291ed0db0a703b,
0x10009142c82291f21f00aa03e3fc0352c51f72c32472c72f76a507c6a109a69d22c41d0314190244150666034345ff42c5fb3ff7463b67423a173e38448805348404b4800b15cc0df5c80995c40ee1ee1071ed4ce1eb3fc0da0740dd5090e13ca,
0x10a703e4ce00517d11318120b2c04f41e90335b702147324373114617f25f5ec01503a00740620c03945341602a40e01840a0166064365fc41d5f43c75f03c60da0740dd5090a62150a54aa03d0081870012cb0091854171834b10e13ca1f5567,
0x194a45744e44644143e43c42040a2c81bb18417d07450100406f32207151907300600094a45744e44644544143c1ba0744f42434720217311465b609b5ec01540620c41602a40e01840a0165fc41d5f43c75f03c61854170009142c82291f30db,
0x13ca18700103d00800091445740f3392c82291f30a703e4ac4ac3d40dd3ea0cd3d32e83d10983db1b43e316758405959a0b05831c658102358b09559308507000406f08651812e6c90346df04e14623314d31b00700b3003338df081073006000,
0x141443b0436f903e47119672f12940547468d3dc5494642cb00994b0002c111342102d56501a17c00517f4e94190245ff36118150a41d0316033c11834b103800703b4db4150665fb40218541741102c5f73da4070155ed35e0dc0740db4ce0e1,
0x102a4170d844001969f1806fe2ce2c40355bb0565f10162c71182c31da40b47569607f0730061bf0025b50ab43d0416fb02747324373110543f1566fd25c4752ed73314744704f70507747d37f73b19244f05d70d08b4853a17432091bd482075,
0x103b15b1462332c111355229e54e0ba03d0082cb00918541700700b29300f0009148de40e40a3eb3da3d92c817d03e50200d1b508e1b90891b708d5900af5840461b33fd06e0044454f40715191bb50144c04470a07848222474025e5c713d5fd,
0x103b0095080ab5b45081f22720009144042280e106f5200740dd3610db3c75fe0245f50180e13ca00041940e22951b05e2915e028f1b828d2f22c60356631a52c551b2c32f600400e28b0546974236931a80031c000910303800752f0b951c120,
0x173829073712a73110572f1290dc0740db3c714f0038df00a0005f45be5b52c91f318618418017c14c1480e003b00944701014b1ee14708251b2c45151873d627c3d00936943b068e0c155144754b12f14f0038df00a00040d4072c917f14c148,
0x11b72e11b31611bf00294b0000009143001bc1ba1b81b41832c401014b1ee14708251b2c45151873d627c3d00936943b068e0c155144854b17618200517f50840c2aa4061795bc2d55b61ab0aa2150a502f0a708747a16c479357473243471196,
0x121151c2513ed05053030700837314f0033d939018123c17d29e8df00a6974875532cb2c83dc3ce2a003a00768c4740394af4040ab03d0082cb0091bf00230302094b0005494641854171870015bf0bb0009145b540e2281f30e006f03e2d500d,
0x13c75f50184052402282fb5bf0bb0005ea44440e22a2261f30e04470292fb2362f73171b600d1b310617e0051832c42ff0d63010942fd1812f927f1bd4500751c71bb1991b90de1b506a6cc0b65880b544401e5f444722a2fb14d32014920e227,
0x15f33145f73da5ff3610006075f55ea2270dd4872150a708b0a503970c05d70302633821947a16c4853a136f24f73829074320972f1290dc0740db3c700094a5f444f44443b22a0e00aa4480263384de7022644711960ab3bd72f1290dc0740db,
0x15244bf2c120b00091441c40c3d718103e03950805e29138d28f20a28d26128b17266022714a01000200e1474ab14d37b00901c1495485134bd00549429300f14f00300700b3ea07e3e308a3db1253d70bd3d108f3d80923cf0b28df0285ed35e,
0x103f0844050585eb35d54946418540800837318700191500c0008de3cf22917f1490dd5251071e906b1ed0ef1ef06e1eb0575d003a5c60525be02f0a42150a75091f10791f55675b543b0ab38a47119672f12900048f48d48347b3ec3cf1f20dd,
0x172f1294732437311054752ed73314747935773712a47d37f73b19248138473f12b4853a174320994b0003ed05053030714f0033d50e65181633eb1e152e2684190245ff36103800703b4db4150665fb40241102c5f73da4070155ed35e03d008,
0x10a53ef5bb0565b50ab3384de5bf0bb1f252447618648e3c348c34d73411274c1b048222447a16c74a5135f101660907a74025e7382904210c340b0684232cd5fd02a5f50186a905b69306f6ab2b44170b440f0ae2c84e955b1f055308c471196,
0x13e618852b2e60083730008de3cf2291490dd4c04f41bb0cd07541459a4c044f05d44b15744704f44310c43f15643d04143b04345603270d08b70920870507770115e6fd25c6fb0276f903e4400197140a30a62156fe5050ab15d4445045d10bc,
0x12df07b68f0f42c82df54a02b17c00517f52518150818342203800703b4db03f08441d03141506641102c40d0be4070154050585eb35d5ed35e5f33145f73da5fb4026033c103d00854946418540818700191500c3d00e551511f3d622651b3d7,
0x174a2326073706df04e30004c33705c3351a333316a3311a21f10381ef05f1ed0476fe0225ba01f4761867341125f10123394d244140b06e00407145807300636d4b91bd48294b0001f55670ab38a00091442040a3d422b2281f20dd0a507403e,
0x147324336d3a273110522a2fb22708f5ed35e0e11905eb35d0a42150a73d70ab38a0009144204073d12281f21f11bc0dd06f5080375b70211f05094732437311050003d11f20dd0a73d747832e0da1ea10732d13f1e906b71403f5d003a48c34d,
0x170507032f4785c80c75c01d847d37f73b1924853a174320900033833633432c1eb0dd0aa0a54714713320da71114533149e32f49d5cc13300048833833633432c1ed0aa0a55240866df04e4564be30004c3382833370646fb0735b603732d4a3,
0x103f0845520ae54e0655494844054af1870012cb00900091440f40b4063d10394780da3334a23314a132f4a01ee1071eb4711ed5244893b67473c21f55670a42150a75090ab38a00033833633432c1f21f01e80dd4100da33341033153570d0a1,
0x114801014b33900700b14f00314d37b0008de3e63d93d114600848b00517d02b1831d218123f17f23e54b06756548b03a00718541718700191509603d57200042040603e0384840f454a02b68e07b17c0052c847518541717f08c183048181055,
0x128d26128b1725150fa14a0101495251473cd14d37b29300f14f00300700b3d03263d53e00094088df1eb18400517d0ba18700117f12f1810db18317600091454e54b52b00e00528500328451816351511f0003d43d114900800652546a28b171,
0x11245ea1900009145f04533e733930122a1f31821800e10a703f52c2fb22b0612272b16034347463b64880a20a62150a501f47618673411e0da0742290160e11ad0007115f15ba45340a3e70dc0aa3e047f6593f700400e29005e00328428f20a,
0x100517f08c56428a55228842117c45718540f14f44111a17d5075d11e971525d5bf1e86ff1cb48d27747b3864772f04724df22c0971870010730061bf0020ab14b1bd4dd94b00021f45c22145d5f52d860717007536d22730f2293ca223123225,
0x152c1870010730061bf0020ab14b1bd4dd94b00018105518304854e1c35ea1905ec1ac5fd31560717060945a07536d0009145f045340a3e73393011f30e10a703f46c3551bb13158514159b11d07000406f5796db46c41d3533ea3285603e5184,
0x157b56657356428a55a30a17f08c42306042117c4172145522885d313817d5075d11e95c71cd40f14f48f1e048d10d4831df4720275bf1e874d30374b1ff7412c16fa04147b1de45934045719e44d38843c24443a33a4412ae73920d36e1ed22a,
0x143e33b43c24436e1ed18700191506c0ab14b5ec1ac5ee1916071700004533e733922b1f31821800e10a503f20d35558514159b11d07000406f1c557f2e71bb3353d047b3cf3733ec4e13ea3283e03773d83743d429d0094088df00a1840052c8,
0x160244660717022730f2293ca2231232251245ea1900004533e733922021e1f31821800e10a503f3a500517f0eb1853e554d2c956135340827341c2ab17d5075b81e65cc2d648d03f47415847216b4883a57150327322bf73022374647c45719e,
0x147b22021e0e12c900d1b536a1b74c61b93d31b34401bf00294b0000009143001bc1ba18520d0051853e517f0eb56135354d2c941c2ab40827317d5075cc2d65b81e648d2774883f64742ee4724df22c09722b20d18700191506c0ab14b5ee191,
0x10e00740db3c622145d21f45c5f13e04521fd3380da1830481810553372db54e1c30ab14b32d30132f30233129433329533529618700194b00091506c5bb05600071140a3e71f30dc03f2d84e522d3867381de5f52d82231232251245ea190000,
0x13e722b1f30e10a703e3531ff45719e36e1ed22a09722d27774a10d48c1e95d017c42028a56501a17c00517f08c55228840f14f5bf1e847b2c918520d1bb33330146c0a62150a53a51bd4822251242231232293ca22730f07536d6071705ea190,
0x14172145d31385d11e95c71cd48f1e048d10d4831df74d30374b1ff7412c145934045719e44d3884412ae36e1ed03d0082cb0090730061bf0025665441854171870015f11ad5fd31560717060945a2293ca1bd48207536d94b00091506c00040a,
0x15ea19000071140a3e71f30e10a703e10d0101470b91491d152e2295242c53eb1313e126e14d37114b2101ba35552b3ac58514159125959b11d0081390700043ed19f06f5206ab0c44054af14f0030380078df00a03b0142c857b42306042117c,
0x122b3533380da3372db0ab4995bf1e832d30132f30233129433329533529603d0082cb0090730061bf0025665441854171870015f11ad5fd31560717060945a22730f2293ca2231232251241bd48207536d94b00091506c47b2c922115021f1b6,
0x152b3ac58514159125959b11d0081390700043ed19f06f5206ab0c44054af14f0030380078df00a03b0142c857b42306042117c45718544d34c41721444111a5d31385d11e971525d70b3be5c71cd6ff1cb48f34148d27748333e4772f022c097,
0x12150ab2de4742ee4723f403d0082cb00954946418541718700191506c5ec1ac5ee1914705142251242231232211505ea1902293ca22730f00040a22d1f30e10a603e1df0101470b91491d152e2295242c53eb1313e126e14d37114b2101ba355,
0x14216912b23d32c35161d014801014743914d29a14b23a3d009351825068e0c100837314f00300700b3d50f254b52b17f0ec17d0ba8df00a69322a54f15b2c83dc3ce2a003a00768c4740394af4082734061794040ab5b81e65b61c95b40f80a4,
0x143e33b43c2444412ae36e1ed22a09722d1df0a710d47051422512422312322115021f1b62293ca22730f5f11ad5ee1915ec1ac5ea19003d0082cb0095bb05654946418541718700191506c00071140a3e71f30e103e1e00051833df1813de54c,
0x13d009351825068e0c100837314f00300700b3d50f254b52b17f0ec17d0ba8df00a69322a54f15b2c83dc3ce2a003a00768c4740394af4082734061794040ab5b81e65b61c95b40f80a42150ab49847415847216b4770ad7322bf7302237352c0,
0x148f48d48347b40a3e71f30ab03e15800518323d18123c55b48855342369e2b36963903e02c53d82515251d151d20e00041640e2c918618417e17c14903900910d0051833df1813de54c4216912b23d32c35161d014801014743914d29a14b23a,
0x114601014910d14d37114b21052b3ac00813917f44c17d44b3ed19f14f0035604896ab0c48df00a0380072c857b03b01441721442117c42306041c53a40f14f5c73115d11ce5d30e93362995bf15f03d00856654418541718700191506c000711,
0x13380da4533e03372db0ab15848e3c348c34d48222447a16c74c14874a1af7402917381ae5f03c60da0740e11e003f2d85bb05632d30132f30233129433329533529600071140a3e71f30dc10d0051831d218123f5654266a83453ea22952f0b9,
0x15eb3c46034347302437423a173e38472e1967463b647202148404b4800b14700874880a20007115c95c55b75b54530e00db0a71df51a44401e0a621522a2fb0a502f2290185bf0bb91506c5f43c700047b40e33928b2261f30e00db0aa1581fd,
0x154418541718700191506c4521fd3380da3372db33329533129432d30133529632f3022271693ed05053030760843768c0f03ce01c5134bd14f0038df00a0007116a547b40b2c91f31470e00db0aa03e0091e021222b0615ed1465ff42c5fb3ff,
0x103122b0616034347463b64881450a42150a71df5b609b40623540e1585c81685c41f35cc2755b40fd41809a41422c41c07c40415a42201403a0070390686a010169c1f569306f3e21a73de3aa3d50e628a0b852720f5233d951812e03d008566,
0x105053030714f0036a40ce8df00a03d00891506c4521fd3380da3372db33329533129432d30133529632f30260843714b21014d37152b3ac00071147b40b3e72c91f30e00db0aa03e0091df2fb22903122b06100060245341d2260e01582fb229,
0x10a70a218700100091471148841d3ec0db03b1ed2150ab0e90a51455d20605cc2750a70a200071148f48842341d1f31e02150a51450a70a24893b67474346021585cc27541c07c03a00703906869306f3d50e65181631480101471e02271693ed,
0x109d30103b2f70a81b301d6d70725930856c503658102307000406f4450730061bf0023030201bd48200094a45744e44544143c4073d11ba0742120e05d20e81f03d60a42151f55670ab38a1f31e042201456654418540800813948e3c374c148,
0x147618673411e1f03d61f55670ab38a0004724072281f20db0a52bf0985810f61ba32206e0040710366c403b30004c1bd48207300600094a91445744544143c4073d136c3362281f20742352361b600d2fa0292fd1832f91821b90fc1b506d2ff,
0x13354b46fe02270203971403f48c34d74a1af7160c603d0081870016aa4b02cb00991500c5b60373d047b00905053030714f0038df02e3ec0e05d20e848e3c374c1483d80715be02f47a16c7381ae3e00ff5c60524822247402913d40385ba01f,
0x11be1bc1ba1b216b0c456654403800718541703b25503f1754234ba1bc3551bb2a159d14459b0f758509f5891c70742354400194440264580d14560323380da33706436d3a243d4546fb07373116b1bf00294b4a832d4a332f4a43314a53334b3,
0x120c68f0f500091441740f40b4063d118403e03b2a50292fb1db2ff09d30103b6d40aa6c503644c04043d02522a1145ed1467302434722bf0e12725fc41d0005904073d13022fc2f82f62281f20db0a507125500d1b92a51b72ea1b532c00059a,
0x113b48e3c348c34d48222447a16c4761864443d107548f74c14874a1af7402917381ae73411e07300630302053030714f00303d00818700191500c8df02e58906a59108e2f73653362830ab38a32d4a300094a3381f21f11b50db0a52d807b2c8,
0x10154720732282556fa0644062a55b60373d047b03a0072fd18100905003f1650393951852c76cc07d3ec0e04200c93e00ff41610240e0b33d807140a05c3d40380700045d20e871403f5c605270a0697020395be02f6fe0225ba01f06f0b52f9,
0x130107b2c803568f0f42c111354a02b17c00517f1f02c339255a0b469e0d81870012cb00918105518304854e0652c50f12c70e269206800091441740b4063d118403e0392ea47840e0b340a05c0009147036ff4063d13370392551467302435ec,
0x105e29117f28f1b828d38b66b1a66631a565b3a63e31013db0c03d31d96a120369915c69128755c0625540a454c0eb17e00500400e17d29e00347755342329300f00700b6963908df00a00041841040e4083d93d52c928a186184182180039008,
0x140f47869206854e0651f55670ab38a4090c85ef3c54190245ff36122708f03800703b4db4150665fb40241102c5f73da4070155ed35e03d00803f0845494641854441870019150134050585eb35d00040b3d93d53d122a2291f20dd0a5008302,
0x11bb0981b301d2ff09d2f70a807507658b0956cf0a05810236c503643b2561bf00230302000094a6c257e44644143c40a3d10713112d017c0058df02e17f4e91f04aa2c930128b4f55be02f47a16c7382905f50182c70e22c50f1183048181055,
0x10180dc0740db3c65f10160e13ca00042040e40a4064043d12c82291f217d03e0083533333010941ba3226cc0b606e00407300600094a45744544140e07407032c0343000296c80592fd1745850891b800d1bd4821b70fb1b50d42fb2802f92bb,
0x10395be02f5d003a6fe0223370c95b60373354b43334b33314a532f4a432d4a38df02e0a42157142791f03fc0a73d70ab38a1bf00230302094b00091501347324373110547d37f73b19247618673411248c34d74a23260703d47a16c7382905f5,
0x10160e13ca00042040e40a4064043d12c822917d03e00836a1d41bc3551bb2a15800c559b0f758509f5891c707432c07131144704f7050705c009c3da50243d04144001944402645603257f3c96c33833d80713ea0636fb0733380da3cf373702,
0x108b6fb0276f903e4560324400190a62157142794445046fe2ce0ab1ab5bf0bb5bb0565b50ab5b71790a53ef3384de1f235394b00018541791501347119672f1294732437311054752ed73314747d37f73b1924853a17432090dc0740db3c65f1,
0x11621eb12d3394d244104a06e00407145822a2fb22708f5ed35e0dc0740db3d61f10371e90330730060e12721f55670ab38a00094a6c85b63d12281f21bb0a50743535011ba4f407541444704f43f15644f05d43d04143b0437050776fd25c70d,
0x10da0740dd1057302434720736fa0410005b743d3392280e00a538604a06e0044404d207145822a2fb2274c933812c5be19c0dc0741e81070db3d60730060e12721f55670ab38a00094a6c82281f21f01ee1ec1ea1bb0a50743711071ed0f91ef,
0x13530730065800980e12721f55670ab38a00094a6c83d13012281f21bb0a50743d32fb22708f22b4d25ed35e0dc0740db11e7351864770226ff01944104a06e00407102343d3860006c85b75813d13392280e00a50740723ac02522a1145ed146,
0x119a32d4a31f01071e912c03d0081870010730063030201f55670ab38a1eb32e1ed32f1ef3303003332ff19394b00091500c8df0810005b745945744d44544143c3381f21bb0743534ca3362833393ac32d4a31f03711ef3301ed32f1eb32e5b6,
0x13003332ff19394b00091500c8df08100045945744d44544143c40b3d11bb07432e2a503a00703f1650394781852ec3ec1d642004e4160d040703b40a0344223e759c2d26de0866d41106c50f66c804a40e32c06e0040712e35800983362833d0,
0x15900af5880b558404653030714f0038df08100045944d4454413d01bb06f32f2a503a00703f1650394781852ec3ec1d642004e4160d040703b4223e759c2d26de0866d41106c50f640e32c06e00407102358009803d008187001073006303020,
0x100991500c0008de2c82c62c418418218003e03900837100517d2d017f1f02c91002c70e22c50f118304818105555a0b469e0d869206854e06518700191500c0008de41740b3e018403900833005000847b3ec1d63e02a23d81993d40dd59c2d2,
0x14564be4404d200094a44540e33922b0dd0a50743f400517f0a418123c17d29e55509e5532cb00041040e18618418203b3e53333010750750c51ba5196d707258102300094a44e44643c4190713e00352c32342c12d917e00517d2d01870012cb,
0x10a70740714404876063895f44fd3ea0e33d80d62fe0292fb2361b600d1bb3331b303c2f721f3010942fd1812f927f1b90de1b506a59a05a6de0866cc0b65880b51bf0023030205eb35d1bd48200094a45744540e2270dd07406f42332c071458,
0x143b0436f903e47119672f12944b15770920848138473f12b44704f70507747d37f73b19229300f54932418700100200e00901c5134bd14f0033cf0b25eb35d00700b0054943d70bd5f33143e308a5ff3618df02800091444540e3392270dd0aa,
0x14110a94050f36cd09441513e40703b30033328b4fa6d31436c50361ba5196c30ca6cf0a003d00894b0001f55671ed1331ef0df5cd0534893b67473c21eb0c75c904b44f05d70d08b4853a17432091e90335b702143d0416fb027473243731105,
0x10fd5b508747119672f1295493243cf0b25eb35d1870010009147146062271f31841820dd0a703945c1071f10381f30565ba5056ff0194761864410597341126c90345850dd5f10e140b4d00380073d547703b4db3d819903f08418544458807d,
0x102800091444540e3392282270e00dd0aa0a707445d00517f4e918150a2c905b17d01a6a80c356402d4200bc5d00a348c34d3eb38974a23241d2755cd0534893b67473c24191685c904b4853a174320941117b5c104d47d37f73b19203f084405,
0x100807300694b0003370b35c104d47d37f73b1925b508747119672f12936d4797381de47a35970224c3d108f5ed35e3d317e5ef3c53d70bd5f33143db1255f73da3e308a5ff36154932418700114d37b00901c5134bd14f0033cf0b25eb35d8df,
0x13392282270e00dd0aa0a71de2ce6ff0195bb05644140b5f10e140b4d03d54ad3ea07e60645c03800703f08403b3e54050fd41117b1832c41f204c18520d1bb3337150323010941b90de1b506a4574236cc0b65880b506e0040714401bd48203d,
0x108444400940818446454808418700100091440403f3e548207517500094a1bd03f35917503e4741bc2e740441457e07607445d68d2a05493243cf0b203d0081870012cb0091bf00294b0005eb35d43b0436f903e47119672f12900091444540e,
0x16a151f0008de68c2c92c11f42c82c71f42c521c2c321b2c127a00068d18618403f2d514b03e2d50aa2db5b40fd91509603d42400040e4053372281f30e006f46c2112262fb0003ec3cf22a2280e045d20d1bb33394b0000009143001bc185074,
0x13c75ea0585f50180e13ca00040e40522921c3ae1f03230ab38a47a16c7381ae0004884844744723d83d31f20db21b00e00347d00549428b4f300901c3e31013e01003d71523d406f3cf0f000700b29300f5134bd14f00369238f69551769e51d,
0x10061bf0021bd31894b00091500c8df1493d92fc6c62fa6df0e347618673411e44401e5f43c747a16c7381ae48222474029145601b60643648c34d74a1af48e3c374c1480006d76d36cc6c56c340f3ea3d32ff22b0db07406e4790740dd35d0db,
0x113644609559611758a0fb4853a14813844752ed4732434711961b600d74342c73f3ff73335f73114672f3c41b303c5fe0a75fa10a5ee0d51b90de1b506a5ec0255ea04259a0b044e07244a14343e20558807d43c03643a0ca0700041bb193073,
0x11f35cd1455d003a5c60525b51045d20e85b70735c51cc0a421540a4596fa0417100907081570a73b46fc1567141856f80433380da4194493372db1f55670ab15f5be14f33529633329533129432f29332d4b51f221b4893b6747434602061452,
0x18df1493d92fc0752130006d76d36cc40f3ea3d33cf2ff22b0db06e4591941ba4fe1bf0021bd31894b00091500c2f75272fb4010083738df1492f92b52fd27e6c21b90006cc3cf2ff07521321341d2754200bc41613d4050fd42227640709b415,
0x101e5f43c71bb1934752ed73335f5ee0d543e2056c62fa07000407300694b00091500c8df1490752130006d76d36cc40f3d33cf2ff22b0db06e4790fa5140e514a0103d109d1470b96c547952e22914f0036c21b914920e14d32051c251008373,
0x11e13ea4594853a174342c5fe0a744e07214f0031870011bf00218540814920e14d32051c2510083733d92fc0e11ad47a16c7381ae4822247402914400125f03c60dd35d5ea04243a0ca6c21b91832c41b506a1bd3183012ba1b90de58807d444,
0x129633329533129432f29332d4b51f221b47324303f2cc73114655229e5ec02517c00543c0234893b618111517f10658001d7474341b200d6020611b708d4520d95840596da1dd6c90cf3e61883d50e628a0b852b26751812e14601014b32152f,
0x120e2150a50730ab15f5b609b5be14f0a70270006fb47b47240f4071f31df01014b26614720f14920e14d32000052751d14e10d20c41613d40709b2c91df5c60525b707340a10d0a42156fa0417100900a751a3380da3372db0ab15f5be14f335,
0x10030008de3ed3cf3203806084635ea0b22262fb3ec45d0003cf22a2280e021b0740dd3ef0e13ca0db11e73518647701f5bb05600040a2291f30a52130352c51732c120b18000517d2331870012cb0090009148de2c82c62c218418217e14603e,
0x18df4232290db0a503e45d11317c0052c003518113c2c51f75610c26a507c1851eb1870012cb0091834b12c900a2c32472c71f60009148df6a041c17e03e03b4593a174342c4844495fe02400044f4192291f30db0aa3ef05053030700837314f,
0x10800730061bf00230302094b00047618673411e47a16c7381ae48c34d74a1af48e3c374c14817f25f03a00703945360643618700103d0084732437311465ec01540620c40a0165f03c640e0185f43c72c900a41602a5fc41d1851eb915013000,
0x101d30103b2f70a85810236c503607000406f44544e21245603244402644001943d0413380da6fb1df3372db1f23fc32d13f32f2bd0ab11133316a3311a21bd48271403f7020395ba01f6fe0220754721bb0812ff1491f102e3350ea3d0159006,
0x12c82290db03e47c2150ab15f0a74ce5be14f91501340e0185f43c747a16c7381ae0002c82291f30db0a403e45913b2f80291b400d2fd1dc2fb2811b91091b71176db0d95971364530907111e04893b674743460203141c4596a109a4193ef1b3,
0x101014d1cf14b0fa14911f5140e53d10375b70210a62150a50e85d30e01f03fc0ab38a91501347618673411e48e3c374c14814f0038df47c0004723ec2c82291f20db03e00945d3fc0ab38a1f34590a545d1f102e91501342207a6084370008df,
0x12292261f31f00db03e0092d603141c2ab6034345cc2d67463b60004892291f30db0a52e43996034345f33607463b67363575f73c848805347809173a37f5cc1225bc0ed47c4663e61883da2523d62263d50e652b26751f26551b2e451812e146,
0x117f25f03a00703945360643640620c40a0165f03c641602a5fc41d3352960ab15f5be14f40e0185f43c744402670203947a16c7381ae3384de4710f85b50ab0a445940547468d3dc5494641854171870012cb00903d0089150130008de41c2c8,
0x10030008de3ec2c82292260db03e0094870040710d906f2d26da10b59d1d630033307300600094a45945241d3ec1bb07439909a4193ef6a024744e4fb2c203528a0b82c111314623317c00518113c2c72482c51f75610c26a507c36b4b61834b1,
0x100740620c03945348e3c342207a48c34d41602a47a16c40e01847618640a01674c14860843774a1af6064365fc41d7381ae5f43c773411e5f03c636b4b60730061bf00294b00040547468d3dc5494641854171870012cb00903d00891501314f,
0x103607000406f4452fe1ec1bb3994530907111ed41c2d64892e443d0414580d14560324440264400191bd4823384de7160c671403f7020396fe0220754724710f81f10e00a44596fb1df5b50ab5d20603352961f245d4732437311465ec01503a,
0x16033c117f4e94190245ff3611834b103800703b4db4150665fb40218541741102c5f73da4070155ed35e18700103d0089150130003ec2c828b2292261f30dd03e1ed01014726714d1cf14b0fa14911f52a1885140e53e71dd3d109d6db0d96c5,
0x10a62157142790a503a0ab15d1f10e05d10bc3384de5b50ab5d206033529636b4b60e13ca5eb1b740547468d3dc54946447119672f1294853a17432094220c46aa53d2cb00956654448c34d74a23260703d42102d56501a17c00518150a41d031,
0x15ff3615fb40273b1925f73da7331475ed35e0dc0740db4873ed3200083730e13ca1834b12270b25eb1b740547468d3dc5494641854171870012cb00903d0089150130008de3cf2c822903e2d64fb44f05d44444722b19e70d08b40f4ac456032,
0x15f01125f429073518673916c47746647b3ae1f03fc0ab38a1f31ed3da2523d91033d50e63d220028a0b851f26551c12051812e51731f14623317c00518150a17f4e903800703b4db41d03141902441506647d37f41102c4752ed4070156033c1,
0x11b218417d0aa07406f0394592790ab31a7150329150130004563392c82290dd03e3fd00d1b508e1b90891b708d5900af58404606e0041b33fd1bd4820730061bf00294b00091501300044d4444412c82291ba07407003e1ed47540a01640e018,
0x10221bf00230302047119672f1294752ed73314747935773712a47d37f73b1924853a17432094893b67473c24761867341120dc0740db3c60e13ca5f10162f721f1bb33330104e42102d56501a94b0009150130007026fe6df40a3392c82291bc,
0x10713e147d3d947700200e2ff0e300946e0054943eb4ad28b4f314d31b29300f14f0033e71223e30ac3db09c3d70ed3d31d70071593d40388df02e3cf0795cd0535c904b5c104d5bd0915b91373d13d71f05095b50871f30560a62155ba5050a5,
0x141703d00894b00091501300044140a3392c822906f03e45d1741b800d2fc0291b70cc1b508e2fb1db2f93965900af6d411044c04470a07848222474025e5fd02a4170d869f1802c42d02c711869607f40e0185f429073916c47b0515c70ff5bf,
0x137d59a05a1bb33307541443b3bc30104e6de0864563fd42102d56501a17c00518150a17f4e941102c5f73da03800703b27d4070155ed35e1834b141d48040547468d3dc5494642cb0091870014190245ff3610dc0740db3c65f10160e13ca185,
0x11802c42d02c711869607f40e36a3d04ab0090b870b04428b4f314623300700b44d0af3ea0e38df14959108e2fe0291b400d2f93ea1b90891b708d2fd21d2fb1f95840463d440b6c804a1bf0023030200ab3bd22b19e60703d2f721f1b303c1bd,
0x103800703b27d4070155ed35e1834b141d48040547468d3dc5494642cb0091870014190245ff36118541703d0089150130dc0740db3c65f10160e13ca00040a3392c822906f03e4874ac1f23d70a62150a506948222474025e5fd02a4170d869f,
0x107541430104e2f721f59a05a43b3bc6de0861bf00230302094b00047119672f1294752ed73314747935773712a47d37f73b1924853a17432094761867341120ab3bd22b19e4563fd60703d42102d56501a17c00518150a17f4e941102c5f73da,
0x114d31b2fd1812f927f1b90de1b506a3e30ac3db09c3d31d73d40388df02e3d70ed3cf0796cc0b65880b53d13d71f03fc5c904b5c104d5bd0915b91375b50874440261f30560a62157024595ba5050a50226ff01944145d1bb3331bd37d1b303c,
0x10089150134563fd4761867341125f101600040a3392c82291ba0dd07406e03e45951944f05d44704f43d04170d08b7050776fb02747324373110547d37f73b1924853a174320900094a3391ba0dd0a707131b0292ff0e32fb2363eb4ad1b600d,
0x100040547468d3dc5494642cb00947324373110547d37f73b19248c34d74a2320ab3bd22b19e60703d42102d56501a17c00518150a17f4e941102c5f73da03800703b27d4070155ed35e1834b141d0316033c11870014190245ff36118541703d,
0x107369607f5b603740e36a00400e3d04ab0031c00090b852f0b96c338328b4f31462333cf2d629300f00700b3ea0633d40388df02e1f03fc4400191f32135d003a5ba01f6fe0220a42150a731b57f4e40700041bd4820730061bf00230302094b,
0x15ed35e18700103d00803f3e59150135b51040a42150a703e0ab3bd22b0426f804343a4144050585eb35d47119672f1290003392c82291ba0dd07536a1a53db09c6622f25c107028c05e70404f2915df28f5dd4463112c42d043d0412c71186fb,
0x13ea0638df02e1f03fc1f30bc5d003a48c34d74a23260703d42102d56501a17c00559b0f718150a17f4e94563fd1834b11bf00294b0b74732437311054190245ff36141d0316033c103800703b4db1854174150665fb40241102c5f73da407015,
0x14050585eb35d00045740a3392291ba0dd07545d01944109f6fe0225843554761861bd1d47341125800c55f101643d04140b3026fb0733d83055b60373d43cd00400e3d04ab0031c000901c52f0b951c1205134bd14623314f00300700b3cf079,
0x15f33144190245ff36133722203800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e59150132c836a58509f4400196fe0224761867341125f10160a42150a703e6f804347119672f1290ab3bd22b04243a414,
0x10008de5bb3eb3392291f21bd0dd0754884e06fc15670010c70c05d70404f48c34d6fa04143e28c4421e544e18d44635674a51343c0c558337a5872415932a458b3e94212425811d41bc35559b0f77141851bf00294b0b74090c85ef3c540d0be,
0x15f33144190245ff36133722203800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e59150135b51040a42150a703e0ab3bd22b0426f804343a4144050585eb35d47119672f1295134bd14f0031ed0471ef05f,
0x16fc15670010c70c05d70404f47a16c6fa04143e28c4421e544e18d44635673829043c0c558337a5872415932a458b3e95f54bc5811d44732437311054752ed73314747935773712a47d37f73b1924853a17432091f54a64090c85ef3c540d0be,
0x101f1b314e1b50a558509f4400196fe0224761867341120005f044740a3391f21e81bc0dd0a507537a37b14c4ad00901c3d31d73d70ed3e30ac3db09c3d10373d40383cf0791f01071eb0571e90335b918e5bd1e75c90a15c10705be02f5b7073,
0x117f2ac6920f21870011854171b314e1b50a500091458441841040c40a3d52c91be1bc1b807503e0393e900d1b94381bb1772272ef3d40381f01071eb1d85c10701b70fb70404f58b4281bf00294b0b747d37f73b1921f54a61ed0471ef05f5ba,
0x11125f10160a42150a703e6f804347119672f1290ab3bd22b04243a4144050585eb35d00040a3392c92291e81bc0dd0754282ad67322828b41829300f0008de3ea0052380051814c31832c43013476ca1532fa23817d0ba1b600d54f1a81bb177,
0x11474853a17432091f54a640d0be5f33144190245ff36103800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e591501300700b14f0038df00a1f32131ed0471ef05f5ba01f58509f4400196fe022476186734,
0x10b469607f5520ae1ba20641602a40e0181b726c59218d5fc25e5f429058228c44f05d74122473916c43f15670d0a148305247b02f6fd18e5c80c75c70a65bf0575b81321ea1071f10383d53e91b945158a35644737a1bf00294b0b74752ed733,
0x104347119672f1290ab3bd22b04243a4144050585eb35d00040a3392c92291bc0dd07535610d51c41b52641e00200e0052383eb13159b0f745603271403f48c34d74a51342102d56501a17c0051812693d80831830dc17f08c3e23ee00919455a,
0x124373110540d0be5f33144190245ff36103800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e591501300700b14f00329300f8df00a1f321358509f4400196fe0224761867341125f10160a42150a703e6f8,
0x18df00a00040a3392c92290dd07537a47f6593f700400e29005e00328428f20a28d2615150fa14a0101473cd14952514d37b3d01970091943d53e91ba2061b914d1b71665800c543d04128b4ef6fb0735be19c5b60331e84281bf00294b0b7473,
0x13eb4882ff3181bc3565ba01f4761867341121f32135f101694b0b703800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e59150130a42150a703e6f804347119672f1290ab3bd22b04243a4144050585eb35d,
0x14144050585eb43022b01244109f5841985f033c18105518304828b4f33d406f6920684421e558724140d3af55146954e06518541703f17518700191500c8df00a00040b3392c92291bd1ba0750392d137d59a2d14210c345745d6a905b1bb298,
0x102c4793574090c84732434070154711965f54bc5ff3615f73da73712a5ef3c57311055ed35e72f1290dc0740ab3f00db4d133322133122033534a33739c32f53032d46f70010c6f80436ff0195134bd14f0031bf00294b0001f54a60e136d43a,
0x100a22b01244109f5841985f033c00040b2c92291bd1ba07503931830100901c3d80713cf0791f01071e90335b70731ed0fe1f30bb1ef06e1eb0576fa0415bd1e75b51045be02f43c0c50a421547a16c5811d40a703e73829040f45e419024411,
0x10761bb2b84044140005ea43a22a1be07535612972e24f0dc07436e2190db48f0e136d00094a43b33822a0752d112a7363a30dc07436e2190db48f3392d14421e558724140d3af55146954e06518700194b0000e136d18541703f17591500c8df,
0x13c53db1255f73da29300f14d37b00200e00901c5134bd14f0033cf0b25eb35d00700b0054943d70bd5f33143e308a5ff3618df0280003d52271f20dd0a517547468d2a05493242cb00918700103d00803f1759153643cf0b21bc4e422624057e,
0x114757f3545b51040a42150a703e0ab3bd6f804343a3565eb35d1bf00294b0b747119672f12900040533922a0dd0753644c91f10635be02f5d003a47a16c48c34d73829074a2325f509260707e3d94773eb4ad28b4f33d108f5ed35e3d317e5ef,
0x11f01ee1ec0dd0a528c2061bb3291b93791b726c58228c43f1566fd18e5b81321ea1071e919c5bf4c958509f1f10381ef05f1ed0474400195ba01f6fe0224761867341125f10e13d51753d317e1f30fd1bd3782262401f54a65ef3c54752ed733,
0x15fc25e6602277412243d80924830525f42905c70a673916c1ea10747b02f1e919c5bf4c929300f1495483db1255f73da14d37b00200e00901c5134bd14f0033cf0b25eb35d00700b0054943d70bd5f33143e308a5ff3618df0280002271f41f2,
0x10012cb00900091442141c41040c3ea03e03837847d28b4f33e021e3d40cf29300f0008de6d56c92ff0031c600406f0af0711c659108e58212100044d43e1b507407235405414601028a05e14b29b28f3fb52428666834f3e015129138d28d21a,
0x13792f429005e66f48328f20a28d26152a21029300f0008de3e628a14b00800324805b2c80356a810f2c111356501a17c00518314c2c724817f0a42c33911811642c52455610c26a507c55509e6990e755122b69516f03a00718541703d008187,
0x117214a01000200e1495480054943e72b13e308a3db1253d70bd6033c15ff3615f73da5f331400700b14f0033cf37314d37b8df0280002271460dd00837d24828b50e14a0106725641474ab00700b14f00314d37b0008de3eb3e63d0148008003,
0x14574414213eb1be0753a32121bb32e00094a45945744e44d44544143c40b4073d107437d41914b45b28b4f33e01513d80923d40e15fc41d5f43c75f03c60da0740dd37d0e130f00700b14f00329300f14d37b8df02800022714600839124828b,
0x113f3311a233316a32f2bd00091471771570b7036ff5d15c75bf5bb47b4723eb3d53d11f30aa3f72061b92371b72622f80292fd21d2fb1f96c80591bf00230302000094a5844413002fe2f61bc1ba0713e93551bd2421bb13158509f59b0f7000,
0x10236c503607000406f4451bb32e1bd4820753a343d0416fb1df4062a503a0074580d144c04444402644001945603203f1653380da0393951852c73372db41613d40e0bb40a0564200bc33529603d0081870010730061bf00230302094b00032d,
0x132e44f05d44704f43d0414580d144c04444402644001945603200094a71771570c70b7047036ff6fa40b3d13390742bd0292fb1db2fd1816d40aa6cc07d2f913b59108e58906a1b400d1b90891b708d5843e91b301d2ff09d30103b2f70a8581,
0x10ab38a00048447c4744723d11f20a44281d41bc3551bb1315800c558509f59b0f700045744143c4063eb1be07541b00703b2a50393954200c903f3cb40706441610240e0b303d00818700100091471570b7036ff6fa40b3d13371843a34f41bb,
0x10352c32da2c120b1803712cb0091854171834b191500c0008de2c82c62c403e03900843800d1b53651b32921bf0021bd48200094a2f71ba1b81b60744301071ef0991ed19d1eb1321f10371e90335c904b5c104d5b91375b70210a62151f5567,
0x14a43314a53334b300091471570c7047036fa6f85b440a4043d43342271f128c05f5ba01f1ee28c4761861ed17a7341125bf4c95f10e11f10633d51755d003a48c34d74a2320dc0740db4360e130f60707e1f55670ab38a0003ea2271f20a545d,
0x107e00091470b7033ea3d836c3392282271f203945e0346c80595850dd3003330700041ba4f406f40b07541444001944402644f05d44704f43b04343d0414560323380da33705c6fe2ce5bb0385f10e107300694b00003f3e50e130f32d13532f,
0x104444402643b04345603218700107300694b00018541703f3e54054af2cb00900901c3cf0b25eb35d5134bd14f0038df0800073ad6f903e47119672f1297140a35d10631f05090a62150a545d0ab38a48c34d74a2320dc0740db4360e130f607,
0x10e130f60707e0009145be40a3ea2271f203900347f0cd59a0b01ba31b07000406f1106df04e6d50d042102d30004c56501a33710217c0054170d818117369f1802c44382c90832c71181830dc17f08c69607f5520ae1bd48240e1de07541444c,
0x100901c3cf0b25eb35d5134bd14f0038df0800073ad6f903e70507747d37f73b19270d08b4853a17432095b508747119672f12932d1356fb0274732437311053354b47140a35d10631f05090a62150a545d0ab38a48c34d74a2320dc0740db436,
0x12c90832c711869e0d869607f41610240e0b333628333945e70a07848222436d41574025e7340ad5c70ff5fd1514761ca2290163e147d5ba2a95f02ef3d428c70205147a16c7382905f50923d945503f3e54054af2cb00929300f28b054146391,
0x14054af2cb00929300f47119672f12947324373110547d37f73b1924853a174320948c34d74a23228b05414639100901c3cf0b25eb35d0dc0740db43660707e0e130f5134bd14f0038df0800073ad00091440a3ea2271f20390030ad4382c5180,
0x107541444001944524c43b0433380da33705c6fe2ce70328c5bb0385f10e13d54773d80715be47f7140a35d10633354b43334b33314a532f4a432d1355b508770d08b7050776f903e1f05096fb0270a62150a545d0ab38a07300694b00003f3e5,
0x119218544400901c3cf0b25eb35d5134bd14f0034151f35c50b148138473f12b40709b5b702147324373110518700103d00803f3e54050fd5b508747119672f12991500c8df0280005f03392271f30dd0a728c2a15892cf1ba31b07000406f40b,
0x100600094a45744e44643e43c42040a3ea3d52c81bb18417d0742a90596c90345850dd3003331ba31b07000406f40b4400196fe2ce5bb05640b4d03d52ef0e130f07300694b00007541443b0436f903e03800703b4db41117b5c104d47d37f73b,
0x17432095ff36173f12b73b1925f33147331477311055ed35e72f1295eb35d00700b29300f5134bd14f00303d0081870010730061bf00230302094b00091500c8df02800040f3392271f30dd0a73ad00407114106f05a44150159b0cd584177073,
0x141117b43f15643d04140709b4050fd43b04300200e1463915cd05370d08b0054945c50b17050775c104d6fd25c6fb0275b70215b50876f903e00901c4893b64853a13e308a48138447d37f3d70bd4752ed4732433d108f4711963cf0b27473c2,
0x169f18017c00574025e2c443840b47518150a5fd1512c90833e147d3d94773d40e15f028c45603271445c2c71181830dc17f08c69607f5520ae0380071bd48260707e03b4db18544403f3e50754143eb4ab28b05441d27544f05d4151f344704f,
0x10201bd48294b0000009143002f62c91b718107406f2a91742fc0291b800d1b70cc2fb1db2f93961b303c30104e2ff0e32f721f5900af6d411059a05a6de08606e0040715191bb2a91b535444c04470a0785c713d42102d4170d856501a482224,
0x10094558df0281f55670ab38a0003d52271f21ee1ec0db0a745e11e7351860da0744770220dd1750e130f0006fe3d52271f20a52112113ce01c3ed0500e130f5303075134bd14f0038df0280002270094550292fd4c42ff5eb2fb2362f9262303,
0x165b3a63e308a3db1253d317e5ff42c5f73c85ef35f7423a173a37f7322ed48404b47c04d4741375c80c75c01d85b81321ea1071f10371e903300400e5b70210034774732433d017d3d80927311465ec1b55f43c700700b29300f28b054146391,
0x10416fb0274732437311460da0740dd35e0e130f5ec08f0006c257e44140a3d13392271f20a70740ad00e0030ad00510e3eb4ab00700b91500c8df02851408214639100945500040a3d02271f203947f05e29117f28f1b828d38b66b1a66631a5,
0x10981b301d70404f58405958102344631107000406f04a6c903430004c1bd4820730061bf00294b00091500c33705c6fe11a2290165f02ef36d41573411e00400e0034773d80925f43c729300f28b0543d43cd14639100700b8df02800945543d,
0x10284732437311460da0740dd35e0e130f5ec08f3d047f00044140a3392271f20a70394831a63e308a66a17f5ff42c29005e7423a128f1b828d2f248408b6631a570c05d3db12544e0855f73c859206d73a37f1b400d47c0771b90891b708d1bb,
0x18df02833705c6fe11a00044140a3392271f20390ad2061bd4d11b914d1b71661bb1775800c558509f0740ad22b24443d0416fb02757f3c91bf0026c33834054af2cb0093cf37330302094b00091500c33705c6fe11a3d43cd1463910094558df,
0x148c34d3ea07e48222447a16c36d41573114674a1af6064367402917381ae73411e2290160da0745f02ef0dd35e3d43cd5ec08f3d047f1f55670ab38a0e130f1463911870010730061bf00294b00003f3e51854444054af2cb00900945591500c,
0x14160d040e0946d40aa6cc07d59108e58906a1b400d1b90891b708d5840591b301d0700045813ac1bb3d306f04a6c903430004c1bd48207541b43d38645603244c0444440265b603771403f70a0697020394072bf1f03d60a42150a7483473243,
0x14b03ec1390094552cb00991500c8df0280005ba2271f30a603941b2150ab0e90a501f48e3c347618674c14873411e0005d35ba0db0a64151a854e0ba6920f217c0052c84381812692c51802c71181830dc17f08c55a0b469e0d869607f5520ae,
0x191500c51408228b0541463910094558df0283380da3372db33529633129432d4b533329532f29300040a2271f30dd0aa0a748315d0aa2154711960a540072f1290dc0740db4150e130f5b50ab5d20604220c45665441854444054af1870016aa,
0x100b8df02800945543d0416fb0274732437311465ec1b50006c259357e44140a3392270db0a70711de2905f509273916c3d947747b05100200e70302600510e5bf0bb4451de2290163d40e13d108f40f3ad5f028c5ed35e0e130f00700b29300f,
0x11b507403928c05e29117f28f1b828d2f266b1a66631a53e308a3db1255ff42c5f73c87423a173a37f48408b47c07770c05d70404f44e08544631194b00091500c3d017d00400e0034773d80925f43c729300f28b0541463913d40e15f03c6007,
0x10214732437311465ec1b50da0740dd4830ab0e948e1385d20604220c45665441854444054af1870016aa4b03ec1390094552cb0090e130f0a641b5bb05617f08c1830dc5520ae2c711869607f1bd48294b00091500c8df02800040f40a2271f3,
0x113d1811955c607830103470b0446c804a44d0af06e0040711de59206d59108e07300657f3c91bf0026c33833cf3733030204822247402913d017d4400196fe18f47618673411e3380da3372db33529633129432d4b533329532f29340709b5b7,
0x10393110f66c409d58001d2fe0291b200d2f93ea2f74301bb3331b90891b708d3010342fd21d2fb1f95840466c804a1bf0023030201bd48294b00000091444143c40a3d11b407406f03e2d007b2c82d068f0f42c518054a02b69e0d817c005416,
0x17030263380da3372db33529633129432d4b533329532f29347a16c7381ae0da0740dd4830ab0e948e1385d20604220c45665441854444054af1870016aa4b03ec1390094552cb00991500c8df0280e130f0a641b5bb05600044440a2271f3074,
0x128c00d1b90fc1b732a1bb0981b301d5931de5892cf58102307000406f2d01b528c1bd48207300603f3e557f3c91bf0026c33833cf37330302094b0003d017d4400196fe18f47618673411e43d0416fb0274732437311465ec1b540e0bb5be051,
0x100406f2d00730061bf0023d017d43d0416fb0274732437311465ec1b51bd48294b00091500c8df0280006c257e44140a3392271b40db0a707403e48800d1bd1d41b914d1b71661bb1771b50a51b314e5800c558509f00044143c4063d51be075,
0x11bf0026c33833cf37330302094b0004220c45665441854444054af1870016aa4b03ec1390094552cb00991500c8df02800040a2271f30394980343003e96c805958508d1b600d1b90fc1bb0981b301d2ff09d2f70a85931de5810236c5036070,
0x107528c43d04140709b4400196fb0275b70216fe18f4732434761863d40e17311465ec1b573411e5f03c60da0740dd4833380da3372db0ab0e948e1380a641b5d20605bb05633529633329533129432f29332d4b50e130f07300603f3e557f3c9,
0x118f0da0740dd35e5ec08f0e130f3d43cd3d047f1463910094558df0281f349800040a3392270391de45e0a62151ef05f1ed0470a52115ba5050ab38a47618673411e0006fe3d52271f20db18f0040711de06f0b559206d58906a1b4488444311,
0x18df0280e130f14639100945500040a22703931145e1ef4a01ed49d32e0da33518432d1356fb0274732437311463311a233316a6fe18f0da0740dd35e5ec08f0e130f3d43cd1463910094558df0280003d13383362271f20a70ad0194410ad6fe,
0x14ab0da0743ea45d0dd1750e130f00700b91500c8df0281463910094551f55670ab38a0006ff40b3d53382271f21840a51de28332d4a31f03d60a42150a70ad3391de33705c6fe18f0da0740dd35e3d43cd5ec08f1f55673d047f0ab38a1f3498,
0x13d44d003f3e540a3111854444054af2cb00900945591500c8df0280ab38a0006ff3382271f20db03941b3a36fb07333628371403f70a0697020395b603732d4a347324348c34d48222447a16c1f03d67311465ec1b574a1af7402917381ae3d0,
0x103f3e51854444054af2cb00991500c0094558df0280ab38a0006ff3382271f20390ad45e1ed0ef1ef06e5c60785be05170b1027032554172ea4070646fb0273360ad4732433d017d48222447a16c7311465ec1b57402917381ae0a62150a51de,
0x138a0003382271f203941b0a37150c948c34d4210c374a2326a905b5d106360707e3362833eb4ab32d4a33d13d71f05090dc0740db41b0a62150a51de0e130f00700b1463913d44d02c83712c50f118304818105554e0652c70e269206840a311,
0x140a31103f3e51854444054af2cb00991500c0094558df0280ab38a33841b0006fe2271f20390ad5091f12830dc0740a621533739c0db18f0a521132d46f6ff0ad0e130f3d44d040a31118544400945503f3e54054af2cb00991500c8df0280ab,
0x174a23243b04300200e5d106360707e6f903e00510e3eb4ab4711963d13d71f050972f1290dc0740a62150db18f0a52110e130f00700b29300f51408228b05414639107300694b0003d44d02c83712c50f118304818105554e0652c70e2692068,
0x169206840a31103f3e51854444054af2cb00991500c0094558df0280ab38a4400196fe0ad33841b0002271f20dd0a703921100407144006f42344402670205147a16c45603240f07f7382907140a36970835bf0715f509248c34d0754143d9477,
0x17140a36970835bf0715f509248c34d0754143d947774a23243b04300200e5d106360707e6f903e00510e3eb4ab4711963d13d71f050972f12900700b29300f94b00051408228b0541463913d44d02c83712c50f118304818105554e0652c70e2,
0x165f3a93e72b13db1253d70bd6034345f73c85f33607463b673a37f73635748805347c04d4780915cc1335c019d5bc0fe29300f28b0541463910094558df0280002271ed0db0a700546f32c07144044402670205147a16c45603240f07f738290,
0x145e1ed46f00400e0034773ea07e3d80926064365f43c70da0740dd2110e130f00700b29300f28b0541463913d44d040a31118544400945503f3e54054af2cb00991500c8df0280002271f20a703947f05e2912f428d2f228f38c66f3066631a5,
0x100b1463911870011bf00294b0003d44d040a31118544400945503f3e54054af2cb00991500c8df0280002271f20392113633e72b13e308a3df2f16034345ff42c5fb3ff7463b67423a173e38448805348404b4800b15cc0df5c80995c40ee1ee,
0x10c671403f70a0697020395b603747324348e3c348c34d48222447a16c2294531f03d67311465ec1b574c14874a1af7402917381ae5f43c73d04ab6063890da0743ea45d0dd1750a42150a747f4400196fe0ad33841b1f55670ab38a0e130f007,
0x191500c8df0280005bb3d52271f30db0a60ad00d1b90de1b70cc1b508e58807d5900aa6cd0946d50d01b301d30004c5810231bd48236d5511bb32e07032c07528c40f4784172ea4580d13373a345603244c04444402643d3866fb0734072bf716,
0x15ba19b1f221140a3110002270a60391753f77160c65d003a71403f5c605270a0695be02f7020396fe0220a42150ab1114732433d017d48e3c348c34d3ea07e48222447a16c4761867311465ec1b574c14874a1af6064367402917381ae73411e,
0x13380da3372db0ab1114761ca0a61755ba19b40a31133329532f29333129433529632d4b51f22110002270dd0390ad15d0aa2154711960a540072f1290dc0740db0ad0e130f3d44d018544400945503f3e55b50ab4054af2cb00991500c8df028,
0x13d947771445c07541400200e60707e43b04300510e3eb4ab6f903e5bf0bb3d108f47119640f3ad5ed35e72f12900700b29300f51408228b05414639107300694b0003d44d018544400945503f3e54054af2cb00991500c8df02818304854e065,
0x11422fb2362f92625910cc5860cb30302094b00091500c8df0282f70a82ff09d6c503643d0416fb0274732437311463d017d5ec1b500044d4163392271b70db0a707407100538900406f42307144044402670205147a16c7382905f5092456032,
0x12270db0a70740710054000943000296cc07d2fd1742fb3672f92375890de30302000094a44540e2fe2f61b90740713ad42c7423a15fe08a48408b3e249470c05d3d70bd44e0725f33606d61837363572fc02947815e3010d070010c6d40aa442,
0x12fb1db3010942fd1816d40aa6cc07d2f913b59108e58906a1b400d1b93ad1b73891bb0981b301d2ff09d2f70a85810236c50361bf0023030203d017d43d0416fb0274732437311465ec1b51bd48294b00091500c8df02800044d44541640e339,
0x100c29300f00700b0094550e130f8df02800022703941b00d1b31061bb3331b70cc1b90de1b506a3010945900af5880b56cc0b606e0040714001bd4820730061bf00294b00091500c8df02800044d44541640e33922717f0db0a7074005389029,
0x10740dd0ad3380da3372db0ab1114761ca0a61755ba19b33529633329533129432f29332d4b51f22112c83712c70e22c50f118304818105569206854e0653d44d040a31118544403f3e51bf0024054af28b05494b0002cb009187001146391915,
0x11d35891c75800c507438944402644c04417e00570205170a07817d02b5bf0bb5c713d54b0f440f4784172ea43d04140709b00400e6fb0275b702168e07b0034774732433d017d48222447a16c3d80927311465ec1b57402917381ae5f43c70da,
0x10180ab3f02282fb33518422b4b26fb11945914444e18d4451c743d22e59c2a65932a358826d58001d1f54a60e136d32d24a32f24b3312203332216f804300094a43b40e3d13393362261b30750ad00d1bb2a11b326d1bd1d41b914d1b71661b5,
0x158114d1b800d1b71750ab31a4570f759a16b1bf0020e136d6f804300094a43b41640e3392261bc1ba1b41b20751d40182282fb5f444822b21744e18d4451c743c0c559337c58832a5811660e136d00094a45643b40e2261b70aa0751754485f5,
0x10e136d43a4144054af2cb00918105518304854e0652c50f12c70e269206840f47800091440b4063d11bb0750391752150a50690a703e48222447119674025e72f1290dc0740db3c75fd02a5f50182282fb70b04422b21744d25a43c0c55901f2,
0x14090c83e31015f73da5ef3c56a12030dc07455c0620db3c717e00541951b5f501817d02b2282fb54b0f422b4b268e07b28b4f345914414b45b2c837114d37b3d44d029300f14f00300700b59c4a70091948df08122741b18700118541703f3e5,
0x158945058419822741b0e136d00043b40e40b3391bd1ba07503925a3182c836a2282fb0dc07422b33d0db3c722741b0e136d0005f444540b3391bd1ba07503921134228c51865830465c0d700200e00530551c1201460103d930114933641102c,
0x11b30ad40f4784172ea22741b1870011bf00294b00018541703f3e50e136d3372226f804343a4144054af2cb00918105518304854e06500091440b4063d13390750392110740db3c60dd35d5f10125ea04222a2fb2290185f421144430e44109f,
0x140b3d13390750391750740db4360dd35e60703d5ec0150004204072290e00ad02b17c00554b0f417f5e868e07b2c836a0dc0743014050db3c741951b5f50182282fb22b2176d618243c0c54570f72f82dc5811d359a16b1b41d41bd25a1bb175,
0x11bb4a71b92711b72701b52a71b32a60da07459d1440dd35d4584b25ea04222a2fb2290ad42102d56501a17c00517f12f54a42040621118304818105554e06522741b1870011bf00294b00018541703f3e50e136d43a4144054af2cb009000914,
0x152b1831761810db17f12f54a42068e1c122741b1bf00294b00056654418541703f3e51870011f54a60e136d32d24a32f24b3312203332213372226f804343a4144054af2cb00900091440a4073390750391d409f5841984400121bc00d5f03c6,
0x11964862256ab0c41bc00d72f3c47444334234ba1bb4a71b92711b72701b52a71b32a60da0747161bf59d1440dd35d4584b25ea04222a2fb2290ad2c827842102d41d48941942540d3af2c111356501a56144b55e4da55d26a55146917c00554e,
0x14144054af2cb00900091433922b0750390ad3231f15401f336c4731aa4893b64853a10a421574743474342c0ab3f06020615fe0a770c05d70010c6fb1193353a045242a44e18d4421e543d22e0a703e3ed19f5974ec5932a458724158044d471,
0x101e6ab0c41bc00d72f3c47381ae5f43c74234ba1bb4a71b92711b72701b52a71b32a60da0747161bf59d1440dd35d4584b25ea0421bf00294b00056654418541703f3e51870011f54a60e136d32d24a32f24b3312203332213372226f804343a,
0x136d22741b1870011bf00294b00018541703f3e54054af2cb0090009143d13390750392113d61f10791f30bb5b51045be02f3ce01c0a42155134bd0ab3f014f00340f3e83353a00081398df00a0a703e5891c73ed19f2c853d47119647a16c444,
0x122e1462330a42155800980091948df08117c0050a703e4761861ba36a18150a17f4e91834b141902441102c4711967341122c937a0ab3bd5ff3615f73da72f1290dc0740db3c641d4805f10162282fb22b0ad4071d440b1756f804343a4140e1,
0x12cd6ab2b459d1d63ed3202c82d63ce3c957e2560a42150700040a703e06f3b56f80430730061bf00203f3e547119672f1298df0816c31f830033394b0004054af2cb00900091443b3392291bb0dd0aa07403917528c4400193d43cd6fe02243d,
0x10392201071f13381f30601ef4f91ed4f81eb4f71e94f60005d24233ed1f42172b43ed32d6aa2cd42207a6081b074d3c348f0c67170d10730061bf00200094a4583393012c92290dd0a50740391d44c548e3c345949574c1b06e11a160907a423,
0x10b67382906cd0945f501800040e3393012290dd0a506f2210051812691830dc17f08c55a0b45520ae41602a40e0185fc25e5f429074122473916c48305247b02f5c70a65bf05718700118541703f3e54054af2cb0090009142291eb17c0dd0a5,
0x11f01ea1e80dd0a52250224761866ff0197341124412d05f101640b47840e22106e00407102307300603f3e54054af2cb0094070155ed35e30033307521194b0001b51d358009800091443c3d13392291bb0dd0a503922203970302647a16c445,
0x141102c5f73da4190245ff3616c51ba30033307521194b0005134bd14f0038df08117d02b54b0f468e07b4070155ed35e00091443a3d13392c92291f41bb0dd0a503922e1071ef05f1ed0475ba01f4761867341121f32135f101600040a2291f4,
0x17382903d930128b4f36cd0945f50181830481810553d44d040f47854e06540a22500901c3cf1b31f10371e903357f2045b70730700046fa04106f30c43c2221eb22018700107300618541703f3e54054af2cb0094732437311054090c85ef3c5,
0x15ed35e4732437311054752ed73314747d37f73b1924853a174320930033307521194b0001b51d35800980009143d133922a2291bb0e00dd0a403924a0b64444476cd0940005ea40e30122a2261f30e006f24102670203944507d47a16c589199,
0x15ff3611f55670ab3bd0009143d133922a2291bb0e00dd03924b2ce6ff0195bb0564412d05f101640b47840e24106e00407102343d0415b50876fb0271f24280a621522741b07300603f3e55eb1b74054af2cb0090ab3bd47119672f129407015,
0x100a00091441841040e4083eb3da3d52c928a1821800390082223fc1f34161f103700901c5b70733cf2d617f4e96fa0412c922e43c2220a424a43b1755134bd14f0038df08103f3e54054af2cb00907521147324373110541102c5f73da419024,
0x14090c85ef3c541102c5f73da4190245ff3615134bd14f0038df00a00091440e40b3eb2c928a22917c0dd03924a00e0031c000530552f0b951c12014601014944e3d930114b45b14d37b18700118541703f3e54054af2cb00900700b14f0038df,
0x14054af2cb0090009144084062c918218014b03900925a01014d36f14b36e1494c05162001470b83ce01c0082223db0c03d31d969915c6912875540a454c0eb17e0053d406f18304818105569206854e06518700118541703f3e54054af2cb009,
0x12003d00e551736f5151cf14c01014b25a18700118541703f3e54054af2cb00914f0038df00a0009144084062c918218014814603900927000517f0eb17d02b54d28754b0f46901d968e07b3d22003d00e551736e5150fa18700118541703f3e5,
0x154f05503f3e54054af2cb00991501314f0038df00a40d0be5f331441d0316033c11eb0575be02f47a16c7382900dc0740db3c70e13ca0005f42c92c02291f41f01811481460a503900925a00517f0eb17d02b54d28754b0f46901d968e07b3d2,
0x100a4070155ed35e4090c85ef3c54150665fb4021eb0575be02f47a16c7382900dc0740db3c70e13ca0005f43cf2c928a2291f40a50392710c36a905b4205133eb1e174b34d52e32148d03a14a0105d106b14d3d81e822551a22640b0653d74bf,
0x10c352e37242051314c01074b34d14b4cf48d03a5223aa5d106b3df1f51e822569d3b140b06555810854f04818227018125a1f10e05d20e848e3c374c1b060907a4232cd2c127a6ab2b41470b81494c068c0f03ed32000837391501314f0038df,
0x11bb0aa2dc1071f10711f30bb1ef0ee1ed0fe1eb1321e90335be0515c50b15bd0915b91375b70210a62150a50391f556700070248047b47847447240e3d80aa2a60d66cc07d2fe3ad5890de00094a44540e3d82f61b90740712a405b3eb1e16a8,
0x173712a48138473f12b47a16c73829003800703b4db41102c5f73da1854174150665fb4024070155ed35e18700103d00803f3e540521c9150138df0815891996cb34740d0be5f33140dc0740db3c75f50180e13ca6cd09400040e3d8339301229,
0x11f342b5be02f4421e50a42155872e90a703e6fa0413d73463cf3736f804343c0c52fe29800919443a4145811970740043d124b07107d06f0b622b33d4440267022a61f556707300694b00047119672f1294732437311054752ed733147479357,
0x11f30aa2360292fb2362f731730302000094a3002fe2fc2f81b70742a63333012dc94b00091509603d42400040e3d83392291bb0aa07415d0ab5b415d1f238a0004704040ab1e50fe1ec1075bd1e71e90331f10711ef06e1eb05770010c5b7073,
0x14db47a16c41506641102c4070154711967382905fb4025f73da5ed35e72f12922b33d0dc0741854174440260db3c75eb1b703f3e57022645f501840521c0e13ca1870010730061bf00230302094b00091509603d4245bf0bb00040e3d8339229,
0x11b915d2e02c83fd17c00545705a17f10618111559b03c2fa0291b200d2f74301b72a61832c41b90de1b506a2ff0d62fd1812f927f3012415880b56cc0b606e00407131b1bb15d1bd48207541443b0436f903e22741b0a62150380070a502f03b,
0x147b02f6970835bf4ef3d910328a0b851c12003800703b4db1854174150665fb40241102c5f73da4070155ed35e18700103d00803f3e54050585eb35d9150130002c92291f21470dd0a50091b70292fb3672f736630302000094a3002fe2fc2f8,
0x10023030201bd48203d00818700191501300094a43b22a2290dd07422610351c1ef3d808314a01069607f14d3d840e01851a2265f425a3d74bf91501300041c40c2c92c02291f41f018114e1481460a503e03900921c2905f501873916c40f07f,
0x11041bb1750a42150380070a703e03b4db6f804307000418541733821906f3bc03f3e51f556741d03141506641102c40d0be4090c840701536f24f4711964050580ab3bd6033c15fb4025f73da5f33145ef3c55ed35e72f1295eb35d0730061bf,
0x102b5530dc54f04854b17618227018121c1471b71f32765d20e848e3c374c1b060907a4232cd2c127a6ab2b468c0f01494c03ed3200083732c82d614f0038df1491f10792fe0293011f83ce3832fd27e2fb2f92f92b52f72f86c225657f4e45b5,
0x144e4193e322a1bc18307121c0ff1f03d65c60524822247402910003e01f41f20db0a51f85223ce01c5134bd14f0038df00a2c820c18541700091442341740f40b40603e03b0091754ef5be19c28a2711e82255f50181eb22040f0ae40b06517d,
0x100091473e71045745244e44a3eb3e33d92c928a22a18314a07403b00824f15d2ff5ec2fd1742f92371b82c41b52391bb3331bd48294b0000009143002c918307403b2412c43010751bb1671b506d6d70725930851b92af94b00000091473e710,
0x13e03d93d32c928a1f218314a0db0aa03b00825600d1b71171b506d1b913059712859325b58f2581bb3ec6da10b6d60756d213e3002411b303c59a05a06e00407121c1bd4820730061bf00294b0004141a955810841804555c0d341c0c256014c,
0x11ef0ee1f11d71eb13233340d33153133539b33740932f52f5bd0915c50b15b91377110a270920870115e6fd25c0a62150a51f81bf00294b00048c34d74a1af41804555c0d34813844083086901d91f556700091473e5ff4884784744213eb3e3,
0x173335f5ee0c84083086901d94793577373605f20be00040d3e33e03d32c92291830db0aa03b00824f16b1bd2421bb1311b32a359b0f759218d07424f45309044b15745603222b33f3380da7140a344f49732d3625d106b5be19c1e81071ed0fe,
0x141804555c0d348138473f3ff5fa0664141a95581084893b674743460203141c0c256014c14b45b3ea22800400e00700b0034773d808369618b5530dc40e0185f43c76722ad28b4f33d406f6921c240a0165f03c654f04829300f8df00a4752ed,
0x13002411bd4820a70b122b33f3380da07546b5c41f37111e044f3ef3372db33529633329533129432f29332d4b51f225607300694b00091501347618673411e47a16c7381ae42003d60643648c34d74a1af42207a60843748e3c374c1485fe024,
0x156014c53030714f0038df00a2c84b103f28955a23d41602a5fc41d9150130002291f31830db03b15f14f5bf15f1f238a00047b40f0ab21c3221bb3ec44b15745603244402644001906e0047091cc71403f7020396fe02207121c0a4215453090,
0x174a1af42207a60843748e3c374c1480ab21c47a16c7381ae41804555c0d33d808369618b5530dc40e0185f43c748138473f3ff5fa0664141a955810800700b29300f28b4f33d406f6921c254f04840a0165f03c64893b674743460203141c0c2,
0x145603244c0444440264400193002417091cc7160c671403f70a0697020396fe0220754720a42154530900a70b13380da5c41f37111e044f3ef3372db33529633329533129432f29332d4b507300694b00047618673411e48222474029148c34d,
0x143460203141c0c256014c1f315f0003e22291830db03b00825641914b45b14d37b1473630090503e726f3e31673df3eb3e02a23ec3993ea0cd59712859325b58f2585900af1ba32259a05a06e0040711436da10b6d60756d213e44b1574580d1,
0x121c47a16c7381ae18541700700b14f00300347729300f28b4f33d406f6921c254f04840a0165f03c68df00a3d80832c84b103f28955a23d41602a5fc41d91501369618b5530dc40e0185f43c74853a174342c5fe02441804555c0d34893b6747,
0x10396fe0220754720a42150a70215b603732d4a31f03234732437311465ec0154062a53d04ee1460101491b23d649452720200400e14b45b14d37b3ec1390730061bf00294b00047618673411e48222474029148c34d74a1af42207a6084370ab,
0x114c5303075134bd14f0038df00a2c84b103f28955a23d41602a5fc41d9150131f315f0002291830db03b00925a3221bb32e06e00445603244c0444440264400190710363382836c403b45832d3373a33002416fb07343d45471403f70a069702,
0x11961f032372f3c44732435ea05873114640415a5ec01568c0f04061753ce01c3ed05040a0165f03c642207a60843748e3c374c1480ab21c47a16c7381ae40e0185f43c74853a174342c5fe02441804555c0d34893b674743460203141c0c2560,
0x121c47a16c7381ae40e0185f43c754b1761854172c84b103f28955a23d41602a5fc41d9150134853a174342c5fe02441804555c0d34893b674743460203141c0c256014c1f315f3ec1393e225600925a0004072291830db03b26443b5b4079471,
0x10a16fb07343d45471403f70a0697020396fe0220754720a42150a70215c80ac5b603732d4a31f03234732433d009373114668e0c15ec0150730061bf00294b00040a0165f03c647618673411e48222474029148c34d74a1af42207a6084370ab,
0x18df00a2c84b118541703f28969618b6921c255a23d5530dc54f04891501340a0165f03c641602a5fc41d0ab21c47a16c7381ae40e0185f43c70002291830db03b15f37d45603244c04444402644001944f05d33828345832d3373a330024170d,
0x118618418217c24f1523d63a969516f65e38c40d24f28e05e3d234e28d13a5161d02914671480106694811474ab3e147b3d12a54072643ea2283e225600400e14b45b14d37b00925a6722ad00347728b4f329300f14f00300700b3d80833d406f,
0x113e0730061bf0021bd48200094a45745244e44a41d4194153df30107425a00e00341e00510e52720f5140820003e33d014700800625617128a41914801000700b14f00329300f14d37b0008de3e13d914a1460081f000518126917f1f000055b,
0x106e0040713191b51951b31151bb33330125a1bd4820730061bf00294b00000091445745244e44a44641d4194153e73df2c918107426400d1b71171b506d1bb3eb1b91301b303c59712859325b58f25859a05a06e0040711436da10b6d60756d2,
0x10535c904b5c50b17110a270d08b7092080a62150a53d61bf00294b00048c34d74a1af1f556700091448848448047c42141d4194153eb3e73df2c91f21f01810db0aa2691dd6db1282fe15d2fd1742f92375961091b800d1b72a92f721f6de086,
0x12c922918417c14a1460db03b00827a16b1bd2421bb1311b32a359b0f759218d07426445309044b15744704f4560323380da7140a344f49732d3625d106b5be19c1e81071ed1331eb0c71ef0ee33141132f39e33540e33728233340d7050775cd,
0x11480103d91f042003d60643648c34d74a1af42207a60843748e3c374c1480ab21c47a16c7381ae40e0185f43c700700b14f00329300f4853a174342c5fe02414d37b8df00a3e010069e1c455b24f18315f18700191501341602a5fc41d000419,
0x173335f74743473b3c866e2f46663f95ee0c86020315f602c29005e40830841c0c241009e40c22b28f50c6901d956013c55411655016466155e3d234e3ea22818000500400e17f08c6722ad00328655218b28d13a28b1715251d15161d0697083,
0x144b1574560327050707091cc71403f0a42154530900a70b13380da07546b5c017b5c41f37111e044f3ef3372db33529633329533129432f29332d4b51f226948138473f3ff5fa06641422c1f13ae69c1f54752ed4893b647d37f3e63063de41c,
0x129148c34d74a1af42207a60843748e3c374c1480ab21c47a16c7381ae40e0185f43c747d37f73b3c85f602c4893b674743460203148138473f3ff5fa0664752ed73335f5ee0c800041d41941541140d4093eb3df2291f317f0db26426444704f,
0x10196fd18e7050707091cc71403f70a0697020396fe0220a42154530901bd4820a70b13380da07546b5b82a85c017b5c41f37111e044f3ef3372db33529633329533129432f29332d4b50730061bf00294b00091501347618673411e482224740,
0x12fb5e92fd4c22ff5ea2f913b3030201bd48294b0000009143002f62c91b517f07406f2a906d1b431959308500044e4461be1bc1ba1b207126900407131906f3221b31061bb33330125a1b535443f15644704f44b15745603244c044444026440,
0x103e3193ea1b92371b72621bb33394b0000009143002f907406f03e3111171b600d5971281b91746da1dc1bf0021bd48200094a4522fd1ba1b41b207406f30e00d1b915d1b72a61bf0021bd4821bb33300094a3002fe2fc2f81b41b2074308029,
0x12c92290db03b25a00d1b91091b70fb59712858b1276da1dd6ce1542fe3082f93112fd30e1b52a92f721f6de08606e0040712691b31061bb33330125a1bd4820730061bf00294b00000091445745244e44a44641d4194153e73df3db2c917f074,
0x10011bf00294b00091501340a0165f03c647618673411e41602a5fc41d42003d60643648c34d74a1af42207a6084371f55670ab21c47a16c7381ae40e0185f43c718315f00700b29300f8df00a4853a174342c5fe02441809a6a01010004063e3,
0x141c3e63ab3d63a83da2013ea22854e1c26663f900400e69306f29005e6722ad0032863d545b28f20a28d26128b17252a21052529b51e23b51a1ee14a27a1472563e010069e1c455b24f1854173d107b17d02b00917503f16e68f0f554b067187,
0x10775cd0535c904b5c50b17110a270d08b7092080a62150a53d61f32641f14664813844893b647d37f73f3ff74743473b3c84082545fa0666020315f602c54c0eb41422c41c07c40c16f4100e717e00569c1f56a40ce6941526980c01810553de,
0x15ec01540625a0003e32c92290db07503b26416b1bd2421bb1311b32a359b0f759218d07431944704f44b1574530904560323380da7140a344f49732d3625d106b5be19c1e81071ed1331eb0c71ef0ee33141132f39e33540e33728233340d705,
0x16fb0275c904b70d08b4050580a62155eb38233848f0a54721bf00294b00091501340a0165f03c647618673411e1f55670ab21c47a16c7381ae40e0185f43c700700b5134bd14f0038df00a4853a174342c5fe02441809a6a0101473243731146,
0x11495253d01973d51771ba2061bd1983e70ce58509f6a507c44001941d0316fe50560343414d37b5bb0471b914d7463b61b737c00901c1ec1075800c548832359218d3cf0f01e903343d0411f10ac1f31681ef0991eb0c744f05d68d15a5b7021,
0x13371bd70d1981f344944e18d6d60755921673003330730061f556700094a4844193e31bb0db0aa0743190ac5c90a11f03d60a42150a708b1f556700070d4843e31f20db0aa19800406f25b0710850006d759344e07407218d01014b3391473cd,
0x132245601b22a2194443d144048c33905d3371bd70d19836f2c21f34490730066064361f55671bb3194853a100094a74247244f4193e30db0aa07433828332d4a30003383361f10aa31a28332d4a31f01071ed0f91ef1621eb12d1e912c33905d,
0x11821b506d5810236d707259308507000406f3224561ff43d22336e2194443d144048c07300674a1af00094a73044e4193e333822a1f41ba0db07433d1071ed17a1e90331eb0c75bf4975b70215c904b0a62151ef4e70a53d61f131a07000406f,
0x12f82c91b318207406f3672e017c0052fa02917f1061811152f72921850841b23082ff1a03010752fd1832f91821b506d6d70725930851870013030201bd48294b00000091444e4193e32c91820740713473081b301d2ff1a03010752fd1832f9,
0x12291f21f00db03b3711071e90331f10ac1f31681eb0c75b70215c904b0a62151ef05f1ed0470a50225ba5051f55670006fe4844774724193e30aa36c2e017c0052fa4ff17f1061811152f72921870013030201850841bd48294b000000914300,
0x10464400196fe36c47618673411e33833d22b33f1f556706e00407134744f3384732437311465ec01540625a18315f0730061bb3194853a174342c5fe02441809a6a01010ab21c47a16c7381ae40e0185f43c707526494b0009150130003e32c9,
0x10af6d411044c04470a0781854175c70ef03f48a1ec1075610c21e903343d0411ef0991eb0c741d0315b70216fb0275c904b6034340a62157463b60a53d64883231bf0023030204822247402911bd4822fb1f96c804a2f74301b708d1b9089584,
0x173411e1f55670ab21c47a16c7381ae40e0185f43c718315f0003e32c92290db03b38944545603244402671403f70203947a16c7381ae48c34d74a1af0004413391be1bc1ba0db0a506f38303b6c50f63004ff58001d1b200d1b508e2f9396590,
0x11b517f07406f25a3711f10ac1f31685c904b0a62150a53834400196fe36c06e00407134733833d22b33f44f3381bb3191bd4820752644732437311465ec01540625a4853a174342c5fe02441809a6a01010730061bf00294b000915013476186,
0x166022729300f0008de3e13d90080033191467302435ec0154724284062a591501340a0165f03c640e0185f43c741602a5fc41d00048447c4743d12291f21840db0a403e03b2640756d718d3002a959206d07300694b00000091444e4192f62c9,
0x126a1f316855c30b18700191501340a0165f03c640e0185f43c741602a5fc41d42207a60843718315f00700b29300f8df00a6a13443e33890005c84844192c92290db0a403b21a05428a05e1461f028f3fb14b29b29138d28d21a66834f524286,
0x11a665d3a751928528b41800400e0033193d547b0091754070c168f0933d126447d37f4752ed73b3c873335f5f602c3d80835ee0c841009e69618b4082543e01005540a455308c54c0eb54b12f69e1c417e00555b24f18532703f3b318126b17d,
0x11c23e010054f05569e1c418000555b24f14d37b17d02b3d12a500917554b06718700100700b14f00329300f8df00a17f06218541703f22d55d04500091442341841740f40b4063e22c918203b22720a28e05e14a27a29117f28d3f814712e66b,
0x147a16c7381ae40e0185f43c700700b29300f3e33891e90331f309b5b70214732437311465ec0153cf3738df00a0004072c92291ee1ea1490db0a703b0082280101491b21474ab5272023ea22800400e6722ad00347d14b45b28b4f33d406f692,
0x110f6a905b3eb1c029300f8df00a00052e42141740b2c928a18618418217e03b0032641071ed19d1f14665c104d47d37f73b3c85f602c4100e76980c03d50d73da54800200e65d51800520228d13a28b1715261b247618673411e1f55670ab21c,
0x11f309b5b70214732437311465ec0154062273e338918315f42207a60843741602a5fc41d40e0185f43c740a0165f03c69150130004182c92291ee1ea1470db0a703b00833d06f3d547d6921c23e010054f05569e1c418000555b24f17d01a564,
0x12290db0a703b33f3574780917373605bc0fe5f20be1ec10740c16f1f10376941523d010e3d649400400e00326428b05452f0b951408218700142003d6064361f55670ab21c47a16c7381ae00700b8df00a17f06218541703f22d55d0451e9033,
0x15fc41d40e0185f43c740a0165f03c69150130004183e62c92291ee1ea0db0a703b00834f1221f03235cd0534893b674743460203141c07c6a40ce0ab21c47a16c7381ae40e0185f43c71f309b5b70214732437311465ec0150004844073e72c9,
0x160643642207a60843718315f14f0038df00a3e33891eb0c71ef0995c904b0004844182c92290db0a703b36c00e0053ab00324828b17252a21014a01014733d14922814d37b00700b14f0038df00a4062273e338918315f42207a60843741602a,
0x10185f43c753030714f0038df00a6a13443e33890004842c92290db0a703b33f0101492e614b26614720f52a1885261a714d32500834f3e733f40622718541703f22d55d04518700191501340a0165f03c640e0185f43c741602a5fc41d42003d,
0x10374062a53d047b0090503ec0e03d80713d40383e01f81f03d65d20e85be02f5ba01f18532703f3b30a421a1f316855c30b41836c5c904b91501340a0165f03c647618673411e41602a5fc41d48e3c374c1481f55670ab21c47a16c7381ae40e,
0x148222474029145603271403f48c34d74a1af4580d17160c648e3c374c14803f1651852ec3ec13942207a60843740a0165f03c618700191501342003d60643640e0185f43c70004193392c92290db0a503b00821a2437311464720215ec0155b6,
0x117d26a55c30b0730061bf00230302041602a5fc41d1f55670ab21c18315f00700b29300f8df00a6a13443e33895ba01f5be02f5c60525d003a1bd48207547294b0004400196fe02247618673411e44402670203947a16c7381ae44c04470a069,
0x13d428541c07c3d04ab51812e6a40ce14627a3e63063da1a514b20a66e38e6621b828e05e29117f28d2f366b1a63ea23828b41847d37f00400e73b3c80033195f602c3d808341009e69618b3e01005540a455308c69e1c417e00555b24f18126b,
0x12291f20db0a503b00827a0292fd1dc2f70a82ff1543010a92fb2802f92bb6db0d96c50366cf0a007000445309044704f06f3837111457050701bb32e5cc1225c009c43d4541f03d61f33f74732434893b67311467474345ec0156020314062a5,
0x129145603271403f48c34d74a1af4580d17160c648e3c374c14803f1651852ec3ec13918700142003d6064364732437311465ec01540622741921a3e338918315f42207a60843741602a5fc41d40e0185f43c740a0165f03c69150130003392c9,
0x100e3d047b00347d3d80713d403828b4ef3e01f81f03d60730061bf0023030201f55670ab21c00700b29300f8df00a5ba01f5be02f1bd48207547294b0004400196fe02247618673411e44402670203947a16c7381ae44c04470a069482224740,
0x11f31f10aa36c1812fc0296cc07d2fb1532f913b58906a6cb1e41b400d44310c1b90891b708d7011e75843e94793571b301d2ff09d30103b2f70a87373605810236c50365f20be07000440c16f06f3835bc0ed6941521bb32e3d649443d454004,
0x144402670203947a16c7381ae44c04470a06948222474029145603271403f48c34d74a1af4580d17160c648e3c374c14800094a43c40b4073d13390db0a50743713f73d019a3d40383ea06300091471771570b7036ff5d15c75bf5bb5b747b472,
0x12f82f61bc1ba1b207138c0292fb1db2fd1816d40aa6cc07d2f913b59108e58906a1b400d1b90891b708d5843e91b301d2ff09d30103b2f70a85810236c503607000406f3831bb32e0730061bf0023030201bd4824400196fe02247618673411e,
0x11035252c60003e13d93d014e00939e01014b1ef14916314d2e551d1035190e61470b85252c600847b28b4f314f0030008de3e13d93d53d038d06a58807d1b400d6cd1811b90891b708d2fc0295843e91bf00230302000094a4454413002fe2fa,
0x102f5ba01f00700b14f00329300f8df14947618673411e48222474029148c34d74a1af1f55670ab21c47a16c7381ae40e0185f43c700091459044f3d93d03392ff2291841820db0a507103e03b2e501014911f14b1ef14d2e51473db5140e551d,
0x105e66b1a628f20a3e338914a1f02c820e28d3f81474ab65d3a73ea23828b41800400e00331900939e2c71f62c324717f0626a109a55d0454193ef1f21071f10383d538d3e021e6d40aa1e906b44c0441eb0571ef05f1ed0475d003a70a0695be,
0x10012cb0091bf00294b00091506c00048e48c4824764713391f31bc0aa0710393a93615fe0a70dc07422a2fb00044f2282260e00da3a745303800740a01603b3896064365f43c75f03c603d0081870010009143e32c92291840db03e20e17f290,
0x126e14f0030081391ba3558df00a3ed19f59b11d2c857b5912595851416ab0c445718542117c41721440b19b44d34c44111a42306071525d5d11e95c71cd5bb1ca70b3be6ff1cb5d31380a62155665440a50f81854175b50ab03f3e54054af187,
0x106c1f227200048e4233390e10aa0710f81385d20600a62154220145665440a50f803a0071854175b50ab03f3e503d00818700191506c00048e4714041f30aa0383af0101470b914d29a14b29b1491d152e2295182505242c53eb1313d51773e1,
0x11505ea1901870011bd48294b00091506c07536d4061795b61c91f227200700b0008de48c47345341941541140d4053390e10aa0a507103f3b53333012ff1ba4ba6e142d59d2304591bf71735b0a42150a71385d206007536d1bf00294b000915,
0x10383511854563bb71549c6de2bc5d017c42028a5653283eb37914954800200e0054943d73e33e344a3db4d63d129c3000843cf4d30094081840053e73a518116417f06218310855556c55135117d50754b25355d3b35593b254941f21f1b6221,
0x18df5264143f14104f040c2aa4521fd5c849a5c43105c05805bc28e7102d75b81e65b61c96f828d5b40fd1f22720005d248c48948548147d4794754734714053390e10aa0a507103f3a501456654403a00718541703d00818700100091442203e,
0x14e322c0974724df5ee1915f11ad5f21ea5f63c05fa2315fd3155fe31660244660717060945a47b2c921f1b64705142251242231232211505ea19022730f1870011bf0021bd48294b00091506c1f227207536d00022a2280e10711e63b5418457,
0x125958514145718541721440f14f44d34c44111a71525d5c71cd5bf1e870b3be6ff1cb0a62150a53a517d50703e3515d32764230f84043af0393a93382190ab2de48f34148d2774883f648446148333e48038747c45f4783854772f04742ee36f,
0x12eb8df0811ba35559d23059b11d59125958514145934045719e44d3884412ae22a1e65f11ad5fd31560717060945a1bf0021bd48294b00091506c1f227207536d0002280e10710f826e1ba3553e037718424f1830dc59b11d55a30a552288591,
0x13293d62e93ce2e71ba4e458e49158248e58642757e1c55803b744a46043e33b4423f543a33a43c2440005fb5f35ef5ed5eb22b1be1bc06f1e60101470b914d29a14b29b1491d152e2295182505242c500813914f0033eb1313d51773e126e3ed,
0x14764754731f31bb0aa06f0380092290f068d2d52c857b03e35142117c41721440b19b4230605d11e95c71cd5bb1ca5d313818700191506c00048e48c4824763cf1f31840a70381fd0821464a951518714f0030083733d01978df0813de32b3d2,
0x13d23293d019758e49158642758248e5803b744a40f4421fb43e40a43c11970843170028f6fc42f6fa1aa0a42150a71fd3ce01c18540891506c3380da3372db33329532f29333129432d4b53352965134bd14f0038df08100048e48c482481479,
0x18df08103d0081870010730061bf0021bd48294b0000394af2cb00991506c3380da3372db0ab2d35b40fd33329532f29333129432d4b533529600048e48c48248147a4794764754734714051f31bb07406f1870821464a95151873de32b3d62e9,
0x15522884591bf45718542117c41721440b19b40f14f44d34c44111a4230607173bf71525d5d11e95c71cd5bb1ca5bf1e870b3be6ff1cb5d31380a62150a528d6f91bb17d50743b1c503e47457f2e768d2a05493243cf3733ec139009229300333,
0x112322115021f1b61f227222730f07536d60945a6071705fd3155fa2315f21ea5f11ad5ee1915ec1ac5ea1900002280e11cb1795b64964072536fb11954a29c43d3353d038d3ea3283e03773d429d3d837418424f1830dc56428a55a30a54e1c3,
0x127748333e4803874783854772f04742ee22c0974724df22b1e63380da3372db0ab2d30394af5b40fd40452006e0040710f81bd4821bf00207300694b0002cb00918700147051447b2c933529633329533129432f29332d4b591506c225124223,
0x129c3d038d3e03773d429d3d837430008418424f8df00a1830dc17d50755a30a2c857b54e1c355228803e35142117c41721440b19b40f14f4230605d11e95c71cd5bb1ca5bf1e85d31380a62150a528d6f91bb43b1c557f4e41bb18748f34148d,
0x14b48df02e0e11cb5eb35d7160c65d20e848e3c374c1b03311a233316a6fe0221f55670ab1115ba01f4761867341121870010730061bf00230302094b0000009146085f032e32c2281f10dd0a509711943d30c6fa4966c51ba5b717940725354a,
0x10006082270f80292ff3492fd3982fb4072f74066e13582f931159c4ba03f0171bb33356654406e00430132d1852c70750764221fe40a05c57f2e73360da1bd4cd3394d245934043b0424412ae07145822a2fb3cf3202272ef3ec0e03d4038335,
0x102148138447d37f47324373f12b73b1927311050001f31861840dd0a703b14f0e948e1385d206042201456654418700118541791506c03f14b1f238a0000ab0a703b1240da3372db32f29300033833433233032c1f30aa1231393ed463009455,
0x141d6064366084370da0740dd14f0e11500003d022b1f318618417c0a703b1904ba1bb4a759d1440004594231be07517d17d5ec1b50003d02270db18743c0e115000022d1701cb2293ca0000e11504db4151f341117b40709b5c50b15c104d5b7,
0x10624110a955d0456cf0a04193e007000406f32f3003331ba4f407517d44c04044401e44001243d5104473b444f50b45601b4580494220145665440730061bf00294b00091501133812333529632d4b53332953312940ab1245f03c65f43c75fc,
0x10174220145665449150110e11500004063d01f31861840a703b1ac0245ff42c4182277423a141602a40e01840a01648433f18315f3e33892c84ce5f03c65f43c75fc41d0009144234062291f30db0a703e03b19111618000555509e1830d317f,
0x118507517d7161bf44c04044401e44001243d5104473b444f50b45601b4580490730061bf0025f03c65f43c75fc41d6064366084370e115000094a5b44233d133922b1f30db0a71902fb22b19022718717d02b54b0672291910da0740dd14f03f,
0x148404b47c04d4741375c81685c017b5b82a841804541009e40825455c0625540a454c0eb29300f8df02800028a2271f317f0db0a703b00518500407102306f50658009830033340b2bd1ba4f470a34c70224c6fe11a6fb11970540c70d1be714,
0x154433812333529632d4b53332953312940ab1245f43c75fc41d0da0740dd14f22d1700e11500004061f31861840a703b1ad05e29117f28f1b828d38b66b1a66631a565b3a63e308a3db1253d317e5ff42c5f73c85ef35f7423a173a37f7322ed,
0x100517f18500400e00331928b4f300716d3d80923e01510094558df0283d454a3cf21b2262fb22b1905b50ab4054741834b168d3dc2c907b3d01ac22919117d02b2c112654b06768f0f554946403d0082cb00994b00091501103f017422014566,
0x129533129432d4b50ab1244220145665440730061bf00294b0009150110e11500001f31861840a703b18508a5ff42c3e24947423a13d70bd48404b5f33605c816873635741809a4780916a01f65bc3322c603540c22b2c51732c32da550164180,
0x104a06e0040710366c403b3003331ba4f407517d44c04044401e44001243d5104473b444f50b45601b45804922a2fb2290152271b55ed1467302434720215b609b4061ad6084376064365fc41d5f43c75f03c60da0740dd14f338123335296333,
0x100406f32f3003331ba4f443d5104473b444f50b07300645601b6064364400125f03c644401e5f43c744c0405fc41d07517d4580496084371bf00294b0009150114220145665440003d033922b18618417c0db0a703b14f37d40a0343d032f6c8,
0x10125f03c607300694b00000091444e43c41641122b2281f21ba0db0a70741910aa0700046d50d05912a206f32f30033307300600094a45944d4454414163e03d01bb07419011618000555509e1830d317f0624110a955d0456cf0a04193e0070,
0x145744e4464414111ba18107106e1ac04c3010d033711b6d40aa7050775910cc47d37f1b600d73b3c81b301d5f60305810234464f41bf00236d4b944c0405fc41d1bd4821b506d1b90fc59308507000406f32244401e5f43c745601b606436440,
0x12c112668f0f545601b6064364400125f03c644401e5f43c744c0405fc41d07517d4580496084371bf00294b00091501142201456654433914f17d02b54b06700044e41840b4063d022b2281861841820db0a703b1ad0a96cf0a0300350000914,
0x170507747d37f73b3c85f60304461ac1e90335b70214732437311465ec02543c19107000406f3221bb1903e12b369f3524172273e310141009e40e2cb2c835a55411655223c18000517f0626a109a55d0451f55670ab12407300603f0171f3185,
0x10730061f318536d4b945601b6064364400125f03c644401e5f43c71bd48207517d4580496084371bf00242201456654494b00091501100044e4192c922b2281ba18618418217c0db0a703b1911071ef4e71f131a1ed19d1eb1d833711b5c104d,
0x10db0a703b1ca0720700046d607506f32f30033307300600094a45944e44d4454414193d01bb0741b637f73b3c847c0775f603070411b44626941009e1b31065540a417e00518126b55c30b33604c6a13443010753e33476d707207000406f322,
0x11bb1b64181ad07300603f0171f31852c112668f0f517d02b54b06736d4b945601b6064364400125f03c644401e5f43c744c0405fc41d1bd48207517d4580496084371bf00242201456654494b00091501100044e40b4063d022b228186184182,
0x158b0956cf0a01bf00294b0001eb0c71ef0990009145c84834464164113e036c3382281f41f21bc1ba1810a70711ad37f73b3c847c0775f603070411b44626941009e33604c1b31065540a430107517e0056d707218135a0700042c919106f322,
0x100091501133914f17d02b54b06770d08b1eb0c71ef0995c904b4853a174342c5fe0a744e1ca0e115000041840b4063d022b2281861841820db0a703b1cb1071f10ff1ed2e21e931e5c60781b800d70b1021b311533604c1b70fb1b50d43010a9,
0x111655223c18000517f0626a109a55d0451f55670ab12407300603f0171f31854822247402912c112668f0f536d4b936f4e245601b6064364400125f03c644401e5f43c744c0405fc41d1bd48207517d4580496084371bf00242201456654494b,
0x118533914f17d02b54b06700040b4063d022b2281861841820db0a703b1ad19c1e81075bf3fa1f131a1ed19d33711b5c104d70507747d37f73b3c85f60304461ad07000406f3221bb1903e12b369f3524172273e310141009e40e2cb2c835a554,
0x14b936f4e245601b6064364400125f03c60e115000091444e41133822b2281f21bc1ba1810db0aa0a707106e1ca1071f131a1ed17a1e919c3371bd5bf4974181cb1ef0991eb0c75c904b70d08b4853a174342c5fe0a744e1ca1f55670ab1241f3,
0x11ee1ea1bc1ba1810aa0711cb3b93335ed7302431b200d4720211b731c5be19c5b60331e81071ef4e730004c1f131a1ed19d1eb1d833711b32f5345c104d70507747d37f73b3c85f60301b90fc1b506d4461ac5930851f55671bf00294b00036d,
0x10e115000091441140a3d433822b2281f21bc1ba1810db0aa0a707106e1cd1071f10381ed2e21e931e5ba5051b800d6ff05c1b311533604c1b70fb1b50d43010a958b0956cf0a01f55671bf00294b00000091447744641140a3d436c3382281f2,
0x191441140a3d433822b2281f21810db0aa0a707403e1cb19c1e81075bf3fa1f131a1ed19d33711b5c104d70507747d37f73b3c85f60304461cb1ef0991eb0c75c904b70d08b4853a174342c5fe0a744e1ca1f556747618673411e36d4b936f4e2,
0x10a703b1e61071f131a1ef0991eb0c73371bd5c904b70d08b4853a11ed17a1e919c74342c5bf4975fe0a71f556700044f41933822b1f20db0aa0a71cd0596c90345850dd3003331ba1cd07000406f40b0730064400125f03c61bd48294b000000,
0x11ad0ab1242cb00907300603f0171f31852c112668f0f545601b6064364400125f03c644401e5f43c744c0405fc41d1bd48207517d4580496084371bf00242201456654494b00091501133914f17d02b54b0670004063d022b2281861841820db,
0x101b6064364400125f03c644401e5f43c744c0405fc41d0009143d033822b1f21830db0a707403e03b1ad0040711ca06f3221bb1b644f1cd41809a6a01f62c60352c90f23d41cb41009e2c51735541161800052c32f617f0ec69322a54f15b40b,
0x15f43c75fc41d17d02b54b06707517d4580496084371bf00294b0009150114220145665440004063d022b1861840db0a703b1e832206e0041bb1b607107244f1cd6d60754180453002412c84b155c0d30ab12407300694b000458049608437456,
0x144626970411b1b310633604c3010756d70721bf00294b00036d4b900091444e41941122b2281f21bc1ba17f0db0a707114f42c5fe0247423a141822748433f3e320e2c820c41602a40e01840a0162281e61831ad33914f03f0171f31855f03c6,
0x122b2281861840db0a703b14f00407114f06f32207300645601b6064364400125f03c644401e5f43c71bd48294b00000091444e41941122b2281f21ba17f0db0a70741cd1cd33950b00044f41922b1f20db0aa0a71ad3c873a37f5f603047c077,
0x10625540a417e00518135a0ab1240730061f31852c112617d02b54b06745601b6064364400125f03c644401e5f43c744c0405fc41d07517d4580496084371bf00294b0001834b12c907b3d01e868f0f503f01742201456654491501100040b406,
0x11ac3b44461ac3381ca07000406f32207300645601b6064364400125f03c644401e5f43c71bd48294b00000091444e41122b2281f21ba1810db0aa0a70741cd00407107206f30c6d60756c51ba43c32e3003331ba1cd44f1ad41804541009e55c,
0x10052c32f617f0ec69322a54f15b40b14f0ab1242cb0090730061f31852c112617d02b54b0674400125f03c607517d4580496084371bf00294b0001834b12c907b3d01e868f0f503f01742201456654491501100040622b2281861840db0a703b,
0x10a71ac2a541602a40e01840a0162281ac3d01e891501103f0174220145665445f03c65f43c75fc41d00040622b1861840db0a703b14f00406f04a0710726c90346d60753003331ba1cd44f1ad41809a6a01f62c603541009e2c5173554116180,
0x142c5fb3ff7463b67423a173e38448805348404b4800b15cc0df5c80995c40ee1ee45e1ed46f00400e00331900716d3d80921463913ea07e3e01510094558df0283d454a3cf21b2262fb5f43c75fc41d60643622d1700e115000022a2281f20db,
0x10db0aa0a707114f42c5fe0247423a141822748433f3e320e2c820c41602a40e01840a01618315f2281ac22b14f91501103f0174220145665441f31855f03c65f43c75fc41d0004061861840db0a703b1ca3633e72b13e308a3df2f16034345ff,
0x13c644401e5f43c71bd48294b0000e115000091441d4114073e23d122b2281f21ba1810db0aa0a70741e60371f03235b70214893b64732437474347311466021585ec0254520d943c0366da10b6c403b0e115000048441d4073d130122b2261f2,
0x10a043d0254531584470305ed1466034345f73c87302437463b673a37f4720274880a247c0776fa06471024e70411b1b31151b519533604c30114f4853a122750074342c5fe0a707000444e1cd06f32207300636d4b945601b6064364400125f0,
0x10c241009e68e0c156013c55411654b0db1f55670ab12494b00045804960843745601b6064364400125f03c644401e5f43c744c0405fc41d00091440b4073e22c922b2281f21810db0a707403b14f3082ff09d2fd1dc2f92bb6c50366db0d96cf,
0x137f47324373b3c87311465f60305ec0254460a043c0361ef3f26ce0a96c403b0004114073db3012c922b1f41f217e0db0a70710381580375b70211f01074732431ed0f91ef1621eb12d1e912c7311463395105ec02543c32e1ba1e63d009341c,
0x147202747c0776fa06470411b33604c3011583da51c69856a1f55670ab12494b00036d4b94400125f03c644401e5f43c70009145544114072c922b2281f21bc1ba17e0db0a707103b0381cd1071f109c1ed19d1eb1d81e90335c104d5b702147d,
0x116c7381ae48222474029100700b0008de3da33833632c1eb1460db0aa0a70081d81071ed19d1eb1d80005c01f41f21f01ee1e815838c1b301d2f70a82ff1542fb2802f92bb5810236c50366cf0a043d0254470305ed1465f73c873024373a37f,
0x136f4e245601b60643600700b53030714f0038df00a0391c168f0930e115000056444e4073e23da3d03012c922b1f21be1bc1ba17e0db0a707103b1e620151e23b00400e14a1f00033193e03003d81bc70a07870205133450f5c70a65bf05747a,
0x142004e6de0b059b03c1b22694470305f73c873a37f47c04d5c01580090503ec34b1f131a1e903333706432d1355b70216fb0274732437311463395105ec02543c0361ef3f26c403b1f55670ab12447618673411e47a16c7381ae482224740291,
0x144401e5f43c745601b6064364400125f03c607300694b0000e115000091456444e4073e23da3d02c922b2281f21ba17e0db0a707403b1e80da33539f33316a70c3fa6fe50533149e32f49d5be17a5bb0471ec1071eb1d81474ab3ea05b6a810f,
0x12fe3081ef4bb5f60301b301d4464f458102333911943d0255ed1467302434720276fa06433604c3011e62fd1832f91821b90fc1b506d6d70725930851f55670ab1241bf00236d4b944c0405fc41d1bd48200700b14f0038df00a07000406f322,
0x11ee1ea0aa0a71e900e00946e0054943e71223d70ed5cd0535bd0914893b647935774743473736028b4f31f01586020610031c65f20bf3d40cf5c104d4521366d40aa4421426c805947d37f1e931c5961175910cc5860cb58508d73b3c81b600d,
0x100d1b70fb1b50d458b0954470305f73c873a37f1b92e247c04d1ec1075c01581bf00200094a33822b1f41f21f01ee1ea1e81bc1ba1b20db0a70711ea17a1ec1075bf3fa1f131a1e90333370645b70216fb0271f556700070c47240736e3381f2,
0x138c1b70fb1b50d42fb2802f92bb58b0956cf0a01bf0024400125f03c644401e5f43c700700b14f00329300f00094a8de4463da3d03002f622b1f11bc1ba1b20db0a70711fb00d1b731c1b54421b931e1bf00200094a3381f41e91bc1ba1b21f3,
0x15752fe15d2fd1742f923758b45100094a4473da3001b90740711fd2fd3ea2386df47600400e14b45b6db34800946e3e71225cd0534893b674743400347728b4f36020613d80d63d40cf4521366cc07d6c80595961095890de5850891b800d2fe,
0x100a07000406f32244401e5f43c745601b6064364400125f03c607300694b0000e11500009145645544073e23d02c922b2281f21ba17e0db0a707403b2293976d64932fe3e959337c58508d00094a44f4413e23002f61bc1ba1b70712145286ce,
0x103b2f70a85810236c503643d0255ed1467302434721e91ef0991eb0c75c904b70d08b4853a174342c5fe0a733950b44e1e83db0c06990e74111cd0391c168f0931f55670ab1241bf00230302036f4e244c0405fc41d1bd48200700b14f0038df,
0x14073d13383012c922b1f21841820db0a707103b1cd1f014b23b1474ab51f2013ea23800400e00331900939e3e021e3d80d62fe0292fb1db2fd1816d40aa6cc07d2f913b59108e58906a1b400d1b72141b91fd4461fb1f01ea1e91f31b301d301,
0x11f21ba0db0a70741e816a3324566fe50532f49d5be17a5bb0471ec1071eb50f1f10371e903333706433518432d1355b70216fb0274732437311465ec02543c0361ef4ea6c403b1f55670ab12447618673411e47a16c7381ae482224740291000,
0x11b72141b301d2ff09d2f70a85810236c503644e21243d0255ed1467302434720276fa06433604c1bf00236d4b944c0405fc41d1bd48207000406f32244401e5f43c745601b6064364400125f03c607300694b0000009144073e23d130022b228,
0x10061f31854061ca45601b6064364400125f03c644401e5f43c707517d4580496084371bf00294b0009150114220145665440005645543e22c922b2281ba18618418217e0db0a703b1fb1db2fa38c6d40aa2f913b59108e1b400d1b90895843e9,
0x11ef3f20700040391c106f32f68f0931f55670730064580496084374400125f03c644401e5f43c744c0405fc41d6c403b30033300094a4073d02c922b1f21bb17e0db0aa0a70741e851043c0363381cd6c403b3001e83d022907000406f322073,
0x14061ca45601b6064364400125f03c644401e5f43c744c0405fc41d07517d4580496084371bf00294b00091501142201456654400041840b2c922b2281861841820db0a703b1fd2833372e332d4a31f01071ed0f91eb12d1e912c33951043c036,
0x10ab1240004193d02c922b2281861841820db0a703b14f0375b70211f01074732431ed0f91ef1621eb12d1e912c7311463395105ec02543c32e3d01e81ba1fb56501a55537517c00518114f3e310117f0626a109a55d0451f55670ab1241f3185,
0x10a703b1912293e334756501a55537507000417f12f17c19106f32254a0c11bb1b668f0930730064061ca45601b6064364400125f03c644401e5f43c744c0405fc41d07517d4580496084371bf00294b00091501142201456654444f1ad1f3185,
0x11fd1f55670ab1240730061f318547a16c7381ae4822247402914061ca36d4b945601b6064364400125f03c644401e5f43c744c0405fc41d1bd48207517d4580496084371bf00242201456654494b00091501100040b2c922b2281861841820db,
0x148347b4774724073d03382c822b2282261f21bc1ba1841470aa0a707114f1071ed0f91ef1621ba44506e0040711cd30004c1eb50f1f10371e903333706433518432d1355b70216fb0274732437311463395105ec02543c37d3d014f44f1ad418,
0x13d81bc5c70a67020511ea1e95bf3fa70d39f3341ec00200e3e32562ff2b70090506c403b1ef4e73ec34b30004c1f131a1e90333370645b70216fb02794b00036b4b836d4b936f4e253030714f0038df08000715900510e5140820e1150000914,
0x158b0955871424530614470304430bf6034345f73c85f33607463b673a37f7363574880a247c07747815e71024e70411b70039d41c07c4100e740c16f6a41f76982466942450003372c522b1be1bc1ba1b20db0a707103b1b63003e131970a078,
0x14400125f03c607300694b0008df08000091452643c4072c82c022b2281f21ba0db0a707403b0060041e80352c71f62c32470006a02ca2c82c42c011300517d11318120b9150110002c118618418217e03e1cd00d1b91091b50d41b70cb597136,
0x158508d3e31a01b600d2fe3082fd1832f91821b90fc1b506d6d707259308544f1ad41809a6a01132c51b633604c1b301d30103b5810236c50360ab1242cb0091bf00236d4b944c0405fc41d1bd48207000406f32244401e5f43c745601b606436,
0x12914061ca1bd48207000406f32244401e5f43c745601b6064364400125f03c607300607517d4580496084371bf00294b0009150114220145665440003d02c82c022b2281ba18618417d0db0a703b1f61c600200e6d40aa6c80590091a75910cc,
0x147618673411e47a16c7381ae48222474029100094a43d4073d122b1f20db0aa0a707114f24347214f7311463395105ec02543c1e800510e52720f5140821462338df0802271870071590ab1241f318547618673411e47a16c7381ae482224740,
0x11bf00242201456654494b0009150110002c82c022b2281ba18618417d0db0a703b1e816a3324566fe50532f49d5be17a5bb0471ec1071ef4e71eb50f1f10371e903333706433518432d1355b70216fb0274732437311463395105ec0251f5567,
0x130122b1f21bb0db0aa0a70711b61132c51b66a109a1b301d4191ad58102344e21233623543d14f3d01f607000406f3220ab1242cb0090730061f31854061ca36d4b945601b6064364400125f03c644401e5f43c71bd48207517d458049608437,
0x117d4580496084371bf00294b00091501142201456654400040b22b2281861841820db0a703b1e92833372e332d5381f010770c1e94732431ed0f91ef1621eb12d1e912c7311463395105ec02543c0361f556736f4e26c403b0e115000094a407,
0x10f91ef1621eb12d1e912c7311463395105ec02543c32e3d032f06e0040711b63003331ba1e817c00518135a2c11cd17f25f2c91911f55670ab12407300603f0171f31854061ca45601b6064364400125f03c644401e5f43c744c0405fc41d075,
0x169322a54f15b40b1e90ab1242cb00903f0171f31854061ca36d4b945601b6064364400125f03c644401e5f43c707517d4580496084371bf00294b00091501142201456654400022b2281861841820db0a703b1910375b70211f01074732431ed,
0x143745601b6064364400125f03c644401e5f43c744c0405fc41d1bd48294b00000091440722b1f21830db0a707403e03b11a05c3362356fe11a43d5103381cb3d00933d50f241009e2c827855411668e0c11800052c138f54b52b17f0ec17d0ba,
0x103b1b60375b70211f01074732431ed0f91ef1621eb12d1e912c7311463395105ec02543c32e40a0341ba4456c804a06e0040710726d607544f1ad3d009341804568e0c13002412c84b155c0d354b1761f55670ab1240730061bf002458049608,
0x106255d0454190245ff42c7423a148433f2c83fc1f131a3370646fb02747324373114633951043c2445ec0150ab12422819118311a07517d4580496084371bf00294b0004061ca1f318503f01742201456654491501100022b1ba1861840db0a7,
0x103041102c56501a5f73c817c00573a37f1810db47c04d54a0c15c01582fd1832f918268f0931ef4e76d70723d114f07000406f3221f556707300630302045601b6064364400125f03c644401e5f43c71bd4821e90335b70213e320e44f0a717f,
0x147324343c2447311465ec01522819118311a07517d4580491f55670ab1241bf00294b00091501103f0174220145665441f31856084374061ca00022b1861840db0a703b1cb5e62fe0293011e62f72922fb2803db0c01b22696cf0a06990e7447,
0x18df00a44048c1f55674443d11f131a0ab12400094a45743c33833632c2c92291f21ee1e81460db0a707403b00819121933904136f22300094a7306fa43d22a11a1071ed0f91ef1621eb12d1ba1b61f131a1e90333370645b70216fb027339510,
0x174029132d13500700b29300f53030714f0038df00a00094a6fa45743c3eb3e23d03383362c92291f21e80db0a707403b1b616a6fe50533247a32f49d5bb0471ec1071eb1d83db0c06990e741102c5f73c873a37f47c04d5c015847618673411e,
0x11b20db0a707407103b1912025261b200400e14801000347714b45b28b4f33d81bc3d41a33340da7020516fe5053334a23314a132f4a05bf06e5bb05f1ee1911474ab14d37b0090503ec34b1f131a0ab12447618673411e47a16c7381ae482224,
0x14f371009070010c3d40cf0031c64521366d40aa4421426c80595961175910cc5860cb58508d2fe3081b600d2fd1832f91821b90fc1b506d6d70725930851bf0021bd48200700b14f0038df00a00094a44e44d4413e23da3d03393002c92291ba,
0x11e81db2fa38c6d40aa2f913b59108e1b400d1b90895843e91bf0021bd48200094a44d4454413002fe2f61ba1b61b20740711e600e00946e0054943e70ce3d71526a507c69516f41d03140d0be6034345f33607463b67363574880a247815e28b,
0x10038df00a00094a44d4454413eb3e23da3d03393002f62c92291ba1b20db0a707407103b1e920151e23b00400e14a1f00033191474ab00939e3e021e3d80d66d40aa6cc07d59108e58906a00700b14f0030008de44d4453eb3da3d02ff1b5071,
0x10db0a707407103b19147614b45b6db34800946e3e70ce6a507c41d0316034347463b64880a228b4f37100903d80d63d40cf4521366cc07d6c80595961095890de5850891b800d1b51e86de2fd2fe1e61b721444e1911bf0021bd48200700b14f,
0x13002f62c92291ba1b61b20db0a707407103b1f61071ed0ef1eb0a65c607870b04444d1e93db0c06990e741102c5f73c873a37f47c04d5c01581f55670ab12448222474029100094a4454413eb3e23d03393002f62c92291f21f01ee1e81ba1b2,
0x15f65f24454413d03393342c91f01861840db0a703b1fb37914954800200e3cf37300700b0008de3eb3e63e23da3d00080041e937f47c07773b3c870404f5f602c4460a04100e76ce1546980c02fe1e63da1e900094a44d4454413eb3e23d0339,
0x191501153030714f0038df00a3ea05b6a810f56501a17c0051810db54a0c168f0934061ca18315f17f06255d0454190245ff42c7423a148433f42003d6064363e70ce6a507c41d0313db0c06990e741102c2281ac22b1cb1f31850e1150000602,
0x101100044f4454413d02c91f01ba1861840db0a707407103b1fd01014b0fa14911f14751514d3255140e53ed0500081e90054943d715269516f40d0be36d4b741602a5fc41d3370646fb0274732437311465ec0153e320e03f017422014566544,
0x10c168f09318315f17f06255d0454190245ff42c7423a148433f42003d6064361b301d58102330103b2f70a86c503643d11a6fb0273e320e03f0174220145665441e90335b70214732437311465ec0154061ca2281ac22b1cb1f318594b000915,
0x13c873a37f47c07770404f4460952f913b58a0d41b400d1b91f259125944d1f633539f1b721470c05d55146954e52b6034347463b64880535cc0df1ee1913381b645611d59a16b1bd4821bf0023370643ea05b6a810f56501a17c0051810db54a,
0x10335b70213370646fb0274732437311465ec0154061ca2281ac22b1cb1f318594b0009150110004454413d02c91f01ba1861840db0a707407103b1fb38c2ff3462fb1536cb1e444310c3d627c70115e6943b047935740c4fc7373605f21fb5f7,
0x100a2f70a830103b6c50363381b63ea05b6a810f56501a17c0051810db54a0c168f09318315f17f06255d0454190245ff42c7423a148433f42003d60643645611d59a16b1b301d5810231bd4821bf0023e320e03f01742201456654443d11a1e9,
0x10e714b45b41102c3d40cf1474ab14d37b5f73c86c805900901c73a37f58508d3cf1b947c0771b600d2fe30870404f2fd1832f91821b90fc1b506d4465196d707259308544f1fd6c30ca43b0436f903e4714651ee19100700b5134bd14f0038df,
0x11b301d5810231bd4821bf0023e320e03f01742201456654443d11a1e90335b70213370646fb0274732437311465ec0154061ca2281ac22b1cb1f318594b0009150110004454413d02c91ba1861840db0a707407103b19144e3db0c0148010699,
0x170c3131ef0991eb0c75c93371f01fb30302048222474029114f0038df00a2f70a830103b6c50363381b63ea05b6a810f56501a17c0051810db54a0c168f09318315f17f06255d0454190245ff42c7423a148433f42003d60643645611d59a16b,
0x13d02c91f01861840db0a703b1f625151d10d3d939e5261a700834f3e70ce6a507c41d0316034347463b64880a27100904520d96da2812fa0292f913b2ff52a1b400d3e00ff2fd5291b91f25c60786d557759125970b04444d1f61b721444e1be,
0x17463b673a37f48805347c04d5cc1335c01581ec1071f55670ab12418315f41602a5fc41d42003d6064361e90335b70214732437311465ec0154061ca14f0038df00a4190245ff42c7423a148433f2281ac22b1cb1f31851eb0571ef06e0005bf,
0x16fb0274732437311465ec0154061ca2281ac22b1cb1f318594b0009150110004413d02c91ba1861840db0a707407103b1fb01014726514b0fa14911f14d32551e2525140e500834f3e70ce3db0c06a507c6990e741d03141102c6034345f73c8,
0x16c50363381b63ea05b6a810f56501a17c0051810db54a0c168f09318315f17f06255d0454190245ff42c7423a148433f42003d60643645611d59a16b1b301d5810231bd4821bf0023e320e03f01742201456654443d11a1e90335b7021337064,
0x14520d947c0776da1dc70404f2fc0294460952f913b58a0d41b400d1b90895843e92ff2fc3d80711f01f61ef06e1eb0575be0511b732a2fb4017030265892cf6cd49044519130302047a16c7381ae41602a5fc41d14f0038df00a2f70a830103b,
0x10021bd4828df00a00094a3eb3e23da3d03392fd2c92291ba1b41b20db0a707407103b00819101014726514b0fa14911f14d32551e2525140e500834f3e70ce6a507c41d0313db0c06034346990e77463b641102c4880a25f73c871009073a37f,
0x144f4453eb3e23da3d03393002f82c92291ba1b20db0a707407103b0081fd1523d649469516f0041e940d0be3e70ce5f33606a507c73635741d03147815e60343470010c7463b64421424880a25860cb7100901b600d4520d91b91746da1dc1bf,
0x118203b00920b23b14a47651f20128b4186db3480041e93e70ce6a507c41d0316034347463b64880a27100903d80d64521366cc07d5961095890de1b82061b737c5924936de2fd6d73972fe3082fd1911bf0021bd4828df00a1b50a500094a584,
0x11465ec0154061ca2281ac22b1cb1f318594b0009150111b50a55851412f92496c91e24411fb0004453da3d02c91ba1861840db0a707407103b22901014726514b0fa14911f14d32551e2525140e514f0038df00a0004214173da3d02c9186184,
0x105b6a810f56501a17c0051810db54a0c168f09318315f17f06255d0454190245ff42c7423a148433f42003d60643645611d59a16b1b301d5810231bd4821bf0023e320e03f01742201456654443d11a1e90335b70213370646fb027473243731,
0x103b0be1e90054943e70ce3d71526a507c69516f41d03140d0be6034345f33607463b67363574880a247815e71009070010c4521364421425961175860cb1b600d1b90fc59308544f1fd00920b41602a5fc41d8df00a30103b6c50363381b63ea,
0x16fb0274732437311465ec0152281ac1f31854061ca22b1cb1bd4821bf00294b0009150110003d02c91ba1861840db0a707407103b1fd1581f109c5c104d47d37f73b3c85f602c4100e76980c01f55670ab1240003db2c92291f21ee1e80db0a7,
0x154a0c168f0930ab12447618673411e47a16c7381ae18315f41602a5fc41d42003d6064363370641e90335b70213e320e03f01742201456654417f06255d0454190245ff42c7423a148433f30103b6c503645611d59a16b1b301d58102343d11a,
0x114d37b00700b14f0030008de3eb3e63e23de3d10081911f61f10715be0513d92fc2fe3087030266cd4902fd19144522900920b3db0be1ef05f2f92491b50a55ba5056c91e25851416ff0194411fb3381b63ea05b6a810f56501a17c0051810db,
0x101d5810231bd4821bf0023351841f10375b70212ff09d3d01fd6c503643d11a6fb0274732437311465ec0152281ac1f31854061ca22b1cb94b0009150110e11500004454413392c91ba1861840db0a707407103b1b601014b339149336147363,
0x12145843e944e2121f55670ab12448222474029136d4b718315f41602a5fc41d42003d6064363370641e90333e320e03f01742201456654453030714f0038df00a17f06255d0454190245ff42c7423a148433f2f70a830103b45611d59a16b1b3,
0x13577463b673e38447815e5f73c84880534800b13ea05b70010c73a37f5cc0df5c40ee6a810f4421e447c0771ee10756501a6ca15370404f1ed0ef1eb0a617c0052fa38c4460955c60781811952f913b58a0d470b0441b400d44d1e61b90891b7,
0x11465ec0152281ac1f31854061ca22b1cb94b0009150110004403392c91ba1861840db0a707407103b11d01014926814b26614751552f1e114d3255261a73ed0500081913e70ce3df1f56a507c69d22c41d0314150665f33606034345fb3ff736,
0x100247618673411e18315f41602a5fc41d42003d6064361e90335b70211bd4823e320e03f01742201456654414f0038df00a17f06255d0454190245ff42c7423a148433f30103b1b301d5810232ff09d3d01fd6c503643d11a6fb027473243731,
0x122c3ea05b41d0314150666a810f6034345fb3ff56501a7463b673e38417c0054880a24802081814c47100907081571b600d4520d944a1431b91746da1dc6d21553db0be2fc3081ef05f2f92491b50a55ba5056c91e25851416ff0190ab1241bf,
0x12ff09d3d01fd6c503643d11a6fb0274732437311465ec0152281ac1f31854061ca22b1cb94b0009150110003392c91ba1861840db0a707407103b15301014926814b26614726552f1e114d3255261a751e2520081913e70ce3df1f56a507c69d,
0x15843e944011d1f55670ab1241bf00247a16c7381ae18315f41602a5fc41d42003d6064361e90331bd4823e320e03f01742201456654414f0038df00a17f06255d0454190245ff42c7423a148433f2f70a830103b1b301d5810231f10375b7021,
0x107103b11d01014926814b26614726552f1e114d3255261a751e25200834f3e70ce6a507c41d0316034347463b63ea05b4880536a810f5cc13356501a1ec1073db0be17c0051ef06e1eb0571811955be0511b400d7030261b90891b708d4451b6,
0x144c2c15843e936e2194443d144048c3391532ff09d3d01fd1b301d30103b2f70a85810236c50361f55670ab12474029143d11a6fb0274732437311465ec0152281ac1f31854061ca22b1cb1bd48294b0009150110002c91ba1861840db0a7074,
0x11f21ee1ec1e81ba1b81b41820a707406f1b603b6c50f63004ff58001d1b200d2f74301b708d2fb1f95840466c804a1bf0023030201bd48294b0001b506a1b90de5880b52f927f6cc0b600091444544143c4072c91ba18407406f1531e61b708d,
0x148347744543c41840b4073e23392c91f21e81ba1841820aa0a707406f1fb1071eb0a61f13375c60785c831370b04470d1be44d0af44f4295910cc6d73971b600d2fe3081b33671bf0021bd48294b0000009144854833e23393002fc2f82c91f4,
0x103b1b60a65c60781ea10770b0441f133744d0af5c83135910cc70d1be1b620644f42958518c6d74056c81343001b61ef05f1ed0475ba5056ff0194411532fd1812f927f1b90de1b506a6cc0b65880b51f55671bf0021bd48294b000000914485,
0x148805341c07c5cc1226a40ce3e634f00920b3db0be1f01f61ef06e1eb05718315f41602a5fc41d42003d6064361e90335b70214732437311465ec0154061ca4190245ff42c7423a148433f2281ac22b1cb1f31850005bf3d02c91861840db0a7,
0x142c7423a148433f2281ac22b1cb1f31850002c91ba1861840db0a707403b1fb48c3391fb4411531f556794b00047618673411e48222474029100091448544543c41840b4073e22c91f21e81ba1841820db0aa0a707406f1f64347463b6602031,
0x10263383d14451f606e00407111d1f55670ab12407300647618673411e47a16c7381ae48222474029118315f40a0165f03c61e90335b702143d11a6fb0274732437311465ec0154061ca94b0003e320e03f0174220145665449150114190245ff,
0x11ec1e81bb0db0a706f03e03c03b11d3082ff3973014051b32a32f93961b508e2fd21d6d64295923ba6d41105900af6c804a44e1be44c04444001970c31370a0786fe5055c94f15c70ef5bb0471ec1071f10373d01b61ef06e1eb0575be051703,
0x141d0314051f160343443b0437463b66f903e4880534714655cc0df5b51781ee1071eb0a65c607870b04444d0af5912a23e138d1f55670ab12448222474029100700b53030714f0038df00a0005483eb3d93d53d03393012ca2c928a2291f21f0,
0x174029118315f41602a5fc41d42003d6064361e90335b702143d11a6fb0274732437311465ec0152281ac1f31854061ca22b1cb94b0009150110002c91861840db0a707403b17801014946a14b45b1474ab14d37b3e70ce0090506a507c3ec511,
0x136f5535810f644f3ba06e0040710366c403b5933ee3003331ba1fb17f06255d0454190245ff42c7423a100700b48433f3e320e8df00a1f55670ab12454946403d0082cb00907300603f01742201456654447618673411e47a16c7381ae482224,
0x144c04470a0781474ab5c70a600920b1ea1073db0be1ef05f5ba5056ff0194410465850dd3d511d3ea05b6a810f3d819956501a28b4fa5880b517c0051f13374440261810db5c83137020511ed17a54a0c170d1be5bf1b668f0933382193d1098,
0x15f602c41c07c4100e76a41f76982462c41136a109a4190245ff42c7423a148408b1b721470c05d2cb0091bf00294b00000091444f4413e23393002f62c82c02291bc1ba1b20db0a707103b11d20100400e51e23b00331914a1f03e02a25900af,
0x144f11d1bf0024822247402911bd48229300f1bb33394b0000009148de4413e23393002f62c82c028a2291f11b20db0a707407103b00317a00d1b91091b50d459713658b09545309044704f7110a27050774893b647d37f74743473b3c8602031,
0x112432d1356fb0274732437311465ec0150009148de43c4073e22c82c028a2291f10db0a707407103b00311d07870b0445c70ff44d0aa3e147d6d51c63d40cf6c80595910cc58508d2fe3081b600d2fd1832f91821b90fc1b506d6d7072593085,
0x142c7463b67423a14880a248408b71009070c05d4520d944e0726da1dc6d61832fc3082ff2b93d40382f92491b50a55ba5056c91e25851416ff01944117a1b301d30103b2f70a85810236c50362cb00994b00047618673411e3382833370640ab,
0x10db0a707403b1823193e00ff3d80715c60785be05170b04470302644d1ed44544500901c5134bd14f0033cf2d60008de48347b4574413392c82291f11be1bc1ba0a707407006f03e00317a1f72c41136a507c6a109a41d0314190246034345ff,
0x11240730061bf00203f01742201456654447618673411e47a16c7381ae48222474029148c34d74a1af18315f40a0165f03c65b702132d13533706443d11a6fb0274732437311465ec0152281ac1f31854061ca22b1cb94b000915011000186184,
0x117a1bb0cd1b303c59a05a06e00407111d4560327140a300200e5d106300510e3eb4ab28b0545140823e325614623300901c17c0055134bd18135a3382833d103729300f14f00300700b2c11cd1f03fc3cf2d68df47c17f25f2c91781bd4820ab,
0x10f068d15a4050585eb3820741825ec0154061ca2281ac22b1cb1f31858df00a0005bf2c91861840db0a703b11d00d1b90de1b70cc1b508e5880b55900af44402644c04470205170a0785bf0715c70ff3d94773e147d3d40385ba5056ff019441,
0x100e00520100328451e23b5150fa14a01014922814733d3d01b61eb0573db0be1ef46547003e6f804343a3561bf00233848f94b0009150111e90335b702147324373114600700b4190245ff42c7423a148433f14d37b00901c5134bd14f0033cf,
0x17381ae18315f40a0165f03c640e0185f43c741602a5fc41d42003d60643633848f0710235800c543d11a6fb02747324373114694b00091501168d15a4050585eb3820741825ec0154061ca2281ac22b1cb1f31850002c91861840db0a703b0be,
0x152f0b951c12014601014933614b27b3d01973d92a11ba3ed28b5235891c74440267020515bf11d17f06255d04514d37b41902400901c5ff42c5134bd7423a114f00300700b3cf0f048433f3e320e8df00a1bf00203f01742201456654447a16c,
0x142003d40e01840a01618315f2281ac22b1cb4061ca48e3c348c34d47a16c47618674c14874a1af6064367381ae5f43c773411e5f03c60ab1241bf00294b00091501103f0174220145665441f31850001861840db0a703b11d00e003264005305,
0x128b0545140824451c71462335883ed17c0050090501bb19753030718135a3ec0e03d103729300f14f00300700b2c11cd1f03fc8df47c17f25f2c90be5d235c7170d145917d5800c533848f07418243d11a5b70216fb0274732437311465ec015,
0x148d0a37150320e11500005d04563ea3392280dd0a70c54db41506641102c4070150005fa5f65ec22918618403b0be01944109f6fe5055843551bd2425bb03859b0f73d54774560323d80717140a300200e5be0515d106300510e7030263eb4ab,
0x120848138473f12b07541443b0436f903e40547468d2a03cf0795b508747119672f1291f05090dc0740db11d1f318503f0174220145665445494642cb00903d0089150110e11500003391861840a707103b1782fb22b01b22707e60623274b34d,
0x117f12f30004c54a0c133706436d3a29150110007306fa6df6a868e4072281f21bc18618403b17a4db40703b41513e4110a93003336d31436cf0a01ba31b6c503694b00043d0416fb02747324373110544704f70507747d37f73b19244b157709,
0x14220145665441bd48294b0009150110004523002fe2f62c91ba1b218618417c07406f03b1b63082fd30e00094a4523002fe2f81ba1b41b207406f1970292fd21d2fb1f90006c93023002fe2f82f618201a56410f17c00542004e1831761810db,
0x11276c730d58a0d45821211b400d1b90891b708d40a0345840466c804a1bf00294b00091501103f01742201456654417d02b54b06700044644143e4063de3011bc1ba1b218618418206f03b1be00517f2a91811951b41972f931118324103f017,
0x118218007406f03b1ca00d1b91091b50d41b70cb59712858b1275872576da10b6ce0a96ca1fa41c0c241009e40c22b56013c5541165501640004524464423011be1bc1ba1b218106f03b1c700518145217f0eb4144db54d2544110a94093946cf,
0x12c91861840a703b1be2061b90fc1b70fb59318d58b12758518c6d60756ce0a96c813441804541009e40a15b55c0625540a454e0ec17e0054411be0730061bf0021bd48294b00091501117d02b54b06700044e44643e4063de3011ba1b2186184,
0x100901c5134bd14f0033cf0795b508747119672f1293db09c5c104d47d37f73b1923e71225cd0534893b67473c20054943d70ed5bd09147935773712a3d13d73e30ac5c904b4853a17432098df02e1f05090dc0740db11d1f31850e1150000339,
0x16fb0274732437311056fd25c4752ed73314770115e70507770920870d08b7110a23df3345c50b148138473f12b40547468d2a003f0174220145665445494642cb00903d0089150115d10632290be5fb4025f73da5ed35e68f0936a905b3eb1e9,
0x14141a956014c55c0d35581081821ca1811c73001b617d02b54b06740717a1bb0cd1b303c2ff0e32f721f59a05a6de08606e0040711784560c51bd48207541445309044f05d44b15744704f44310c43f15643b0430730061bf00294b0006f903e,
0x12ca2c82c01b507407206f03b1cb4db4073a241554f41154c00073e73a73036d18618403b1b64db41528241111b4070640007087046fa33718618403b17a00d1b71171b506d1b913059712859318d58f2586da10b6d60756d213e41c0c2418045,
0x107c6a109a41d10b4190756db1286d718d5961095920fc00045244e3012ca2c82c01b907407206f03b1f600d1b90891b708d0005851be1bc1ba1b41b21ed1132c52466a109a6990e74190754110a96d718d6cf12759206d58a0d400044e446301,
0x13d13d77473c274320973f12b5fb40273b1925f73da73712a7331477311055ed35e72f1290dc0740db11d1f318503f0171bf00207300642201494b0002cb00903d0085494645665449150110ab1240e11500001861840a703b1fb1f72c41136a5,
0x13e71223e30ac3df3343db09c3d70ed3cf07914f0035cd0537110a25c904b70d08b5c50b17092085c104d7050775bd09170115e6fd25c6fb0275b50876f903e32d4a38df02e4893b64853a148138447d37f4793574752ed4732434711961f0509,
0x14061ca1811c742004e30004c36d1b61bb0cd1b303c59a05a6de0861bd4821834b106e0040754142c91be0711784560c545309044f05d44704f44310c43f15643b04333828333717a2290be5d10633eb1e940547400901c00549468d2a05134bd,
0x100a1f55670ab38a0003392c92291f20db0a503b12411c68d5164040d22ca5a903c0969140015494d400018703b11d37841d10b4110a940d1fa6db1286cf1276cb25759611758a0fb5860cb1b600d1b91f61b51cb0391c168f2782c11cd17f25f,
0x10185f43c70a71fb18711d4822247402910da0740dd1780e11500003d03393002f62291b51b218418207407103b0be0be5fb4025f73da5ed35e18711d0002291840dd03b1780e05d20e83ed05048e3c31f03d600827a74c14853030714f0038df,
0x16df6da3d93d53d02ff0081850d63d92e52fe1e644e0856cc07d1b726c59206d59108e58906a58212103f0174220145665441bb33394b0009150114400196fe02247618673411e44402670203944c04470a0690a42150ab21c47a16c7381ae40e,
0x103d60643648e3c374c1484892e41f21244440267020390a42150ab21c40e0185f43c70a71fb18711d47a16c7381ae0da0740dd17828b4f38df00a0e11500006df3d53d03392ff2c92291b918418207103b1be47614b45b00700b28b4f30008de,
0x10030008de3eb3e23d53d00080021090101491d114b2661470b85242c514d3255261a70081856db3483e70ce6a507c41d1e03e138d7100903d80d64521366cc07d5961095890de14f0033e320e03f01742201456654491501141602a5fc41d420,
0x10196fe02247618673411e44c04470a0690a42150ab21c47a16c7381ae40e0185f43c70a71fb18711d4822247402910da0740dd1780e11500004073393002c922918407407103b1ca1b252720214801000400e14b45b1474ab14d37b00700b14f,
0x10051810db17f12f54a0c168f0931b301d2f70a83d13715810236c503643d0416fb1df4732437311465ec0151bf0021bd48214f0038df00a1bb33394b0001832413e320e03f01742201456654491501140a0165f03c642003d6064361f2124440,
0x103f01742201456654418324191501118711d0e11500003393002c922918407407103b10d10d51c2515261a70081093d938d3e021e0031c66d40aa5910cc1b600d1b91be6de2fd3d40cf2fe3e96c80595851ed1b50be3ea05b6a810f56501a17c,
0x10db0a507407103b1c911943d3866fa1aa5b61c94722bf0a42150ab38a0e11500004073392281f20db0a61be21a4182270091754071ca0a42150ab21c41602a47a16c40e01840a0163e320e5fc41d7381ae5f43c75f03c60da0740dd1780a71fb,
0x10c073b3c83da1e85f603070404f2fe1e64460951b726c58a0d45821218df00a1bb33394b00091501118711d4400196fe02247618673411e44402670203947a16c7381ae44c04470a0694822247402910003eb3d03393002f62c922b1f31b51b2,
0x11bb33394b00018324191501118711d22910d0e11500004073393002c91840db07407103b1f637f73b3c847c0705f603070404f5c017b4460a04100e76ce1546980c00003db3392ff2c922b1f30db0a507103b1ca17b5c10704100e747d37f698,
0x15810236c50364200bc41613d44001943d3865d003a5c60526fe02240a0560a42155ba4150ab0e95b609b5d20601f21be48e3c348c34d48222447618674c14874a1af74029173411e1bf0020a71fb4220145665441bd48200700b14f0038df00a,
0x12150ab38a5ed35e0e11500002281f20dd0a60710061fd01014b45b1474ab14d37b14944e00920b3db1ca3d40cf2fe3e96c80595851ed1b51c93ea05b6a810f56501a17c0051810db17f12f54a0c122a2fb68f0932271871b301d2f70a83d1371,
0x100094a2282261ba0da0712142150a54580ab1e522a2fb40547422739168d2a01474ab3cf37303d0082cb00900700b47119672f1290e11500009148de5483eb3d02280dd0a607103e00820b4ab3ea45d1463913d108f0094552262fb22b4580a4,
0x135d0dc0740db1f603d0082cb0090a71fb54946403f01742201456654400700b8df00a1bb33394b00018324191501118711d22910d0e11500004073393002c918407407103b21d51944703043d02522a2fb44f3a75ed35e5f73da0dc0740e1150,
0x111e47a16c7381ae0008de3d01f20db0a60b210f4200bc56501a5d003a17c0050a421548c34d1810db17f12f0ab1e574a23254a0c140547460707e6a905b68f09368d2a03eb20b3d108f3cf0b20094552262141f21fd4711965ed35e72f1295eb,
0x137b8df00a0006c93392ff2c922b1f31460db0a507103b0081c91c92f736594b00091501118711d0003eb3d03393002c922b1f31b51b20db0a507407103b1f638d3d80713d40385be02f5ba01f3e01f81f03d60a42151f55670ab38a476186734,
0x11b20db0a507407103b1c91c92fe3e96c805994b00091501118711d4400125f03c60005843393002f62c922b1f31bc1ba1460db0a507103b00820b4301b93661b731700094a2f71ba0741ca01014944e14b45b3d40cf3db1ca00700b14f00314d,
0x11bb33394b00091501118711d0003eb3d03393002c922b1f31b20db0a507407103b00810600517f1061811159150110003001bc1b318618418217c1f61ed1b51f61bf0021bd4821bb33394b00091501118711d0005853eb3d03393002c922b1f3,
0x11fb03f01742201456654400700b14f0038df00a22910d3d107b68f0f555b24f1b31f617d02b54b06740721d1832411bd48294b00091501118711d0e11500003393002c91840db07407103b1c920b5851c91474ab1bd48200700b8df00a2f71ca,
0x11d13d931952428600200e0052383eb1063e010014d37b69e1c40091754200bc41613d40e0bb5d003a5c60525be02f0a421540a0560ab0e95ba4155d206022a2fb48e3c348c34d48222447a16c1f20b222718774c14874a1af7402917381ae0a7,
0x103f01742201456654418711d00700b29300f8df00a0e11500003393002c918407407103b20b0525c713d4822244171c474025e69f1005fd15100055a3e02c92271f30dd0a503b10626417f08c28b05452f0b955218b14601069708314b29b149,
0x13e01060a421500200e0ab1ab00549428b05452f0b94204845b71794732433d70bd3e308a14639103941b0094551f21fd5ff3615f33147311052262140dc0740db1c955b24f17d02b54b06740721d22910d1832411bb33394b0009150110a71fb,
0x16fa04147324343c0367311466c403b5ec01547a16c7381ae40e0185f43c70004073393012291f30db07110d08c17e26455218b40a05640e0bb5ba01f5be02f47618647a16c7341127382905f10e16970835f50924163523d547d3d931969e2b3,
0x13392c92281f20db0a603b15f21a00917541822740710d1f21240a42150ab21c41602a40e01840a0163e320e18315f9150110a71fb03f01742201456654418711d5f03c65f43c75fc41d47a16c7381ae0003393012c92291840db07103b1c91df,
0x14495fe0a744e0726d607500041930122b1f30db0aa07121a1013e22276a109a91501118711d00042341841740f40b4062c918203b20e38643c0365b609b6c403b0e11500004073393012281f30a507117507b68f0f53d00b24071be8df00a000,
0x12a540717541613d40e0bb5c60525be02f0a421540a0560ab0e95ba4155d20601f215f2291c948e3c348222447a16c74c1487402917381ae9150110a71fb03f01742201456654418711d0e11500003393012c91840db07103b21d3a174342c484,
0x100e0054943d70bd5f33143e308a5ff36100700b8df00a0094550004212c92271f318418217c0dd0a503b21f3bd22b0250aa21543c0360a51756c403b5ed35e0004073393012281f30dd0a60711c90d318220e55d04541921a22a2fb2271873d1,
0x156654418711d0e11500003392c918407407103b10608c17e26455218b40a05640e0bb5ba01f5be02f47618647a16c7341127382905f10e16970835f50924163523d547d3d931969e2b33e010655b24f18711d29300f52f0b928b054146391002,
0x10db0aa0a60741c907244f4496d607541804555c0d318221f42048403941b2262fb22b4580a42150ab1ab17d02b5b717954b0674071c94853a14732431f21fd2291787432097311050dc0740db21d30020b00700b8df00a0a71fb03f017422014,
0x123059c4ba1bb3334220145665441bf00294b00091501118711d5f03c65f43c75fc41d47618673411e47a16c7381ae48222474029148c34d74a1af0003393002291840db07407103b20b37143d4543d00b20a421500094a8de47240b4073391f2,
0x103f5d003a5c605270a0697020395be02f5ba01f6fe0222c11cd7311465134bd0a421517f25f5ec01529300f14f00300700b0ab21c40637e3cf2d68df47c41602a40e01840a01636b4b60a71fb1bd4821834b12c910603f0172f71ca7161bf458,
0x10cc6cd0d65900aa3d94776d51c63d40cf6c80595851ed00200e2fe1ec1b50be00510e2271871b301d3d137158102343d0411f136c6fb1df5b609b3352961f21c928b05451408214623317c00544c04444402644001918135a47324300901c714,
0x10a42151f55674071be0ab38a0a71fb1bd4821834b12c910603f0174220145665442f71ca1bb33394b00091501118711d47618673411e47a16c7381ae48222474029122920b0e11500003393001f21840db07407103b0be0de1b820658807d1b7,
0x100800600421f3193e021e3d80d66d40aa6cc07d59108e58906a0008de44d4452ff1b507100800321d08d1b61e65843e92ff09d6c503643d3865b60373d00b21b31f68df02e44c04444402644001917d02b1f03d670a0697020396fe02254b067,
0x10145665441bb33394b00091501118711d0e11500003393001840db07407103b21d0de1b820658807d1b70cc6cd0d65900aa3d94776d51c63d40cf6c80595851ed1b521d28b05400200e29300f8df08000044d4454412ff1be1bc1ba1b2147071,
0x113d44c04444402640e0bb4400195c605270a0697020395be02f6fe0220a421540a0560ab0e95ba4155d20603352961f20be22920b48e3c348222447a16c47618674c1487402917381ae73411e1bf0020a71fb1bd4821834b12c910603f017422,
0x12003d91033e21a73ce01c00821f00510e2fe1ec52720f5233d951c12051731f5140825134bd36b4b814623314f00322a2fb8df0801f119a2271870071591b301d17c0053d137158102318135a43d3862c11cd5b609b17f25f40637e06f383416,
0x14884844233392fd2c82c01f30aa07103b1a72466990e72c411341117b6a109a5c107041944970404f44e08544609559206d58a0d42cb00991501118711d00048447c3392c82c01f31b50aa0a507103b0be4796d24036cd0d66d61a03de3aa3d2,
0x11be1bc1ba1b20dd0a507120b2496c91e22f83084413e92f71ca5851ed1bb3331bd4821bf00200094a3002fe2fc1b41b20740711f71f76a507c2c411341d1e06a109a7100904194494520d944e0726da1dc6d61832cb00991501118711d00048f,
0x12b94770226c91e26ff0190004403392ff2270dd0a507122725e7412245fd1514830693e147d70b0443d40cf44d21f6c805929300f28b05414639100200e0054943d70bd5f33143e308a5ff36100700b8df0280094550005844454413392ff227,
0x10145665445494642cb00903d0081f21fd0a71fb00200e0054943d70bd5f33143e308a5ff36100700b8df0280094552262142291780dc0740db21d1bb33394b00091501118711d0e115000040733930018407407103b2281125f10e17351863d5,
0x13862c11cd5b609b17f25f1bd4821834b147d37f73b1924853a17432094893b67473c229300f28b05414639148e35b0a42157161bf45823059c4ba1bf0025d22173ec1696080f81f55670ab1e547119672f12940547468d3dc2c910603f017422,
0x140547468d3dc2c910603f0174220145665445494642cb00903d00891501118711d0e115000033930018407407103b22929073916c5f509247b0393d94777030263d40cf44520b6c80594402272fe1f72fd1a75851ed1b50be1b301d58102343d,
0x11f55673ec1693d70bd3e308a6080f81463910094558df0280ab1e52262144893b64853a147d37f4711962291787473c27432095ff36173b1925f331472f1290dc0740db21d7161bf45823059c4ba1bb3331bf0020a71fb1bd48294b0001834b1,
0x12c82291f218407403b0be29073916c5f509247b0393d94777030263d40cf44520b6c80594402272fe1f75851ed1b31f62fd1a71b50be17d02b2c112654b06768f0f540722800200e1f21fd48e35b5d221700549428b05429300f00700b0a4215,
0x11f03d61f55670ab38a00033922b1f21b50db0a50711a72437311464721c95ec01540637e41602a40e01840a0165fc41d5f43c75f03c68df02e0da0741f03fc0dd17894b0009150110a71fb03f01742201456654418711d0ab38a0e1150000339,
0x13e31985c10704853a147d37f74342c73b3c870c05d5fe0a75f603070404f44e08544609559206d58a0d400400e00347d28b4f33d40385ba01f47618673411e3e01f829300f00700b0090503ec0e05d20e848e3c374c14853030714f0038df02e,
0x114853030714f0034731aa6fb1191b301d1bb09858102343d3865b60372290be2c91063d00b28df02e1f03d61f55670a42150ab38a0a71fb18711d0e115000033922b1f21840db07407103b1c905e28f1b829117f28d2f36631a566b1a63db09c,
0x11ed1b51a71bf0021bd48294b0001834b103f0174220145665449150113002292c112668f0f517d02b54b0674071be4400196fe02200400e00347d28b4f33d40385ba01f47618673411e3e01f829300f00700b0090503ec0e05d20e848e3c374c,
0x149a7423a10004852271f10db0a51f71b828e05e6631a529117f28d2f33db09c66b1a65c10703e333847d37f74342c73b3c85fe0a75f603070404f44e0724460a06d60756ce0a941804541009e55c0625540a417e00518135a40a0346c8059585,
0x14f33d40385ba01f47618673411e3e01f829300f00700b0090503ec0e05d20e848e3c374c14853030714f0038df02e4851f71f03d61f55670a42150ab38a0a71fb18711d0004063393012271f21b51841820db07103b20b08a3e23375ff42c5c8,
0x10bd17f0ec3d649454f15b3e319840b2a570c05d4160d040e09444e0856d40aa6cc07d59206d59108e58906a91501103f0174220145665443d00b217d02b54b06744402670203947a16c7381ae44c04470a06948222474029100400e00347d28b,
0x111e1bf0021bd48294b0001834b103f0174220145665449150113002291f55670a42150ab38a0a71fb18711d2290be2c91060e11500003391f21840db07407103b1641e444310c6ca1fa7011e740c22b4793575501647373601800055bc0ed5f2,
0x101d4731aa5810236fb11900400e43d38600905000347d28b4f35b60375303073ec0e03d403844001917d02b2c11263d00b229300f14f00300700b5d20e85ba01f6fe02254b06768f0f58df02e48e3c34761864071be3e01f81f03d674c148734,
0x137f47c07073b3c85c009c5f61253da1a56621b828e05e29117f28d2f366b1a63e333870404f44e0724460a06d60756ce0a941804541009e55c0625540a417e00518135a40a0346c80595851ed1b520b7433934851f72262fb22b1c91bb0981b3,
0x147a16c5ba4157402917381ae9150110a71fb03f0175d206042201456654418711d0004062c81f31840db0a503b16421b3ce16d22b4580061fd0dc0740db1642290be0a42150ab38a0a71fb18711d2c91060e11500003391f218407407103b198,
0x11751834b103f0179150117161bf45842d6e02ff5d206042201456654418711d0e11500003393012c82281f31840a507103b1e00904520d97111e06da10b00048f48842341d3393011f30711c937e41613d40e0bb5c60525be02f40a056482224,
0x10da0740dd1782281e00e11500003393012c81f31840a507103b1f70740dd1290db14872e19674d3c34701e548f0e90e11500005d34040ab1e407244f4496d607541827d41d1c94893b64853a17473c27432090dc0740db1640ab0e948e35b407,
0x111e1f55670a42150ab38a0003393012281f21be1bc0db0a607406f1061f70a42150ab1e45d20601f219830022940547468d3dc2c910603d0082cb0099150110a71fb54946403f01742201456654418711d00033918407407103b10d10d406164,
0x15ec2271f20a500619803440b32e6c804a1ba3834580d145603244c04444402644001943d30c3d00b27160c671403f70a0697020396fe0226c51ba8df02e48e3c348c34d48222447a16c4761864071be1f03d674c14874a1af7402917381ae734,
0x118407403b1a60b952e1c014601000200e1495480090503cf32000700b53030714f0030008de3ed3eb3e23da14c14a00417f05e29117f28f1b828d38b66b1a66631a565b3a60003e23da3d229228a0051e04ab3ea45d1463913d108f009455000,
0x100300700b2cb0090a42150ab38a1834b103f0174220145665445ed35e5ef3c55f73da0dc0740db1062290be06e00407110d0730061bd4820a71fb1bf00294b00091501118711d2c112668f0f517d02b54b0670e11500008de4063393012c81f2,
0x130d6d60756ce0a96c639441804541009e40825414b43e14d43f55c0625540a454c0eb28b4f317e0053d40dd3ea0cd18135a1ba1ed40a0341b303c1b51cb6c804a58404659a05a44703043f0d54404d24564be22a2fb44f3a722719829300f14f,
0x10ab38a5f73da0dc0740db1062290be06e00407110d0730061bd4820a71fb1bf00294b00091501118711d0e11500004063393012c81f218407403b1b80101492681470b852f1e10081393ed17f0051e03e31673db1b43d32e859318d58b127583,
0x11cd2cb00917f25f4061b81834b103f01742201456654491501118711d0e11500008de3393012c81f218407403b1261ed1b303c1b51cb58404659a05a4470304404d24564be22a2fb44f3a72270281bb0818de1a62c112668f0f52cb0090a4215,
0x10f658404659a05a44703043d0254404d24564be22a2fb44f3a751812e22719814623300700b0a42150ab38a5ed35e5f73da0dc0740db1062290be06e00407110d0730061bd4820a71fb1bf00294b0006c403b17c0051810db54a0c168f2782c1,
0x10740db1062cb0091bf0021bd48206e00407110d07300694b0000a42150ab38a0a71fb1834b103f01742201456654491501118711d2290be0e11500003393012c81f218407403b1a64ab0090e63d10983d40dd3ea0cd1ba1ed1b303c1b51cb581,
0x118711d0005fa5f65ec33933722b18403b1b80226ff01947618644138373411e0003391be1bc1ba0db0a506f1261ed1b303c1b51cb58404659a05a4470304404d24564be22a2fb44f3a72270281bb0818de1262c11cd17f25f4061b85f73da0dc,
0x140273b1925f73da7311055ed35e0dc0740db1261bb3333011a62290be1bf0021bd48206e00407110d07300694b0009150110a42150ab38a0a71fb18711d0e11500003392c81f218407403b17a17a70940f70540c6fb11944b10a44703043d025,
0x11a622474025e4830695fd04070b04400044c33922b0dd0a515f16c73829047b0395f501e70302600044433922b0dd0a512415f2291240a42150ab38a0003392c91f20db0a603b0be16d0061983cf21b2262fb22b1b833604c36d1b673f12b5fb,
0x15f73da7311055ed35e5eb35d0dc0740db0be5134bd14f00300700b8df00a2c817a0a42150ab38a03d0082cb0091bf0020a71fb54946403f0174220145665441bd48206e00407110d07300694b00091501118711d0e11500003391f218407403b,
0x11fb18711d0e11500003392c81840db07403b17a32e3d032f44c15f45832d3ec13900901c3cf0f068d15a4051f11ba44544412440a03430004c6c804a3371b843d02543b0424404d24564be22a2fb36d1b622719822917873f12b5fb40273b192,
0x13c348c34d48222447a16c4761865ba4151ba12640616474c14874a1af7402917381ae73411e1bf0021bd48206e00407110d07300694b0000a42150ab1e440547468d3dc03f0175494642cb00903d0089150115d20601f21a64220145665440a7,
0x102800094a4413392271bc1ba0dd0a506f1641467302435ec0154723f72283863ea0cd43c3713d40dd59a05a3d032f5840464580d145603244c0444440264400197160c671403f5d003a5c605270a0697020395be02f6fe02240a0565b609b48e,
0x116c44d0af47b03959108e7030261b41ed4453225840461bf00200200e0051e03e308a5ff3613db1255f73da3d317e5ef3c528b05429300f1b303c59a05a45603271403f48c34d74a23260707e3eb4ab1463913d108f5ed35e00945500700b8df,
0x100200e60707e0051e03eb4ab28b05429300f00700b3e308a3db1253d317e1463913d108f0094558df0281bf0025ed35e5ef3c55f73da5ff36100094a3392271bc1ba0dd0a506f1b81515fc25e3e13197412243d80924830695f429070b044739,
0x11ba0dd0a506f0e100d1b90de1b70cc1b508e5880b55900af44402644c04470203970a06947a16c48222473829074025e5f50925fd1513d94773e147d3d40e15f01127351864770226ff0194411641b303c59a05a45603271403f48c34d74a232,
0x118711d0e11500003392c818407403b16403f71503248c34d45705a74a23259b0cd60707e3eb4ab1463913d108f0094555ed35e00700b8df0810003392271bb0dd0a506f1253224441244404d24564be22a2fb2271b80e115000094a3392281bc,
0x143d02540a5064404d222a2fb2271253003338df0811ba0e12291785ed35e0dc0740db17a0a42150ab1e45b50ab40547468d3dc03d0082cb0090a71fb54946403f0171bd48206e00407110d07300694b0009150115d20601f21a6422014566544,
0x10171bd48206e00407110d07300694b0009150115d20601f21a642201456654418711d0e11500003391840db0a507403b17a0f66c403b58009840620c3d038d4160d03e02a23d81993d40dd6d41105900af40e3f45880b558404644c15f444124,
0x10464580d145603241613d44c04444402640e0bb4400197160c671403f5d003a5c605270a0697020395be02f0ab1116fe02240a05648e3c348c34d48222447a16c4761865ba4151ba12674c14874a1af7402917381ae73411e1bf0020a71fb03f,
0x100254946403f0174220145665441bd48206e00407110d07300694b00091501118711d5134bd14f0038df00a2c81640e11500003391840a507403b1260155ed1462283867302435b609b4723f74062a543c32e3ea0cd3d40dd3d032f59a05a584,
0x113945932e00901c3d038d3cf0f03e02a23d819968d15a40a0343d40dd5900af5880b54051f16c804a58404644c15f44412443d02543b0424404d24564be22a2fb2271253003331ba0e12291785ed35e5eb35d0dc0740db17a03d0082cb0091bf,
0x159c2d23ce2a043a1bb4580d168c11c6f80e47164734041e43362990aa2150a51268df00a2c81645d20601f21a606e00407110d2cb0090730061bf0020a71fb5494644220145665441bd48294b00091501118711d00033918407403b0e132d3ec,
0x16084374443d16fe0225ba01f47618673411e5be02f70203947a16c7381ae70a06948222474029144048c1f55670ab0e95d20e848e3c374c1483390e194b00091501118711d0e11500002281f21840db0a507403b10d1d61ba4e43ed32057e1c5,
0x12f71ca1bb35343d0255ed14645804944c04045601b73024322a2fb4722bf2271de5b60374062a541610240e0b340a05c3d038d1b52d833631a3d80713d40388df02e3e01f81f03d60730061bf00203f0174220145665441bd4825fc41d606436,
0x118674c14874a1af7402915fc41d7381ae5f43c773411e5f03c691501103f01742201456654418711d3390e10001840db0a507403b12312333529600033833233032c1f30aa1261ed5843e91b301d2ff09d30103b5810236c503607000406f445,
0x10156fa3a35b60374062a541602a40e01840a0163d038d33631a3d80713d40388df02e22810d3e01f81f03d61f31261f556732d13f33316a3311a20ab0e95d20e871403f70a0697020395be02f5ba01f6fe02248e3c348c34d48222447a16c476,
0x13b67473c21f55670ab38a32d13f0008de71552a4163d133830122b1f21e80dd0a506f17a0101492e614726700052b14e14c14a1641cd17f2d99150110002c118618418203e15f00b0061988df0280005ec2271f20a510d2437311464720735ec,
0x11840dd0a506f03e1a61880081913e72be3e324d3df40e71114570d0a17091cc5cc0df5c80995c40ee3ea1a41ee1073344101f12831ed0ef1eb0a63371025c605270a06948222474025e5fd04044d1106d50d048138473f12b4853a1743209489,
0x15c01581ec1073344101f12833370b31ef06e1eb0577020395be02f47a16c7382905f501e4450b66cd09440f20c41617a47d37f73b1924893b67473c21f55670ab38a00700b29300f32d13f0009148de71552a40b4063d13383012c822b1f21e8,
0x11f55670ab38a00700b14f00332d13f0008de7154163d033830122b1f21e814c14a0dd0a506f00817a05e28d2f22912f428f38e6631a566f30600400e0031c028b05452f0b914648b0091883e72be3db1fc7111457050705cc1333d81bc3ea1a4,
0x11f21e818414c14a0dd0a506f03e0081a500e0052020032865261b25251d13e324d14801070d0a11474ab5c80993e03003ea1a41ee1073344101f12831ed0ef1eb0a63371025c605270a06948222474025e5fd04044d1106d50d04853a1743209,
0x15cc1333d81bc3ea1a41ec1073344101f12833370b31ef06e1eb0577020395be02f47a16c7382905f501e4450b66cd09440f20c41617a4893b67473c21f55670ab38a00700b32d13f3d11a652b16414f0030009148de71540b4063383012c822b,
0x11834b103f01742201456654407300694b0002cb00991501118711d0e11500008de4413012c81f21ba1840a507403b1cd1ec1f10ff3353005c605270a0690008de4833e036a2fe2c82261ba1840a51c546a28b1713e72be1480107111451474ab,
0x16c50f618135a59b03c58001d40a0341b21ed6c804a5840461bf0021bd4823390e14752ed7331470ab38a36b4b843d02553030714f0036e02ff1b51cb44f3a706e00407145844703022a2fb22710d5ed35e2291785f73da0dc0740db1232c115f,
0x144c0405fc25e7412244831c53e12c63d91033d22005243db51c12051731f14601014911f2ff2fe5140e53ed0500081a53d11a652b16432d13f1e906b14b43e14d43f71403f5d003a17e00548c34d17d02b74a23254b06760701b40703b45705a,
0x12291780dc0740db1230e11500008de40a3012fe2c81f21ba18417c0a507403b1a617f14b45b3ec13900700b0008de3eb3e23da3d514c0080041a54103351bc3370b31f13ae70203947a16c7382905f501e4450b66cd09440f20c4160d06d4110,
0x11f55670ab38a36b4b84430bf5f33144470305f73da4530616033c106e00407145807300694b0001834b103f01742201456654491501118711d14f00329300f6fe0221ed0471ef05f5ba01f4761867341125f10124411cd22a2fb22710d5ed35e,
0x174a2323db1fc70d0a16fd18e60701b7050705c80c75b813245705a28b4f35c01581ea10759b03c3d41a31e94411b21c714d4c13341ec1800051f131a17f0ec33705c54f15b1bf0021bd4823390e14752ed73314747d37f73b1924853a1743209,
0x10dc0740db12307300694b0002c115f1834b191501103f01742201456654418711d4411cd0e11500008de4063d13012c81f21ba1840a507403b1a501014b36e1491635162001470b85190e60081a53ea1a471403f0051e048c34d3e324d3d339b,
0x11500008de3d13012c81f21ba1840a507403b1c51276ce0a958a0fb41009e1b62065540a458518c17e0056c813418135a40a1a62ff09d17d02b6c51ba54b0671bf0021bd4821b93314470305f73da06e00407145822a2fb22710d5ed35e229178,
0x138a1b933143d0251b51cb44f3a706e0040714584470305f73da2c115f1834b103f01742201456654407300694b0002cb00991501118711d1ed0471ef05f5ba01f4761867341125f10124411cd22a2fb22710d5ed35e2291780dc0740db1230e1,
0x12fb22710d5ed35e2291780dc0740db1233d11c50e11500008de40a3012c81f21ba18417c0a507403b1a50736fa0645b603733631a1f01071eb31d1b600d1e91f31b301d5810f66c403b4061a51bf0021bd4823390e14732437311051f55670ab,
0x14823390e10ab38a44f3a736b4b84430bf5f33144470305f73da4530616033c106e00407145807300694b0002c115f1834b191501103f01700700b29300f53030714f0036e02ff42201456654418711d6fe0224761867341125f10124411cd22a,
0x14fb4163523d80d64443b81474ab69e51e6cc2ba3ea0e358826d2c603540e2cb6de2bc1b21c714d4c12c517355223c3351a34202df0090501800053d52b93ec2fe1f131a2c32f617f0ec2fe1a633705c6c903469322a54f15b2cb0091bf0021bd,
0x122a2fb22710d5ed35e2291780dc0740db12307300694b0002c115f1834b191501103f01742201456654418711d4411cd0e11500008de3012c81f21ba18417c0a507403b1a605e2915e128f20a28d26100400e14a4190033193e021e6d440428b,
0x11834b103f0174220145665442cb00991501118711d00700b0e11500008de3012c81f21ba1840a507403b1a51276ce0a958a0fb41009e1b62065540a458518c17e0056c813418135a40a1a51bf0021bd4821b93314470305f73da06e004071458,
0x11ef05f1ed0475ba01f4761867341125f10124411cd1bf0021bd4823390e11f55670ab38a1b933143d0254430bf5f33144470305f73da4530616033c106e00407145822a2fb22710d5ed35e2291780dc0740db12307300694b00068f2782c115f,
0x13eb4ab4202b00090e633631a3d403841d10b4110a940d1fa1f01076db1286cf1276cb2571eb31d59611758a0fb5860cb1e91f31b62061b301d58518c5810f66c81340391c16c403b51812e40a15b40606714623354e0ba54a02b17c1a63d11c5,
0x100694b00000091440b4063372c822b1b51840dd0a507403e1c50464400125851ed5f01121b519573518618000547702217f0ec6ff05c54f15b1bf00294b0009150111b31f618711d00040a33730022b1bc1ba18418217c0dd0a506f03b1a6378,
0x11b673f12b73b19273110518711d2291780dc0740db1230e11500008de4062c81f21ba1840a507403b1cd20c40e0b341610270203970a06947a16c48222473829074025e5f501e5fd0404450b544d35458906a43f0d55ef3c506e004071458073,
0x12ed73314747d37f4853a17432091f55670ab38a1b93314430bf5f33144530616033c12c115f1834b100700b14f00329300f2f931106e00407145822a2fb22710d5ed35e07300603f01742201456654433604c3011a51bd48294b00091501136d,
0x100d5851ed1b51c53e30ac1f01071ef0991ed19d1eb1325c90a15c10705b918e70c1bd70411b6fc40952b16441804541009e40825414b43e14d43f55c0625540a454c0eb17e00518135a40a1a61e91f31b31f617d02b54b0671bf0023390e1475,
0x18de58544e44643e43c3d53d12ff1ba07406f00819d47d3e00ff28b4f35c60523d403800200e4822245ba01f00918874025e0054944761863e71dd5fd0403d73467341126db12844d0af6cb2575f10125961175910cc5860cb4410462fe1971b6,
0x144e4413002f822b1f21e81ba1470dd0a50741a651828d34265c0d765830400200e0051e03e31a03db1543d32fa6d718d6cf1276c730d59206d58a0d45821211b41ed1b301d5810f66c409d0730061bf0021bd48200700b29300f28b4f300094a,
0x13703d94776d51c66df0e300200e3eb4ab00510e3d119d0090e628b4f33d40cf2fe1826c804a5840463030201f55670ab38a43d0255ed35e43f0d55ef3c54470305f73da06e0040714580730062f71ca00700b29300f51408251812e00094a8de,
0x15c01582cb00991501118711d1f55670ab38a00048447c3372c82c01f21f01ee1ec1e80a503b1c606e1ee1075be02f1ed0ef1eb0a647a16c5c60521f10637382904822245d003a5f501e74025e48c34d4450b65fd04074a2326cd0d644d110607,
0x12fb22710d5ed35e2291780dc0740db12307300694b00068f2782c115f1834b103f0174220145665442cb00991501118711d0e11500008de2c81f21ba1840a507403b1131136a109a2c52464191bd6990e770d0a141111b5c80c77050701ea107,
0x112e5140821462331e903317c0055b70731810db6fa06454a0c117f25f4061cd33604c2f93113011a529300f00700b1bf0021bd48247324347d37f36d1b673f12b73b1927311054853a174320944f3a71b933143f0d55ef3c506e00407145822a,
0x100d1b70cc1b303c1b53545900af59a05a44c04045601b5fc25e60623274122474b34d48305248d03a5c70ff5d10633e147d3eb4ab00200e0090e628b4f300510e3d40383d10371f01c61ef05f1ed0475ba01f4761867341125f10124411a6518,
0x11f55670ab38a43d02506e00407145822a2fb22710d5ed35e2291780dc0740db12307300694b0002c115f1834b191501103f01742201456654418711d1f102e3350ea3d01590060808de1130e11500004412c81f21ba1b418417c0a507403b1a5,
0x11cd0991ee1585c90a15c107070c1bd70411b33641032d13f1e906b71403f5d003a48c34d74a23241804541009e60701b55c0625540a445705a17e00559b03c18135a1b21ed40a2d05840461bf0021bd4823390e147d37f73b1924853a1743209,
0x18df44033830122b1f21bc1ba1b81b40dd0a506f1f131d1ea1071b600d1e91f31bf0021f55670ab38a1ed0471ef05f00094a5bb3381f21f01bc1ba1b81b41b21de41032d13f1e906b71403f5d003a1f102e3350ea0008df48d3383361f20dd0a5,
0x10002c115f1834b191501103f01742201456654418711d8de1130e11500003012c81f21ba1840a507403b1f734d48d1cd74a23233705c60701b40b13445705a6c918c59b03c58414e1b21de5ba01f6fe0224761867341125f10121f102e00094a,
0x12c81f21ba1840a507403b1a503b6c50f640606758001d54a02b1b21ed17c1a55840464401f11b51cb2cb0091bf0021bd4823390e144f3a71b933143d0254470305f73da06e00407145822a2fb22710d5ed35e2291780dc0740db12307300694b,
0x11ca3030201bd4823390e147324347d37f36d1b673f12b73b1927311054853a17432091f55670ab38a06e00407145822a2fb22710d5ed35e2291780dc0740db12307300694b0002c115f1834b191501103f01742201456654418711d0e1150000,
0x11ef1621eb12d1e912c3003331f55670ab38a00094a3381f21bb0a507411306754a02b40706417c1f66fb0731b21f35b60331e81c61ef05f1ed0475ba01f4761867341125f101244104a6c918233604c2f93113011f71f102e2ff1498de1132f7,
0x140b4063383353012c922b1f21f01e81821810dd0a506f03b1c704555c06241925a17e0051b41ed1811c71bf0021bd4822f71ca94b00091501118711d00058545244e4464423012c91ba1b218418217c07406f03b1c64ca33631a1f01071ed0f9,
0x11fc3e23443da44e6a030b14801041820e1474ab41617a14b45b14d37b0093cc6fe34a3d406f40e2cb6921c255d26b55223c54f05547d37f73b1924853a17432091f55670ab38a00700b14f0038df00a6fb39a3d107b68f0f53ea1a4000715423,
0x11003d808369e1c469618b4160d040e0946d41106cc0b644c04044401e5fc25e5f429074122473916c48305247b02f5c70a65bf05700700b8df00a00055a5523da3012c922b1eb1460dd0a506f03b0081cb0991ee1585c90a15c107070c24d704,
0x119200055a5523eb3d03353012c922b1f21f01ee1e80dd0a506f03b0081fd00e0032860052855251d15181630003e13d41490080061f701014944e14b45b00700b14f00314d37b0008de3da3d51460081f120151e23b00400e14a1f00033193e0,
0x110069e1c44160d06d411044c0405fc25e3e72be7412243d74707111454830527011e75cc1335c70ef5bc0fe1ec1071eb1cb1474ab14d37b47935773712a4893b67473c200700b14f0038df00a3db1fc7050705c01581f55670ab38a47d37f73b,
0x114726514d1cf14b0fa14911f51e2525140e50081fd3db1fc7050705c015847d37f73b1921f55670ab38a14f0038df00a00055a5523eb3d03353012c922b1f21f01ee1e80dd0a506f03b1cb3a800400e51a1ee00337914a0101491f73d51f13e0,
0x194b00091501118711d1f131a3390e10ab38a0e11500004414063363011f21841820a507403b1ee3ab00400e52a21000337914a0101491ee1474ab14d37b00700b14f0030008de3eb3e63d93d000817146a28b1710008de3e63d91490081ee010,
0x155b24f17d02b3d107b54b06768f0f54220145665444893b67473c244f3a74430bf5f33144470305f73da4530616033c114f0038df00a2c81a51bb11358404640a0346c804a06e00407145822a2fb22710d5ed35e2291780dc0740db123073006,
0x114b0fa52a1885140e50081713d808369618b40e0946cc0b644401e5f42903e72be73916c71114547b02f5cc0df5bf06e1ee1cb55308c17e0051811c73ea1a433441032d13f1e906b71403f5d003a48c34d74a23260701b45705a59b03c1b21c6,
0x11b41ed1e91f37382901b301d5f501e5810f64451536c403b1bf0021bd4824893b67473c21f556743d0255ed35e1bb11358404606e00407145807300694b0001f131a0ab38a0009144414073383363012c922b1f21840dd0a507418816414d1cf,
0x100a2c81a51bb1133390e158404640a0346c804a06e00407145822a2fb22710d5ed35e2291780dc0740db12307300694b00091501118711d0e11500004413363011f21840a507403b18b52433521832d4921ec1071ef06e1eb0575be02f47a16c,
0x134d74a23260701b45705a59b03c1b21ed1b506d59318d28b4f36d60753d406f4180456921c255c0d354f0483d107b1821ee68f0f54071881f131a1bf0021bd48247d37f73b1924853a17432091f55670ab38a44f3a700700b14f00329300f8df,
0x10734060f55b603768e07b0004723d13372c91f10a503b18824d70d0a13e21095c80990030d71ee15865d5185c107028d13a7041fc1480103da1f114b45b1474ab14d37b0093cc6fe34a3ea1a46fb39a33441032d13f1e906b71403f5d003a48c,
0x100e0032860052023e01005261b25251d169e1c414801041617a00700b14f00314d37b8df00a00071555a3e23d03383012c922b1f21e814a1460dd0a506f03b00809a1bd70d0a141809a5c80ac6a01010004843e33372c91f10a503b0f50646fb,
0x17311053e30f54853a17432093e71c433618b2c81a51bb1133390e194b00091501118711d4893b67473c20dc0740db1230e11500004413011f21f118418217c0a507403b07c24e71114541c07c5cc1226a40ce0004883e73372c91f10a503b1c4,
0x15f73da4530616033c100700b58404606e0040714587144124202b00ab38a22a2fb22710d5ed35e22917807300600901c3cf0f068d15a40542e54946447119672f12903f0174220145665445134bd14f0038df00a1e90335b719a3d1188473243,
0x10e194b00091501118711d0e11500004414213e63d01f21f118417d0a507403b00809a00e00530500324828b17251c1ef14a09a3d91711474ab3ea0635d003a48c34d74a23260701b45705a59b03c1b21c655b24f44f3a74430bf5f3314447030,
0x118711d0e11500004413011f21f11840a507403b0ce02f47a16c5bf0717382903d91715f501e3ea05b4451536a810f40606756501a54a02b43d02506e00407145822a2fb22710d5ed35e2291780dc0740db1230730068df00a2c81a51bb113339,
0x14732437311054853a17432094893b67473c244f3a700700b29300f5134bd14f0038df00a2c81a51bb1133390e158404640a0346c804a06e0040714584202b033618b0ab38a22a2fb22710d5ed35e2291780dc0740db12307300694b000915011,
0x160701b45705a59b03c1b21ed1b506d59318d14b45b28b4f36d60753d406f4180456921c255c0d354f04818207c17d09a3e71c43e30f53d118814d37b00901c3cf0f068d15a40542e1bf00254946403f0174220145665441bd48247119672f129,
0x14824732437311051f55670ab38a43d0255ed35e43f0d55ef3c51bb11358404606e00407145807300694b0000009144414073383373012c922b1f21f01840dd0a507407c51828d13a65c0d71480100021091474ab3ea0635d003a48c34d74a232,
0x109e55c0625540a41f55670ab38a00048447c3371f21f01e817f0a503b09a0525c70ef4822241ec10774025e1ef06e5fd0405be02f1eb5ef44d35447a16c1b41ed7382901e90331b301d5f501e5b70735810f64451536fa0646c403b1bf0021bd,
0x107145807300617d02b54b06740707c1f10ce33618b2c81a51bb11394b00022a2fb22710d5ed35e2291780dc0740db1233390e191501118711d0e11500004413011f21841820a507403b10f0991ee1585c90a15c107070c1bd70411b418045410,
0x107403b0670df1ee1585cd1455c107071024e70411b41c0c241009e56013c55411618000517f09a1e94c81b21c647d37f73b1924853a17432094893b67473c21f55670ab38a44f3a74430bf5f33144470305f73da4530616033c158404606e004,
0x11f10ce33618b5840461bf0021bd48248138473f12b4853a17432094893b67473c21f55670ab38a44f3a706e00407145822a2fb22710d5ed35e2291780dc0740db1230730061bb1133390e194b00091501118711d0e11500004413011f21840a5,
0x122710d5ed35e2291780dc0740db1230e11500003011f21f11840a507403b0454c81e81071b21ed1ed1331eb0c71b506d1ef0ee5cd1455c90a159318d5c51cc71024e70c1bd6d607570828241c0c24180454141a956014c55c0d355810818210f,
0x14732437311054853a17432090ab38a1b93314430bf5f33144470305f73da4530616033c106e00407145807300600700b5134bd14f0038df00a2c81a51bb1133390e194b00091501118711d6fe0225ba01f4761867341125f101244106722a2fb,
0x16cf1276cb25714b45b14d37b59611758a0fb5860cb00901c1b62063cf0f058518c1e903368d15a6c813471441228b4f35b719a40542e40a05c4202b03d40383e30f53d118833631a1bf00254946403f0174220145665441bd48247119672f129,
0x132d46d1bf00294b00091501118711d1f55670006ff4403383363012c91eb1bc1ba1b80dd0aa0a506f03b07c26452f0b900200e1461f100549418314c17f0a43db0c03d71525610c255509e6990e769516f41d10b4110a940d1fa41617a6db128,
0x107403b07c0da32f4c73354411b21f332d3621e81071eb07c94b00091501118711d1f55670ab38a3311a233316a0006ff4403383363012c91f21f01ee1ec1bc1ba1b80dd0a506f03b09a13440a22a6c918c6920f25842063d41a31b731d334471,
0x113440a05c33609a1f10451ef05f1ed0475ba01f6fe0224761867341125f10124410671bd4821b933106e00407145822a2fb22710d5ed35e2291780dc0740db1230730062c81a51bb1133390e194b00091501118711d0e11500003011f21840a5,
0x106f0671543da1f16cf1273d40cf58a0d42fe1821b41ed1471a66c804a5840461bf0023030201bd4824470305f73da06e0040714580730062f71ca00094a8de44e4413002f822b1f21e81ba1b20dd0a50740080451de1b50a51b314e58518c6c8,
0x10e11bd48294b00091501118711d1f55670ab38a0e11500001f21f11840a507403b09a0292fd1832fb2806d718d6cf12759206d58a0d42ff2b91b41ed6c918c0730061bf0023030201bd4822f71ca00094a58544e4464403d53002f81ba1b2074,
0x13da4530616033c100700b29300f5134bd14f0038df00a33604c36d1b673f12b73b1927311051e91f31b33672f931103f01742201456654406e00407145822a2fb22710d5ed35e2291780dc0740db12307300618324130107c2c81a51bb113339,
0x134644d0af6cb2575910cc5860cb2fe1971b62061b50a558506728b4f33d40385ba01f4761867341125f101244104500901c3cf0f068d15a40542e3e30f51bf00254946447119672f1294853a174320944f3a71b93314430bf5f33144470305f7,
0x12fe1821b41ed0080451471a66c804a5840461bf0023030201bd48243f0d55ef3c506e0040714580730062f71ca14f00300094a8de44e4413002f822b1f21e81ba1b20dd0a507409e0ff5c60523e147d48222400200e74025e0054945fd0403d7,
0x144f3a722710d1f55670ab38a07300603f0174220145665441bd48294b00091501118711d3390e15ed35e5ef3c52291780dc0740db1230e11500001f21840a507403b04501014d36f14b36e5162001491633d32fa5190e66c730d3d40cf582121,
0x11500001840a507403b07c22474025e4830525fd0405c70a644d3541ea1071b41de1ef05f1ed0475ba01f4761867341125f101244109e1f109a1e91f31b33672f931118324130107c8df00a2c81a51bb11306e00443f0d51b933107145822a2fb,
0x138a0aa2150a507c2cb00907300630302094b0009150110a71fb54946442201456654418711d0e115000018407403b0451046f80e45b40fd3360da4044de33529633329533129432f29332d4b51f204547119672f1290dc0740db1233390e10e1,
0x110a43d02543b0424893b64752ed4732436081b022a3bd2291787473c26033c15ff3615fb4027331477311055ed35e5eb35d3ed32000837314f00300700b0dc0748df00a0db1482c83dc3ce2a074d3c368c11c48f0e94041e45d20603362991f2,
0x125068e0c13d50f254b52b17f0ec17d0ba69322a54f15b40b19b5bb1114761867341125f101244115344401e5f429073916c47b1df40e46c1bb3996fa06406e00441c2ab40827340617907143d5cc49b5b82d45b61ab45804945306144f0a744b,
0x135e0dc0740db14874d3c348f0c67170d13382d122b4b245917d0740451bf00294b00091501142201456654418711d0e115000043b1f21840a503b07c0051833df1813de54c4216912b23d32c35161d014801014743914d29a14b23a3d0093518,
0x11bb2b857e07640441443b07c2cb0095494641f54a645917d0740451bf00294b00091501142201456654418711d0e11500001f21840a503b0be48f3390be94b0009150110a71fb18711d0740450002c91f21840db03b09a2fb22710d2291785ed,
0x11f30dd0a507509a0c67170d148e3c333848f74c14800094a4580db0a507507c1071ed36b1eb4cc1ef3d51e94cb3390d11f10e07160c65d20e848e3c374c1b060904922a3565eb35d0dc0740db09a3ed3208df00a2c83dc3ce2a01bc4e468c11c,
0x10db07c33529633329533129432f29332d4b51f20be2cb00954946445917d0740451bf00294b00091501142201456654418711d0e11500001840a503b0c131203942b2262fb3cf21b22b4b243a4143384de47119672f1290e1150000458404228,
0x12991f238a0aa2150a50c145917d0740454220145665440a71fb1bf00294b00091501118711d0e115000018403b07c3c348f0c674c1b07170d16090493380da22a21b3370e43ce2a06f910468c11c5b40fd40409a47119622917872f1290dc074,
0x191500c03b0140e11500008de3392c828a22a2281f21841470db0112a068c11c3cf37354941f40444400940803e4178df1eb18407c2cb00991501118711d00003b0140496081b022a3bd0dc0740db48f74d3c33390d148f0e97164735d2060336,
0x10008de40b2c803e00807c00703f16542003d03945340e01840a01603b0140006075f55f122918618403c04505e28f3cf28d3ce2913d02c014a17c0051831761810db17f12f54a16e03e00703941b4071be2262fb0a71ac29300f03d008187001,
0x122904518700103d00891500c8df02e1f03d61f55670ab38a6064365f43c75f03c60e11500003392c81f21840db0a50740be52b54f18a54a16e03e07c91500c0008de40b4062c800809a4382c70e22c50f169206803800703d00891500c03b014,
0x11bf0021bd48294b4a828b4f31461f014b45b00700b0090503ec0e05d20e848e3c374c14853030714f0034400196fe0220a70214072bf4731aa6fb11943d3865b60373d038d3d80715be02f47a16c7381ae3e01f83d40385ba01f47618673411e,
0x100922904518700103d00891500c8df02e1f03d61f55670ab38a6064365f43c75f03c60e115003b0140003391f21840db0a50740c11ed1b301d1b51a75813ac5840591bb3d30700046c903406f10630004c33705c40b09a36d4b922a011073006,
0x11aa6fb11943d38644c0444440264400190730061bf0021bd48294b4a86fe02270203970a0694822247402915b60373d038d3d80715be02f47a16c7381ae3e01f83d40385ba01f47618673411e68d2a03cf3203ec0e05d20e848e3c374c1482cb,
0x13ad6d50d040f4784172ea40a0346c80595851ed1bb0981b301d1b51a75810232ff09d2f70a80700046c51ba06f10630004c36d4b922a2fb33725522741b03800703f2c82c70e22c51802c33922c11f46920f269e2b32c80be4072bf0a7021473,
0x10b340a05c3360da3390c118700103d00891500c71403f7020396fe0223354b43334b33314a532f4a432d4a38df02e48c34d47a16c4761861f03d674a1af7381ae73411e1f55670ab38a03b0140001f21840db0a50740be0cc1b600d5900aa1b9,
0x13fc1834b103800718700103f3e503d0d241d03141902441102c4070159150134052402282fb0ab38a5eb35d5f73da5ff3616033c122710d5ed35e0dc0740db0be0e115003b0140003392c822a1f21840a50740c100703f1650393954200c940e,
0x15ed35e5f73da5ff36107300694b0b703b01400033922b1840dd0a50740c24ab3ea0633d124b5d003a1ba45948c34d06f48774a23240b09a60703d00901c42102d5134bd14623356501a3cf2d614f00300700b17c0058df02e18150a17f4e91f0,
0x10130005853d53392c92291f11bc1ba18418217e17c0dd0a507103e0390080ce00703f16503939518700103d00840a03442004e91500c3003338df0816c804a6de0861ba4f440e32c06e00444f0a74470304441244404d24564be43d025071458,
0x10080e101d5810231b21ed43d0411b506d6fb0735930855b651244f05d52f0b951408270d0a11461f15c80ac3db0c03e218969915c4170b455411655b24f1800054732437311054853a17432091bf00294b0b741102c5f73da8df00a187001915,
0x154f1a817f2ac14b45b6920f228b4f33d40385ba01f4761865840597341126c90345f101691501341102c5f73da4150665fb4024190245ff36141d0316033c100700b29300f8df00a00044140a3393012c92291f11bc1ba1840dd0a507103e039,
0x15ed35e03b0140e115000040b3d53d122a1f21f10dd0a50080e72383eb36300400e1461f000347d3d80713e01005be02f69e0d847a16c4161897382903e31013df1f55f50186a120369d3b140f0ae3e742255c0d35581085530dc1820ce17d0ba,
0x11500004413393012c922a1f21f11bc1ba1840dd0a50710080f551252f0b95140820005b62c92291f11470dd0a50390080e916c73829047b02f5f50185bf07140f4783d930240701503800703f3e59150132282fb03d0d24052405eb35d22710d,
0x10e714b45b28b4f31830481810553d44d054e06540a0e114d37b47d37f73b1924853a17432091bf00294b0b741102c5f73da18700103800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e00700b14f00329300f8df00a03b0140e1,
0x10dd0a50390e10b059b03c4560321b226971403f44f05d48c34d70d0a16df04e74a5135c80ac42102d3e220256501a00400e17c0050030d744704f17f0a465d51870507055515c28d13a5261b25c009c6980c01480103da1f11470e95b719a3d1,
0x14413393012c922a1f21f11bc1ba1840dd0a507111703271403f45708648c34d6df04e74a51342139540a03440e2216c804a9150130004413393012c92290dd0a506f03910f1b074d3c360907a48f0e84232cd5d30e06ab2b40003ec2c92291f1,
0x11b51840dd0a507103911906970b04448222444d0aa74025e6d50d05fd02a0005904163393012290dd0a50710f50500080f53ec0e103800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e53030714f0038df00a03b0140e1150000,
0x144507d7382906cd0945f501840f0ae5530dc18224f17d01a56402d42051374b34d48d03a5d106b1e81585c107055a0b470404f4160f544609559108e58a0d458906a1f55670ab38a47d37f73b1921870019150130003393012c92291f21f01ee,
0x15b70736fa04143c02359b03c58001d1b21ed1b51191ef05f5ba01f4761865840597341126c90345f10161f55670ab38a4732437311051bf00294b0b791501300044140a3393012c92291f21f01bc1ba1840dd0a507103911c03970302647a16c,
0x10e115000022a1f21f01e818418218017c0dd0a51190a170c05d5c809944e0851ee11959206d4853a17432090003393012c92291f21f01b51840dd0a507103911d03271403f4570b048c34d6df04e74a51342102d56501a17c2201ea2251e9033,
0x11800dd0a507112306e1ee1075be02f1ed0ef47a16c5c60527382904822245f501874025e40f0ae5fd02a55308c4170b417e00555b24f1eb2201f55670ab38a18700103800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e03b014,
0x171403f4570b048c34d6df04e74a51342102d56501a17c1191e90335b70736fa04143c02359b03c58001d47324373110503800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e03b0140e11500003393012c922a1f21f01b3184182,
0x13eb24a48d03a40f0ae5d106b55308c1e811917e00518700118105518304854e06528b4f33d406f69206803800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e8df00a03b0140e115000040b2c922a1f21f018417c0dd0a5124032,
0x10ef1eb0a67102af5c60521b800d4822241b70cc74025e5900f55fd02a1f55670ab38a73f12b4893b67473c21bf00294b0b72282fb22710d5ed35e0e115000041633930122a1f21f01e81bc1ba1b41b20dd0a50711190c34205136a905b74b34d,
0x147d37f73b1920730061bf0021bd4824070158df00a2c80c103800703f3e59150132282fb03d0d240524022b0c25eb35d22710d5ed35e0dc0740db0be2f71ca94b0b703b0140e11500004413393011f21ba1840a50740f50df1ee1075cd1451ed,
0x17382905f501840f07f6970833d938d3e010069e0d84161191e906b5d003a48c34d74a5133d107b42102d68f0f456501a54a02b17c1245851ed1b31231b511d1830481810553d406f54e06569206840a11c1f111707000406f10f1f55670ab38a,
0x194b0b72c80c103800703f3e59150132282fb03d0d240524022b0c25eb35d22710d5ed35e0dc0740db0be03b0140e11500003393011f21ba1840a507411709558a0fb44704f1b62067050701b92a45c01584440261ef06e7020395be02f47a16c,
0x13d40385ba01f4761867341125f101600044140a3393002f62c92291f11bc1ba1841820dd0a507103e0390f503271403f45708648c34d6df04e74a51342139540e22106e0040711e26c813440a0165f01127351864770226ff0194410f5073006,
0x11bc1ba1840dd0a507103e0390ce05d44e07270d0a16d61a05c80ac3e21894170b42fe3e955b24f5850ce4853a174320994b0b71870019150130090503ec0e153030714f0038df00a17f2ac4190245ff36141102c5f73da17d0ba54f1a86920f2,
0x10f517d0ba54f1a814b45b17f2ac6920f23d40385ba01f4761867341125f10161bf00294b0b791501341102c5f73da4150665fb4024190245ff36141d0316033c100700b0090503ec0e153030714f0038df00a00044140a3393002f62c92291f1,
0x12383eb19100421f1461f03d038d4440263d80713e01007020395be02f69e0d847a16c44c2594161897382902fe3e95901f23e31013df1f55f50185851ed1b800d6a120369d3b140f0ae1b52391b31611b72e13e742255c0d35581085530dc182,
0x10090503ec0e147d37f73b1921bf00230302094b0b741102c5f73da18700103800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e53030714f0038df00a03b0140e11500004413393002f62c922a1f21f11bc1ba1840dd0a5071066,
0x12f62c92291b518418217c0dd0a50740710390ce1ed1b33695843e92fc0291b50d42ff1542fb2802f92bb58b0956cf0a017c00544704f17f0a470507055515c5c009c6980c03da1f11470e95b719a1830481810553d10e73d44d054e06540a0ce,
0x109d3db0c05f50182fe02969915c40f0ae2fd4c25540a455308c2fb1db17e0056d40aa1811952f913b59108e3030201bd48294b0b741102c5f73da8df00a44c04470a06948222474025e5fd02a4170b455b24f1870019150130006c43eb339300,
0x135d00700b5134bd14f0038df00a6c30ca43b2262282fb22710d5ed35e1f10663011172f71ca2c80c122b0c21bd48294b0b70dc0740db0be0e115003b01400044140a3391f21ba18418217c0a50740710f503970302647a16c4451e87382903d1,
0x10592fe3e95851ed1b50ce3ea05b6a80c34205136c503674b34d43d04148d03a6fb0735d106b5b60331e82251b31f61eb2201f55670ab38a4732437311051bf00241102c5f73da4190245ff36118700103800703f3e591501303d0d24052405eb,
0x100230302094b0b74070155ed35e00700b14f0038df00a1ef05f5ba01f4761867341125f101600040a3393002f62c92291f21f01bc1ba17d0dd0a50710390ce15c5541166980c01800053da1f117f2ac1474ab00901c3d40cf3d109d3cf1b96c8,
0x122473916c44704f70d0a148305247b02f7050705c80c75c70a65bf0575c01581ea2254560321e906b71403f5d003a48c34d74a5133d50f23d107b42102d6931a868f0f456501a54e0ba54a02b1f55670ab38a47d37f73b1924853a17432091bf,
0x11ba1840a507407110820151e23b00400e14a01000331914d37b1474ab1491f700939e3ea0e33db1543e01003d80836de0b02fe02969e0d869607f59b03c2fd18341602a40e0182fb2802f92bb1b22696d70725fc25e5f42906cf0a044f05d741,
0x15670ab38a4732437311051bf00241d0316033c103800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e5134bd14f0038df00a1f10663011172f71ca2c80c122b0c21bd48294b0b70dc0740db0be0e115003b01400044140a3391f2,
0x10396a80c33d109d00901c47a16c4205136c50363cf27173829074b34d43d0412fe15d2fd1742f92375f501848d03a28b4f56fb0731b800d40f0ae5d106b5be19c5b60331b52391b31611b72e13e74225530dc1e82251820f51eb22017d0ce1f5,
0x100f28b4f30008de40b3d93d53d03392ff2291f21f01e81840dd0a50710390080f50991ee1585c90a15c107070c05d70404f44e08544609559206d58a0d41f55670ab38a00048447c3391f21f01e81b50a50710ce2a43d91714440263ea05b702,
0x10740db0be03b0140e11500005844413391f21ba1840a50740711190df5cd1451ee1077100901ed0ef1eb0a64520d95c60526da1dd4822243e617174025e3ea2385fd02a00400e4173300034773e138d1f55670ab38a4893b67473c200700b293,
0x10ca43b2263d406f6920683d107b68f0f454a02b4070151e906b5d003a48c34d74a51342102d56501a17c12440a1081f10663011172f71ca1bd48294b0b72c80c103800703f3e59150132282fb03d0d240524022b0c25eb35d22710d5ed35e0dc,
0x13391f21ba1840a507407111c09558a0fb44704f1b62067050701b92a45c01584440261ef06e7020395be02f47a16c7382905f501840f07f6970833d90f500901c3cf1b92fe3e91f55670ab38a47d37f73b1921bf0025134bd14f0038df00a6c3,
0x147d37f73b1924853a17432091bf0023030201bd48243b22640701503800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e00700b5134bd14f0038df00a2c80c122b0c20dc0740db0be2f71ca94b0b73011170e115003b014000441,
0x13d90f500901c3cf1b93ea0e32fe0296de0b02fb2e02fd3692f93d259b03c1b21ed5841191b50ce4560321e906b71403f5d003a48c34d74a5133d107b42102d68f0f456501a54a02b3d406f17c12469206840a1081f10666c30ca1f55670ab38a,
0x12282fb03d0d240524022b0c25eb35d22710d5ed35e0dc0740db0be2f71ca94b0b730111703b0140e11500004413391f21ba1840a507406606e1ee1585be02f5c107047a16c70404f7382904460a05f50186ce15440f07f3da1f16970831474ab,
0x154a02b70b04470302617c00544d0af4450b517f2a918323918119559108e58906a1b41ed1b34ff3d40cf2fe1822fb1f92f93116c804a58404606e00407111c0730061bf0023030201bd4824070158df00a2c80c118700103800703f3e5915013,
0x106f69206803800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e03b0140e11500005c040b2c922a1f21f10dd0a50ce38d3e01003d808369e0d869607f41602a40e0185fc25e5f42903d107b74122473916c68f0f448306947b039,
0x10226ff01944106603800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e2c80c122b0c20dc0740db0be0e115003b0140003391f21ba1840a50740710f519a5b60e93d10e71461f10090503db09c3ec0e153030714f0038df00a3d4,
0x107244a1431b91746da1dc6d61836d21552fc3082ff2b92f92491b50a51b314e6c91e25851411f55670ab38a47d37f73b19248138473f12b4853a17432094893b67473c21bf0021bd48294b0b73011173d406f69206840a0165f0112735186477,
0x14173305c70ff0008de40b3e02291f11840dd0a50390080ce34d74a51348d03a42102d5d106b56501a1e810717c1241f10ce5c107070404f1ed1331eb0c71ef0ee4460955cd1455c90a15c51cc58a0fb71009070c05d7081571b62064520d944e,
0x10503ec0e10ab38a4752ed73314700700b29300f53030714f00328b4f33d406f69206803800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e8df00a03b0140e115000040b2c922a1f21f11840dd0a510825e7412245fd02a483052,
0x159108e58906a8df00a3d406f69206800040b3d03392c92291b51840dd0a506f0390080ce2905f501873916c40f07f47b3ae6970833d938d3e00ce3d234e00400e0030d765d51828d13a5161d01480101470e95b719a14b45b3d10e714d37b009,
0x125e5fd02a4173301bf0023030201bd4822f71ca94b0b70008de58440b3e03393002f82291ba1840dd0a507406f0390080e138d3d80833e033069607f41602a40e0185fc25e5f429074122473916c48306947b03970b04470302644d0af4450b5,
0x10e15851ed1b50ce1bf0021bd48294b0b78df00a3d406f6920681b336718304854e06591501300040b3d03393002f82c92291ba1840dd0a507406f0390080e71742fc0291b82062ff21e2fb1db1b70cc6d41105900af44c04470a069482224740,
0x19150132282fb03d0d24052405eb35d22710d5ed35e5134bd14f0038df00a2c80c122b0c20dc0740db0be0e115003b0140003391f21ba1840a50740ce3082ff0d62fd1816cc0b644402670203947a16c7382905f501840f07f6970833d938d3e0,
0x10a50710390080664c01482701471b73ce01c0080e73d107b68f0f454a02b17c1241f11082f931106e0040710f518304818105554e06540a0165f01127351864770226ff01944106630111707300694b0b74070154090c85ef3c503800703f3e5,
0x10245ff36118700191501300700b14f00329300f14d37b8df00a00040a3d03393012c92291f21bb1840dd0a507103e0390080e104f7050704460955c009c58a1b43da1f11470e95b719a47d37f73b1928df00a0003d53d03392c92291f11bb0dd,
0x11f11474ab3ea05b6a80c342051374b34d48d03a5d106b1e81071f10661eb22017d0ba54f1a817f2ac14b45b6920f228b4f33d40dd5840591ef05f1ed0474400195ba01f6fe0224761867341126c90345f10161f55670ab38a41102c5f73da419,
0x122e1f55670ab38a03800703f3e59150132282fb03d0d24052405eb35d22710d5ed35e03b0140e115000043a3393012c922a1f21bb1840dd0a50710662036a010155c0d33e21091820050030d718111665d51855515c28d13a6980c01480103da,
0x11f11474ab3ea0cd59a0b04560321e906b71403f5d003a48c34d6df04e74a51342102d56501a14b45b28b4f317c1243d44d01f110840a0e114d37b00901c3cf1b357f20447d37f73b1924853a174320900700b29300f5134bd14f0038df00a3d1,
0x10132c80c14052402282fb22b0c207300694b0b75eb35d22710d5ed35e0dc0740db0be03b0140e11500003391f21840a50740e105d70d0a144e0855c80995921671ee1583e21095c10700030d770404f65d51844609528d13a58a1b41480103da,
0x18de5bb48447c4744723d53d13351f21f00a500806617758518c3d44d06c813440a0165f01127351860090504770223ec1d66ff01959c2d244110f06e0040710664581d43003331ba0ce53030714f0030380078df00a03f3e503d0d243b226915,
0x13353011f21f01ee1ec1bc1ba1b81b61b20b751828d34265c0d765830400200e0051e03e324d3d339b3db1fc70d0a16fd18e7050705c80c75b81325c01581ea1071e90335b70736fa1841f55670ab38a1ed0471ef05f00700b29300f28b4f3000,
0x14732437311054752ed73314747d37f73b1924853a174320994b08836b4b81b93311ed0471ef05f00700b0008de6ff6e05bb3383012c822b1f21f01bc1ba1b61840dd0a506f0080c14431ea1071b400d1e91f31f55670ab38a1bf00200094a338,
0x11f55671f131a0ab38a1ed0471ef05f0005bb3383363341f21e80dd0ce1a43eb4ab71403f1461f148c34d3db1fc74a23270507060701b5c015845705a1e944159b03c1b20b73d10663d41a33341ec2ff3493ec1391f55670ab38a22710d5ed35e,
0x11b06090494591c86e11a14230175665441870019151b10ab38a00040a3383012c822b1f21bc1ba1840dd0a506f03f0e70da32f4c71b21f332d3621e80ce1f55670ab38a00094a5bb3383363343323303011f21bc1ba0dd0d246d32c4101ea107,
0x11ba1b20dd0a506f0c10505303070080c114f0033ec3a08df0ea3340d233316a3311a21b70cb5ba01f6fe0225872574761866ca1fa73411240c2ca5f101255146944104a54e1c36c903494b0884430bf5f33141f131a3371fe7160c648e3c374c,
0x10b700094a3383353011f21f01ee1ec1bc1ba1b81b20e916c47b02f7382905bf06e5f501e1ee1074450b51ed21858906a1b41ed5840464400125f011273518647701f1eb2741bf0021e91f394b0881f55670ab38a0005ba33833522b1f21f01bc,
0x156654403e00718700103d0089151b11f55670ab38a94b0881b933143d0255ed35e03b0140003383012c822b1f21bc1ba1840dd0a506f0380c10e91ef05f1ed0475ba0c194b08800033833530122b1f21f01bc1ba1b81b20dd0a506f0b74f21b6,
0x14580732070008de44e44130022b1f21e81ba1b20dd0a50740e71071ef49f1ed4921eb27432c4105bb0ce3350b71e91f31b301d5810f66c403b40616e54b52b54f18a40a0e71f131a3371fe7160c648e3c374c1b06090494591c86e11a1423017,
0x10e10ab38a47119672f1290dc0740db0be5134bd14f0038df02e0e11500003002281f21f11b21840a507403f0672492f80676c918c00094a58544e4464403d53001ba1b207406f0e913b1b41ed2f809e5840461bf0021bd48294b08806e004071,
0x11125f10124410e71e91f31f55674732437311051b93314470305f73da4530616033c11bf0021bd4821bb11394b08806e00407145822a2fb07320744f3a722710d5ed35e00700b18700100901c3cf0795b51046f80e44043e591500c33631a339,
0x10a50740380733706df0e36064323eb4ab7150c91461f14211403db15456423f6cf1272fe2a61800052f926258a0fb2fd30e1832c41b62061b50a55850e93d103717f0ec17d0ba5b707354f18a3d40386fa3cb40a05c5ba01f6fe022476186734,
0x14043e503e00718700103d0085134bd91500c29300f14f00333631a8df02e0ab38a47119672f1293010c106e00407145807320744f3a71bb1131bd48294b08822a2fb22710d5ed35e3390e10dc0740db0be03b0140e11500002c82281f21f1184,
0x10e118700133604c91500c1bd48294b08836d4b922a2fb22710d5ed35e0dc0740db0be0e11500008de3002281f21f01b21840a507403f0f505e28b05428f3cf28d3ce2913d01462332c014a17c1f61831611b206700901c3cf0795b51046f80e4,
0x13a722710d5ed35e0dc0740db0be03b0140e11500008de3002281f21f01840a507403810f00517f0ec17d0ba18323918119554f18a1b41de40a05c5ba01f6fe0224761867341125f10124410e71e91f31f55670ab38a44f3a71b93311bb113339,
0x130940c2ca40848660701b5593765513e154d3dd45705a17c1f618316159b03c1b20f503e00733604c18700103d00891500c1f55670ab38a4752ed73314747935773712a48138473f12b36d4b91bd48294b08806e00407145822a2fb07320744f,
0x10461bf0023030201bd4822f71ca00094a4413002fe1ba1b207406f0fe1071ef49f1ed4921eb46d1f55670ab38a00032d1f21f01e80f51071e906b1ef0ee1ed0fe1eb1325d003a5c51cc5bd1e75b918e48c34d70828270039d6fc40974a232414,
0x122a2fb07320744f3a722710d5ed35e0dc0740db0be03b0140e11500002c82281f21840a50740381192622f81971b62061b50a55850e94410fe1bf0021bd48200094a45244e4463d53002fe1ba1b81b207406f11713b2f81821b41ed6c804a584,
0x11e906b3361cd5d003a48c34d74a23260701b45705a59b03c1b21173d441a2ff1490060808de10f1f10733010c11f55670ab38a47d37f73b19248138473f12b1b93314470305f73da4530616033c11bd4821bb11394b0883390e106e004071458,
0x155b24f17d01a56402d4202b00ab38a06e0040714580dc0740db0be0e115000033730122b1f21861841820a50740720390730ee1ee1585c51cc5c107070828270411b41430941056b55937655537517c1f603e00718316118700103d008915260,
0x11bb11394b08806e00407145822a2fb22710d5ed35e07320732d4a332f4a433631a0ab38a91500c53030714f0038df02e0e115000044e3383002c82281f21f11b81b20dd0a507403e0c125e7412245fd04048306944d11070b1026d50d04170b4,
0x122710d5ed35e0dc0740db0be0381190e11500002c82281f21f11840a50740e72fe3ed0502fe11700807c3d403840a05c6e01c85ba01f6fe0224580494761866080977341125f10124410e71e91f31f55674470305f73da4530616033c11bd482,
0x11f01bc1ba1b81b20dd0a506f0c10c971443242102d60701b56501a45705a17c1f659b03c1b20c13010731834b103f3e54054af2cb00918700191500c33631a8df02e0ab38a3390e11b93311bd48294b08806e00407145822a2fb07320744f3a7,
0x11205f501e1460104450b614d37214b3211492686cd09452f1e140f47500807c03f3e54054af2cb0099151b114f0030008de40b3eb3353012c822b1840dd0a506f0390b741032d0f53350b71e91f31f55670ab38a94b08800033833630122b1f2,
0x14af2cb0091870019151b11f55670ab38a1b93311bd4821bb11394b0883390e106e00407145822a2fb07320744f3a722710d5ed35e0dc0740db0be0381191f10e70e11500003012c82281f21840a50740ee0397031bc47a16c3d910373829051c,
0x116c48305247b02f5c70a65bf0571ea1071ef05f1ed0475ba01f4761867341125f101244104a6c903440b0b73ea1a433441032d13f1e906b8df1cd71403f5d003a48c34d74a23260701b45705a59b03c1b20c13370732c115f1834b103f3e5405,
0x13010ee4071c168f2782c115f1834b103f3e54054af1870012cb00991500c0381190e11500008de2c82281f21b21840a50740b70352c51802c71182c31da69e0d869607f4160d040e0946d41106cc0b644c04044401e5fc25e5f4290741224739,
0x11f21840a50740e71c51b41de40a05c5ba01f6fe0224761867341125f101244109e1e91f31f55670ab38a1b93311bb1133390e11f10e733604c1bd48294b08836d4b92f931106e00407145822a2fb07320744f3a722710d5ed35e0dc0740db0be,
0x142102d60701b56501a45705a17c1f659b03c1b20b71834b103f3e54054af33604c2cb00918700191500c0ab38a36d4b91bd48294b08806e00407145822a2fb07320744f3a722710d5ed35e0dc0740db0be0381193010ee0e11500008de2c8228,
0x103c1b21173d441a2ff1490060808de0e73010ee03811906e0041bb1131bd4820732074530614470301b933107145894b08844f3a722a2fb5f73da6033c122710d5ed35e0dc0740db0be3390e10e11500002c82281f21840a50740b70c9714432,
0x103141902441102c4050589150132280b70ab38a5eb35d5f73da5ff3616033c10dc0740db0be3390e103b0140e11500002c81f21840a50740e71f617d01a18316118700156402d9152604200c93361cd71403f48c34d74a23260701b45705a59b,
0x12c11f442301768d2d50ab38a56654418700191500c8df00a1b933143d0255ed35e0003383012c922b1f21bc1ba1840dd0a506f03f0b701a56402d17c0054200c933631a18150a17f4e97142791834b11f03fc03800703f3e518700103d00841d,
0x194b0003390e10dc0740db0be03d00891500c8df00a2c80e703b0140e11500003373012281f21840a50740ee0051831761810db17f12f54a16e40703b6c50f658001d1b20c11f131a3371fe7160c648e3c374c1b06090494591c817d14a6e11a1,
0x100555b24f1f55670ab38a00030122b1f21f01e818618418218017c0dd0a506f0391191127351865f101247702244104a6ff05c6c903440b06554f04818207318700103800703f0b706e00407121407300622a2fb22710d5ed35e1bb1131bd482,
0x100191500c8df00a3ea1a400071540b4063383353012c922b1f21f01e81841820dd0a506f03906e06e1ee1075be02f1ed0ef1eb0a647a16c5c60527382904822245f501e74025e4450b65fd0406cd09444d11040f0ae6d50d055308c4170b417e,
0x124d1ee1583e21095c107000347d7041fc3e03303da1f141617a1474ab14b45b14d37b0093cc6fb39a3d107b68f0f454a02b17c1196fe34a28b4f31810553d406f54e0656920681f55670ab38a47d37f73b1924853a174320900700b29300f187,
0x117d0ba5c70a654f1a81ea1076920f21ef05f1ed0473d41a35ba01f6fe0224761867341125f101244104a6c903440b06e1f55670ab38a18700191500c8df00a0007154063383353012c922b1f21f01e81841820dd0a506f0391190a15c809970c,
0x138a03d0081bd4821b933143d02522a2fb06e0040712141bb1133390e122710d5ed35e0dc0740db0be07300694b00091500c8df00a2c80e703b0140e11500003012281f21840a507406e11044c0406d50d05fc25e4170b474122455b24f483052,
0x12907341125f501e5f10124450b644104a6cd0946c903440f0ae40b0655530dc54f04818211933441032d13f1e906b71403f5d003a48c34d74a23260701b40703b45705a6c50f659b03c58001d1b20c11f131a3370ee03800703f0b71f55670ab,
0x11f21f11841820a50740671f617d14a1831612c11f41b206768d2d51f010f03e00703d0081870011bd48294b00091500c8df00a2c80e730106e03b0140002281f21840a507403805f1071eb0571ef05f1ed0475be02f5ba01f47a16c476186738,
0x144f3a71b93314470305f73da4530616033c133604c1bd48236d4b922a2fb2f931103f3e540552103805f06e0040712141bb1133390e122710d5ed35e0dc0740db0be07300694b00030106e91500c8df00a2c80e732d4a332f4a40e1150000228,
0x13db15444d0af6cf1275910cc58a0fb0090501b62063ec2fe5850e92fe11728b4f33d403840a05c6e01c85ba01f6fe0224580494761866080977341125f101244109e1e91f31b33671f55670ab38a00700b29300f53030714f0031870011bf002,
0x100091500c8df00a2c80e73390e10e11500002281f21840a50740822c41b52390009143001bc1ba1b81830695084062ea42102d3d010e56501a00400e17c24f00347d55a0b43e00ff4161025c605270a06948222451408274025e1461f15fd040,
0x10224761867341125f101244109e1e91f31f10671b33671830692f931103f3e540552103805f33604c30106e06e0044470301b933136d4b907121444f3a722a2fb1f55670ab38a5f73da22710d5ed35e0dc0740db0be0730061bd4821bb11394b,
0x103800703f3e54050582280825eb35d0dc0740db0be03d00891500c8df00a2c80e703b0140e11500003011f21f11840a50740671864770227341126ff05c5f101600040a3372290dd0a505f0e93d406f5840a56920681b41de40a05c5ba01f6fe,
0x10dc0740db0be03d00891500c8df00a2c80e71f106703b0140e115000030122a1f21840a50740972c044104a7341126c90345f101600040a36f3012290dd06f06e07318304822a10854e06540a05f33631a0ab38a3390e118700107300694b000,
0x13012c922b2291f21f01bc1ba1840dd0a506f06e0864561ff6df04e74a51342102d56501a17c12440a06e06e0040715194473a443d22344f2c236e21973110573b1927432090730061bb11394b0003390e103800703f3e54050582280825eb35d,
0x13011f21840a50740af4266a83455641d23ea1a418211933441032d13f1e906b71403f5d003a48c34d74a23242146260701b45705a59b03c1b20c14070155ed35e03800703f3e54050585eb35d03d00891500c8df00a1b933103b014000338336,
0x122a2291f21f11840dd0a506704854e06518207340a05f33606e06e00407145822a0971f10671870010730061bd4821bb11394b0003390e103800703f3e54050582280825eb35d0dc0740db0be03d00891500c8df00a2c80e703b0140e1150000,
0x12c01b93d45ba2747341121ea2255f101606e0040715194473a473b19244f2c274320943d2237311050730061e91f31bb1131bd4821f55670ab38a00094a40a36f3383353002291f21f01b20dd0a507406e05f40b10833631a0ab38a0003382c9,
0x100b14f00329300f1bd4821bb1134070155ed35e03800703f3e54050585eb35d03d0083010af36e21994b00091500c8df00a1f10672280822c80e73390e10dc0740db0be0e115003b01400033622a1f21b21840a50740735ee2fe0fe1b41de440,
0x11fc1480103da1f11474ab3ea1a414b45b14d37b71403f0093cc48c34d6fb39a74a5133d107b42102d68f0f46fe34a28b4f356501a54a02b3d406f17c12469206840a06e33441032d0f51e91f31f55670ab38a47d37f73b1924853a1743209007,
0x15eb35d0dc0740db0be03d00891500c8df00a2c80e73010af03b0140e115000022a1f21840a50740703671831611bd48294b00091500c8df00a0003002f82c91b307406f06e24d70d0a13e21095c80990030d71ee15865d5185c107028d13a704,
0x11500001f21840a507406703f48c34d7150c974a51342102d56501a17c12440a05f3360731b306e1f10672f931106e0040715194473a443d22344f2c236e21973110573b1927432090730061bb11394b0003390e103800703f3e5405058228082,
0x133c5f101244109e1e91f31b33672f931118306906e00444f0a74470301b933107145822a0703010af03f3e54050582280821bb1131bd48207300694b00091500c8df00a2c80e73390e15ff3615f73da5eb35d0dc0740db0be1f55670ab38a0e1,
0x142301728b05403e00729300f00716d14639103941b0094558df0283cf21b2262fb03d00856654418700191506c0e115003b0140002c822a2281f31840a505f0e93d41a35840a53340ce1b41de5ba01f6fe0221f131a47618633705f73411240b,
0x11af7381ae73411e03d00818700191506c03b0140001f31840db0a507005e28f3cf28d3ce2913d02c014a17c0051831d218123f17f23e5651404200bc5d003a48c34d74a23260707e3eb4ab3d108f5ed35e0dc0740db14874d3c348f0e85d3276,
0x10c222a05f68d3dc32d4b533129433329503d0082cb00954946418700191506c47119672f1290dc0740db0701f20670e11500002c82281840a507407300703939503f1654200bc40e0bb40a0565d003a5be02f5ba01f48c34d47a16c47618674a,
0x12c72f72c52452c32f54230172c11f469d3fe69527c6912b26aa19f03e00768d2a03df2f13d70bd3d317e3ec1696080f803941b3cf21b2262fb8df00a03b0140e11500005fa5f25ee5672ca2c922a22818403c08247403f14b4044de0aa126339,
0x100956654418700191506c5ef3c55f33145fb40222b0c233809747119672f1290dc0740db0701f20670e11500002281840a50740990070394af03f14b4044de0aa12632d4b533129433329503d0082cb00991506c03b0140004703381f3097585,
0x134d5d10bc74a5132c847542139540e07303800703f3e540505840a2132280995eb35d0dc0740db07003d00891506c1f20670e115003b0140001840a507401816c47b02f7382905bf0bb5f501800040e2291f30dd0a50730822c807303d0082cb,
0x130302094b4a800042240533922b0db0a707406714f07000443c21206f3223d01591bb0810060808de00c44f1ad91400841856e4065680ab38a4400125f03c644401e5f43c745601b60643607300694b4a800022b1f20db0a707403d02f03a48c,
0x10730726d607544f1ad0ab38a00041930122b1f20db0a707107019647003e72f3c46f80435ea04243a0ca07000406f3e76c20f32ff1933003331ba4f443d5104473b444f50b4400125f03c644401e5f43c745601b606436458049608437073006,
0x103b42114040616e56423e54b12f17e0055840591830486c903454e1c31f55670ab38a4400125f03c645601b6064361bf00236b4b81ef4e794b4a817d26a18126b55c22d41907000040a3383012c822b2261f21f01bc1ba1861840db0a707103f,
0x119672f3c45ea04243a0ca6c20f34043e50ab38a94b4a817d26a18126b55c22d4190700009143383012c822b1f21bc1ba1840db0a707103f0824433341ec8df0801b41ed1ea1ea1e91f32ff2b70071591b303c3d114f59a0b043c0366df04e6c4,
0x12b700715959a0b05900aa3d114f6df04e6d50d043c0364211404172896c403b5641d255a23d40616e18200554b52b17f0ec54f18a40a07344c0405fc41d45601b6064361bf00236b4b81870012273806084371ef4e71f131a3370e46f903e471,
0x107000406f1c86e11a16c20f31f55674580496084370730061bd48294b4a83390674230175665441870014043e591509603d02f0a62150ab38a0a50180003012c822b1f21840db07403f0734e61b800d3341ec8df0801b303c1b70cc1b508e2ff,
0x156423e56144c5594d754b12f44401e5f43c748c34d74a1af1bf00294b4a88df02e0003d53372ff22b1f11bc1ba1b61b217f0db0a707103f0080821071ed0f91eb12d1e912c1ba0821ef4e71f131a3370e46f903e47119672f3c45ea04243a0ca,
0x158906a6cd0d61b400d3d91851b91303d109d6db0d958f22f6c503645306144b10a43d0256de2fd6034345fb3ff5ed1463ea0637463b673e3847302435d00a34880a24802084720277150c971024e7082826fa06442114041c48a41430940616e,
0x100901c3cf3203ec0e05d235c7171fe42301756654448e3c374c1480a62150a50185134bd14f0038df02e00040a3373002c822b1f11861840db0aa07403f05e05e2913d028f3cf28d3ce1462332c014a29300f0008de2c828a18417d03f09907d,
0x15871424430bf5f336073635747815e28b4f370039d3d403840c2ca5ba5055514691830481810556ff05c54e1c347618673411e44c0405fc41d1bd4822f71ca07000406f3221bb33344401e5f43c745601b6064364400125f03c607300694b4a8,
0x10276fa3cb6fe39c18700191509603d02f0a62150ab38a0a501807000406f3221bb33344401e5f43c745601b6064364400125f03c607300694b4a800040b40733730022b1f21f11841820db07403f0820822fe1e617e0051b31f617d0991b70cb,
0x126b7030b318000540f21647a16c7381ae48c34d74a1af1bf0021bd4822f71ca29300f00901c3cf3203ec0e05d235c7171fe42301756654448e3c374c1485134bd14f0038df02e17d0ba17f0ec54f18a1b301d58102343d0255ed146730243472,
0x109603d02f48e3c374c1480a62150ab38a0a50180003372c822b1f21f11840db07403f09e10900347728b4f33ea0633e31a03d40cf5d00a33d12126d70726c80592fe3e97150c944f1ad3d80715851ed42114041822d5be0511b519556423f55d,
0x139c40a05e00901c5134bd3cf32014f0033ec0e08df02e44c0405fc41d4822247402911bf0021bd4822f71ca07000406f3221bb33330107344401e5f43c745601b6064364400125f03c607300694b4a85d235c7171fe423017566544187001915,
0x122b1f21f01ee1ba1b20db0a707405e38d3e00ff3d80d63d40cf5c60786cc07d6c80593d109d70b1025890de5851ed2fe1e64172891b80691b52391b72e155a23d1820821b301d6c503658102343d0255ed1467302434720276fa3cb40609a6fe,
0x10a50180002c82281f21840db07403f0a10d55ef35f43e3547322ed1b41de4741371b93d45ba2745b81321ea1ea1e91f31f55670ab38a44c0405fc41d1bd48207000406f32244401e5f43c745601b6064364400125f03c607300694b4a8000338,
0x147003e0700046f80e406f32233604c1bb3333010733390674230174043e51f55674400125f03c647618673411e44401e5f43c747a16c7381ae45601b6064360730061bd48294b4a836d4b956654418700191509603d02f22a1ac0a62150ab38a,
0x103909e51943d5104473b444f50b94b4a800033922b1ba0db0a70710731071e90331eb0571ed0475b70215be0515ba5054732437030b36ff05c73114640f2cc40b18a5ec02555229e54e0ba43c02317c1f618316158001d1b205e1f109e1ef465,
0x154e06569206800809a4071c168f2782c115f1834b11870012cb0098df02e00091447b40b3372c81f11840a703e0390af0352c51802c71182c31da69e0d869607f4160d040e0946d40aa6cc07d59108e58906a00044d4453012ca2c82c01b5071,
0x16064361bf00294b4a82cb0092c115f1834b11870018df02e40b0af47a16c7381ae0009143d53373012c822b1f11bc1ba1840db0a707103e0390b712014623351d10317c0053d807117f2345be0512c20357030b31810552c70e22c50f140f475,
0x15bf0713d938d3e00ff5c607870b1024170b43d103755b24f5b702117d01a47324356402d73114642004e5ec0256de0b043c02359b03c58001d1b21ed5840596c90341b509e4400125f03c644401e5f43c744c0405fc41d48222474029145601b,
0x14b118700100091440f2c818417c03e0390be38d3d109d3d80d62fe1e66cc07d1b726c58906a5821212f71ca00094a8de6c444d4454413e13d53001ba1b51b207407109e1731800052c403517f08c2c71182c31da5520ae69607f40e0b3702051,
0x11ca8df02e3010b707000406f32244401e5f43c745601b6064364400125f03c60730061bd48294b4a80009143d53372c822b1f11ba1b218417c0db0a707403e0390c21731800052c403517f08c2c71182c31da5520ae69607f2cb0092c115f183,
0x10db0a707403e0390ce3e95851ed2ff09d1b509e6c503643d0255ed1467302434720215b60373d038d3d80715be0517030b340f0be3e00ff5c607870b1024170b455b24f47a16c7381ae44c0405fc41d4822247402911bf0021870011834b12f7,
0x152f0b95243db42102d14623356501a17c0c244c0405fc41d48c34d74a1af1bf0022f71ca00700b28b4f38df02e3010b707000406f32244401e5f43c745601b6064364400125f03c60730061bd48294b4a80009143d53372c822b1f11ba1b2184,
0x145601b6064364400125f03c607300694b4a80a62150a50180009142c822b1f11ba1840db0aa07403e03909e3e95851ed2ff09d1b509e6c503643d0255ed1467302433e056047202100400e5b60370031c03d04ab3ea0635d00a37150c90090b8,
0x10090b842102d5ec02514623356501a43c02317c1f658001d1b20ce3010b728b4f33d40385ba5056ff05c40b0af00700b33631a8df02e47618673411e47a16c7381ae48c34d74a1af1bd4821870011834b133907307000406f32244401e5f43c7,
0x11ae4822247402911870011834b132d1356cf0a04470305f73c873a37f47c04d5c01581ef4e794b4a81f55670ab38a0009146fa6df3383012c822b1f21f01e81840db0a707103e0390af4ab3d10373ea0635b70215d00a34732437150c9731146,
0x139e14f00300700b3e72be3e03003d81bc3d11848df0ea70a07870205133450f5c70a65bf0571ea1071ed13333724e5cd0537110a24893b67474346020614520d96da10b41c50a18000517d01a17f4e956402d4110a942004e41907047a16c738,
0x10740b90352c51802c711869e0d869607f41610240e0b370a0787020515c70a65bf0571ea1071ed0472c32f65ba5056931a86ff05c1f55670ab38a00054f48347b47740a3372ca2c82c01f21f01ee1e80a70390b723800400e3eb171003319009,
0x10125f03c647618673411e44401e5f43c747a16c7381ae48222474029145601b6064360730061bd48294b4a836d4b92cb0090380072c115f1834b103f0a118700191509603d02f22a1ac0a62150ab38a0a501803b0140002c82281f21ba1840db,
0x10d81eb05769f3925be0512c20357030b32c70e22c50f140f47569206840a0b754e0ba17c1f633604c3010af1e90336fb0275b70214732437311465ec0256de0b043c02359b03c58001d1b205e1ef4e71f109e33907307000406f3221f5567440,
0x103e03909e0dd5840593d538d6c90343d819940b06558807d3e019054f0556cd0944170b418000540f0be55b24f1870011834b18df08130033300094a91445944d4454413d02c81bb18417e17c07407103e0390350785c70ef70b1021ec107417,
0x142102d14623356501a17c03517f4e93d10984110a95810236cf0a028b51a43d5104473b44400125f03c644401e5f43c744c0405fc41d45601b60643645804960843730033394b4a800700b8df0810009144183392c822b1bb1840db0a7074071,
0x107300600094a9144574454413012c818407407003e0390af2e333631a33909e4190701f556791509603800703d02f0a62150ab38a0a501830033394b4a803b0140002c822b1f21f11bb1840db07407103e0350b059b0cd6df04e3eb4ab0090b8,
0x14e733909e1f10354190700700af3003331ba0b903800703f0a191509603d02f45601b44401e44001222a1ac94b4a86064365f43c75f03c61f55670a62150ab38a0a501803b0140002c82281f21840db0740b703440b4756c804a40e32c06e004,
0x15cd0534893b67473c23e30ac5c904b4853a17432093d13d700901c3cf0795b508747119672f1295134bd14f0038df02e1f05090dc0740db0b70a62150ab38a0a501803b0140e11500002c82282271f218407402f1071ed0f91eb12d1e912c1ef,
0x133831a7140a33370e436d41348c34d17d0994043e574a23228b05403e00760707e14639103941b6f903e03d0081870010730061bd48294b00091500c5d10633eb1e90054943d70ed5bd09147935773712a3db09c5c104d47d37f73b1923e7122,
0x103800703d0082c115f1834b118700191500c8df02e1f05090dc0740db0b70a62150ab38a0a50180e115003b0140002c82281f218407407103e0350051831d218123f17f23e56514042004e6de08606e0040710ca6c20f343b04345603230004c,
0x15bd09147935773712a3db09c5c104d47d37f73b1923e71225cd0534893b67473c23e30ac5c904b4853a17432093d13d700901c3cf0795b508747119672f1295134bd14f00344f3a743d0255ed35e4470305f73da45306122a2fb22702f6033c1,
0x10140003ea3393012c822b2281f11840dd0aa0a706f03e0030a12e333631a3390c54570b06df04e42102d56501a17c0051814e817f4e941d10b4110a959b0cd3003336db0d94193e06cf0a01ba2141f556794b0005d10633eb1e90054943d70ed,
0x109440f0be5bf07117d01a3d947728b4f356402d3d403842004e5ba5056de0866ff0194560c529300f5d106303800703d00891500c4761867341125f101244104a6c903440b07c00901c3cf0795b508747119672f1295134bd14f0038df02e03b,
0x131a3390a170507747d37f73b19270d08b4853a17432097110a24893b67473c203800703d0082c115f1834b118700191500c8df02e03b0140003ea3012c822b2281f11840dd0aa0a706f03e0030af16c73829047b0515f501e7030264450b66cd,
0x10a62150ab38a0a501844f3a736d4b94470305f73da45306122a2fb22702f6033c10dc0740db0b70e115003b0140002c82281f218407403e0a101b6064324570867150c96df04e42102d56501a17c0051814e817f4e941d24e4191bd41111b336,
0x194b00091500c00200e0071593eb1e90054943d70ed5bd09147935773712a3db09c5c104d47d37f73b1923e71225cd0534893b67473c23e30ac5c904b4853a17432093d13d700901c3cf0795b508747119672f1295134bd14f0038df02e1f0509,
0x11b303c6de08659a05a45601b6064327150c942102d56501a17c0051814e817f4e96ff05c41d24e4191bd41111b2f931133604c1bb3333010af06e0040710352c115f40b07c1834b103800770507770d08b7110a203d0081870010730061bd482,
0x16f903e8df02e4893b64853a147d37f4793574711963d13d71f05097473c274320973b19273712a72f1295eb35d0dc0740db0b70a62150ab38a0a50180e11500002c82281f21840740350383d50e95ba2ce5840a55f10121b41974410fe2ff0e3,
0x16c20f34560c530004c33831a3370e44043e503e0a143b04236d4b922a2fb22702f5d10633eb1e91bd48207300600549400901c94b0001870015134bd3e71223e30ac3db09c3d70ed3cf07991500c14f0035cd0535c904b5c104d5bd0915b5087,
0x14220c40380075665446aa53d40547454946418700168d3dc2cb00903d00891506c32d4b533129433329503b0140003012c822b1f31840db07407103e02f05414623328a09917c0051831d218123f17f23e56514042004e6de08606e0040710ca,
0x133329548e1380a62150ab1e440547454946468d3dc0a50185d20604220c403800703d0085665441870016aa53d2cb00991506c1f20350e115003b0140003012c822818407407103e09e09e41921a1ba0730a62150a50183381260ab1e45d2060,
0x158102357f20414f0034190753e31674893b64530614470304430bf43d02543b0428df0816d70725930857473c26033c15f73da5f33145ed35e5eb35d1ba21444f3a70dc0740db02f94b0002c115f1834b122a2fb22741b33812632d4b5331294,
0x12951f203503b0140e11500002c822818407407103e02f0b04560c56df04e5d10bc42102d59b0cd56501a3eb1e917c00517f4e900549400901c1814e83e726f4110a93db1b43d71d53d10983cf1b35134bd41d1c95971366cf0a058b095587142,
0x10e115003b0140003012c822b1f31840a706f03e09e0730da2141bb33330109e94b00022a2fb22741b0a62150a50183381260ab1e45d20604220c40380075665446aa53d40547454946418700168d3dc2cb00903d00891506c32d4b5331294333,
0x11ba0db0a70740a12900dc07473916c0db3c747b0515f501e7030264450b66cd0945bf0bb40f47540a5065b50ab3381260ab1e45d20604220c40380075665446aa53d40547454946418700168d3dc2cb00903d00891506c32d4b5331294333295,
0x13ec0e08df02e0dc0740db0a11bb33322a2fb22741b03800703d00894b00091506c0e115003b0140005d35d05b43393002c82281f31f10a707406f03e0af4f445601b44401e44001243d5104473b444f50b6064365f43c75f03c600094a33922b,
0x118407406f03e0b719d3d04ab0090e63d40cf6c804a58404600700b51812e00094a8de44e44644143e43c3eb2ff1ba14707406f0b62ce6ff0195f10125bb0564410fe40b07c2ff0e31b303c0090506de08659a05a5303074560c514f0033eb3f3,
0x10dc0740db0a11bb33330109e33812632d4b533129433329594b0000a62150ab1e45d20604220c45665446aa53d40547454946468d3dc2cb0090a50182c115f1834b103800703d00818700191506c0e115003b0140008de6df44e2c822b1f31f0,
0x15f10124410b63ea0e32fe1ec14623333529622741b5b50ab36b4b84071c168f27843d0255ed35e43f0d55ef3c54470305f73da17c00517f4e941117b5c104d47d37f73b1924191685c904b4853a17432091814e841d2755cd0534893b67473c2,
0x10075665446aa53d40547454946418700168d3dc2cb00903d0080a501894b00091506c0e115003b01400045744e2c822b1f31f018407406f03e0b616c73829047b0515f501e7030264454fb28a0b85bf0bb00809a40f47540a0565ba2ce6ff019,
0x10140002c822818407403e0b70a55850e91b41974410fe3d441a2ff1490060808de0b71b303c6de08659a05a2f93114470305f73da4530616033c10dc0740db0a11bb33330109e33812632d4b53312943332950a62150ab1e45d20604220c4038,
0x133330109e06e00407102f3381260a62150ab1e45d206022a2fb5b50ab2c115f4220c422741b4054741834b10380070a501832d4b533129433329503d0085665445494641870016aa53d68d3dc2cb00907300694b00091506c1f20350e115003b,
0x10e11500002c822818407402f34d48d0a374a23271503260701b4570b61f10af5d10bc42102d56501a17c0051814e817f4e941d27541916841117b5cd0535c904b5c104d4893b64853a147d37f7473c274320973b19244f3a70dc0740db0a11bb,
0x154a16e40709b5b702117d09947324328b4f37311468df0283d454a5ec1142262fb22b0670da0740dd12972e1964700873381260a62155b40fd0ab14b4230174043e503e0b756654418700133329533129432d4b591506c1f20350a501822d170,
0x11bb18407103e09e04e6de0b04210c359b0cd6a905b0004573ea3012c91bb07103906c0596c90345850dd40b4d03d51f11474ab00700b03800703d00891500c03b0140008de4413eb3da3d03011bb18407103e0080350051831761810db17f12f,
0x15fc41d45601b6064364580496084370003393012c922b1840db0a707403e03501014d1cf14b0fa14911f5140e51470b80080353ea06c3db1b43d109858b09558102314f00303800703d00891500c8df00a03b01400045744644143c3012c928a,
0x11b70cc1b508e1bf0021bd4822f71ca94b0000009145914454414063d13012fe1ba1b207407103909e32e40a0343d032f6c804a06e00407109e28b51a1ba0a143d5104473b407300694b00091500c8df00a4400125f03c644401e5f43c744c040,
0x11467302434720215b603768e07b1870011bf0021bd48294b00003800703d00891500c8df00a4400125f03c644401e5f43c744c0405fc41d03b0140003d13012c922b1f11ba1840db0a707407103e0af47840a03440e3ad6c80591b800d5851ed,
0x10946d40aa6cc07d59108e58906a00044d4453011b518618417c07103909e07d58906a6cd0941b41ed40f0ae5840595530dc6c903418224f40b2ea55a0b44160d06d40aa59109e17d02b54b0f42ff09d40703b1b301d6c503658102343d0255ed,
0x103908c0de1b800d58807d1b70cc6cd0945900aa40f0ae6d50d055308c4170b417e00555b24f18304818105554e06540a0346c80595851ed1b509e00044d4454413011be1bc1ba1b218618417c07103908e24f1830dc55a0b45520ae4160d040e,
0x10d773a37f65d51847c04d28d13a5c009c1480103da1f114b45b1474ab14d37b00700b14f00329300f94b00091500c28b4f30008de43c3eb3d53d022b1f11ba0db0a707100809e0383d50f25ba5056931a86ff05c00054f47740a3372c91f10aa,
0x100091500c8df00a4400125f03c647618673411e44401e5f43c744c0405fc41d48c34d74a1af4071c168f09300043c3d03373012c922b1f11bc1ba1840db0aa0a70710390aa42c7423a15fe0a748404b44e5195c80ac4470303e21095f73c8003,
0x13d03012c922b1f118417e17c0db0a707103900808e11f1482705140e51470b800809e28b4f33d406f69206840a08c3ea0635d00a37150c942102d4094851831761810db56501a54e0ba54d3dd54a02b17c08e1b301d5810231870011bf00294b,
0x10b611618000555515c1830d34110a955d2036cf0a06a01014470303e21095f73c80030d773a37f65d51847c04d28d13a5c009c6980c01480103da1f114b45b1474ab14d37b00700b14f00329300f18700191500c28b4f38df00a0004183eb3d5,
0x10004183012c922b1f11ba1840db0aa07407103e08c01014d1cf14b0fa14911f5140e51470b800808e28b4f33d403817f0ec5ba50554f08c6ff05c14f0038df00a47618673411e00041840a3eb3d03373012c922b1f118417c0db0aa0a7071039,
0x142004e6de0b059b03c1b200d1b914d1b71661b51d358028b43c0aa6c51ba4071c168f0933d10af33631a1870011bf0021bd48294b00003800703d00891500c8df00a47a16c7381ae48222474029145601b6064363390350a62150a501803b014,
0x149e32f49d5bb0471ec1071eb50f1f55670ab38a00048347b47733833633432c1f21f01ee1e80a708e0ff5c60783e138d70b1023d80714170b45be05155b24f7030b31830483d406f40f39554e06569206840a0b63ea05b17d01a6a80c356402d,
0x10aa24f1830dc55a0b45520ae41610240e0b370a0787020515c70a65bf0571ea1071ed0475ba5056ff05c1f55670ab38a47618673411e47a16c7381ae48222474029100040a3371f21f01ee1e818618417c0db0a703909316a3320da6fe505331,
0x116c7381ae47618673411e03b01400041841040a33832c2c91f21f01ee1e818418217c1460db0a703e0080ae15c5541166980c01800053da1f117f2ac18700103800703d00891500c8df00a03b01400041841040a3d52c918418217c14603e008,
0x103b0140006fa41841040a3eb3382281f21f01ee1e818417c0db07403e0aa00518111617f0a455515c6980c03da1d81ea1071ed0475ba5056ff1a33d50aa1f55670ab38a33408e33709303800703d00818700191500c8df00a48222474029147a,
0x11474ab3d118400905033408e3ec34b33709300700b53030714f00318700136d4b936f4e20a62150ab38a0a50184400125f03c622a2fb22741b03800703d00891500c8df00a2c802f47618673411e47a16c7381ae48222474029132d1350e1150,
0x11eb0575c60785be05170b1027030b31f55670ab38a47a16c7381ae48222474029100041640e3371f21f01ee1e80db0a70934346020617463b64524ae4880a241c4227102be3e61713d81bc7020515bf3fa70d39f3e31016a120355c0d31820ae,
0x118700194b0001f556747618673411e47a16c7381ae48222474029145601b60643633903541907022a2fb22741b03800703d00891500c8df00a2c802f0a62150ab38a0a50180e115003b0140003012281f21ba1840db07407103e0ae1071ed0ef,
0x154e06569206840a0aa4110a96cf0a04470305f73c873a37f47c04d5c015832d1351e90336fb0275b70213ea05b17d01a4732436a80c356402d73114642004e5ec0256de0b043c02359b03c58001d1b205e1ef4e71f108c00700b53030714f003,
0x138a0a501822a2fb22741b03800703d00891500c8df00a2c802f0e115003b0140003012281f21840db07407103e0331f11474ab3d118400905033408e3ec34b3370933db0c069915c4170b45540a455b24f17e0051830481810553d406f40f395,
0x101e4400126064365f43c75f03c607300694b00022a2fb22741b03800703d00891500c8df00a2c802f0e115003b0140003012281f21840db07403e0502e333631a1f01071ed0f91ef1621eb12d1e912c1ba0ae94b0001f55673390350a62150ab,
0x10140003012281f218407403e08c38133631a3390c545706c1ba21494b00091500c8df00a22a2fb22741b0dc0745d10630e11500003ea3012c92281f10da0aa0a707103903339542004e40a0346de0866c804a40e32c06e00407103345601b444,
0x104d5bd0915b50874893b64853a147d37f4793574711963d13d71f05097473c274320973b19273712a72f1290dc0740db0505134bd14f00307300694b00022a2fb22741b03800703d00891500c8df00a2c802f0a62150ab38a0a50180e115003b,
0x13390731bb33344c0405fc41d00094a4413d130022b1f10db0a70740710334327150c933631a3390c560701b45708606e0040710336df04e4210c35d10636a905b3eb1e900549400901c3e71223e30ac3db09c3d70ed3cf0795cd0535c904b5c1,
0x11f10a70390710b370205140f07f5bf07169708300047b3d83372c91f10a70390501f61831611870010009143001bc1b318417c03608d5843e91b61e62ff09d1b301d6c503658102343d0255ed1467302434720215b60371bd4822f71ca4443d1,
0x100303800703d00844048c3390731bb3330a62150a501894b00091500c8df00a1f556747618673411e47a16c7381ae48222474029103b0140003373002c922b1f11840db0aa07407103e08e10270a0784170d85c70ff69f1000004833e03372c9,
0x12ed48404b70a0787020514741375c80c75c70a65bf0575b813200700b14f00329300f8df00a47a16c7381ae4822247402910003da3d03372ff2c922b1eb0db0a707103905005c6fe50540b4d05bb03800939e3d538d3e00713d80503d103314f,
0x11bb33330108c94b00091500c8df00a2c802f0e115003b0140002281f218407407103e0571e028b41800400e3e31a00033193d32fa6d707200939e6c720544f0a73e01003d808343f0d55ff42c69e0d869607f5ef35f7423a141610240e0b3732,
0x117c03618111518316159b03c58001d1b205e1ef4e71f108e48c34d45601b48222447618674a1af60643674029173411e3390730da21414f0033030201f55670a62150ab38a0a501833604c1bd48236d4b922a2fb22741b03800703d0082f71ca,
0x16cf0a04470305f73c873a37f3d107b47c04d68f0f45c01584070641e906b6fb0275d00a34732433ea0e37150c97311462fe02942102d4194254115694094855ec0252fb2e02f93d22fd36956501a55d26a55537554d3dd54a02b6de0b043c023,
0x14365f43c75f03c600022b1be1bc1ba0db06f04722200946e40f07f3e71dd6970836db0d93d938d28b4f34530613e01003d406f60343469e0d86920687463b641610240a05c48805370a0786fe5055cc1335c70ef5bb0471ec1071eb0503db154,
0x131106e00407105733604c1bb33330108c0a62150ab38a0a50185134bd14f0030730061bf0021bd48294b00036d4b922a2fb22741b03800703d00891500c8df00a2c802f0e115003b0140002281f218407403e05044545601b44401e440012606,
0x149400901c3e71223e30ac3db09c3d70ed3cf0795cd0535c904b5c104d5bd0915b50874893b64530614853a147d37f4470304793574711963d13d71f05097473c26033c174320973b1925f73da73712a72f12944f3a70dc0740db0471b306e2f9,
0x11840db07407103e0350353381260a62150a501832d4b53312943332950003012c922b1f31840db0aa07403e05705c6fe2ce40b4d05bb0383d50e95840a55f10121b41974410fe2ff0e36de08645601b6064327150c94210c36a905b3eb1e9005,
0x11ce40f21c5bb1115d31e40aa05745804948c34d45601b47a16c44401e47618644001260843774a1af6064367381ae5f43c773411e5f03c65665441870011bf0021bd48294b00040552103800703d00891500c8df00a03b0140003012c922b1f3,
0x140552122a2fb22741b03800703d00891500c8df00a2c802f1f20500e115003b01400030122818407407103e07103c1b21ed1bb1d659a0b01b506a58405959c4953ed19f6df04e58807d6c90346e11a16ab0c442117c6cd09440b19b4230605d1,
0x13d10980a62153cf1b359713658b0955871425810230ab1e533809757f2043e31674530614470304430bf43d02547119643b0425930856033c15f73da5f33145ed35e72f1295eb35d1ba21444f3a70dc0740db0350a50185134bd14f00394b000,
0x11f30dd0a706f05732c40f21c45601b47a16c44401e4400120aa0576064367381ae5f43c75f03c694b00091500c8df00a0003012c922b1f31840db07407003e0350bc5d00c54210c345706c6a905b3eb1e900549400901c3e726f3db1b43d71d5,
0x10a501818700107300694b00022a2fb22741b5b50ab1f205040552103800703d00891500c8df00a2c802f0e115003b01400030122818407403e07322474025e4830785fd04070b04444d1106d50d05c713d33809747119672f12900041630122b,
0x14b533129433329500094a22b1f31ba0db0aa0a407403534d48d0a374a23271503260701b4570866df04e5d10bc42102d56501a17c24f55a0b441605718304854e0650a621540a5060ab1e533809747119672f1290dc0740db03506e004071071,
0x10aa03507000444c04044401e44001206f0475fc41d5f43c75f03c60a50185134bd14f0035665441870010730061bf0023030201bd4824055212f71ca1bb33394b00091500c8df00a0003002c922b1f31840db0740390570a13381260a621532d,
0x10011bf0021bd4822f71ca1bb33394b00091500c8df00a0005853002c91b218417c07406f0290292fb2e02f93d22fd36917c0361b21e61b708d5843e92ff1b93ce01c0081396c30ca3ed19f43b0426ab0c45eb3c442306072e1965d31e44701e5,
0x13a17432090dc0740db0570e11500003d13002c922b1f31b218407406f0390712701491631470b85190e691500c18105518304854e06528b4f33d406f6920688df00a00040b4084062c903900906000517f2a91811951830691b41ed1b9089187,
0x104658502917d02b54b0f468e07b00700b29300f18700191500c8df00a5b50ab33809740709b5b70214732437311054092a85b91374752ed73314741117b5c104d47d37f73b1924191685c904b0a62150ab1e547119672f1294055210a5018485,
0x100044140a3002c918407406f03e06251828d34265c0d765830400200e0090600051e03e31013db0c03d31d96a120369915c69128755c0625540a454c0eb17e00528b4f31830481810553d406f54e06569206840a0565ba2ce6ff0195f1012441,
0x15b50ab40552133809747119672f1290dc0740db05703800703d00891500c8df00a0e115003b01400040a3002c922b1f318407406f03e08c1a854e0ba6920f217c0293d440b58404694b00003800703d0081b306e2f931191500c8df00a03b014,
0x17311050dc07400700b28b4f33d406f69206840a08c06e0040712140db0571bb33307300694b0003010731f205022a2fb22741b03800703d00891500c8df00a2c802f03b0140e115000044122818407403e08e2ce6ff0195f10124410625bb056,
0x117c0291b41ed5840462fe0fe29300f1bf0021bd48244f3a743f0d55ef3c54470305f73da3380971b306e2f93113ec13914d37b14b45b0090604092a85b91374752ed73314740709b5b70210a62150ab1e547119672f1294055210a5018473243,
0x107403e09d0c55d10bc4570864210c36df0e36a905b33809747119672f1290003ea2ff2c92281f30dd0a706f0390930866df0e34560c53eb17f0051e05d10bc3e31a03db1543d32fa42102d6d718d6cf1276c730d56501a59206d58a0d4582121,
0x10046033c15f73da73314773110572f12907121444f3a70dc0740db0571bb3333010731f205022a2fb40552122741b0380070a501800700b14f00329300f03d0080730061bf0021bd48294b00091500c8df00a2c802f0e115003b014000228184,
0x112728d13a6ce1541480103da1f11474ab3ea0932fe1971b50a55850e944108e28b4f314b45b14d37b3d406f00906069206840a08c3d10714092a840709b5b91375b70210a62151b306e0ab1e52f93114530614470304752ed47324347119606e,
0x12c11f468d2d56c20f34043e56e11a142301703e09d56654418700191500c8df00a2c802f6064366084370003012281f21840db0740500051831d217f23e00056418618418017c03018d6d61a05920fc3e21091b800d0030d71b70fb65d51858b,
0x11eb12d1e912c1ba05e1b303c59a0b06df04e4211405640301ef4e71f131a3370e46f903e47119618126b72f3c455c22d5ea04241907043a0ca07000406f1c845804945601b33906722a1ac0a62151f55670ab38a0a501807300694b00017d14a,
0x12c50f168e07b6920f23d01873d454a2262fb22b0670a62153381260ab14b33329533129432d4b51f20500a50184043e54230175665442c11f468d2d503e09d18700191500c8df00a2c802f22d1700e11500003012281840db0740571071ed0f9,
0x12f72c52452c32f569d3fe69527c6912b23df3343d70ed3d31d71f05095c50b15bd0915b91370a62150ab38a2c11f468d2d518700191500c8df00a4752ed73314747935773712a48138473f12b0002c91f21840dd0a403f0502c82c33432c70e2,
0x10f05134bd14f00317d14a2c11f468d2d518700191500c8df00a47618673411e00040a3d03372c922b1f11ba1840db0aa0a707103f0500870a62155b40fd0ab14b1f205047119672f1294043e591500c8df00a0002c91840dd0a403f0612c82c7,
0x13010570da0740dd06103e09d0a501894b00091500c8df00a2c802f0e11500002281f218407405c1465ec02573024343c09e4720273ea05b6fa0646a846840616e2c226354b12f3d403817e0055ba5051830481810556ff05c54e1c300901c3cf,
0x11f005e0700041ef46506f04744c04044401e44001233906747003e22a1ac6f80e40a621533604c0ab38a0730061bf0024043e55f03c65f43c75fc41d36d47e74c1484230175665441b303617d14a2c11f468d2d51870011bd4822f71ca1bb333,
0x11bb3333010570da0740dd0612c11f468d2d503e09d94b00018700191500c8df00a2c802f0a501822d1700e115000022818407403307d6cd0d63d93905890de2fe1e66971181b80691b72e12c636818208240616e54b52b54f18a40a0503d1033,
0x14050585eb35d0dc0740db02f9150132280330e115003b0140006de2c81f11840740350456064365f43c75f03c603d0081870019150130002291840db02f2c82c33432c70e22c50f168e07b6920f23d01873d454a2262fb22b0350ab14b1f205c,
0x15c50b148138473f12b5c904b4853a17432095cd0530a62150a50184893b67473c23370c942102d56501a17c00518150a41d0316033c11834b117f4e941102c5f73da4190245ff36118700103800703d00871427903f3e50ab1e547119672f129,
0x10585eb35d0a50184893b67473c20dc0740db02f2280330e115003b0140003012c81840740400cd59a0b01ba31b3eb36307000400901c06f0865134bd4563fd14623314f00333831a3e71223e30ac3df3343cf0798df02e07300694b0005b5087,
0x102d56501a17c00518150a17f4e91834b136b4b618700107300694b00041102c5f73da4190245ff36141d0316033c122741b03800703f3e503d00891501370507747d37f73b19270d08b4853a17432097110a20a62150ab1e547119672f129405,
0x10dd0a407403546e0084ab14623314f00300700b3e726f3db1b43ea0cd3d124b8df08128b4fb59713658b09559a0b01ba31b44444707000440f4ac06f08622b19e45309044f05d44704f4563fd3380973352961f23fc1f10356df04e60703d421,
0x11054752ed73314703800703f3e503d0089150135b50875bd09147935773712a5c104d47d37f73b1925c904b4853a17432095cd0530a62150ab1e547119672f1294050585eb35d4893b67473c25134bd14f0038df00a03b0140003012c92291f2,
0x10140003012c92291f30dd0a707104506c1ba31b07000406f08645603233831a3370c97140a348c34d6df04e74a5134210c35d10636a905b3eb1e900549400901c3e71223e30ac3db09c3d70ed3cf0791f05093d142807300694b000473243731,
0x10585eb35d03d0089150135134bd14f0038df00a43b0436f903e43d0416fb02747324373110544310c70115e47935773712a44704f70507747d37f73b19244f05d70d08b4853a174320945309033809747119672f1297110a24893b67473c203b,
0x11500005b440a3393012291f306f04734d48d0a35d10bc74a5137150324210c345706c6a905b3eb1e900549400901c3e726f3e31673db1b43d71d53d10983cf1b357f20459713659308558b0955871425810231ba31b94b00003800703f3e5405,
0x12150ab1e54050585eb35d0a501847119672f1290dc0740db02f2280330e115003b0140003011840740570327140a345708648c34d5d10bc6df04e74a5130004203393012c92291f30a706f03905001944104a6fe2ce6c90345bb0565f10160e1,
0x123640f39542005028b4f31830481810553d44d000906054e06540a04706e0040710453380971f20358df00a2c804018700107300694b0004070155ed35e4090c85ef3c541102c5f73da4190245ff36103800703f3e503d0089150135b50870a6,
0x19150132280330e115003b0140002c818407402e07c40a48700901c06e0045134bd07131b14f00333831a3cf0798df02e07300694b00003f3e59150130ab1e54050585eb35d5b508747119672f1290003362c82291f11ba0dd0a70740353013d8,
0x11870010730064070155ed35e41102c5f73da4190245ff36141d0316033c122741b03800703f3e503d00870d08b4853a17432097110a20a62150ab1e547119672f1294050585eb35d0a50184893b67473c20dc0740db02f1bb33330105794b000,
0x11462338df1492fe1971b506a1b303c28b4fb5880b559a05a40a4872f931144444706e00440f4ac22b19e07131b45309044f05d4563fd3380973352961f23fc1f10353370c960703d42102d56501a17c00518150a17f4e91834b171427936b4b6,
0x170d08b5c904b4853a17432097110a25cd0530a62150ab1e547119672f1294050585eb35d0a50184893b67473c20dc0740db02f1bb33330105794b0009150132280335134bd14f0038df00a2c802e0e115003b0140001f21840740350b800809a,
0x17140a348c34d74a5134210c35d10636a905b3eb1e900549400901c3e71223e30ac3db09c3d70ed3cf0791f05093d14280730064732437311054752ed73314703800703f3e503d0085b50875bd09147935773712a7050775c104d47d37f73b192,
0x115003b0140004211840740080162ce5bb0565f10160e11500006fe5b440a2291f301c0165f02ce40b4d05bb0383d50e95840a56ff0191b41974410fe2ff0e31b306e6de0862f931106e00445603207131b45309044f05d44704f33831a3370c9,
0x10293ea05b17d01a6a80c356402d03800703d0085b50878df00a1b306e2f931103f3e506e00407131b3380971f20351bb3333010570a62150ab1e547119672f1294050585eb35d0dc0740db02f0a501807300694b0009150132280332c802e0e1,
0x13e55b50872c802e06e00407131b3380971f20351bb3333010570a62150ab1e547119672f1294050585eb35d0dc0740db02f0a501807300694b0009150132280330e115000040a1840740294f328a24a40f3953d44d040a01c6ff019441046585,
0x10089150132280330a50180e115003b0140001840740381543da1f16cf1271474ab58a0d43ea0e33d119d1b41ed2fe0fe5840461bf0021bd4821bb33300700b00094a8de6df44e44644143e43c3d53001b207406f00801c0196fe01c44106203f,
0x10776fd25c6fb0270a62150380070ab1e503f3e54893b64853a147d37f4752ed4090c84732434070154711964050587473c274320973b1927331475ef3c57311055ed35e72f1295eb35d0dc0740db02f1bd4821bf00207300694b00018700103d,
0x134d5d10bc74a51314b45b28b4f342101614d37b1810553d44d000906054e06540a0291b306e2f931106e00407131b45309044f05d44704f43f15643d0413380971f203529300f14f00300700b8df00a2c802e1bb3333010577110a270d08b705,
0x12ca2c82281be07503e03c01618d6d61a05920fc3e21091b800d0030d71b70fb65d51858b12728d13a6ce1541480103da1f11474ab3d107b68f0f454a02b17c0305654266a83453ea0e32fe1971b50a55850e944101c6de0864560327140a348c,
0x13ec1392fe2980091941ba4fe2fd27e2fb2f92f92b52f72f86e11a16c20f34230174043e51bd3591bf00294b0009151b100056730107503f0184b245917d22a2fb43a4144220c422741b4054740380076aa53d68d3dc0e115003b014000567548,
0x14645665442cb00918700103d0080740380009142c82281be18403e0290740dd35d0db48f5ea0423390ad43a41422a2fb4054af22741b03800703f01856654494b0002cb00918700103d0089151b10740380e115003b01400030122818401c349,
0x194b0290e115003b01400022818403e02b0282262fb8de00c22b0889140000e115000094b22802907643b4b222a2fb57f4e445917d2270281bb08142248d8de00c03c0969140291bd2dd30101c0740380e11500002c82281be18403e016016549,
0x12281f207501105428a0111463910094550da0742262fb0dd3640740380e11500008de4053392c822a2281f218400a0740dd35d0db48f5ea0423390ad43a41422a2fb4054af22741b0380072cb00903d00891500c8df00a2c80160740381bf002,
0x10e11500009148de3392c822a22818400a0288de00a2262fb22b01107403830101c4043e542301756654418700103e02b0e11500009143392c82281f21840164b24591bf43a1bb7171fe6f80e433604c36d4b91bd2dd00091442240533930022b,
0x15b70211b303671635c47324317d09948e3c373114628b0543d454a74c1480a62155ec1b51463910094550da0740a505f2262fb0dd3641bd2dd30101c0740381bf00294b0294043e50ab14b5d32761f201642301756654418700103e02b22d170,
0x100022b1be1bc0750214e41bb2b857e07600043a1be1bc0750164a71ba35559d14459b0f758509f45804945601b4400126084376064365f03c600022b1be1bc0db0750111ed5841e31bb4a71b52a744128c59d14443d11a40709b4580d16fb027,
0x14b068d2d55665442c800a4043e52cb00918700103d00891500c3ec1696080f88df0282262fb3382d122b02143a01603e02b1bf00294b0291bd2dd30101c07403803b01422d1700e115000022818401135d0dc0745ea0420db01143a0160e1150,
0x10071593d12113382d122b04243a41494b00007403803800703f3e54050585eb35d0dc0740db02f03d00891501322801103b0140e11500002c818400a5852c33432c70e22c50f168e07b6920f23d01873d454a0da0742c11f44230170dd3646aa,
0x100134d74a23248d03a60703d5d106342102d1f03fc3eb13156501a1f342b59b0f717c0053cf2d61ba36a4563fd1834b118150a17f4e918700141102c5f73da4190245ff36141d0316033c10a42150a703e6f80430ab1e547119672f1298df080,
0x15ef3c54070155ed35e8df0800071593d121140a37a2c800a03800703f3e503d0080a42150a703e6f80430ab1e547119672f1293382d122b04243a4144050585eb35d0dc0740db02f94b0009150132280110740380e115003b0140001ba1b2184,
0x119672f1293382d122b04243a4144050585eb35d0dc0740db02f94b0009150132280110740380e115003b01400030118400516b1bd3181bf00259b0f745603271403f48c34d74a51342102d56501a17c1241f11081f342b3cf3730090604090c8,
0x11ba29300f28b4f33d44d059b0f745603271403f48c34d74a51342102d56501a17c1241f11081f342b3cf3730090604090c85ef3c54070155ed35e8df0800071593d121140a37a2c800a03800703f3e503d0080a42150a703e6f80430ab1e5471,
0x10ab1e547119672f12940a37a2c800a3382d122b04243a4144050585eb35d0dc0740db02f94b0009150132280111bd2dd3010050740380e115003b0140001b318401707f40e2dc6970833d947700200e0052383eb1311ba0011b32972f70a86c5,
0x15eb35d0dc07494b00003d0080db02f9150132280111f54a607403803b0140e11500001840055e52f629717c1241f11081f342b3cf3730090604090c85ef3c54070155ed35e8df0800071593d121103800703f3e503d0080a42150a703e6f8043,
0x11f342b14b45b28b4f314d37b3cf3733d44d000906040a37a2c800a29300f14f0038df0800a42150071590a703e3d12116f80433382d122b0420380070ab1e543a41403f3e54893b64090c84070154711964050587473c25ef3c55ed35e72f129,
0x10010a61ea1075c60521ef0df1ed1334822245cd14574025e7100905fd02a45242a4173305974eb3e147d3e756300200e0052383eb1311ba0011b301759b0f74560321e906b71403f5d003a48c34d74a51342102d56501a17c1241f110852b164,
0x118400591500a0002c800f41718400591500a00003e00c43a18400591500a0002c300000091500a00094b00900991500a0002cb00b00c8df00100091500a00f8df0010002930030038df00100014f00800b8df0010000070071eb1840050008df,
0x18df0010090110003cf01a1390090110003ec0173e591500a03e00c00040401535994b00903e00c0001bd00026303e00c2c300000017f01402094b00900030300200294b0090001bf00600694b00900007301340818400591500a000009011539,
0x16064362262fb1bd0001bf0060e115007301303e00c18400591500a22d17000033922a2281f21ba0db0740173e61840053ec0170005660242ec91500a1840053ec01700042300b4af2cb00b40401500003902037b8df00100901100014d01c373,
0x158807d5813ac1b90891b708d4440265b60375840597020391f03d60700044400190a421506f1066fe18f0a71ac3d018747a16c7381ae6c903440b2c73d454a6cd09440f2cc5523e43d80925f43c73000841f55670ab16042114056429f3ea07e,
0x10924761863d454a74c1486064367402915fc41d7381ae5f43c773411e30008428b0541463912262fb07301342300b03e00c00700700901118400529300391500a22d1708df0010e11501bd00000033922a2281ba0db07402800d1b506a1b301d,
0x140007000444c04444402606f04a70a0787020514400190a62156fe5050a50e85c713d5bf0bb5bb0565d32761f20170ab16042114041728900400e40f2cc6c903456429f55a4d90034775523e440b2c748e3c33ea07e4822243e015147a16c3d8,
0x107402600d1b70cb1b301d1b90fc1b506d5872575810f659325b44f05d44310c06e00443d11a70d08b70115e07131b6fb02747324373110547935773712a4853a17432091bd0001bf00607301394b0090006d76cb6c533922a1ba0dd0a7074017,
0x12150a70176d60756ca1fa6c403b41822d40c2ca40616e55d3275513e254b3263e308a3d70bd3d108f0ab3bd5ff3615f33145ed35e0dc0740db0283000842262fb0730130070071bd00094b00903e00c1840050e115091500a00033922a2281ba,
0x100033922a2280db0740282150a53d30a71ac3d01876c903440b2c73d454a3000840ab16042114056429f3ea07e6064362262fb94b00903e00c1840050e115091500a1bd00022d17000022a2281f21bb0db0740170040711751f219806f1b80a4,
0x15bb0565d32761f20170ab1604211406c903447324356429f58009840b2c773114648e3c33ea07e4761863d01873d454a5ec11474c14860643673411e3000842262fb1ba02607301394b00942300b03e00c18400591500a22d1700e11501bd000,
0x10ab3bd47119672f12959b0cd3eb4ab3d108f5ed35e0dc0740db0281463912262fb1ba0260730130070070090110e115040401591500a1bd00018400500033922a2281f207401702307000443d11a06f04a6fb0274400190a62156fe5050a50e8,
0x108a4711960ab3bd7432095ff36172f1290dc0740db0281ba0262262fb30008407301340401503e00c1840050e115091500a1bd00000033922a22807402705a06e0044560c50710ca5d106343b0431f05096f903e0a62150a510d6c20f3300084,
0x13d654a29c0a42151f55673d00b20ab38a4400125f03c61bd0001bf0060e115003e00c91500a1840058df00100033930122b2281f21ba0db0a607101712506e0040a42150710720a708744f4495b40fd1f20176d607541822d55d3274853a13e3,
0x100c91500a94b0091840058df00107301342300b3030024040153cf01a1bd0000003392280db0740281040a42155b40fd0ab14b40401503e00c0006f94701f30a60261ed1b301d5840595810236c903443d38640b18a5b603754e52b1b51a71f0,
0x10dd0a406f01718a40a03454e52b6c83d354a29c0a42151ba0173d00b20ab38a1f302647119672f3c46f80435ea04243a0ca07000406f3e745804945601b44401e4400120a70676084376064365f43c75f03c62ff2b66c20f330008422a02703e,
0x13df3343d70ed3d31d740616e5c50b15bd0915b91371f050954b3260a62153d14280ab38a4732437311054752ed73314747935773712a47d37f73b19248138473f12b4853a17432091bd0001bf00603e00c18400500044a44243e43c3011f21ba,
0x11bd00018400540401500033922807401e0870a62155b40fd0ab14b40401503e00c0004701f30a400d00d1b91301b70cb1b512158f25858725758330d6d213e6ca1fa6c63941b301d41430940c2ca4084865810f65594d85513e254d4d56c403b,
0x14793574430bf4752ed43f0d547324343d02547119643b0427473c27432095fb40273b19273712a5f33147331475ef3c57311055ed35e72f1295eb35d0dc0740db02822a0276c20f36e11a13000840090118df0010730130e115042300b91500a,
0x100d0c545705a5d106359b0cd3eb1e90054943e71223e30ac3db09c3d70ed5cd0535c904b5c104d5bd0911f05090a62151ba0173d14280ab38a1f300d0a50c648e3c374c1b07170d16090494591c806e0040710ca4893b64853a144b10a47d37f,
0x15034402c03d01874443d13d454a5ec11474c14874a1af74844f60443573411e2ff2b66c20f33000842262fb36e21933901e1bd0001bf00603e00c07301318400542300b30300291500a94b00922d1700e11503cf01a40401500022a2280db074,
0x10974711960ab3bd5ed35e72f1290dc0740db00d2262fb33901e4040150e115000022a2280740234ed59857a1b41ed1bb0981b301d6dd52e58405958102341f5710700046c903443d2235624dc06f3e740b2c77311464583034561ff4545573e8,
0x150d14b26614720f66a56252641e00200e00523829300314f00814d01c0070070090118df0010003ea3e30261fe33631a7160c61f03d648e3c374c1481f55670ab38a42300b0003381f20db0a500d31a3370e41f05096f903e0a62150a510d1f3,
0x13e745804945601b4400124443d16084376064365f03c62ff2b66c20f330008433901e22a02394b00903e00c1840054040152c800f17f01403902007301342300b3030023cf01a91500a1bd0000002280db07400356552e2686722ad14801028b,
0x13d133830122b1ba0dd06f0021071ed0f91eb12d1e912c1ba05e1b303c59a0b06df04e42114056429f3ea0263e23271f131a55c22d3370e41ef3f24190706f903e0a62150a500d1f55670ab38a1f309747119672f3c45ea04243a0ca07000406f,
0x11924853a17432091f131a3371fe7160c60a401744b10a5fb4024430bf5f331443f0d55ef3c543d0255ed35e48e3c374c1b06090494591c86e11a10ab38a1f309747119672f1291bd00094b0098df00100901118400503e00c91500a42300b000,
0x16090494591c86e11a194b0091bd00003e00c18400542300b00033830122b1ba0dd06f0010d233506633316a3311a25ba01f6fe0224761867341125f101244104a6c90343d429d40b18a54e52b54a29c4732437311054752ed73314747d37f73b,
0x11ee1073344101eb3d41ed2e232d0f51b80c11e91f31b301d5810f66c403b40616e54b3263d10021f131a3371fe7160c60a401743d0255ed35e43f0d55ef3c54430bf5f331444b10a5fb4021f55670ab38a1f309747119672f12948e3c374c1b0,
0x11070a62151ed0f91ef1621eb12d1e912c0a51131ba0011f55670ab38a06e0041f30970710ca47119643b04272f1295eb35d0dc0740db00322a02333901e6c20f330008440401594b0090730130e115091500a1bd0001840050002280740025f2,
0x100400033800701856602403e00c0740030003010060211bd0001bf00607400300022b0040161bd0001bf00607400300043a0020022290010000740030740db4370dd35d60907a5ea0580e115042300b4040150002290010e433631a6f903e1f0,
0x13d400b4360da00000060600811e0da0000007340060740e11500dd0080000da00020d91500a1840051bd0003010060001ba00936440401507400333800722b0040000dd0082fb0e115022900122b0040002260022d194b00907400343a00222b,
0x100c56400900042100309f07400358400a00044100529f1840053ea0060005640091771ba0093d400b00058400a2c718400591500a3d400b00040b00807e2260026060080003ea00618673400600047600154a22d17022900122b0040da000000,
0x105640b0081f20035ba0000000005050ab0054760016ff0060005ba00018f2260020da0003d400b6ff0060001f200316022b0044210030000ab0050193380074410050006ff00614003e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    6 ≤ t :=
  size_of_unsat2 4 5 fn rows (by decide) unsat

end CoreOne

-- Adapted from 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/Outside/V_meta_77294__k8.lean.
-- Port the general one-gate and two-gate restriction lemmas.
namespace Restrict
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



end Restrict

namespace Relabel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Adapted from 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/MetaComplexity/Helpers/Support.lean.
-- Port the append lookup lemma used by rel_step.
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

-- Adapted from 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/MetaComplexity/Helpers/PermInputs.lean.
-- Port the relabeling theorem and exactly its supporting definitions and lemmas.
/-- The renaming of wires: input wire `w < n` goes to `π w`, gate wire `w ≥ n` to
`w - n + m`. -/
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

/-- A gate with its wires renamed. -/
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

/-- A circuit with its wires renamed. -/
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

/-- One gate evaluated on a wire list. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The invariant: the wire lists match along the renaming. -/
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

/-- Renaming inputs along any map keeps the circuit size. -/
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Relabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The witness proof pattern is adapted from commit 6d279714c31498d52d4764de0250e343c96e951e,
-- lean/PEqualNP/Outside/V_meta_70564__k6.lean, with the seven-input function and a new witness.
def fn (x : Fin 7 → Bool) : Bool := (333527085630492594252196150614050777736 : ℕ).testBit (tableIndex x)

def wit : Circuit := Circuit.mk [
  Gate.mk .or [1,3], Gate.mk .or [7,5], Gate.mk .and [2,4], Gate.mk .or [8,9],
  Gate.mk .and [0,10], Gate.mk .and [1,5], Gate.mk .or [3,12], Gate.mk .and [2,6],
  Gate.mk .and [13,14], Gate.mk .or [11,15]] 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩


def gtrue (x : Fin 6 → Bool) : Bool := fn (Restrict.insertBit 6 true x)

def efalse (x : Fin 5 → Bool) : Bool := gtrue (Restrict.insertBit 4 false x)

def etrue (x : Fin 5 → Bool) : Bool := gtrue (Restrict.insertBit 4 true x)

def row {n : ℕ} (r : ℕ) (i : Fin n) : Bool := r.testBit i.val

def perm : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem zero_eq : (fun x : Fin 5 → Bool => efalse (x ∘ perm)) =
    (fun x : Fin 5 → Bool => (4274845896 : ℕ).testBit (tableIndex x)) := by
  funext x
  revert x
  decide +kernel

theorem zero_floor (t : ℕ) (h : HasCircuitSize 5 efalse t) : 7 ≤ t := by
  have h' := Relabel.relabel_size perm efalse t h
  rw [zero_eq] at h'
  exact CoreZero.core_lower t h'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem one_eq : (fun x : Fin 4 → Bool => etrue (Restrict.insertBit 3 false x)) = CoreOne.fn := by
  funext x
  revert x
  decide +kernel

theorem one_floor : ∀ t, HasCircuitSize 5 etrue t → 7 ≤ t :=
  Restrict.size_ge_add_one_of_restrict etrue 3 false
    ⟨row 4, by decide +kernel⟩
    ⟨row 0, row 15, by decide +kernel⟩
    6 (by rw [one_eq]; exact CoreOne.sub_lower)

theorem gtrue_floor : ∀ t, HasCircuitSize 6 gtrue t → 9 ≤ t :=
  Restrict.size_ge_add_two_of_restrict gtrue 4
    ⟨row 5, by decide +kernel⟩
    ⟨row 0, row 31, by decide +kernel⟩
    ⟨row 0, row 31, by decide +kernel⟩
    7 zero_floor one_floor

theorem lower : ∀ t, HasCircuitSize 7 fn t → 10 ≤ t :=
  Restrict.size_ge_add_one_of_restrict fn 6 true
    ⟨row 12, by decide +kernel⟩
    ⟨row 0, row 63, by decide +kernel⟩
    9 gtrue_floor

end PEqualNP.Outside.V_meta_109309__k10

theorem PEqualNP.Outside.V_meta_109309__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (333527085630492594252196150614050777736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (333527085630492594252196150614050777736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109309__k10.upper, PEqualNP.Outside.V_meta_109309__k10.lower⟩
