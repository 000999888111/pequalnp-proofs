import Mathlib.Data.List.Sort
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

namespace PEqualNP.Outside.V_meta_97077__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

section
variable {d y : Nat}

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  [(0xaaaaaaaaaaaaaaaa + (0xaaaaaaaaaaaaaaaa <<< 64) + (0xaaaaaaaaaaaaaaaa <<< 128) + (0xaaaaaaaaaaaaaaaa <<< 192)),
   (0xcccccccccccccccc + (0xcccccccccccccccc <<< 64) + (0xcccccccccccccccc <<< 128) + (0xcccccccccccccccc <<< 192)),
   (0xf0f0f0f0f0f0f0f0 + (0xf0f0f0f0f0f0f0f0 <<< 64) + (0xf0f0f0f0f0f0f0f0 <<< 128) + (0xf0f0f0f0f0f0f0f0 <<< 192)),
   (0xff00ff00ff00ff00 + (0xff00ff00ff00ff00 <<< 64) + (0xff00ff00ff00ff00 <<< 128) + (0xff00ff00ff00ff00 <<< 192)),
   (0xffff0000ffff0000 + (0xffff0000ffff0000 <<< 64) + (0xffff0000ffff0000 <<< 128) + (0xffff0000ffff0000 <<< 192)),
   (0xffffffff00000000 + (0xffffffff00000000 <<< 64) + (0xffffffff00000000 <<< 128) + (0xffffffff00000000 <<< 192)),
   ((0xffffffffffffffff <<< 64) + (0xffffffffffffffff <<< 192)),
   ((0xffffffffffffffff <<< 128) + (0xffffffffffffffff <<< 192))]

def word64 (hi lo : Nat) : Nat := (hi <<< 64) + lo
def dom_127 : Nat := 2^128-1
def goal_127 : Nat := (word64 361701078944003959 375774827781764983)
def roots_127 : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
def basis : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320)]

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def xsM := roots_127.map (· &&& dom_127)
def goalM := goal_127 &&& dom_127
def pairsG : List (Nat × Nat) := [(41, 9), (35, 34), (107, 106), (38, 6), (38, 34), (38, 36), (105, 104), (105, 97), (105, 73), (103, 101), (39, 37), (35, 33), (41, 33), (41, 40), (102, 100), (102, 98), (102, 70), (99, 98), (99, 97), (43, 42), (44, 12), (44, 36), (28, 24), (25, 17), (25, 24), (116, 52), (115, 114), (27, 26), (113, 112), (113, 97), (28, 12), (28, 20), (113, 49), (44, 40), (110, 106), (29, 13), (29, 21), (109, 101), (109, 77), (30, 22), (30, 26), (108, 104), (108, 100), (108, 76), (81, 17), (85, 69), (85, 21), (59, 58), (83, 82), (60, 52), (60, 56), (61, 53), (81, 80), (81, 65), (62, 58), (57, 56), (79, 77), (67, 65), (67, 66), (78, 76), (78, 74), (78, 70), (71, 69), (71, 70), (75, 73), (75, 74), (51, 49), (94, 90), (94, 86), (93, 77), (45, 13), (45, 37), (92, 88), (92, 84), (46, 42), (92, 76), (91, 90), (3, 1), (51, 50), (89, 88), (54, 22), (89, 73), (54, 50), (54, 52), (87, 86), (55, 53), (85, 84), (57, 49), (14, 10), (23, 21), (116, 112), (117, 53), (19, 18), (19, 17), (117, 101), (15, 13), (118, 86), (118, 114), (14, 12), (116, 84), (14, 6), (121, 120), (11, 10), (11, 9), (123, 122), (7, 6), (7, 5), (124, 120), (126, 122), (3, 2), (25, 9), (23, 22), (116, 100), (123, 114), (89, 9), (89, 17), (89, 24), (89, 65), (89, 72), (116, 48), (123, 120), (89, 120), (89, 77), (89, 80), (123, 106), (123, 90), (89, 90), (91, 73), (124, 52), (87, 84), (87, 82), (87, 70), (87, 69), (124, 56), (87, 22), (87, 21), (85, 101), (85, 86), (124, 76), (85, 80), (124, 84), (85, 77), (116, 86), (116, 53), (92, 77), (93, 84), (116, 96), (121, 88), (93, 76), (93, 73), (121, 97), (93, 69), (93, 21), (93, 13), (92, 120), (92, 90), (121, 104), (92, 86), (121, 112), (92, 80), (91, 26), (115, 122), (121, 122), (92, 72), (92, 68), (92, 24), (92, 20), (92, 12), (91, 122), (123, 58), (91, 88), (91, 82), (116, 20), (116, 36), (91, 74), (85, 65), (126, 106), (81, 16), (81, 1), (126, 58), (79, 76), (79, 74), (126, 86), (126, 90), (79, 73), (79, 70), (79, 69), (79, 13), (78, 106), (78, 90), (78, 86), (78, 77), (125, 120), (126, 114), (78, 72), (126, 120), (116, 68), (3, 0), (78, 68), (78, 66), (78, 12), (78, 10), (78, 6), (75, 106), (75, 90), (75, 77), (116, 80), (127, 122), (83, 18), (94, 22), (85, 53), (124, 88), (85, 20), (85, 17), (124, 100), (85, 5), (83, 114), (83, 90), (83, 86), (124, 104), (83, 80), (83, 66), (124, 112), (83, 65), (85, 68), (83, 17), (81, 112), (81, 97), (81, 88), (81, 84), (81, 82), (124, 122), (125, 53), (81, 73), (81, 69), (125, 77), (81, 64), (81, 49), (81, 21), (125, 101), (115, 49), (109, 37), (117, 69), (109, 13), (117, 84), (108, 120), (108, 106), (117, 97), (108, 101), (113, 114), (108, 96), (108, 77), (113, 120), (108, 72), (108, 68), (117, 100), (109, 69), (108, 40), (108, 36), (108, 12), (107, 122), (117, 112), (107, 104), (107, 98), (107, 97), (118, 22), (107, 74), (107, 73), (115, 50), (118, 50), (107, 42), (105, 120), (117, 21), (113, 96), (113, 101), (113, 80), (113, 65), (116, 101), (113, 53), (116, 114), (116, 120), (113, 48), (113, 33), (113, 17), (111, 106), (111, 101), (111, 77), (110, 122), (105, 106), (110, 104), (110, 100), (110, 98), (110, 76), (110, 74), (110, 70), (117, 37), (110, 42), (109, 104), (117, 49), (117, 52), (109, 100), (109, 97), (109, 76), (109, 73), (121, 49), (102, 66), (102, 36), (102, 34), (102, 6), (99, 114), (99, 106), (99, 101), (119, 86), (119, 101), (99, 96), (119, 114), (99, 66), (99, 65), (99, 34), (99, 33), (102, 68), (95, 90), (95, 86), (121, 56), (95, 77), (115, 98), (94, 122), (115, 112), (94, 88), (121, 73), (94, 84), (94, 82), (94, 76), (94, 74), (94, 70), (94, 26), (103, 97), (118, 52), (105, 101), (118, 70), (105, 96), (105, 77), (118, 82), (105, 72), (105, 65), (105, 40), (105, 33), (105, 9), (118, 84), (103, 100), (103, 98), (115, 82), (93, 88), (103, 70), (103, 69), (103, 37), (118, 98), (102, 114), (102, 106), (118, 100), (102, 101), (118, 112), (115, 97), (118, 122), (102, 96), (102, 86), (119, 53), (30, 10), (29, 9), (29, 12), (29, 17), (29, 20), (29, 24), (29, 53), (29, 77), (30, 6), (29, 5), (30, 12), (30, 18), (30, 20), (30, 24), (30, 58), (30, 86), (30, 90), (31, 13), (28, 16), (27, 17), (27, 18), (27, 24), (27, 58), (27, 90), (28, 4), (28, 8), (28, 13), (31, 21), (28, 21), (28, 22), (28, 26), (28, 52), (28, 56), (28, 76), (28, 84), (28, 88), (39, 36), (38, 52), (38, 70), (38, 98), (38, 100), (75, 72), (39, 6), (39, 33), (39, 34), (38, 50), (39, 53), (39, 101), (41, 1), (41, 8), (41, 13), (41, 32), (41, 37), (41, 42), (35, 50), (31, 22), (31, 26), (35, 1), (35, 2), (35, 32), (35, 37), (35, 42), (35, 49), (27, 10), (35, 97), (35, 98), (38, 2), (38, 4), (38, 22), (38, 32), (38, 37), (38, 42), (11, 74), (7, 70), (11, 1), (11, 2), (11, 8), (11, 13), (11, 26), (11, 42), (11, 73), (7, 69), (14, 2), (14, 4), (14, 8), (14, 13), (14, 22), (14, 26), (14, 42), (14, 70), (3, 65), (3, 5), (3, 6), (3, 9), (3, 10), (3, 17), (3, 18), (3, 33), (3, 34), (14, 74), (3, 66), (7, 1), (7, 2), (7, 4), (7, 13), (7, 21), (7, 22), (7, 37), (25, 13), (23, 6), (23, 17), (23, 18), (23, 20), (23, 53), (23, 86), (25, 1), (25, 8), (23, 5), (25, 16), (25, 21), (25, 26), (25, 49), (25, 56), (25, 73), (25, 88), (27, 9), (19, 2), (14, 76), (15, 5), (15, 6), (15, 9), (15, 10), (15, 12), (15, 77), (19, 1), (39, 5), (19, 16), (19, 21), (19, 22), (19, 26), (19, 49), (19, 50), (19, 82), (55, 21), (57, 33), (62, 122), (57, 24), (57, 17), (57, 9), (63, 53), (55, 52), (55, 50), (63, 58), (67, 1), (55, 49), (67, 2), (67, 64), (55, 37), (55, 22), (57, 40), (54, 114), (54, 86), (54, 58), (54, 53), (54, 48), (54, 36), (54, 34), (54, 20), (54, 18), (54, 6), (51, 114), (51, 58), (67, 69), (51, 53), (51, 48), (60, 40), (61, 56), (61, 52), (61, 49), (62, 22), (62, 26), (62, 42), (62, 50), (61, 37), (61, 21), (61, 13), (62, 52), (60, 120), (60, 58), (60, 53), (60, 48), (67, 70), (60, 36), (60, 24), (60, 20), (60, 12), (59, 122), (59, 56), (59, 50), (62, 56), (59, 49), (59, 42), (59, 26), (57, 120), (57, 58), (57, 53), (57, 48), (44, 32), (43, 58), (71, 77), (71, 68), (43, 106), (71, 66), (44, 4), (44, 8), (44, 13), (43, 40), (44, 37), (44, 42), (44, 52), (71, 65), (44, 56), (44, 76), (51, 34), (71, 6), (71, 86), (71, 101), (43, 34), (43, 33), (43, 10), (43, 9), (75, 9), (41, 104), (75, 10), (41, 97), (75, 65), (75, 66), (41, 73), (41, 56), (41, 49), (44, 100), (67, 73), (51, 33), (67, 74), (67, 82), (51, 18), (51, 17), (47, 42), (47, 37), (47, 13), (46, 106), (46, 58), (46, 40), (46, 36), (46, 34), (46, 12), (46, 6), (71, 5), (67, 98), (44, 104), (67, 97), (45, 5), (45, 9), (45, 12), (45, 33), (45, 36), (45, 40), (45, 53), (45, 77), (45, 101), (46, 10), (81, 53), (81, 77), (41, 53), (81, 86), (41, 77), (41, 101), (38, 101), (38, 86), (38, 53), (44, 53), (44, 77), (44, 101), (28, 86), (28, 77), (28, 53), (14, 86), (25, 77), (25, 53), (14, 77), (81, 101), (116, 122), (41, 122), (3, 53), (14, 122), (3, 77), (3, 86), (3, 101), (38, 122), (81, 122), (44, 122), (28, 122), (116, 77), (25, 122), (14, 53), (25, 86), (14, 101), (38, 77), (3, 122), (44, 86), (28, 101), (25, 101), (41, 86)]
def pairsE : List (Nat × Nat) := [(3, 2), (3, 1), (14, 10), (14, 6), (25, 9), (38, 6), (81, 17)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_97077__k10_aux

namespace PEqualNP.Outside.V_meta_97077__k10_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_97077__k10_aux
abbrev RawBank := List Nat
abbrev DecorWord := Nat × Nat × Nat
abbrev DecorBank := List DecorWord
def decorate (pairs : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

def raw (ds : DecorBank) : RawBank := ds.map Prod.fst

def ValidWord (pairs : List (Nat × Nat)) (a : DecorWord) : Prop := a = decorate pairs a.1

def ValidBank (pairs : List (Nat × Nat)) (ds : DecorBank) : Prop :=
  ∀ a ∈ ds, ValidWord pairs a

def rawInsert (w : Nat) : RawBank → RawBank
  | [] => [w]
  | a :: ws => if w ≤ a then w :: a :: ws else a :: rawInsert w ws

def rawCanon : RawBank → RawBank
  | [] => []
  | w :: ws => rawInsert w (rawCanon ws)

def negWord (dm mp : Nat) (a : DecorWord) : DecorWord :=
  (negD dm a.1, a.2.1 ^^^ mp, a.2.2 ^^^ mp)

def binWord (dm : Nat) (conj : Bool) (a b : DecorWord) : DecorWord :=
  if conj then (andD dm a.1 b.1, a.2.1 &&& b.2.1, a.2.2 &&& b.2.2)
  else (orD dm a.1 b.1, a.2.1 ||| b.2.1, a.2.2 ||| b.2.2)

def pickBank (b : Bool) (ds : DecorBank) : List DecorBank := if b then [ds] else []
def emitUnary (ok0 ok1 : Bool) (dw da : DecorWord) (ra : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: ra) ++ pickBank ok1 (dw :: da :: ra)
def emitBinary (ok0 ok1a ok1b ok2 : Bool) (dw da db : DecorWord) (rest : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: rest) ++ pickBank ok1a (dw :: da :: rest) ++
  pickBank ok1b (dw :: db :: rest) ++ pickBank ok2 (dw :: da :: db :: rest)

def gateOK (dm : Nat) (ds : DecorBank) (w : Nat) : Bool :=
  w != 0 && w != dm && !(ds.any (fun a => a.1 == w))

def rawFastChildren (dm mp : Nat) (t : Nat) (ds : DecorBank) : List DecorBank :=
  let s := t - 1
  let slack := t + 1 - ds.length
  let len := ds.length
  let covF := cov3 mp false ds
  let covT := cov3 mp true ds
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  ds.flatMap fun da =>
    let ra := ds.erase da
    let dw := negWord dm mp da
    let ok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 dw.2) == mp
    let ok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 dw.2) == mp)
    let unary := if slack ≥ 1 && (ok0 || ok1) && gateOK dm ds dw.1 then
      emitUnary ok0 ok1 dw da ra else []
    unary ++ ra.flatMap fun db =>
      if da.1 ≤ db.1 then
        [false, true].flatMap fun conj =>
          let dw := binWord dm conj da db
          let rest := ra.erase db
          let pz := dw.2
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          if (ok0 || ok1a || ok1b || ok2) && gateOK dm ds dw.1 then
            emitBinary ok0 ok1a ok1b ok2 dw da db rest
          else []
      else []

theorem valid_map (pairs : List (Nat × Nat)) (ws : RawBank) :
    ValidBank pairs (ws.map (decorate pairs)) := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  rfl

theorem reconstruct_raw {pairs : List (Nat × Nat)} {ds : DecorBank}
    (hv : ValidBank pairs ds) : (raw ds).map (decorate pairs) = ds := by
  rw [raw, List.map_map]
  calc
    ds.map (decorate pairs ∘ Prod.fst) = ds.map id :=
      List.map_congr_left (fun a ha => (hv a ha).symm)
    _ = ds := List.map_id ds

theorem raw_decorate (pairs : List (Nat × Nat)) (ws : RawBank) : raw (ws.map (decorate pairs)) = ws := by
  simp only [raw, List.map_map, Function.comp_def, decorate, List.map_id_fun', id_eq]

theorem pair_rows1 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem pair_rows2 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem any_pickBank_eq (b : Bool) (ds : DecorBank) (f : DecorBank → Bool) :
    (pickBank b ds).any f = (b && f ds) := by
  cases b <;> simp [pickBank]

theorem any_emitUnary_eq (b0 b1 : Bool) (dw da : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitUnary b0 b1 dw da ra).any f =
      ((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) := by
  simp only [emitUnary, List.any_append, any_pickBank_eq]

theorem any_emitBinary_eq (b0 b1 b2 b3 : Bool) (dw da db : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitBinary b0 b1 b2 b3 dw da db ra).any f =
      ((((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) ||
        (b2 && f (dw :: db :: ra))) || (b3 && f (dw :: da :: db :: ra))) := by
  simp only [emitBinary, List.any_append, any_pickBank_eq, Bool.or_assoc]

theorem any_bool_ite_eq (b : Bool) (ys : List DecorBank) (f : DecorBank → Bool) :
    (if b then ys else []).any f = (b && ys.any f) := by
  cases b <;> simp

set_option maxHeartbeats 0 in
theorem rawFastChildren_any_eq (dm mp k : Nat) (ds : DecorBank) (f : DecorBank → Bool) :
    (rawFastChildren dm mp (k+1) ds).any f =
      nextD_cov dm mp k (k+2-ds.length) ds f := by
  unfold rawFastChildren nextD_cov
  simp only []
  simp only [Nat.add_sub_cancel, List.any_flatMap, List.any_append]
  apply List.any_congr rfl
  intro da
  apply congrArg₂ (fun x y : Bool => x || y)
  · simp only [any_bool_ite_eq, any_emitUnary_eq, negWord, gateOK, Bool.and_assoc]
  · apply List.any_congr rfl
    intro db
    by_cases hab : da.1 ≤ db.1
    · simp only [hab, if_pos, decide_true, Bool.true_and, List.any_flatMap]
      apply List.any_congr rfl
      intro conj
      cases conj <;>
        simp only [binWord, Bool.false_eq_true, reduceIte,
          any_bool_ite_eq, any_emitBinary_eq, gateOK, Bool.and_assoc]
    · simp [hab]

def cheapGate (mp s : Nat) (ds : DecorBank) : Bool :=
  decide (ds.length ≤ s+1) && coversD mp s ds

theorem cheapGate_true {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (s : Nat) (ds : DecorBank) (hv : ValidBank pairs ds)
    (hr : RunD dm (T &&& dm) s (raw ds)) :
    cheapGate (maskP pairs.length) s ds = true := by
  have hl : ds.length ≤ s+1 := by
    simpa only [raw, List.length_map] using run_len hr
  have he := reconstruct_raw hv
  have hcov : coversD (maskP pairs.length) s ds = true := by
    rw [← he]
    change coversD (maskP pairs.length) s
      ((raw ds).map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) = true
    rw [coversD_eq]
    exact coversP_ok hd pairs hp hr
  unfold cheapGate
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hl, hcov⟩


end PEqualNP.Outside.V_meta_97077__k10_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7
open PEqualNP.Outside.V_meta_97077__k10_aux PEqualNP.Outside.V_meta_97077__k10_aux.CombinedMemo7

inductive WordDict where
  | empty
  | node (id word : Nat) (left right : WordDict)

def D := WordDict.node
def E := WordDict.empty

def WordDict.findID : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == id then some word else if q < id then left.findID q else right.findID q

def WordDict.findWord : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == word then some id else if q < word then left.findWord q else right.findWord q

def decodeCost (code : Nat) : Nat := code % 16

def decodeBank (dict : WordDict) (roots : List Nat) (code : Nat) : Option (List Nat) := do
  let n := (code >>> 10) % 8
  if n ≤ 4 then
    let extras ← (List.range n).mapM (fun j => dict.findID ((code >>> (13+12*j)) % 4096))
    let keptRoots := (roots.zipIdx.filter (fun p => code.testBit (4+p.2))).map Prod.fst
    pure (keptRoots ++ extras)
  else none

def checkedIDs (dict : WordDict) : List Nat → Option (List Nat)
  | [] => some []
  | w :: ws => do
      let id ← dict.findWord w
      if id < 4096 then
        let ids ← checkedIDs dict ws
        pure (id :: ids)
      else none

def codeCandidate (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat := do
  if k < 16 then
    let extras := rawCanon (ws.filter (fun w => !(roots.contains w)))
    if extras.length ≤ 4 then
      let ids ← checkedIDs dict extras
      let rootMask := roots.zipIdx.foldl (fun acc p => if ws.contains p.1 then acc + (1 <<< p.2) else acc) 0
      let packed := ids.foldr (fun id acc => id + (acc <<< 12)) 0
      pure (k + (rootMask <<< 4) + (extras.length <<< 10) + (packed <<< 13))
    else none
  else none

def certifiedCode (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat :=
  match codeCandidate dict roots k ws with
  | none => none
  | some code =>
      if decodeCost code = k then
        match decodeBank dict roots code with
        | none => none
        | some zs => if ws.isPerm zs then some code else none
      else none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem certifiedCode_spec (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat)
    (code : Nat) (h : certifiedCode dict roots k ws = some code) :
    decodeCost code = k ∧ ∃ zs, decodeBank dict roots code = some zs ∧ ws.Perm zs := by
  cases hc : codeCandidate dict roots k ws with
  | none => simp [certifiedCode, hc] at h
  | some q =>
      by_cases hk : decodeCost q = k
      · cases hd : decodeBank dict roots q with
        | none => simp [certifiedCode, hc, hk, hd] at h
        | some zs =>
            by_cases hp : ws.isPerm zs = true
            · simp only [certifiedCode, hc, hk, ite_true, hd, hp] at h
              cases h
              exact ⟨hk, zs, hd, List.isPerm_iff.mp hp⟩
            · simp [certifiedCode, hc, hk, hd, hp] at h
      · simp [certifiedCode, hc, hk] at h

def CodeSound (dict : WordDict) (roots : List Nat) (dm goal code : Nat) : Prop :=
  ∀ ws, decodeBank dict roots code = some ws → ¬ RunD dm goal (decodeCost code) ws


inductive CodeTree where
  | empty
  | node (code : Nat) (left right : CodeTree)

def CodeTree.contains : CodeTree → Nat → Bool
  | .empty, _ => false
  | .node code left right, q =>
      if q = code then true else if q < code then left.contains q else right.contains q

def CodeTree.all : CodeTree → (Nat → Bool) → Bool
  | .empty, _ => true
  | .node code left right, f => f code && left.all f && right.all f

theorem CodeTree.checked_contains (tree : CodeTree) (f : Nat → Bool)
    (h : tree.all f = true) (q : Nat) (hq : tree.contains q = true) : f q = true := by
  induction tree with
  | empty => simp [contains] at hq
  | node c l r ihl ihr =>
      have hs : (f c = true ∧ l.all f = true) ∧ r.all f = true := by
        simpa only [all, Bool.and_eq_true] using h
      obtain ⟨⟨hc, hl⟩, hr⟩ := hs
      by_cases he : q = c
      · simpa only [he] using hc
      · by_cases hlt : q < c
        · exact ihl hl (by simpa only [contains, he, hlt, ite_false, ite_true] using hq)
        · exact ihr hr (by simpa only [contains, he, hlt, ite_false] using hq)

def staticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (k : Nat) (ws : List Nat) : Bool :=
  match certifiedCode dict roots k ws with
  | none => false
  | some code => tree.contains code

theorem staticClosed_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm goal k : Nat}
    (hc : ∀ code, decodeCost code = k → tree.contains code = true →
      CodeSound dict roots dm goal code)
    {ws : List Nat} (h : staticClosed dict roots tree k ws = true) :
    ¬ RunD dm goal k ws := by
  cases he : certifiedCode dict roots k ws with
  | none => simp [staticClosed, he] at h
  | some code =>
      have hh : tree.contains code = true := by simpa only [staticClosed, he] using h
      obtain ⟨hk, zs, hz, hp⟩ := certifiedCode_spec dict roots k ws code he
      have hn := hc code hk hh zs hz
      rw [hk] at hn
      intro hr
      exact hn (Run.perm hp hr)

def virtualStaticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (gate : Nat → DecorBank → Bool) (k : Nat) (ds : DecorBank) : Bool :=
  !gate k ds || staticClosed dict roots tree k (raw ds)

def nodeStatic (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (goal : Nat) (gate : Nat → DecorBank → Bool) :
    Nat → DecorBank → List DecorBank → Bool
  | 0, ds, _ => raw ds == [goal]
  | k+1, ds, kids => decide (ds.length ≤ k+2) &&
      kids.any (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStatic_possible {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (gate : Nat → DecorBank → Bool)
    (hg : ∀ s ds, ValidBank pairs ds → RunD dm (T &&& dm) s (raw ds) → gate s ds = true)
    (dict : WordDict) (roots : List Nat) (tree : CodeTree) (s : Nat) (ds : DecorBank)
    (hc : ∀ k, k < s → ∀ ws, staticClosed dict roots tree k ws = true → ¬ RunD dm (T &&& dm) k ws)
    (hv : ValidBank pairs ds) (hr : RunD dm (T &&& dm) s (raw ds)) :
    nodeStatic dict roots tree (T &&& dm) gate s ds
      (rawFastChildren dm (maskP pairs.length) s ds) = true := by
  cases s with
  | zero =>
      have he := zero_done hr rfl
      simp [nodeStatic, he]
  | succ k =>
      let ws := raw ds
      have heq : ws.map (decorate pairs) = ds := reconstruct_raw hv
      have hrun : RunD dm (T &&& dm) (k+1) ws := hr
      simp only [nodeStatic, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · simpa only [ws, raw, List.length_map] using run_len hrun
      · rw [rawFastChildren_any_eq, ← heq]
        simp only [List.length_map]
        rw [nextD_cov_eq]
        change nextD_decor dm (maskP pairs.length) (k+2-ws.length)
          (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
          (fun dzs => coversD (maskP pairs.length) k dzs &&
            !virtualStaticClosed dict roots tree gate k dzs) = true
        rw [nextD_decor_eq hd pairs (pair_rows1 hp) (pair_rows2 hp)]
        apply nextD_complete hrun k rfl ws (List.Perm.refl ws)
        intro zs hz
        rw [coversD_eq, coversP_ok hd pairs hp hz, Bool.true_and]
        have hzrun : RunD dm (T &&& dm) k (raw (zs.map (decorate pairs))) := by
          simpa only [raw, List.map_map, Function.comp_def, decorate,
            PEqualNP.Outside.V_meta_97077__k10_aux.decorate,
            PEqualNP.Outside.V_meta_97077__k10_aux.CombinedMemo7.decorate,
            List.map_id_fun', id_eq] using hz
        have hg' := hg k (zs.map (decorate pairs)) (valid_map pairs zs) hzrun
        have hfalse : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) = false := by
          cases hb : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) with
          | false => rfl
          | true => exact False.elim (hc k (Nat.lt_succ_self k) _ hb hzrun)
        change !virtualStaticClosed dict roots tree gate k (zs.map (decorate pairs)) = true
        simp [virtualStaticClosed, hg', hfalse]

def staticCheckCode (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStatic dict roots tree goal gate k ds
        (rawFastChildren dm (maskP pairs.length) k ds)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTree_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckCode dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  suffices hall : ∀ n code, decodeCost code = n → tree.contains code = true →
      CodeSound dict roots dm (T &&& dm) code by
    intro code hc
    exact hall (decodeCost code) code rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro code hcost hc ws hdecode hr
      have hlocal := tree.checked_contains _ h code hc
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      have hrun : RunD dm (T &&& dm) n (raw ds) := by
        simpa only [ds, raw, List.map_map, Function.comp_def, decorate,
          PEqualNP.Outside.V_meta_97077__k10_aux.decorate,
          PEqualNP.Outside.V_meta_97077__k10_aux.CombinedMemo7.decorate,
          List.map_id_fun', id_eq, hcost] using hr
      have hg : gate n ds = true := cheapGate_true hdm pairs hp n ds (valid_map pairs ws) hrun
      have hclosed : ∀ k, k < n → ∀ zs,
          staticClosed dict roots tree k zs = true → ¬ RunD dm (T &&& dm) k zs := by
        intro k hkn zs hz
        exact staticClosed_sound (fun c hck hcm => ih k hkn c hck hcm) hz
      have hn := nodeStatic_possible hdm pairs hp gate (cheapGate_true hdm pairs hp)
        dict roots tree n ds hclosed (valid_map pairs ws) hrun
      have hf : (false : Bool) = true := by
        simpa only [staticCheckCode, hdecode, hcost, ds, gate, hg, hn,
          Bool.not_true, Bool.false_or] using hlocal
      cases hf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def certDict : WordDict := (D 60 (word64 18422818335611355050 18422818335611355050) (D 30 (word64 14757170082422194176 14757170082422194176) (D 15 (word64 3689292520605548544 3689292520605548544) (D 7 (word64 56294136361779 3689348814741910323) (D 3 18446744073709551615 (D 1 3689348814741910323 (D 0 71777214294589695 E E) (D 2 18446462603027742720 E E)) (D 5 (word64 56294136361779 56294136361779) (D 4 (word64 4294967295 4294967295) E E) (D 6 (word64 56294136361779 14411517951947571) E E))) (D 11 (word64 71777214294589695 0) (D 9 (word64 281470681808895 72057589759737855) (D 8 (word64 281470681808895 281470681808895) E E) (D 10 (word64 281470681808895 18446744073709551615) E E)) (D 13 (word64 361700864190383365 361700864190383365) (D 12 (word64 71777214294589695 71777214294589695) E E) (D 14 (word64 1085102592571150095 1085102592571150095) E E)))) (D 23 (word64 12297641735351828480 12297641735351828480) (D 19 (word64 6148914691236517205 6148914691236517205) (D 17 (word64 3689348814741910323 3689348814741910323) (D 16 (word64 3689348814741910323 0) E E) (D 18 (word64 5787213827046133840 5787213827046133840) E E)) (D 21 (word64 11574427654092267680 11574427654092267680) (D 20 (word64 9838263505978427528 9838263505978427528) E E) (D 22 (word64 12249977906276641280 12249977906276641280) E E))) (D 27 (word64 13889313184910721216 13889313184910721216) (D 25 (word64 12297829382473034410 0) (D 24 (word64 12297829379609722880 12297829379609722880) E E) (D 26 (word64 12659530246663417775 12659530246663417775) E E)) (D 29 (word64 14699973487531969536 14699973487531969536) (D 28 (word64 14468034567615334600 14468034567615334600) E E) E)))) (D 45 (word64 18084767257870336000 18084767257870336000) (D 38 (word64 17361641477096079360 17361641477096079360) (D 34 (word64 14757451553104003071 14757451553104003071) (D 32 (word64 14757395258967641292 0) (D 31 (word64 14757395255531667456 14757395255531667456) E E) (D 33 (word64 14757395258967641292 18446744073709551615) E E)) (D 36 (word64 17294086455919964160 17294086455919964160) (D 35 (word64 17216961135462248174 17216961135462248174) E E) (D 37 (word64 17361376567555522560 17361376567555522560) E E))) (D 42 (word64 18014673391583296000 18014673391583296000) (D 40 (word64 17361641481138401520 0) (D 39 (word64 17361641481122672640 17361641481122672640) E E) (D 41 (word64 17940362863843014904 17940362863843014904) E E)) (D 44 (word64 18082228416801733360 18082228416801733360) (D 43 (word64 18062524867779689130 18062524867779689130) E E) E))) (D 53 (word64 18085043209519168250 18085043209519168250) (D 49 (word64 18085043209350738160 18085043209350738160) (D 47 (word64 18085043205308416000 18085043205308416000) (D 46 (word64 18085032171453214960 18085032171453214960) E E) (D 48 (word64 18085043208171727530 18085043208171727530) E E)) (D 51 (word64 18085043209519168250 0) (D 50 (word64 18085043209513925290 18085043209513925290) E E) (D 52 (word64 18085043209519168250 17361641481138401520) E E))) (D 57 (word64 18374966859414961920 0) (D 55 (word64 18374686483949813760 18374686483949813760) (D 54 (word64 18229723555195321596 18229723555195321596) E E) (D 56 (word64 18374966855136706560 18374966855136706560) E E)) (D 59 (word64 18413248040372076424 18413248040372076424) (D 58 (word64 18374966859414961920 18446744073709551615) E E) E))))) (D 90 (word64 18446744069414584320 0) (D 75 (word64 18446674533894045888 18446674533894045888) (D 68 (word64 18446462603027742720 0) (D 64 (word64 18432388630850633676 18432388630850633676) (D 62 (word64 18432388629994982604 18432388629994982604) (D 61 (word64 18432332555757604044 18432332555757604044) E E) (D 63 (word64 18432388630837264128 18432388630837264128) E E)) (D 66 (word64 18442521884633399280 18442521884633399280) (D 65 (word64 18442521880339415040 18442521880339415040) E E) (D 67 (word64 18446462598732840960 18446462598732840960) E E))) (D 72 (word64 18446612720724707464 18446612720724707464) (D 70 (word64 18446462603027742720 18374686483949813760) (D 69 (word64 18446462603027742720 14757170082422194176) E E) (D 71 (word64 18446462603027742720 18432107379212156928) E E)) (D 74 (word64 18446650250148948650 18446650250148948650) (D 73 (word64 18446650250148948650 0) E E) E))) (D 83 (word64 18446687779573189836 18446687779573189836) (D 79 (word64 18446687779573189836 14757395258967641292) (D 77 (word64 18446687779573137408 18446687779573137408) (D 76 (word64 18446686903399861248 18446686903399861248) E E) (D 78 (word64 18446687779573189836 0) E E)) (D 81 (word64 18446687779573189836 18432332555757604044) (D 80 (word64 18446687779573189836 18374910784321932288) E E) (D 82 (word64 18446687779573189836 18446462603027742720) E E))) (D 87 (word64 18446742978492890880 0) (D 85 (word64 18446727516610621680 18446727516610621680) (D 84 (word64 18446727516610621680 0) E E) (D 86 (word64 18446742978492825600 18446742978492825600) E E)) (D 89 (word64 18446742978492890880 18446742978492890880) (D 88 (word64 18446742978492890880 18374966859414961920) E E) E)))) (D 105 (word64 18446744073709551615 12249977906276641280) (D 98 (word64 18446744073692774400 18446744073692774400) (D 94 (word64 18446744072277895850 18446744072277895850) (D 92 (word64 18446744072277852160 18446744072277852160) (D 91 (word64 18446744071705233544 18446744071705233544) E E) (D 93 (word64 18446744072277895850 0) E E)) (D 96 (word64 18446744072850558156 18446744072850558156) (D 95 (word64 18446744072837188608 18446744072837188608) E E) (D 97 (word64 18446744073456906480 18446744073456906480) E E))) (D 102 (word64 18446744073709551615 0) (D 100 (word64 18446744073709486080 0) (D 99 (word64 18446744073692839680 18446744073692839680) E E) (D 101 (word64 18446744073709486080 18446744073709486080) E E)) (D 104 (word64 18446744073709551615 9838263505978427528) (D 103 (word64 18446744073709551615 281470681808895) E E) E))) (D 113 (word64 18446744073709551615 17361641481138401520) (D 109 (word64 18446744073709551615 14757170082422194176) (D 107 (word64 18446744073709551615 13889313184910721216) (D 106 (word64 18446744073709551615 12297829382473034410) E E) (D 108 (word64 18446744073709551615 14699973487531969536) E E)) (D 111 (word64 18446744073709551615 14757395258967641292) (D 110 (word64 18446744073709551615 14757395255531667456) E E) (D 112 (word64 18446744073709551615 17294086455919964160) E E))) (D 117 (word64 18446744073709551615 18432388630850633676) (D 115 (word64 18446744073709551615 18374966855136706560) (D 114 (word64 18446744073709551615 18374686483949813760) E E) (D 116 (word64 18446744073709551615 18374966859414961920) E E)) (D 119 (word64 18446744073709551615 18446744069414584320) (D 118 (word64 18446744073709551615 18446462603027742720) E E) E))))))


def nodeStaticStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) : Nat → DecorBank → Bool
  | 0, ds => raw ds == [goal]
  | k+1, ds => decide (ds.length ≤ k+2) &&
      nextD_cov dm mp k (k+2-ds.length) ds
        (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStaticStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) (s : Nat) (ds : DecorBank) :
    nodeStaticStream dict roots tree dm mp goal gate s ds =
      nodeStatic dict roots tree goal gate s ds (rawFastChildren dm mp s ds) := by
  cases s with
  | zero => rfl
  | succ k =>
      simp only [nodeStaticStream, nodeStatic, rawFastChildren_any_eq]

def staticCheckStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticCheckStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) :
    staticCheckStream dict roots tree dm goal pairs code =
      staticCheckCode dict roots tree dm goal pairs code := by
  simp only [staticCheckStream, staticCheckCode]
  cases hd : decodeBank dict roots code with
  | none => rfl
  | some ws => simp only [nodeStaticStream_eq]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTreeStream_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckStream dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have heq : staticCheckStream dict roots tree dm (T &&& dm) pairs =
      staticCheckCode dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckStream_eq dict roots tree dm (T &&& dm) pairs code
  rw [heq] at h
  exact staticTree_sound hdm pairs hp h


def K := CodeTree.node
def Z := CodeTree.empty
noncomputable def t0 : CodeTree := (K 567287 (K 83959 (K 26616 (K 18423 (K 10231 (K 2039 Z Z) Z) (K 26615 Z Z)) (K 59350 (K 50901 Z Z) (K 75510 Z Z))) (K 419831 (K 133111 (K 92151 Z Z) (K 272375 Z Z)) (K 559095 (K 477175 Z Z) (K 559096 Z Z)))) (K 649207 (K 600055 (K 575479 (K 575223 (K 575222 Z Z) Z) (K 583414 Z Z)) (K 649174 (K 641015 Z Z) (K 649175 Z Z))) (K 665334 (K 665301 (K 657142 Z Z) (K 665302 Z Z)) (K 690167 (K 665558 Z Z) (K 714743 Z Z)))))
noncomputable def t1 : CodeTree := (K 944119 (K 878583 (K 837625 (K 837623 (K 821239 (K 763895 Z Z) Z) (K 837624 Z Z)) (K 854007 (K 845815 Z Z) (K 862199 Z Z))) (K 911351 (K 894967 (K 886775 Z Z) (K 903159 Z Z)) (K 919543 (K 911352 Z Z) (K 935927 Z Z)))) (K 570452951 (K 268462839 (K 960503 (K 952312 (K 952311 Z Z) Z) (K 134244855 Z Z)) (K 402746231 (K 402680695 Z Z) (K 469789623 Z Z))) (K 1778805687 (K 637561831 (K 570559447 Z Z) (K 1778412471 Z Z)) (K 2281769719 (K 2281736695 Z Z) (K 2281802615 Z Z)))))
noncomputable def t2 : CodeTree := (K 2651237270 (K 2348952278 (K 2282203862 (K 2282138551 (K 2281860071 (K 2281843671 Z Z) Z) (K 2282154743 Z Z)) (K 2348911222 (K 2348845302 Z Z) (K 2348927670 Z Z))) (K 2650868438 (K 2349247158 (K 2348968678 Z Z) (K 2650835414 Z Z)) (K 2650917782 (K 2650901334 Z Z) (K 2650958790 Z Z)))) (K 2785028822 (K 2718026389 (K 2717944021 (K 2651360215 (K 2651253462 Z Z) Z) (K 2718009941 Z Z)) (K 2718345877 (K 2718067397 Z Z) (K 2718485206 Z Z))) (K 2785667798 (K 2785577719 (K 2785045239 Z Z) (K 2785659639 Z Z)) (K 3288983765 (K 3288893686 Z Z) (K 3389557495 Z Z)))))
noncomputable def t3 : CodeTree := (K 3422694359 (K 3422653303 (K 3422595831 (K 3422587384 (K 3422587383 (K 3422579704 Z Z) Z) (K 3422587896 Z Z)) (K 3422620408 (K 3422620407 Z Z) (K 3422620664 Z Z))) (K 3422669751 (K 3422653432 (K 3422653304 Z Z) (K 3422661559 Z Z)) (K 3422669816 (K 3422669752 Z Z) (K 3422677751 Z Z)))) (K 3422735352 (K 3422710760 (K 3422702519 (K 3422694392 (K 3422694360 Z Z) Z) (K 3422710759 Z Z)) (K 3422718968 (K 3422710776 Z Z) (K 3422727160 Z Z))) (K 3422768055 (K 3422751736 (K 3422743544 Z Z) (K 3422759928 Z Z)) (K 3422784471 (K 3422776312 Z Z) (K 3422792696 Z Z)))))
noncomputable def t4 : CodeTree := (K 3422948327 (K 3422882808 (K 3422850040 (K 3422833399 (K 3422817272 (K 3422809080 Z Z) Z) (K 3422841848 Z Z)) (K 3422866424 (K 3422858232 Z Z) (K 3422874551 Z Z))) (K 3422915511 (K 3422899063 (K 3422890935 Z Z) (K 3422907367 Z Z)) (K 3422931895 (K 3422923511 Z Z) (K 3422939639 Z Z)))) (K 3423013880 (K 3422989240 (K 3422981047 (K 3422964646 (K 3422956471 Z Z) Z) (K 3422989239 Z Z)) (K 3422997496 (K 3422989304 Z Z) (K 3423005688 Z Z))) (K 3423054807 (K 3423038327 (K 3423022072 Z Z) (K 3423046648 Z Z)) (K 3423071095 (K 3423062999 Z Z) (K 3423079416 Z Z)))))
noncomputable def t5 : CodeTree := (K 3423259383 (K 3423185655 (K 3423144695 (K 3423112184 (K 3423103992 (K 3423095800 Z Z) Z) (K 3423128311 Z Z)) (K 3423169271 (K 3423161336 Z Z) (K 3423177463 Z Z))) (K 3423234807 (K 3423218390 (K 3423202263 Z Z) (K 3423226615 Z Z)) (K 3423235064 (K 3423234808 Z Z) (K 3423251448 Z Z)))) (K 3423357431 (K 3423325176 (K 3423300087 (K 3423292408 (K 3423284216 Z Z) Z) (K 3423308279 Z Z)) (K 3423341560 (K 3423332855 Z Z) (K 3423349752 Z Z))) (K 3557608440 (K 3423382520 (K 3423366136 Z Z) (K 3456174839 Z Z)) (K 3724585686 (K 3724577271 Z Z) (K 3724610295 Z Z)))))
noncomputable def t6 : CodeTree := (K 3892751287 (K 3725380600 (K 3725224662 (K 3724700647 (K 3724684247 (K 3724659639 Z Z) Z) (K 3724979127 Z Z)) (K 3725224695 (K 3725224663 Z Z) (K 3725224919 Z Z))) (K 3892415351 (K 3892349431 (K 3792489464 Z Z) (K 3892382455 Z Z)) (K 3892456407 (K 3892431799 Z Z) (K 3892472807 Z Z)))) (K 14019175943543 (K 3926551254 (K 3892996855 (K 3892980438 (K 3892890359 Z Z) Z) (K 3893152760 Z Z)) (K 3993816056 (K 3960261624 Z Z) (K 14019041725687 Z Z))) (K 14019243118391 (K 14019243052471 (K 14019175976567 Z Z) (K 14019243085495 Z Z)) (K 14019343748823 (K 14019343715799 Z Z) (K 14019343781719 Z Z)))))
noncomputable def t7 : CodeTree := (K 14020552027575 (K 14020551675319 (K 14019410907047 (K 14019410857703 (K 14019410824679 (K 14019343806167 Z Z) Z) (K 14019410890599 Z Z)) (K 14019410939815 (K 14019410931655 Z Z) (K 14020350659894 Z Z))) (K 14020551798695 (K 14020551741239 (K 14020551708343 Z Z) (K 14020551782295 Z Z)) (K 14020551986999 (K 14020551872407 Z Z) (K 14020552011447 Z Z)))) (K 14021558800087 (K 14021558390455 (K 14021558308087 (K 14020786958247 Z Z) (K 14021558374007 Z Z)) (K 14021558431463 (K 14021558415063 Z Z) (K 14021558709943 Z Z))) (K 15258508971670 (K 15258508889302 (K 14021927808935 Z Z) (K 15258508955222 Z Z)) (K 15258509291158 (K 15258509012678 Z Z) (K 15259147071191 Z Z)))))
noncomputable def n2 : CodeTree := K 722935 t0 t1
noncomputable def n3 : CodeTree := K 3389647574 t2 t3
noncomputable def n1 : CodeTree := K 2281819063 n2 n3
noncomputable def n5 : CodeTree := K 3423087095 t4 t5
noncomputable def n6 : CodeTree := K 14019343798167 t6 t7
noncomputable def n4 : CodeTree := K 3724643191 n5 n6
noncomputable def certTree : CodeTree := K 3422800888 n1 n4
noncomputable def lc : Nat → Bool := staticCheckStream certDict basis certTree dom_127 goalM pairsG
def pivotCodes : List Nat := [3422800888, 2281819063, 722935, 3389647574, 3724643191, 3423087095, 14019343798167]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem an {t : CodeTree} {code : Nat} {left right : CodeTree} {f : Nat → Bool}
    (he : t = CodeTree.node code left right) (hc : f code = true)
    (hl : left.all f = true) (hr : right.all f = true) : t.all f = true := by
  rw [he]; simp only [CodeTree.all, hc, hl, hr, Bool.true_and]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem asm
    (h0 : t0.all lc = true)
    (h1 : t1.all lc = true)
    (h2 : t2.all lc = true)
    (h3 : t3.all lc = true)
    (h4 : t4.all lc = true)
    (h5 : t5.all lc = true)
    (h6 : t6.all lc = true)
    (h7 : t7.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 3422800888 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 2281819063 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 722935 (by decide +kernel)) h0 h1) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 3389647574 (by decide +kernel)) h2 h3)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 3724643191 (by decide +kernel)) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 3423087095 (by decide +kernel)) h4 h5) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 14019343798167 (by decide +kernel)) h6 h7)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v0 : t0.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v1 : t1.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v2 : t2.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v3 : t3.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v4 : t4.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v5 : t5.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v6 : t6.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v7 : t7.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact staticTreeStream_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG (by decide +kernel) cta

end PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_97077__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certTree 8 xsM &&
  PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certTree 9 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 8 xsM) : False := by
  exact PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 8) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 9 xsM) : False := by
  exact PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 9) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_97077__k10_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.2) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem padFull {s : Nat} (h : RunD dom_127 goalM s xsM) : RunD dom_127 goalM (s+2) xsM := by
  change RunD dom_127 goalM (s+2) [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
  change RunD dom_127 goalM s ((word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) at h
  have hinv : negD dom_127 (negD dom_127 (word64 12297829382473034410 12297829382473034410)) = (word64 12297829382473034410 12297829382473034410) := by decide +kernel
  have hstep : RunD dom_127 goalM (s+1) (negD dom_127 (word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) := by
    apply Run.one false
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ 0)
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ dom_127)
    · rw [hinv]; decide +kernel
    · simpa [hinv, kept] using h
  exact Run.one false (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simpa [kept] using hstep)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s+1 at hl; omega
  interval_cases s
  · exact eightImpossible (padFull h)
  · exact nineImpossible (padFull h)
  · exact eightImpossible h
  · exact nineImpossible h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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
  · have hcov := unorientedCov_ok (by decide +kernel) pairsE (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def target (x : Fin 7 → Bool) : Bool := goal_127.testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [15]⟩], 16⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 10 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 10 ≤ t := lower_to_circuit7 target goal_127 10 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_97077__k10_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_97077__k10 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_97077__k10_aux.word64 361701078944003959 375774827781764983).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_97077__k10_aux.word64 361701078944003959 375774827781764983).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_97077__k10_aux.upper, PEqualNP.Outside.V_meta_97077__k10_aux.lower⟩
