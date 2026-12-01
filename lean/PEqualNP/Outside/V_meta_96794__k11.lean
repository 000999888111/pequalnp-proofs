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

namespace PEqualNP.Outside.V_meta_96794__k11_aux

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
def goal_127 : Nat := (word64 1393603874402017119 1393604011840970623)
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
def pairsG : List (Nat × Nat) := [(83, 67), (110, 108), (46, 38), (55, 54), (91, 75), (35, 3), (83, 82), (58, 50), (83, 81), (58, 56), (115, 113), (21, 20), (21, 17), (115, 114), (21, 5), (91, 89), (103, 102), (35, 33), (35, 34), (45, 44), (101, 100), (79, 75), (59, 57), (117, 113), (101, 97), (45, 41), (19, 18), (19, 17), (45, 37), (19, 3), (101, 37), (53, 37), (90, 74), (90, 82), (29, 25), (51, 49), (51, 50), (27, 25), (107, 75), (29, 28), (106, 104), (27, 11), (107, 105), (87, 86), (106, 98), (90, 88), (106, 74), (117, 116), (53, 49), (109, 105), (109, 108), (53, 52), (26, 24), (30, 22), (26, 18), (30, 28), (26, 10), (85, 84), (85, 81), (46, 44), (23, 22), (110, 102), (13, 9), (14, 10), (14, 6), (43, 41), (99, 67), (77, 76), (42, 10), (69, 5), (77, 73), (69, 65), (69, 68), (42, 34), (13, 12), (125, 121), (123, 121), (125, 124), (13, 5), (43, 11), (42, 40), (71, 70), (126, 118), (71, 67), (126, 124), (94, 86), (7, 6), (7, 5), (7, 3), (94, 92), (61, 57), (93, 92), (61, 60), (122, 114), (78, 70), (99, 98), (39, 38), (122, 120), (99, 97), (62, 54), (39, 37), (119, 118), (62, 60), (15, 11), (93, 89), (78, 74), (14, 12), (78, 76), (85, 80), (94, 76), (94, 82), (94, 74), (90, 89), (90, 86), (94, 84), (90, 120), (93, 84), (93, 28), (94, 88), (93, 81), (90, 80), (93, 76), (94, 22), (93, 121), (91, 82), (91, 81), (91, 88), (91, 74), (91, 73), (93, 124), (91, 67), (93, 73), (90, 92), (91, 25), (94, 28), (91, 11), (91, 121), (93, 25), (93, 88), (90, 114), (94, 70), (78, 86), (77, 108), (78, 6), (78, 10), (78, 12), (78, 66), (78, 68), (78, 72), (78, 75), (77, 105), (78, 92), (78, 102), (78, 108), (79, 11), (79, 67), (79, 70), (79, 73), (79, 74), (77, 9), (71, 6), (71, 65), (71, 66), (71, 68), (71, 75), (71, 86), (71, 102), (77, 5), (79, 76), (77, 12), (77, 65), (77, 68), (77, 72), (77, 75), (77, 89), (77, 92), (87, 81), (85, 86), (85, 89), (85, 92), (85, 113), (85, 116), (87, 22), (87, 67), (87, 70), (101, 68), (87, 82), (87, 84), (87, 118), (90, 10), (90, 18), (90, 24), (90, 66), (90, 72), (83, 89), (83, 3), (83, 17), (83, 18), (83, 65), (83, 66), (83, 75), (83, 80), (83, 86), (90, 75), (83, 113), (83, 114), (85, 5), (85, 17), (85, 20), (85, 65), (85, 68), (117, 124), (117, 49), (117, 52), (117, 81), (117, 84), (117, 97), (117, 100), (117, 112), (117, 118), (117, 121), (117, 37), (119, 54), (119, 86), (119, 102), (119, 113), (119, 114), (119, 116), (122, 50), (122, 56), (115, 50), (110, 104), (110, 118), (110, 124), (111, 75), (111, 102), (111, 105), (111, 108), (115, 49), (122, 74), (115, 67), (115, 81), (115, 82), (115, 97), (115, 98), (115, 112), (115, 118), (115, 121), (126, 92), (125, 92), (125, 105), (125, 108), (125, 113), (125, 116), (125, 120), (126, 54), (126, 60), (126, 86), (125, 89), (126, 102), (126, 108), (126, 114), (126, 116), (126, 120), (127, 118), (127, 121), (7, 1), (123, 57), (122, 82), (122, 88), (122, 98), (122, 104), (122, 112), (122, 118), (122, 121), (122, 124), (110, 100), (123, 75), (123, 89), (123, 105), (123, 113), (123, 114), (123, 120), (125, 57), (125, 60), (103, 37), (101, 36), (101, 65), (127, 124), (101, 96), (101, 102), (101, 105), (101, 108), (101, 113), (101, 116), (101, 33), (103, 38), (103, 67), (103, 70), (103, 97), (103, 98), (103, 100), (103, 118), (106, 10), (99, 65), (94, 124), (95, 75), (95, 86), (95, 89), (95, 92), (99, 3), (99, 33), (99, 34), (106, 34), (99, 66), (99, 75), (99, 96), (99, 102), (99, 105), (99, 113), (99, 114), (101, 5), (109, 104), (107, 121), (109, 37), (109, 41), (109, 44), (109, 73), (109, 76), (109, 97), (109, 100), (107, 104), (109, 121), (109, 124), (110, 38), (110, 44), (110, 70), (110, 74), (110, 76), (110, 98), (106, 114), (106, 40), (106, 66), (106, 72), (106, 75), (106, 96), (106, 102), (106, 105), (106, 108), (94, 118), (106, 120), (107, 11), (107, 41), (107, 67), (107, 73), (107, 74), (107, 97), (107, 98), (29, 20), (27, 24), (27, 57), (27, 75), (27, 89), (29, 5), (29, 9), (29, 12), (29, 17), (27, 18), (29, 24), (29, 57), (29, 60), (29, 89), (29, 92), (30, 6), (30, 10), (26, 56), (26, 2), (26, 8), (26, 11), (26, 16), (26, 22), (26, 25), (26, 28), (26, 50), (30, 12), (26, 74), (26, 82), (26, 88), (27, 3), (27, 9), (27, 10), (27, 17), (39, 6), (35, 41), (35, 49), (35, 50), (35, 67), (35, 97), (35, 98), (39, 3), (39, 5), (35, 38), (39, 33), (39, 34), (39, 36), (39, 54), (39, 102), (42, 2), (42, 8), (31, 22), (30, 18), (30, 20), (30, 24), (30, 54), (30, 60), (30, 86), (30, 92), (31, 11), (23, 86), (31, 25), (31, 28), (35, 1), (35, 2), (35, 11), (35, 32), (35, 37), (14, 38), (13, 73), (13, 76), (14, 2), (14, 4), (14, 8), (14, 11), (14, 22), (14, 28), (13, 44), (14, 44), (14, 70), (14, 74), (14, 76), (15, 3), (15, 5), (15, 6), (13, 1), (7, 2), (7, 4), (7, 11), (7, 22), (7, 37), (7, 38), (7, 67), (7, 70), (15, 9), (13, 4), (13, 8), (13, 11), (13, 25), (13, 28), (13, 37), (13, 41), (21, 84), (21, 16), (21, 22), (21, 25), (21, 28), (21, 37), (21, 49), (21, 52), (21, 81), (21, 4), (23, 3), (23, 5), (23, 6), (23, 17), (23, 18), (23, 20), (23, 54), (71, 3), (21, 1), (19, 82), (19, 81), (19, 67), (19, 50), (19, 49), (19, 25), (19, 22), (19, 16), (19, 11), (19, 2), (19, 1), (15, 75), (15, 12), (15, 10), (58, 114), (58, 18), (58, 24), (58, 34), (58, 40), (58, 48), (58, 54), (58, 57), (58, 60), (58, 10), (58, 120), (59, 11), (59, 25), (59, 41), (59, 49), (59, 50), (59, 56), (59, 121), (53, 116), (53, 20), (53, 33), (53, 36), (53, 48), (53, 54), (53, 57), (53, 60), (53, 113), (61, 25), (55, 22), (55, 37), (55, 38), (42, 11), (55, 50), (55, 52), (55, 118), (69, 67), (62, 124), (63, 54), (63, 57), (63, 60), (69, 1), (69, 4), (69, 37), (69, 64), (62, 118), (69, 70), (69, 73), (69, 76), (69, 81), (69, 84), (69, 97), (69, 100), (71, 5), (61, 124), (61, 28), (61, 37), (61, 41), (61, 44), (61, 49), (61, 52), (61, 56), (61, 121), (55, 49), (62, 22), (62, 28), (62, 38), (62, 44), (62, 50), (62, 52), (62, 56), (45, 60), (43, 105), (45, 5), (45, 9), (45, 12), (53, 17), (45, 36), (45, 40), (45, 57), (43, 75), (45, 105), (45, 108), (46, 6), (46, 10), (46, 12), (46, 34), (46, 36), (42, 104), (42, 32), (42, 38), (42, 41), (42, 44), (42, 50), (42, 56), (42, 74), (42, 98), (45, 33), (43, 3), (43, 9), (43, 10), (43, 33), (43, 34), (43, 40), (43, 57), (46, 40), (51, 54), (51, 48), (51, 34), (51, 57), (51, 33), (51, 18), (51, 113), (51, 114), (51, 17), (53, 5), (51, 3), (47, 44), (47, 38), (47, 37), (47, 11), (46, 108), (46, 102), (46, 60), (47, 41), (46, 54), (13, 75), (35, 75), (42, 75), (19, 75), (69, 75), (26, 75), (14, 75), (7, 75), (69, 118), (69, 121), (69, 124), (7, 118), (26, 124), (35, 121), (35, 118), (26, 118), (26, 121), (42, 37), (13, 121), (14, 124), (19, 121), (14, 118), (21, 118), (19, 37), (19, 118), (21, 121), (21, 124), (14, 37), (42, 124), (42, 121), (42, 118), (13, 124), (21, 75), (13, 118), (26, 37), (19, 124), (14, 121), (7, 121), (7, 124), (35, 124)]
def pairsE : List (Nat × Nat) := [(7, 6), (7, 5), (7, 3), (13, 5), (19, 3), (35, 3), (69, 5)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_96794__k11_aux

namespace PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_96794__k11_aux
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


end PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7
open PEqualNP.Outside.V_meta_96794__k11_aux PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7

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
            PEqualNP.Outside.V_meta_96794__k11_aux.decorate,
            PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7.decorate,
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
          PEqualNP.Outside.V_meta_96794__k11_aux.decorate,
          PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7.decorate,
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
def certDict : WordDict := (D 738 (word64 18374966857988876800 18374966857988876800) (D 369 (word64 12297923203170304000 12297923203170304000) (D 184 (word64 723401728380766730 723401728380766730) (D 92 (word64 3311419789071 281470681808895) (D 46 (word64 3855 3855) (D 23 4557430888798830399 (D 11 71777214294589695 (D 5 264913582878960 (D 2 56294136361779 (D 1 1095216660735 (D 0 4294967295 E E) E) (D 4 187647121205930 (D 3 56294136414207 E E) E)) (D 8 14355442858917939 (D 7 281474976710655 (D 6 281470681808895 E E) E) (D 10 67555025218437360 (D 9 47851476196393130 E E) E))) (D 17 2459565876494606882 (D 14 1085102592571150095 (D 13 72057589759737855 (D 12 71777218572845055 E E) E) (D 16 1152657617789587455 (D 15 1085367506154029055 E E) E)) (D 20 3689348818177884159 (D 19 3689348814741910323 (D 18 3472328296227680304 E E) E) (D 22 3746770586177582079 (D 21 3689573991287357439 E E) E)))) (D 35 18229723555195321596 (D 29 12297829382473034410 (D 26 6196766167432910335 (D 25 6149102338357723135 (D 24 6148914691236517205 E E) E) (D 28 11574427654092267680 (D 27 8608480567731124087 E E) E)) (D 32 17361641481138401520 (D 31 17216961135462248174 (D 30 14757395258967641292 E E) E) (D 34 18229723554993205488 (D 33 18085043209519168250 E E) E))) (D 41 18446727516610621680 (D 38 18442521884633399280 (D 37 18422818335611355050 (D 36 18374966859414961920 E E) E) (D 40 18446650250148948650 (D 39 18446462603027742720 E E) E)) (D 44 18446744073456906480 (D 43 18446744072277895850 (D 42 18446744069414584320 E E) E) (D 45 18446744073709551615 E E))))) (D 69 (word64 1431699455 1431699455) (D 58 (word64 252645135 252645135) (D 52 (word64 65535 4294967295) (D 49 (word64 3855 281470681808895) (D 48 (word64 3855 56294136364863) (D 47 (word64 3855 65535) E E) E) (D 51 (word64 65535 65535) (D 50 (word64 52428 52428) E E) E)) (D 55 (word64 16711935 16711935) (D 54 (word64 65535 281470681808895) (D 53 (word64 65535 56294136414207) E E) E) (D 57 (word64 202116108 202116108) (D 56 (word64 16777215 16777215) E E) E))) (D 64 (word64 858993459 858993459) (D 61 (word64 252645135 18446744073709551615) (D 60 (word64 252645135 3689348814944026431) (D 59 (word64 252645135 4294967295) E E) E) (D 63 (word64 268374015 268374015) (D 62 (word64 252706815 252706815) E E) E)) (D 67 (word64 1431655765 1431655765) (D 66 (word64 1061109567 1061109567) (D 65 (word64 859045887 859045887) E E) E) (D 68 (word64 1431655765 18446744073709551615) E E)))) (D 81 (word64 4294954188 4294954188) (D 75 (word64 4244438268 4244438268) (D 72 (word64 3435973836 3435973836) (D 71 (word64 2863311530 2863311530) (D 70 (word64 1600085855 1600085855) E E) E) (D 74 (word64 4042322160 4042322160) (D 73 (word64 4008636142 4008636142) E E) E)) (D 78 (word64 4291624908 4291624908) (D 77 (word64 4289396650 4289396650) (D 76 (word64 4278255360 4278255360) E E) E) (D 80 (word64 4294901760 18446462603027742720) (D 79 (word64 4294901760 4294901760) E E) E))) (D 87 (word64 219043397631 219043397631) (D 84 (word64 4294967295 4294967295) (D 83 (word64 4294967295 3435973836) (D 82 (word64 4294967295 0) E E) E) (D 86 (word64 4294967295 18446744073709551615) (D 85 (word64 4294967295 3689348818177884159) E E) E)) (D 90 (word64 1095216726015 1095216726015) (D 89 (word64 1095216660735 1095216660735) (D 88 (word64 1095216660735 0) E E) E) (D 91 (word64 3311419789071 56294136414207) E E)))))) (D 138 (word64 14355442858917939 14355442858917939) (D 115 (word64 225176545447116 225176545447116) (D 104 (word64 56294136414207 0) (D 98 (word64 16557098929935 281470681808895) (D 95 (word64 16557098929935 16557098929935) (D 94 (word64 16557098926080 281470681743360) (D 93 (word64 16557098926080 16557098926080) E E) E) (D 97 (word64 16557098929935 69539815505727) (D 96 (word64 16557098929935 17587891081215) E E) E)) (D 101 (word64 56294136361779 0) (D 100 (word64 17587891081215 17587891081215) (D 99 (word64 16557098929935 18446744073709551615) E E) E) (D 103 (word64 56294136364863 56294136364863) (D 102 (word64 56294136361779 56294136361779) E E) E))) (D 110 (word64 93823560602965 18446744073709551615) (D 107 (word64 69539815505727 69539815505727) (D 106 (word64 56298431315967 56298431315967) (D 105 (word64 56294136414207 56294136414207) E E) E) (D 109 (word64 93823560602965 281470681808895) (D 108 (word64 93823560602965 93823560602965) E E) E)) (D 113 (word64 187647121205930 187647121205930) (D 112 (word64 187647121205930 0) (D 111 (word64 104861626556255 281470681808895) E E) E) (D 114 (word64 225176545394688 225176545394688) E E)))) (D 127 (word64 281470681808895 0) (D 121 (word64 278159262022908 278159262022908) (D 118 (word64 264913582878960 0) (D 117 (word64 262705969688302 262705969688302) (D 116 (word64 225176545447116 281470681808895) E E) E) (D 120 (word64 264913582882815 264913582882815) (D 119 (word64 264913582878960 264913582878960) E E) E)) (D 124 (word64 281470681743360 281470681743360) (D 123 (word64 281105609588650 281105609588650) (D 122 (word64 280375465148160 280375465148160) E E) E) (D 126 (word64 281470681805040 281470681805040) (D 125 (word64 281470681743360 18446744069414584320) E E) E))) (D 133 (word64 281474976710655 281474976710655) (D 130 (word64 281470681808895 281470681808895) (D 129 (word64 281470681808895 280375465148160) (D 128 (word64 281470681808895 225176545447116) E E) E) (D 132 (word64 281474976710655 0) (D 131 (word64 281470681808895 18446744073709551615) E E) E)) (D 136 (word64 4222189076152335 18446744073709551615) (D 135 (word64 4222189076152335 71777214294589695) (D 134 (word64 4222189076152335 4222189076152335) E E) E) (D 137 (word64 14355442858917939 0) E E))))) (D 161 (word64 71777214294589695 0) (D 150 (word64 47851476196393130 0) (D 144 (word64 23925738098196565 18446744073709551615) (D 141 (word64 23925738098196565 23926468242637055) (D 140 (word64 23925738098196565 23925738098196565) (D 139 (word64 14355447150542847 14355447150542847) E E) E) (D 143 (word64 23925738098196565 71777214294589695) (D 142 (word64 23925738098196565 33496033337475191) E E) E)) (D 147 (word64 24206843707785215 24206843707785215) (D 146 (word64 23926468242637055 23926468242637055) (D 145 (word64 23925742387593215 23925742387593215) E E) E) (D 149 (word64 33496033337475191 33496033337475191) (D 148 (word64 26740530815631455 71777214294589695) E E) E))) (D 156 (word64 67555025218437360 67555025218437360) (D 153 (word64 57421771435671756 71777214294589695) (D 152 (word64 57421771435671756 57421771435671756) (D 151 (word64 47851476196393130 47851476196393130) E E) E) (D 155 (word64 67555025218437360 0) (D 154 (word64 66992066674950382 66992066674950382) E E) E)) (D 159 (word64 71776123356119040 71776123356119040) (D 158 (word64 71776119077928960 71776119077928960) (D 157 (word64 70932776479359228 70932776479359228) E E) E) (D 160 (word64 71777214277877760 71777214277877760) E E)))) (D 173 (word64 217020518514230019 18446744073709551615) (D 167 (word64 71777218572845055 71777218572845055) (D 164 (word64 71777214294589695 71777214294589695) (D 163 (word64 71777214294589695 71776119077928960) (D 162 (word64 71777214294589695 57421771435671756) E E) E) (D 166 (word64 71777218572845055 0) (D 165 (word64 71777214294589695 18446744073709551615) E E) E)) (D 170 (word64 72057589759737855 72057589759737855) (D 169 (word64 72057589759737855 0) (D 168 (word64 72057589742960640 72057589742960640) E E) E) (D 172 (word64 217020518514230019 3689348814741910323) (D 171 (word64 217020518514230019 217020518514230019) E E) E))) (D 179 (word64 217033764193373967 217033764193373967) (D 176 (word64 217020518716346127 3689348818177884159) (D 175 (word64 217020518716346127 217020518716346127) (D 174 (word64 217020518514233103 217020518514233103) E E) E) (D 178 (word64 217020522758668287 217020522758668287) (D 177 (word64 217020518716346127 18446744073709551615) E E) E)) (D 182 (word64 361700864190383365 361700864190383365) (D 181 (word64 287953294993589247 287953294993589247) (D 180 (word64 217298677776252927 217298677776252927) E E) E) (D 183 (word64 361700864190383365 18446744073709551615) E E))))))) (D 277 (word64 6872316419617283935 6872316419617283935) (D 231 (word64 3689292524041469952 3689292524041469952) (D 208 (word64 1152640029898506240 1152640029898506240) (D 196 (word64 1085102592571146240 1085102592571146240) (D 190 (word64 1083695196212432650 1083695196212432650) (D 187 (word64 868082074056920076 868082074056920076) (D 186 (word64 868082073854803968 868082073854803968) (D 185 (word64 723401728380766730 12297829382473034410) E E) E) (D 189 (word64 1080880403494997760 1080880403494997760) (D 188 (word64 1012762419733073422 1012762419733073422) E E) E)) (D 193 (word64 1085102592318504960 1085102592318504960) (D 192 (word64 1085086035472220160 18446462603027742720) (D 191 (word64 1085086035472220160 1085086035472220160) E E) E) (D 195 (word64 1085102592318504960 18446744073456906480) (D 194 (word64 1085102592318504960 18446744069414584320) E E) E))) (D 202 (word64 1085102592571150095 18446744073709551615) (D 199 (word64 1085102592571150095 1085367506154029055) (D 198 (word64 1085102592571150095 1085102592571150095) (D 197 (word64 1085102592571150095 0) E E) E) (D 201 (word64 1085102592571150095 4557430888798830399) (D 200 (word64 1085102592571150095 1152657617789587455) E E) E)) (D 205 (word64 1085367506154029055 0) (D 204 (word64 1085367505901322240 1085367505901322240) (D 203 (word64 1085102596613472255 1085102596613472255) E E) E) (D 207 (word64 1107620934310629215 1107620934310629215) (D 206 (word64 1085367506154029055 1085367506154029055) E E) E)))) (D 220 (word64 2242545357980376863 2242545357980376863) (D 214 (word64 1229782938247303441 18446744073709551615) (D 211 (word64 1152657617789587455 1152657617789587455) (D 210 (word64 1152657617789587455 0) (D 209 (word64 1152657617521213440 1152657617521213440) E E) E) (D 213 (word64 1229782938247303441 3689348814741910323) (D 212 (word64 1229782938247303441 1229782938247303441) E E) E)) (D 217 (word64 1248923528725860693 1248923528725860693) (D 216 (word64 1230045644216991743 1230045644216991743) (D 215 (word64 1229782942255939583 1229782942255939583) E E) E) (D 219 (word64 1374463283923456787 3689348814741910323) (D 218 (word64 1296775004922253823 1296775004922253823) E E) E))) (D 226 (word64 3472328299461538032 3472328299461538032) (D 223 (word64 2497847057451721386 2497847057451721386) (D 222 (word64 2459565876494606882 2459565876494606882) (D 221 (word64 2459565876494606882 0) E E) E) (D 225 (word64 3472328296227680304 3472328296227680304) (D 224 (word64 3472328296227680304 0) E E) E)) (D 229 (word64 3684563667122271010 3684563667122271010) (D 228 (word64 3674993371882992384 3674993371882992384) (D 227 (word64 3472540227093983472 3472540227093983472) E E) E) (D 230 (word64 3689292520605548544 3689292520605548544) E E))))) (D 254 (word64 4919131752989213764 4919131752989213764) (D 243 (word64 3689348818177884159 3689348818177884159) (D 237 (word64 3689348814741910323 18446744073709551615) (D 234 (word64 3689348814741910323 3674993371882992384) (D 233 (word64 3689348814741910323 0) (D 232 (word64 3689348813882916864 3689348813882916864) E E) E) (D 236 (word64 3689348814741910323 3689348814741910323) (D 235 (word64 3689348814741910323 3689292520605548544) E E) E)) (D 240 (word64 3689348814944026431 3689348814944026431) (D 239 (word64 3689348814741962751 3689348814741962751) (D 238 (word64 3689348814741913407 3689348814741913407) E E) E) (D 242 (word64 3689348818177884159 3435973836) (D 241 (word64 3689348818177884159 0) E E) E))) (D 249 (word64 3746770586177582079 3746770586177582079) (D 246 (word64 3689573991287357439 3689573991287357439) (D 245 (word64 3689573991287357439 0) (D 244 (word64 3689573990428311552 3689573990428311552) E E) E) (D 248 (word64 3746770586177582079 0) (D 247 (word64 3708489405220467575 3708489405220467575) E E) E)) (D 252 (word64 4557430888798830399 0) (D 251 (word64 4557430887737720832 4557430887737720832) (D 250 (word64 4557361348983324672 4557361348983324672) E E) E) (D 253 (word64 4557430888798830399 4557430888798830399) E E)))) (D 266 (word64 6148914691236517205 6196766167432910335) (D 260 (word64 6125175870115086080 6125175870115086080) (D 257 (word64 6076574518398440532 6076574518398440532) (D 256 (word64 5787213827046133840 17361641481138401520) (D 255 (word64 5787213827046133840 5787213827046133840) E E) E) (D 259 (word64 6124988953138320640 18374966859414961920) (D 258 (word64 6124988953138320640 6124988953138320640) E E) E)) (D 263 (word64 6148914691236517205 0) (D 262 (word64 6148914689804861440 6148914689804861440) (D 261 (word64 6148820867675914240 6148820867675914240) E E) E) (D 265 (word64 6148914691236517205 6149102338357723135) (D 264 (word64 6148914691236517205 6148914691236517205) E E) E))) (D 272 (word64 6149102338357723135 6149102338357723135) (D 269 (word64 6148914694099828735 6148914694099828735) (D 268 (word64 6148914691236517205 18446744073709551615) (D 267 (word64 6148914691236517205 8608480567731124087) E E) E) (D 271 (word64 6149102338357723135 0) (D 270 (word64 6149102336926023680 6149102336926023680) E E) E)) (D 275 (word64 6293595036912670551 6293595036912670551) (D 274 (word64 6196766167432910335 6196766167432910335) (D 273 (word64 6196766167432910335 0) E E) E) (D 276 (word64 6872316418017198080 6872316418017198080) E E)))))) (D 323 (word64 12297641735351828480 12297829382473034410) (D 300 (word64 11574427655692353535 11574427655692353535) (D 289 (word64 9838263505978427528 18446744073709551615) (D 283 (word64 9799982325021313024 9799982325021313024) (D 280 (word64 8608480567731124087 0) (D 279 (word64 8574984534393648896 8574984534393648896) (D 278 (word64 6872316419617283935 18446744073709551615) E E) E) (D 282 (word64 9259542123273814144 9259542123273814144) (D 281 (word64 8608480567731124087 8608480567731124087) E E) E)) (D 286 (word64 9838263505978427528 0) (D 285 (word64 9838263503687778304 9838263503687778304) (D 284 (word64 9838113388281462784 9838113388281462784) E E) E) (D 288 (word64 9838263505978427528 12297829382473034410) (D 287 (word64 9838263505978427528 9838263505978427528) E E) E))) (D 295 (word64 11574427654092267680 9259542123273814144) (D 292 (word64 11574251045037015040 11574251045037015040) (D 291 (word64 11529390970613309440 11529390970613309440) (D 290 (word64 9871759539315902719 9871759539315902719) E E) E) (D 294 (word64 11574427654092267680 0) (D 293 (word64 11574427651397386240 11574427651397386240) E E) E)) (D 298 (word64 11574427654092267680 11574427654092267680) (D 297 (word64 11574427654092267680 11574251045037015040) (D 296 (word64 11574427654092267680 11529390970613309440) E E) E) (D 299 (word64 11574427655439708400 11574427655439708400) E E)))) (D 312 (word64 12249977906276641280 12249977906276641280) (D 306 (word64 12153149036796881064 0) (D 303 (word64 12153149036662136992 0) (D 302 (word64 11577242446809702570 11577242446809702570) (D 301 (word64 11574515958619894000 11574515958619894000) E E) E) (D 305 (word64 12153149036796879008 12153149036796879008) (D 304 (word64 12153149036662136992 12153149036662136992) E E) E)) (D 309 (word64 12249790989299875840 12249790989299875840) (D 308 (word64 12153149036796881064 12153149036796881064) (D 307 (word64 12153149036796881064 9838263505978427528) E E) E) (D 311 (word64 12249977906276641280 0) (D 310 (word64 12249977903424471040 12249977903424471040) E E) E))) (D 318 (word64 12295014589755599520 12295014589755599520) (D 315 (word64 12288259087233755784 12288259087233755784) (D 314 (word64 12249977906276641280 18446744073709551615) (D 313 (word64 12249977906276641280 12297829382473034410) E E) E) (D 317 (word64 12295014589755599520 12249977906276641280) (D 316 (word64 12295014589755599520 0) E E) E)) (D 321 (word64 12297641735351828480 0) (D 320 (word64 12297641732488560640 12297641732488560640) (D 319 (word64 12297266423929547432 12297266423929547432) E E) E) (D 322 (word64 12297641735351828480 12297641735351828480) E E))))) (D 346 (word64 12297829382473034410 9259542123273814144) (D 335 (word64 12297829379609722880 0) (D 329 (word64 12297818344407081120 0) (D 326 (word64 12297641736783527935 12297641736783527935) (D 325 (word64 12297641736783462400 12297641736783462400) (D 324 (word64 12297641735351828480 18446744073709551615) E E) E) (D 328 (word64 12297791853048793224 12297791853048793224) (D 327 (word64 12297791853048758272 12297791853048758272) E E) E)) (D 332 (word64 12297827174859841696 12297827174859841696) (D 331 (word64 12297818344407081120 12297818344407081120) (D 330 (word64 12297818344407081120 12297641735351828480) E E) E) (D 334 (word64 12297828652328593920 12297828652328593920) (D 333 (word64 12297827174859843752 12297827174859843752) E E) E))) (D 341 (word64 12297829382461893120 12297829382461893120) (D 338 (word64 12297829382304604320 0) (D 337 (word64 12297829381900372104 12297829381900372104) (D 336 (word64 12297829379609722880 12297829379609722880) E E) E) (D 340 (word64 12297829382439348392 12297829382439348392) (D 339 (word64 12297829382304604320 12297829382304604320) E E) E)) (D 344 (word64 12297829382473034410 0) (D 343 (word64 12297829382473031840 12297829382473031840) (D 342 (word64 12297829382472990720 12297829382472990720) E E) E) (D 345 (word64 12297829382473034410 723401728380766730) E E)))) (D 358 (word64 12297829382473034410 12288259087233755784) (D 352 (word64 12297829382473034410 11574251045037015040) (D 349 (word64 12297829382473034410 9838263503687778304) (D 348 (word64 12297829382473034410 9838113388281462784) (D 347 (word64 12297829382473034410 9799982325021313024) E E) E) (D 351 (word64 12297829382473034410 11529390970613309440) (D 350 (word64 12297829382473034410 9838263505978427528) E E) E)) (D 355 (word64 12297829382473034410 12249790989299875840) (D 354 (word64 12297829382473034410 12153149036796881064) (D 353 (word64 12297829382473034410 11574427654092267680) E E) E) (D 357 (word64 12297829382473034410 12249977906276641280) (D 356 (word64 12297829382473034410 12249977903424471040) E E) E))) (D 364 (word64 12297829382473034410 12297829236444146312) (D 361 (word64 12297829382473034410 12297791853048758272) (D 360 (word64 12297829382473034410 12297641735351828480) (D 359 (word64 12297829382473034410 12297641732488560640) E E) E) (D 363 (word64 12297829382473034410 12297828652328593920) (D 362 (word64 12297829382473034410 12297791853048793224) E E) E)) (D 367 (word64 12297829383904690175 0) (D 366 (word64 12297829382473034410 18446744073709551615) (D 365 (word64 12297829382473034410 12297829379609722880) E E) E) (D 368 (word64 12297829383904690175 12297829383904690175) E E)))))))) (D 554 (word64 17361376567808229375 17361376567808229375) (D 462 (word64 14771750698387243008 14771750698387243008) (D 416 (word64 14757382013288497344 14757170082422194176) (D 393 (word64 13889313185971830783 13889313185971830783) (D 381 (word64 12659530246663417775 1085102592571150095) (D 375 (word64 12321755120571230975 12321755120571230975) (D 372 (word64 12321568203594465535 12321568203594465535) (D 371 (word64 12297923206033637375 12297923206033637375) (D 370 (word64 12297923206033637375 0) E E) E) (D 374 (word64 12321755120571230975 71777214294589695) (D 373 (word64 12321755120571230975 0) E E) E)) (D 378 (word64 12659337080509235200 12659337080509235200) (D 377 (word64 12658122850304700330 12658122850304700330) (D 376 (word64 12370169555311111083 12370169555311111083) E E) E) (D 380 (word64 12659530246663417775 0) (D 379 (word64 12659530243715891200 12659530243715891200) E E) E))) (D 387 (word64 13889313181676863488 13889313181676863488) (D 384 (word64 13527612320720337851 13527612320720337851) (D 383 (word64 13527612320720337851 0) (D 382 (word64 12659530246663417775 12659530246663417775) E E) E) (D 386 (word64 13889101254044418048 13889101254044418048) (D 385 (word64 13835269164735971328 13835269164735971328) E E) E)) (D 390 (word64 13889313184910721216 17361641481138401520) (D 389 (word64 13889313184910721216 13889313184910721216) (D 388 (word64 13889313184910721216 0) E E) E) (D 392 (word64 13889313185112837324 13889313185112837324) (D 391 (word64 13889313184910721216 18446744073709551615) E E) E)))) (D 405 (word64 14738254668489084040 14738254668489084040) (D 399 (word64 14699973487531969536 14699973487531969536) (D 396 (word64 14699749187159851008 14699749187159851008) (D 395 (word64 14468034567615334600 14468034567615334600) (D 394 (word64 13889382724726226943 13889382724726226943) E E) E) (D 398 (word64 14699973487531969536 0) (D 397 (word64 14699973484109365248 14699973484109365248) E E) E)) (D 402 (word64 14700029562624999168 14700029562624999168) (D 401 (word64 14699973487531969536 18446744073709551615) (D 400 (word64 14699973487531969536 18374966859414961920) E E) E) (D 404 (word64 14738254668489084040 14699973487531969536) (D 403 (word64 14738254665057566720 14738254665057566720) E E) E))) (D 411 (word64 14757170082422194176 18446462603027742720) (D 408 (word64 14757170078986272768 14757170078986272768) (D 407 (word64 14756269341880667336 14756269341880667336) (D 406 (word64 14754017507706719424 14754017507706719424) E E) E) (D 410 (word64 14757170082422194176 14757170082422194176) (D 409 (word64 14757170082422194176 0) E E) E)) (D 414 (word64 14757170083281240063 14757170083281240063) (D 413 (word64 14757170082422246604 14757170082422246604) (D 412 (word64 14757170082422194176 18446744073709551615) E E) E) (D 415 (word64 14757320200119158920 14757320200119158920) E E))))) (D 439 (word64 14757395258967638208 14757395258967588864) (D 428 (word64 14757395257822316680 14757395257822316680) (D 422 (word64 14757395255531667456 18229723554993205488) (D 419 (word64 14757394966909865096 14757394966909865096) (D 418 (word64 14757394382794312704 14757394382794312704) (D 417 (word64 14757382013288497344 14757382013288497344) E E) E) (D 421 (word64 14757395255531667456 14757395255531667456) (D 420 (word64 14757395255531667456 0) E E) E)) (D 425 (word64 14757395255531667456 18446744073709551615) (D 424 (word64 14757395255531667456 18446744070273577779) (D 423 (word64 14757395255531667456 18446744069414584320) E E) E) (D 427 (word64 14757395257822281728 14757395257822281728) (D 426 (word64 14757395257687572608 14757395257687572608) E E) E))) (D 434 (word64 14757395258954219520 14757395258954219520) (D 431 (word64 14757395258765525184 14757395255531667456) (D 430 (word64 14757395258765475840 14757395258765475840) (D 429 (word64 14757395258752942080 14757395258752942080) E E) E) (D 433 (word64 14757395258765525184 18446744073456906480) (D 432 (word64 14757395258765525184 14757395258765525184) E E) E)) (D 437 (word64 14757395258967588864 14757395255531667456) (D 436 (word64 14757395258963184776 14757395258963184776) (D 435 (word64 14757395258954271744 14757395258954271744) E E) E) (D 438 (word64 14757395258967588864 14757395258967588864) E E)))) (D 451 (word64 14757395258967641292 18229723555195321596) (D 445 (word64 14757395258967641292 14738254668489084040) (D 442 (word64 14757395258967641292 9838263505978427528) (D 441 (word64 14757395258967641292 0) (D 440 (word64 14757395258967638208 14757395258967638208) E E) E) (D 444 (word64 14757395258967641292 14699973487531969536) (D 443 (word64 14757395258967641292 13889313184910721216) E E) E)) (D 448 (word64 14757395258967641292 14757451553104003071) (D 447 (word64 14757395258967641292 14757395255531667456) (D 446 (word64 14757395258967641292 14757170082422194176) E E) E) (D 450 (word64 14757395258967641292 17216961135462248174) (D 449 (word64 14757395258967641292 14771750701826559231) E E) E))) (D 457 (word64 14757451553104003071 14757395258967641292) (D 454 (word64 14757451549668016128 14757451549668016128) (D 453 (word64 14757395259826634751 14757395259826634751) (D 452 (word64 14757395258967641292 18446744073709551615) E E) E) (D 456 (word64 14757451553104003071 0) (D 455 (word64 14757451549668081663 14757451549668081663) E E) E)) (D 460 (word64 14770906264011328764 14757395258967641292) (D 459 (word64 14762180406587280605 14762180406587280605) (D 458 (word64 14757451553104003071 14757451553104003071) E E) E) (D 461 (word64 14771525306237779968 14771525306237779968) E E)))))) (D 508 (word64 17207390840222969548 17207390840222969548) (D 485 (word64 17072020291429597184 17072020291429597184) (D 474 (word64 15987178197214944733 18446744073709551615) (D 468 (word64 14974415774248013583 14974415774248013583) (D 465 (word64 14771750701826559231 14771750701826559231) (D 464 (word64 14771750701826559231 14757395258967641292) (D 463 (word64 14771750701826559231 0) E E) E) (D 467 (word64 14974415773995368448 14974415773995368448) (D 466 (word64 14974203846615568143 14974203846615568143) E E) E)) (D 471 (word64 15948897016257830229 15948897016257830229) (D 470 (word64 14974415777481871311 18446744073709551615) (D 469 (word64 14974415777481871311 14974415777481871311) E E) E) (D 473 (word64 15987178197214944733 15987178197214944733) (D 472 (word64 15987178193492639744 15987178193492639744) E E) E))) (D 480 (word64 16927600444109941482 0) (D 477 (word64 16204198715729174752 13889313184910721216) (D 476 (word64 16204198715729174752 0) (D 475 (word64 16186184042337591456 16186184042337591456) E E) E) (D 479 (word64 16909585770718358186 16909585770718358186) (D 478 (word64 16204198715729174752 16204198715729174752) E E) E)) (D 483 (word64 17005851681654631424 17005851681654631424) (D 482 (word64 16927600444109941482 16927600444109941482) (D 481 (word64 16927600444109941482 13889313184910721216) E E) E) (D 484 (word64 17063273453090303180 17063273453090303180) E E)))) (D 497 (word64 17149969068787297792 17149969068787297792) (D 491 (word64 17072280789583978720 17072280789583978720) (D 488 (word64 17072280785811144704 17072280785811144704) (D 487 (word64 17072280785811144704 14757395255531667456) (D 486 (word64 17072245467975044300 17072245467975044300) E E) E) (D 490 (word64 17072280788506026144 17072280788506026144) (D 489 (word64 17072280788506026144 14757395255531667456) E E) E)) (D 494 (word64 17072280789786094828 17063273453090303180) (D 493 (word64 17072280789786094828 14757395258967641292) (D 492 (word64 17072280789786094828 0) E E) E) (D 496 (word64 17072280789786094828 17072280789786094828) (D 495 (word64 17072280789786094828 17072245467975044300) E E) E))) (D 503 (word64 17197820544983690922 12297829382473034410) (D 500 (word64 17197820540979511296 17197820540979511296) (D 499 (word64 17197745778192984746 17197745778192984746) (D 498 (word64 17197558131071778816 17197558131071778816) E E) E) (D 502 (word64 17197820544983690922 0) (D 501 (word64 17197820543842822826 17197820543842822826) E E) E)) (D 506 (word64 17197820544983690922 17197820544983690922) (D 505 (word64 17197820544983690922 17149969068787297792) (D 504 (word64 17197820544983690922 14699973487531969536) E E) E) (D 507 (word64 17207390836216561664 17207390836216561664) E E))))) (D 531 (word64 17216961135462248174 17207390840222969548) (D 520 (word64 17216961134316923562 0) (D 514 (word64 17216923604892647424 17216923604892647424) (D 511 (word64 17216886076613765802 14757170082422194176) (D 510 (word64 17216886076613765802 0) (D 509 (word64 17216698429492559872 17216698429492559872) E E) E) (D 513 (word64 17216923602029379584 17216923602029379584) (D 512 (word64 17216886076613765802 17216886076613765802) E E) E)) (D 517 (word64 17216945682169913568 17216698429492559872) (D 516 (word64 17216923606038006988 17216923606038006988) (D 515 (word64 17216923606037954560 17216923606037954560) E E) E) (D 519 (word64 17216961131453612032 17216961131453612032) (D 518 (word64 17216961131453612032 14757395255531667456) E E) E))) (D 526 (word64 17216961135462187008 17216961135462187008) (D 523 (word64 17216961134889585868 17216961134889585868) (D 522 (word64 17216961134316923562 17216961134316923562) (D 521 (word64 17216961134316923562 14757395255531667456) E E) E) (D 525 (word64 17216961135226446048 17216961135226446048) (D 524 (word64 17216961135226446048 14757395258765525184) E E) E)) (D 529 (word64 17216961135462248174 14757395258967641292) (D 528 (word64 17216961135462248174 12297829382473034410) (D 527 (word64 17216961135462248174 0) E E) E) (D 530 (word64 17216961135462248174 17149969068787297792) E E)))) (D 543 (word64 17339123139398922400 0) (D 537 (word64 17294086455919964160 0) (D 534 (word64 17216961135462248174 17216961135462248174) (D 533 (word64 17216961135462248174 17216923606038006988) (D 532 (word64 17216961135462248174 17216698429492559872) E E) E) (D 536 (word64 17294086451893370880 17294086451893370880) (D 535 (word64 17293822573129236480 17293822573129236480) E E) E)) (D 540 (word64 17294086455919964160 18446744073709551615) (D 539 (word64 17294086455919964160 17361641481138401520) (D 538 (word64 17294086455919964160 17294086455919964160) E E) E) (D 542 (word64 17294104043811045375 17294104043811045375) (D 541 (word64 17294086456188338175 17294086456188338175) E E) E))) (D 549 (word64 17361376567555522560 0) (D 546 (word64 17348130476094714048 17348130476094714048) (D 545 (word64 17339123139398922400 17339123139398922400) (D 544 (word64 17339123139398922400 17294086455919964160) E E) E) (D 548 (word64 17361376563513262080 17361376563513262080) (D 547 (word64 17357137812790505696 17357137812790505696) E E) E)) (D 552 (word64 17361376567555522560 18446744073709551615) (D 551 (word64 17361376567555522560 17361641481138401520) (D 550 (word64 17361376567555522560 17361376567555522560) E E) E) (D 553 (word64 17361376567808163840 17361376567808163840) E E))))))) (D 646 (word64 18085043209350738160 18085043209350738160) (D 600 (word64 17361641481391046655 252645135) (D 577 (word64 17361641481138401520 11574427654092267680) (D 566 (word64 17361641479790960800 17361641479790960800) (D 560 (word64 17361623820232876256 17361623820232876256) (D 557 (word64 17361553176610775200 17361553176610775200) (D 556 (word64 17361553176610775200 17361376567555522560) (D 555 (word64 17361553176610775200 0) E E) E) (D 559 (word64 17361588498421825728 17361588498421825728) (D 558 (word64 17361588498421776384 17361588498421776384) E E) E)) (D 563 (word64 17361641477096079360 0) (D 562 (word64 17361641137541017760 17361641137541017760) (D 561 (word64 17361640450346250240 17361640450346250240) E E) E) (D 565 (word64 17361641479790960800 0) (D 564 (word64 17361641477096079360 17361641477096079360) E E) E))) (D 572 (word64 17361641481138401520 0) (D 569 (word64 17361641481122672640 17361641481122672640) (D 568 (word64 17361641480868913376 17361641480868913376) (D 567 (word64 17361641480329937088 17361641480329937088) E E) E) (D 571 (word64 17361641481138339840 17361641481138339840) (D 570 (word64 17361641481133158560 17361641481133158560) E E) E)) (D 575 (word64 17361641481138401520 11529390970613309440) (D 574 (word64 17361641481138401520 9259542123273814144) (D 573 (word64 17361641481138401520 5787213827046133840) E E) E) (D 576 (word64 17361641481138401520 11574251045037015040) E E)))) (D 589 (word64 17361641481138401520 17361376567555522560) (D 583 (word64 17361641481138401520 17293822573129236480) (D 580 (word64 17361641481138401520 13889313181676863488) (D 579 (word64 17361641481138401520 13889101254044418048) (D 578 (word64 17361641481138401520 13835269164735971328) E E) E) (D 582 (word64 17361641481138401520 16204198715729174752) (D 581 (word64 17361641481138401520 13889313184910721216) E E) E)) (D 586 (word64 17361641481138401520 17339123139398922400) (D 585 (word64 17361641481138401520 17294086455919964160) (D 584 (word64 17361641481138401520 17294086451893370880) E E) E) (D 588 (word64 17361641481138401520 17361376563513262080) (D 587 (word64 17361641481138401520 17348130476094714048) E E) E))) (D 595 (word64 17361641481138401520 18446744073709551615) (D 592 (word64 17361641481138401520 17361640450346250240) (D 591 (word64 17361641481138401520 17361588498421825728) (D 590 (word64 17361641481138401520 17361588498421776384) E E) E) (D 594 (word64 17361641481138401520 17361641477096079360) (D 593 (word64 17361641481138401520 17361641274979971264) E E) E)) (D 598 (word64 17361641481340517628 17361641481340517628) (D 597 (word64 17361641481340517628 3435973836) (D 596 (word64 17361641481138405375 17361641481138405375) E E) E) (D 599 (word64 17361641481391046655 0) E E))))) (D 623 (word64 17940354033390252272 17940354033390252272) (D 612 (word64 17365863670214553855 17365863670214553855) (D 606 (word64 17361658038237327600 17361658038237327600) (D 603 (word64 17361641481391046655 17361641481391046655) (D 602 (word64 17361641481391046655 13889313185112837324) (D 601 (word64 17361641481391046655 4294967295) E E) E) (D 605 (word64 17361658034195005440 17361658034195005440) (D 604 (word64 17361654726817542384 17361654726817542384) E E) E)) (D 609 (word64 17361658038237331455 17361658038237331455) (D 608 (word64 17361658038237331455 281470681808895) (D 607 (word64 17361658038237331455 0) E E) E) (D 611 (word64 17365863670214553855 0) (D 610 (word64 17363048877497118965 17363048877497118965) E E) E))) (D 618 (word64 17723336826295808240 17723336826295808240) (D 615 (word64 17578661999652631539 17578661999652631539) (D 614 (word64 17578661999652631539 0) (D 613 (word64 17433981653976478193 17433981653976478193) E E) E) (D 617 (word64 17654379923751630080 17654379923751630080) (D 616 (word64 17578661999854747647 17578661999854747647) E E) E)) (D 621 (word64 17723342345328784885 6148914691236517205) (D 620 (word64 17723342345328784885 0) (D 619 (word64 17723342345244569840 17723342345244569840) E E) E) (D 622 (word64 17723342345328784885 17723342345328784885) E E)))) (D 635 (word64 18084767257870336000 18084767257870336000) (D 629 (word64 18062524867779689130 0) (D 626 (word64 17940362863843014904 9838263505978427528) (D 625 (word64 17940362863843014904 0) (D 624 (word64 17940362863708270832 17940362863708270832) E E) E) (D 628 (word64 18014673391583296000 18014673391583296000) (D 627 (word64 17940362863843014904 17940362863843014904) E E) E)) (D 632 (word64 18082228416801733360 0) (D 631 (word64 18062524867779689130 18062524867779689130) (D 630 (word64 18062524867779689130 17294086455919964160) E E) E) (D 634 (word64 18082228416801733360 18082228416801733360) (D 633 (word64 18082228416801733360 12249977906276641280) E E) E))) (D 641 (word64 18085032171453214960 18085032171453214960) (D 638 (word64 18084954904991541930 18084954904991541930) (D 637 (word64 18084954904991541930 17361376567555522560) (D 636 (word64 18084954904991541930 0) E E) E) (D 640 (word64 18085032171453214960 12297641735351828480) (D 639 (word64 18085032171453214960 0) E E) E)) (D 644 (word64 18085043208171727530 18085043208171727530) (D 643 (word64 18085043208171727530 0) (D 642 (word64 18085043205308416000 18085043205308416000) E E) E) (D 645 (word64 18085043209350738160 0) E E)))))) (D 692 (word64 18229723554993205488 18229723554993205488) (D 669 (word64 18229445395731185664 18229445395731185664) (D 658 (word64 18206079296368868520 18158790778715962368) (D 652 (word64 18085043209519168250 18084767257870336000) (D 649 (word64 18085043209519168250 14468034567615334600) (D 648 (word64 18085043209519168250 12297829382473034410) (D 647 (word64 18085043209519168250 0) E E) E) (D 651 (word64 18085043209519168250 18014673391583296000) (D 650 (word64 18085043209519168250 17361641481138401520) E E) E)) (D 655 (word64 18158790778715959296 18158790778715959296) (D 654 (word64 18158790778514632704 18158790778514632704) (D 653 (word64 18085043209519168250 18085043209519168250) E E) E) (D 657 (word64 18206079296167014560 18206079296167014560) (D 656 (word64 18158790778715962368 18158790778715962368) E E) E))) (D 664 (word64 18226345803733070064 18226345803733070064) (D 661 (word64 18216212550151634124 18216212550151634124) (D 660 (word64 18216212549936934912 18216212549936934912) (D 659 (word64 18216212545910341632 18216212545910341632) E E) E) (D 663 (word64 18226332609794863344 18226332609794863344) (D 662 (word64 18225219886641115296 18225219886641115296) E E) E)) (D 667 (word64 18226345803934399728 18226345803934399728) (D 666 (word64 18226345803934399728 14699973487531969536) (D 665 (word64 18226345803934399728 0) E E) E) (D 668 (word64 18228597637906493680 18228597637906493680) E E)))) (D 681 (word64 18229723550950883328 14757395255531667456) (D 675 (word64 18229710309314064624 18229710309314064624) (D 672 (word64 18229670572276580352 18229670572276580352) (D 671 (word64 18229670568234319872 18229670568234319872) (D 670 (word64 18229445395933298688 18229445395933298688) E E) E) (D 674 (word64 18229670572478745804 18229670572478745804) (D 673 (word64 18229670572478693376 18229670572478693376) E E) E)) (D 678 (word64 18229710309516177648 17361641481138401520) (D 677 (word64 18229710309516177648 14757170082422194176) (D 676 (word64 18229710309516177648 0) E E) E) (D 680 (word64 18229710309516177648 18229710309516177648) (D 679 (word64 18229710309516177648 18229445395933298688) E E) E))) (D 687 (word64 18229723554993205488 17361641481138401520) (D 684 (word64 18229723554993205488 0) (D 683 (word64 18229723554386857164 18229723554386857164) (D 682 (word64 18229723550950883328 18229723550950883328) E E) E) (D 686 (word64 18229723554993205488 14757395258765525184) (D 685 (word64 18229723554993205488 14757395255531667456) E E) E)) (D 690 (word64 18229723554993205488 18229445395731185664) (D 689 (word64 18229723554993205488 18216212549936934912) (D 688 (word64 18229723554993205488 18158790778514632704) E E) E) (D 691 (word64 18229723554993205488 18229670572276580352) E E))))) (D 715 (word64 18374403896593350656 18374403896593350656) (D 704 (word64 18229723555195321596 17361641481138401520) (D 698 (word64 18229723555195318512 18229445395933298688) (D 695 (word64 18229723555195256832 18229723555195256832) (D 694 (word64 18229723555194532080 18229723555194532080) (D 693 (word64 18229723555127947504 18229723555127947504) E E) E) (D 697 (word64 18229723555195318512 14757395258967588864) (D 696 (word64 18229723555195318512 0) E E) E)) (D 701 (word64 18229723555195318512 18229723555195318512) (D 700 (word64 18229723555195318512 18229723554993205488) (D 699 (word64 18229723555195318512 18229670572478693376) E E) E) (D 703 (word64 18229723555195321596 14757395258967641292) (D 702 (word64 18229723555195321596 0) E E) E))) (D 710 (word64 18302063727814439152 18302063727814439152) (D 707 (word64 18229723555195321596 18229445395933298688) (D 706 (word64 18229723555195321596 18216212550151634124) (D 705 (word64 18229723555195321596 18158790778715962368) E E) E) (D 709 (word64 18229723555195321596 18229723555195321596) (D 708 (word64 18229723555195321596 18229670572478745804) E E) E)) (D 713 (word64 18374123533996261376 18374123533996261376) (D 712 (word64 18350759642045021866 18158790778715962368) (D 711 (word64 18302908165848628736 18302908165848628736) E E) E) (D 714 (word64 18374388447579140336 17216698429492559872) E E)))) (D 727 (word64 18374873400926579200 18374873400926579200) (D 721 (word64 18374403900871474942 18374403900871474942) (D 718 (word64 18374403900804102906 18374403900804102906) (D 717 (word64 18374403900804102906 0) (D 716 (word64 18374403900635672816 18374403900635672816) E E) E) (D 720 (word64 18374403900871474942 14757395258967641292) (D 719 (word64 18374403900871474942 0) E E) E)) (D 724 (word64 18374686483949813760 18374686483949813760) (D 723 (word64 18374686483949813760 0) (D 722 (word64 18374686479671623680 18374686479671623680) E E) E) (D 726 (word64 18374686483966590975 18374686483966590975) (D 725 (word64 18374686483949813760 18446744073709551615) E E) E))) (D 733 (word64 18374963560880074752 18374963560880074752) (D 730 (word64 18374948167717285376 18374948167717285376) (D 729 (word64 18374910784321932288 18374910784321932288) (D 728 (word64 18374910784321880064 18374910784321880064) E E) E) (D 732 (word64 18374950366740541440 18374950366740541440) (D 731 (word64 18374950366740541440 18374686483949813760) E E) E)) (D 736 (word64 18374966855136706560 18374966855136706560) (D 735 (word64 18374966855136706560 0) (D 734 (word64 18374963560880077824 18374963560880077824) E E) E) (D 737 (word64 18374966855136706560 18446744073709551615) E E))))))))) (D 1107 (word64 18446743850371252224 18446743850371252224) (D 923 (word64 18446462603027742720 18446650250148948650) (D 831 (word64 18422818335611355050 18422537230001766400) (D 785 (word64 18413248040372076424 18374966859414961920) (D 762 (word64 18374967950353432575 18374967950353432575) (D 750 (word64 18374966859414961920 18158790778715962368) (D 744 (word64 18374966859414958080 18374966859414958080) (D 741 (word64 18374966859163299840 18374966859163299840) (D 740 (word64 18374966859129744896 18374966859129744896) (D 739 (word64 18374966858559310848 18374966858559310848) E E) E) (D 743 (word64 18374966859414896640 18374966859414896640) (D 742 (word64 18374966859364629504 18374966859364629504) E E) E)) (D 747 (word64 18374966859414961920 14699973487531969536) (D 746 (word64 18374966859414961920 12249977906276641280) (D 745 (word64 18374966859414961920 0) E E) E) (D 749 (word64 18374966859414961920 17294086455919964160) (D 748 (word64 18374966859414961920 17149969068787297792) E E) E))) (D 756 (word64 18374966859414961920 18442521884633399280) (D 753 (word64 18374966859414961920 18374967954631622655) (D 752 (word64 18374966859414961920 18374966855136706560) (D 751 (word64 18374966859414961920 18374686483949813760) E E) E) (D 755 (word64 18374966859414961920 18422818335611355050) (D 754 (word64 18374966859414961920 18389322302273879859) E E) E)) (D 759 (word64 18374967078458294067 18374966859414961920) (D 758 (word64 18374966859431673855 18374966859431673855) (D 757 (word64 18374966859414961920 18446744073709551615) E E) E) (D 761 (word64 18374967950353367040 18374967950353367040) (D 760 (word64 18374967589559402410 18374966859414961920) E E) E)))) (D 774 (word64 18389322083230547712 18389322083230547712) (D 768 (word64 18379189044211875840 18379189044211875840) (D 765 (word64 18374967954631622655 18374967954631622655) (D 764 (word64 18374967954631622655 18374966859414961920) (D 763 (word64 18374967954631622655 0) E E) E) (D 767 (word64 18377781652132396810 18377781652132396810) (D 766 (word64 18375811297230192387 18375811297230192387) E E) E)) (D 771 (word64 18379752007034601233 18379752007034601233) (D 770 (word64 18379189048491114255 18446744073709551615) (D 769 (word64 18379189048491114255 18379189048491114255) E E) E) (D 773 (word64 18388477864458649392 18374966859414961920) (D 772 (word64 18384537154654240546 18374966859414961920) E E) E))) (D 780 (word64 18398892597513158485 18446744073709551615) (D 777 (word64 18389322302273879859 18389322083230547712) (D 776 (word64 18389322302273879859 18374966859414961920) (D 775 (word64 18389322302273879859 0) E E) E) (D 779 (word64 18398892597513158485 18398892597513158485) (D 778 (word64 18389322302273879859 18389322302273879859) E E) E)) (D 783 (word64 18413248036084908032 18413248036084908032) (D 782 (word64 18413247456256524032 18413247456256524032) (D 781 (word64 18410996206198128512 18410996206198128512) E E) E) (D 784 (word64 18413248040363163392 18413248040363163392) E E))))) (D 808 (word64 18422818292661682080 18374966859414961920) (D 797 (word64 18422537230001766400 18422537230001766400) (D 791 (word64 18420003542893920160 18420002855699152640) (D 788 (word64 18420003542893920160 0) (D 787 (word64 18420002855699152640 18420002855699152640) (D 786 (word64 18413248040372076424 18413248040372076424) E E) E) (D 790 (word64 18420003542893920160 18410996206198128512) (D 789 (word64 18420003542893920160 18374966859414961920) E E) E)) (D 794 (word64 18422255377067868072 18374966859414961920) (D 793 (word64 18422255377067343776 18374966859414961920) (D 792 (word64 18420003542893920160 18420003542893920160) E E) E) (D 796 (word64 18422537230001766400 18374686483949813760) (D 795 (word64 18422255377067868072 18413248040372076424) E E) E))) (D 803 (word64 18422817605455773440 18422817605455773440) (D 800 (word64 18422724877122972330 18422724877122972330) (D 799 (word64 18422724877122972330 18374686483949813760) (D 798 (word64 18422724877122972330 0) E E) E) (D 802 (word64 18422801799987261600 18422537230001766400) (D 801 (word64 18422762114489384960 18422762114489384960) E E) E)) (D 806 (word64 18422818189582466816 18422818189582466816) (D 805 (word64 18422817605466914560 18422817605466914560) (D 804 (word64 18422817605466914560 18374966859414961920) E E) E) (D 807 (word64 18422818189582466952 18422818189582466952) E E)))) (D 820 (word64 18422818335611289600 18422818335611289600) (D 814 (word64 18422818334185269930 18374966855136706560) (D 811 (word64 18422818331321958400 18413248036084908032) (D 810 (word64 18422818331321958400 18374966855136706560) (D 809 (word64 18422818292661682080 18422817605466914560) E E) E) (D 813 (word64 18422818334185269930 0) (D 812 (word64 18422818331321958400 18422818331321958400) E E) E)) (D 817 (word64 18422818335600213760 18374966859414961920) (D 816 (word64 18422818335359037600 18422818335359037600) (D 815 (word64 18422818334185269930 18422818334185269930) E E) E) (D 819 (word64 18422818335610699680 18374966859414961920) (D 818 (word64 18422818335600213760 18422818335600213760) E E) E))) (D 826 (word64 18422818335611355050 18410996206198128512) (D 823 (word64 18422818335611355050 14738254668489084040) (D 822 (word64 18422818335611355050 12297829382473034410) (D 821 (word64 18422818335611355050 0) E E) E) (D 825 (word64 18422818335611355050 18377781652132396810) (D 824 (word64 18422818335611355050 18374966859414961920) E E) E)) (D 829 (word64 18422818335611355050 18413248040372076424) (D 828 (word64 18422818335611355050 18413248040363163392) (D 827 (word64 18422818335611355050 18413247456256524032) E E) E) (D 830 (word64 18422818335611355050 18420002855699152640) E E)))))) (D 877 (word64 18442521884633399280 18374966859414961920) (D 854 (word64 18432388630850633676 18446744073709551615) (D 843 (word64 18432387754677305088 18432387754677305088) (D 837 (word64 18427603483230994363 18374966859414961920) (D 834 (word64 18422818335611355050 18422818189582466816) (D 833 (word64 18422818335611355050 18422817605466914560) (D 832 (word64 18422818335611355050 18422817605455773440) E E) E) (D 836 (word64 18422818335611355050 18422818335611355050) (D 835 (word64 18422818335611355050 18422818189582466952) E E) E)) (D 840 (word64 18432332551465992192 18432332551465992192) (D 839 (word64 18432107379212156928 18432107379212156928) (D 838 (word64 18429010879589711808 18429010879589711808) E E) E) (D 842 (word64 18432332555757604044 18432332555757604044) (D 841 (word64 18432332555744182272 18432332555744182272) E E) E))) (D 849 (word64 18432388630850568192 18432388630850568192) (D 846 (word64 18432388629994982604 18432388629994982604) (D 845 (word64 18432388626559008768 18432388626559008768) (D 844 (word64 18432388626559008768 14757395255531667456) E E) E) (D 848 (word64 18432388630837264128 18432388630837264128) (D 847 (word64 18432388630598185152 18432388630598185152) E E) E)) (D 852 (word64 18432388630850633676 18374966859414961920) (D 851 (word64 18432388630850633676 14757395258967641292) (D 850 (word64 18432388630850633676 0) E E) E) (D 853 (word64 18432388630850633676 18432388630850633676) E E)))) (D 866 (word64 18442505391958978800 18374686483949813760) (D 860 (word64 18441958926089912302 14757395258967641292) (D 857 (word64 18441958921796059136 18432388626559008768) (D 856 (word64 18441902704963485696 18441902704963485696) (D 855 (word64 18441677528422547456 18441677528422547456) E E) E) (D 859 (word64 18441958926089912302 0) (D 858 (word64 18441958921796059136 18441958921796059136) E E) E)) (D 863 (word64 18441958926089912302 18441958926089912302) (D 862 (word64 18441958926089912302 18432388630850633676) (D 861 (word64 18441958926089912302 18374966859414961920) E E) E) (D 865 (word64 18442505391958978800 0) (D 864 (word64 18442240478376099840 18442240478376099840) E E) E))) (D 872 (word64 18442521884381737200 18442521884381737200) (D 869 (word64 18442521880339415040 18442521880339415040) (D 868 (word64 18442520853841248000 18442520853841248000) (D 867 (word64 18442505391958978800 18442505391958978800) E E) E) (D 871 (word64 18442521884381737200 18374966855136706560) (D 870 (word64 18442521884381737200 0) E E) E)) (D 875 (word64 18442521884633399280 14754017507706719424) (D 874 (word64 18442521884633399280 0) (D 873 (word64 18442521884617670400 18442521884617670400) E E) E) (D 876 (word64 18442521884633399280 17361641481138401520) E E))))) (D 900 (word64 18445899635894321148 18432388630850633676) (D 889 (word64 18445336677350834170 18445336677350834170) (D 883 (word64 18445320141726740720 18422537230001766400) (D 880 (word64 18442521884633399280 18442520853841248000) (D 879 (word64 18442521884633399280 18442240478376099840) (D 878 (word64 18442521884633399280 18429010879589711808) E E) E) (D 882 (word64 18445055228143861760 18445055228143861760) (D 881 (word64 18442521884633399280 18442521884633399280) E E) E)) (D 886 (word64 18445336677350834170 0) (D 885 (word64 18445336677098516720 18445336677098516720) (D 884 (word64 18445336673056194560 18445336673056194560) E E) E) (D 888 (word64 18445336677350834170 18442521884633399280) (D 887 (word64 18445336677350834170 18374966859414961920) E E) E))) (D 895 (word64 18445899635893534704 18374966859414961920) (D 892 (word64 18445899635641872624 18432388626559008768) (D 891 (word64 18445899631599550464 18445899631599550464) (D 890 (word64 18445618178097414144 18445618178097414144) E E) E) (D 894 (word64 18445899635893534704 0) (D 893 (word64 18445899635641872624 18445899635641872624) E E) E)) (D 898 (word64 18445899635894321148 14757395258967641292) (D 897 (word64 18445899635894321148 0) (D 896 (word64 18445899635893534704 18445899635893534704) E E) E) (D 899 (word64 18445899635894321148 18374966859414961920) E E)))) (D 912 (word64 18446462603027742720 0) (D 906 (word64 18446462602168762368 18446462602168762368) (D 903 (word64 18446462598732840960 18446462598732840960) (D 902 (word64 18446462598732840960 0) (D 901 (word64 18445899635894321148 18445899635894321148) E E) E) (D 905 (word64 18446462601596108800 18446462601596108800) (D 904 (word64 18446462598732840960 18446744073709551615) E E) E)) (D 909 (word64 18446462602977214464 18446462602977214464) (D 908 (word64 18446462602775101440 18446462602775101440) (D 907 (word64 18446462602741415936 18446462602741415936) E E) E) (D 911 (word64 18446462603022172160 18446462603022172160) (D 910 (word64 18446462603011031040 18446462603011031040) E E) E))) (D 918 (word64 18446462603027742720 18374686483949813760) (D 915 (word64 18446462603027742720 17216698429492559872) (D 914 (word64 18446462603027742720 14757170082422194176) (D 913 (word64 18446462603027742720 12297641735351828480) E E) E) (D 917 (word64 18446462603027742720 18229445395933298688) (D 916 (word64 18446462603027742720 17361376567555522560) E E) E)) (D 921 (word64 18446462603027742720 18446463698244403455) (D 920 (word64 18446462603027742720 18446462598732840960) (D 919 (word64 18446462603027742720 18422537230001766400) E E) E) (D 922 (word64 18446462603027742720 18446518897164104499) E E))))))) (D 1015 (word64 18446725304702468096 18446725304702468096) (D 969 (word64 18446650248717314730 0) (D 946 (word64 18446518897164104499 0) (D 935 (word64 18446463698244403455 18446463698244403455) (D 929 (word64 18446462603027808255 18446462603027808255) (D 926 (word64 18446462603027746575 18446462603027746575) (D 925 (word64 18446462603027742720 18446744073709551615) (D 924 (word64 18446462603027742720 18446727516610621680) E E) E) (D 928 (word64 18446462603027808255 4294967295) (D 927 (word64 18446462603027795148 18446462603027795148) E E) E)) (D 932 (word64 18446463633819894000 18446462603027742720) (D 931 (word64 18446462968099962965 18446462968099962965) (D 930 (word64 18446462822071074867 18446462603027742720) E E) E) (D 934 (word64 18446463698244403455 18446462603027742720) (D 933 (word64 18446463698244403455 0) E E) E))) (D 941 (word64 18446479160126672655 18446744073709551615) (D 938 (word64 18446479155831767040 18446479155831767040) (D 937 (word64 18446475848706883584 18446475848706883584) (D 936 (word64 18446465914447528707 18446465914447528707) E E) E) (D 940 (word64 18446479160126672655 18446479160126672655) (D 939 (word64 18446479160126668800 18446479160126668800) E E) E)) (D 944 (word64 18446515585744318512 18446462603027742720) (D 943 (word64 18446500132451983906 18446462603027742720) (D 942 (word64 18446481367739863313 18446481367739863313) E E) E) (D 945 (word64 18446518678120772352 18446518678120772352) E E)))) (D 958 (word64 18446612720724707464 18446612720724707464) (D 952 (word64 18446556426588323840 18446556426588323840) (D 949 (word64 18446518897164104499 18446518897164104499) (D 948 (word64 18446518897164104499 18446518678120772352) (D 947 (word64 18446518897164104499 18446462603027742720) E E) E) (D 951 (word64 18446550907555369040 18446550907555369040) (D 950 (word64 18446518897164156927 18446518897164156927) E E) E)) (D 955 (word64 18446567464654274560 18446567464654274560) (D 954 (word64 18446556426588345685 18446744073709551615) (D 953 (word64 18446556426588345685 18446556426588345685) E E) E) (D 957 (word64 18446612720724672512 18446612720724672512) (D 956 (word64 18446603890271944832 18446603890271944832) E E) E))) (D 964 (word64 18446639212082995360 18446639212082995360) (D 961 (word64 18446639212082995360 18446462603027742720) (D 960 (word64 18446639212082995360 0) (D 959 (word64 18446638524888227840 18446638524888227840) E E) E) (D 963 (word64 18446639212082995360 18446638524888227840) (D 962 (word64 18446639212082995360 18446603890271944832) E E) E)) (D 967 (word64 18446649520004508160 18446649520004508160) (D 966 (word64 18446649520004464640 18446649520004464640) (D 965 (word64 18446648042535755936 18446462603027742720) E E) E) (D 968 (word64 18446650245854003200 18446650245854003200) E E))))) (D 992 (word64 18446687778714209484 18446687778714209484) (D 981 (word64 18446650250148948650 18446649520004508160) (D 975 (word64 18446650250148948650 0) (D 972 (word64 18446650250148904960 18446462603027742720) (D 971 (word64 18446650248717314730 18446650248717314730) (D 970 (word64 18446650248717314730 18446462598732840960) E E) E) (D 974 (word64 18446650250148946080 18446462603027742720) (D 973 (word64 18446650250148904960 18446650250148904960) E E) E)) (D 978 (word64 18446650250148948650 18374873400926579200) (D 977 (word64 18446650250148948650 14757320200119158920) (D 976 (word64 18446650250148948650 12297829382473034410) E E) E) (D 980 (word64 18446650250148948650 18446612720724707464) (D 979 (word64 18446650250148948650 18446462603027742720) E E) E))) (D 987 (word64 18446686903399809024 18446686903399809024) (D 984 (word64 18446674533893996544 18446674533893996544) (D 983 (word64 18446673709260324864 18446673709260324864) (D 982 (word64 18446650250148948650 18446650250148948650) E E) E) (D 986 (word64 18446674533894045888 18446674533894045888) (D 985 (word64 18446674533894045888 18446462603027742720) E E) E)) (D 990 (word64 18446687775278235648 14757395255531667456) (D 989 (word64 18446687487515361280 18446687487515361280) (D 988 (word64 18446686903399861248 18446686903399861248) E E) E) (D 991 (word64 18446687775278235648 18446687775278235648) E E)))) (D 1004 (word64 18446687779573189836 14757395258967641292) (D 998 (word64 18446687779573137408 18446744073709551615) (D 995 (word64 18446687779573137408 14757395255531667456) (D 994 (word64 18446687779573137408 0) (D 993 (word64 18446687779320545472 18446687779320545472) E E) E) (D 997 (word64 18446687779573137408 18446687779573137408) (D 996 (word64 18446687779573137408 18446462603027742720) E E) E)) (D 1001 (word64 18446687779573186752 18446687779573137408) (D 1000 (word64 18446687779573186560 18446687779573186560) (D 999 (word64 18446687779573170304 18446687779573170304) E E) E) (D 1003 (word64 18446687779573189836 0) (D 1002 (word64 18446687779573186752 18446687779573186752) E E) E))) (D 1010 (word64 18446709855705096416 18446462603027742720) (D 1007 (word64 18446687779573189836 18446744073709551615) (D 1006 (word64 18446687779573189836 18446687779573189836) (D 1005 (word64 18446687779573189836 18446462603027742720) E E) E) (D 1009 (word64 18446706544285253632 18446706544285253632) (D 1008 (word64 18446691090992922624 18446691090992922624) E E) E)) (D 1013 (word64 18446723101384220832 18446687779573137408) (D 1012 (word64 18446723101384179712 18446687779573137408) (D 1011 (word64 18446709855705096416 18446674533894045888) E E) E) (D 1014 (word64 18446725162968481792 18446725162968481792) E E)))))) (D 1061 (word64 18446738554676574970 18446462603027742720) (D 1038 (word64 18446727516610560000 18446462603027742720) (D 1027 (word64 18446726485818408960 18446726485818408960) (D 1021 (word64 18446725308997427424 18446687779573186752) (D 1018 (word64 18446725308997413546 0) (D 1017 (word64 18446725308997369856 18446725308997369856) (D 1016 (word64 18446725308997369856 18446687779573137408) E E) E) (D 1020 (word64 18446725308997413546 18446725308997413546) (D 1019 (word64 18446725308997413546 18446687779573137408) E E) E)) (D 1024 (word64 18446725308997431022 18446462603027742720) (D 1023 (word64 18446725308997431022 14757395258967641292) (D 1022 (word64 18446725308997431022 0) E E) E) (D 1026 (word64 18446725308997431022 18446725308997431022) (D 1025 (word64 18446725308997431022 18446687779573189836) E E) E))) (D 1033 (word64 18446727512315658240 18446462598732840960) (D 1030 (word64 18446727173013237920 18446462603027742720) (D 1029 (word64 18446726485818470400 18446726485818470400) (D 1028 (word64 18446726485818470400 18446462603027742720) E E) E) (D 1032 (word64 18446727310452191424 18446727310452191424) (D 1031 (word64 18446727173013237920 18446726485818470400) E E) E)) (D 1036 (word64 18446727516357980400 18446462598732840960) (D 1035 (word64 18446727516357980400 0) (D 1034 (word64 18446727512315658240 18446727512315658240) E E) E) (D 1037 (word64 18446727516357980400 18446727516357980400) E E)))) (D 1050 (word64 18446727516610621680 18446674533893996544) (D 1044 (word64 18446727516610621680 18374950366740541440) (D 1041 (word64 18446727516610621680 0) (D 1040 (word64 18446727516610601120 18446462603027742720) (D 1039 (word64 18446727516610560000 18446727516610560000) E E) E) (D 1043 (word64 18446727516610621680 17361641481138401520) (D 1042 (word64 18446727516610621680 14757382013288497344) E E) E)) (D 1047 (word64 18446727516610621680 18446603890271944832) (D 1046 (word64 18446727516610621680 18446550907555369040) (D 1045 (word64 18446727516610621680 18446462603027742720) E E) E) (D 1049 (word64 18446727516610621680 18446673709260324864) (D 1048 (word64 18446727516610621680 18446638524888227840) E E) E))) (D 1056 (word64 18446727516610625535 18446462603027808255) (D 1053 (word64 18446727516610621680 18446726485818470400) (D 1052 (word64 18446727516610621680 18446726485818408960) (D 1051 (word64 18446727516610621680 18446674533894045888) E E) E) (D 1055 (word64 18446727516610621680 18446727516610621680) (D 1054 (word64 18446727516610621680 18446727310452191424) E E) E)) (D 1059 (word64 18446738554676572400 18446462603027742720) (D 1058 (word64 18446730828030407667 18446462603027742720) (D 1057 (word64 18446727516610625535 18446727516610625535) E E) E) (D 1060 (word64 18446738554676574970 0) E E))))) (D 1084 (word64 18446740762289765628 18446687779573189836) (D 1073 (word64 18446740762289762544 0) (D 1067 (word64 18446740757994799104 18446687775278235648) (D 1064 (word64 18446739679958003712 18446739679958003712) (D 1063 (word64 18446738554676574970 18446738554676574970) (D 1062 (word64 18446738554676574970 18446650250148948650) E E) E) (D 1066 (word64 18446740556131332096 18446740556131332096) (D 1065 (word64 18446740556131270656 18446740556131270656) E E) E)) (D 1070 (word64 18446740762037121264 18446740762037121264) (D 1069 (word64 18446740762037121264 18446687775278235648) (D 1068 (word64 18446740757994799104 18446740757994799104) E E) E) (D 1072 (word64 18446740762289700864 18446740762289700864) (D 1071 (word64 18446740762289700864 18446687779573137408) E E) E))) (D 1079 (word64 18446740762289762544 18446740556131332096) (D 1076 (word64 18446740762289762544 18446687779573137408) (D 1075 (word64 18446740762289762544 18446462603027742720) (D 1074 (word64 18446740762289762544 14757395255531667456) E E) E) (D 1078 (word64 18446740762289762544 18446739679958003712) (D 1077 (word64 18446740762289762544 18446687779573186752) E E) E)) (D 1082 (word64 18446740762289765628 14757395258967641292) (D 1081 (word64 18446740762289765628 0) (D 1080 (word64 18446740762289762544 18446740762289762544) E E) E) (D 1083 (word64 18446740762289765628 18446462603027742720) E E)))) (D 1096 (word64 18446743042917335040 18446743042917335040) (D 1090 (word64 18446742978492887040 18446742978492887040) (D 1087 (word64 18446742978476179200 18446742978476179200) (D 1086 (word64 18446742974197923840 18446742974197923840) (D 1085 (word64 18446740762289765628 18446740762289765628) E E) E) (D 1089 (word64 18446742978492825600 18446742978492825600) (D 1088 (word64 18446742978492825600 18446462603027742720) E E) E)) (D 1093 (word64 18446742978492890880 18446462603027742720) (D 1092 (word64 18446742978492890880 18374966859414961920) (D 1091 (word64 18446742978492890880 0) E E) E) (D 1095 (word64 18446742978492890880 18446744073709551615) (D 1094 (word64 18446742978492890880 18446742978492890880) E E) E))) (D 1102 (word64 18446743708637331370 0) (D 1099 (word64 18446743708637265920 18446742978492825600) (D 1098 (word64 18446743704342364160 18446743704342364160) (D 1097 (word64 18446743562608377856 18446743562608377856) E E) E) (D 1101 (word64 18446743708637265920 18446743708637265920) (D 1100 (word64 18446743708637265920 18446743562608377856) E E) E)) (D 1105 (word64 18446743708637331370 18446742978492890880) (D 1104 (word64 18446743708637331370 18446462603027742720) (D 1103 (word64 18446743708637331370 18374966859414961920) E E) E) (D 1106 (word64 18446743708637331370 18446743708637331370) E E)))))))) (D 1292 (word64 18446744073709547760 14757395258967638208) (D 1200 (word64 18446744072850558156 18446744072850558156) (D 1154 (word64 18446744069987246626 18446744069987246626) (D 1131 (word64 18446744069414584320 18422818331321958400) (D 1119 (word64 18446744009285042160 18446742978492890880) (D 1113 (word64 18446744000695042048 18446743854666153984) (D 1110 (word64 18446743854666215616 18446743854666215616) (D 1109 (word64 18446743854666153984 18446743854666153984) (D 1108 (word64 18446743854666153984 18446687779573137408) E E) E) (D 1112 (word64 18446743854666219468 18446743854666219468) (D 1111 (word64 18446743854666219264 18446743854666219264) E E) E)) (D 1116 (word64 18446744009285042160 0) (D 1115 (word64 18446744009285038320 18446742978492825600) (D 1114 (word64 18446744009285038320 18446462603027742720) E E) E) (D 1118 (word64 18446744009285042160 18446462603027742720) (D 1117 (word64 18446744009285042160 18374966859414961920) E E) E))) (D 1125 (word64 18446744069414584320 12297829379609722880) (D 1122 (word64 18446744069414584320 0) (D 1121 (word64 18446744060824645872 18446743854666153984) (D 1120 (word64 18446744009285042160 18446744009285042160) E E) E) (D 1124 (word64 18446744069414584320 1085102592318504960) (D 1123 (word64 18446744069414584320 281470681743360) E E) E)) (D 1128 (word64 18446744069414584320 17361641477096079360) (D 1127 (word64 18446744069414584320 17216961131453612032) (D 1126 (word64 18446744069414584320 14757395255531667456) E E) E) (D 1130 (word64 18446744069414584320 18374966855136706560) (D 1129 (word64 18446744069414584320 18229723550950883328) E E) E)))) (D 1143 (word64 18446744069414649855 18446744069414649855) (D 1137 (word64 18446744069414584320 18446744073709486080) (D 1134 (word64 18446744069414584320 18446687775278235648) (D 1133 (word64 18446744069414584320 18446462598732840960) (D 1132 (word64 18446744069414584320 18432388626559008768) E E) E) (D 1136 (word64 18446744069414584320 18446744073456906480) (D 1135 (word64 18446744069414584320 18446744070273577779) E E) E)) (D 1140 (word64 18446744069414646000 18446744069414646000) (D 1139 (word64 18446744069414597427 18446744069414597427) (D 1138 (word64 18446744069414584320 18446744073709551615) E E) E) (D 1142 (word64 18446744069414649855 281470681808895) (D 1141 (word64 18446744069414649855 0) E E) E))) (D 1149 (word64 18446744069431296255 18446744069431296255) (D 1146 (word64 18446744069430313200 18446744069430313200) (D 1145 (word64 18446744069420154965 18446744069420154965) (D 1144 (word64 18446744069417926707 18446744069417926707) E E) E) (D 1148 (word64 18446744069431296255 0) (D 1147 (word64 18446744069431296000 18446744069431296000) E E) E)) (D 1152 (word64 18446744069667229455 18446744069667229455) (D 1151 (word64 18446744069667225600 18446744069667225600) (D 1150 (word64 18446744069465113347 18446744069465113347) E E) E) (D 1153 (word64 18446744069700915473 18446744069700915473) E E))))) (D 1177 (word64 18446744072277852160 18446744072277852160) (D 1166 (word64 18446744071705198592 18446744071705198592) (D 1160 (word64 18446744070273577779 18446744069414584320) (D 1157 (word64 18446744070273564672 18446744070273564672) (D 1156 (word64 18446744070270235392 18446744070270235392) (D 1155 (word64 18446744070223048752 18446744070223048752) E E) E) (D 1159 (word64 18446744070273577779 14757395255531667456) (D 1158 (word64 18446744070273577779 0) E E) E)) (D 1163 (word64 18446744070846218240 18446744070846218240) (D 1162 (word64 18446744070762025040 18446744070762025040) (D 1161 (word64 18446744070273577779 18446744070273577779) E E) E) (D 1165 (word64 18446744071570489472 18446744071570489472) (D 1164 (word64 18446744070846240085 18446744070846240085) E E) E))) (D 1172 (word64 18446744072109465760 18446744069414584320) (D 1169 (word64 18446744072109424640 18446744072109424640) (D 1168 (word64 18446744072098979840 18446744072098979840) (D 1167 (word64 18446744071705233544 18446744071705233544) E E) E) (D 1171 (word64 18446744072109465760 14757395257687572608) (D 1170 (word64 18446744072109465760 0) E E) E)) (D 1175 (word64 18446744072266754560 18446744072266754560) (D 1174 (word64 18446744072266711040 18446744072266711040) (D 1173 (word64 18446744072109465760 18446744072109465760) E E) E) (D 1176 (word64 18446744072277852160 18446744069414584320) E E)))) (D 1189 (word64 18446744072648442048 18446744069414584320) (D 1183 (word64 18446744072277895850 18374966857988876800) (D 1180 (word64 18446744072277895850 0) (D 1179 (word64 18446744072277893280 18446744072277893280) (D 1178 (word64 18446744072277893280 18446744072277852160) E E) E) (D 1182 (word64 18446744072277895850 14757395257822316680) (D 1181 (word64 18446744072277895850 12297829382473034410) E E) E)) (D 1186 (word64 18446744072277895850 18446744072277895850) (D 1185 (word64 18446744072277895850 18446744069414584320) (D 1184 (word64 18446744072277895850 18446462601596108800) E E) E) (D 1188 (word64 18446744072648392704 18446744072648392704) (D 1187 (word64 18446744072635858944 18446744072635858944) E E) E))) (D 1195 (word64 18446744072850555072 18446744072850505728) (D 1192 (word64 18446744072837188608 18446744072837188608) (D 1191 (word64 18446744072837136384 18446744072837136384) (D 1190 (word64 18446744072648442048 18446744072648442048) E E) E) (D 1194 (word64 18446744072850505728 18446744072850505728) (D 1193 (word64 18446744072850505728 18446744069414584320) E E) E)) (D 1198 (word64 18446744072850558156 14757395258967641292) (D 1197 (word64 18446744072850558156 0) (D 1196 (word64 18446744072850555072 18446744072850555072) E E) E) (D 1199 (word64 18446744072850558156 18446744069414584320) E E)))))) (D 1246 (word64 18446744073692835840 18446744073692835840) (D 1223 (word64 18446744073456906480 18374966859163299840) (D 1212 (word64 18446744073456844800 18446744069414584320) (D 1206 (word64 18446744073441116160 18446744073441116160) (D 1203 (word64 18446744073423220462 0) (D 1202 (word64 18446744073423159296 18446744073423159296) (D 1201 (word64 18446744073187418336 18446744073187418336) E E) E) (D 1205 (word64 18446744073423220462 18446744073423220462) (D 1204 (word64 18446744073423220462 14757395258967641292) E E) E)) (D 1209 (word64 18446744073451663520 18446744073441177600) (D 1208 (word64 18446744073441177600 18446744073441177600) (D 1207 (word64 18446744073441177600 18446744069414584320) E E) E) (D 1211 (word64 18446744073453760704 18446744073453760704) (D 1210 (word64 18446744073451663520 18446744073451663520) E E) E))) (D 1218 (word64 18446744073456906480 1085102592318504960) (D 1215 (word64 18446744073456894144 18446744073456894144) (D 1214 (word64 18446744073456885920 18446744073456885920) (D 1213 (word64 18446744073456844800 18446744073456844800) E E) E) (D 1217 (word64 18446744073456906480 0) (D 1216 (word64 18446744073456906240 18446744073456906240) E E) E)) (D 1221 (word64 18446744073456906480 17361641481138401520) (D 1220 (word64 18446744073456906480 14757395258765525184) (D 1219 (word64 18446744073456906480 14757395255531667456) E E) E) (D 1222 (word64 18446744073456906480 18229723554993205488) E E)))) (D 1235 (word64 18446744073625334000 18446744073625334000) (D 1229 (word64 18446744073456906480 18446744072648442048) (D 1226 (word64 18446744073456906480 18446687779320545472) (D 1225 (word64 18446744073456906480 18446462602775101440) (D 1224 (word64 18446744073456906480 18432388630598185152) E E) E) (D 1228 (word64 18446744073456906480 18446744072109465760) (D 1227 (word64 18446744073456906480 18446744069414584320) E E) E)) (D 1232 (word64 18446744073456906480 18446744073456906480) (D 1231 (word64 18446744073456906480 18446744073456844800) (D 1230 (word64 18446744073456906480 18446744073441177600) E E) E) (D 1234 (word64 18446744073625272320 18446744073625272320) (D 1233 (word64 18446744073507435507 18446744073507435507) E E) E))) (D 1241 (word64 18446744073659022588 14757395258967641292) (D 1238 (word64 18446744073658957824 18446744073658957824) (D 1237 (word64 18446744073625336570 18446744073625336570) (D 1236 (word64 18446744073625336570 0) E E) E) (D 1240 (word64 18446744073659022588 0) (D 1239 (word64 18446744073659019504 18446744073659019504) E E) E)) (D 1244 (word64 18446744073692774400 18446744073692774400) (D 1243 (word64 18446744073692774400 18446744069414584320) (D 1242 (word64 18446744073659022588 18446744073659022588) E E) E) (D 1245 (word64 18446744073692835840 18446744073692774400) E E))))) (D 1269 (word64 18446744073709486080 18446742978492825600) (D 1258 (word64 18446744073706209228 18446744073706209228) (D 1252 (word64 18446744073703915520 18446744073703915520) (D 1249 (word64 18446744073692839680 18446744069414584320) (D 1248 (word64 18446744073692839680 18374966859414961920) (D 1247 (word64 18446744073692839680 0) E E) E) (D 1251 (word64 18446744073703915520 18446744073692774400) (D 1250 (word64 18446744073692839680 18446744073692839680) E E) E)) (D 1255 (word64 18446744073703980970 18446744073692839680) (D 1254 (word64 18446744073703980970 18374966859414961920) (D 1253 (word64 18446744073703980970 0) E E) E) (D 1257 (word64 18446744073706143744 18446744073706143744) (D 1256 (word64 18446744073703980970 18446744073703980970) E E) E))) (D 1264 (word64 18446744073709486080 0) (D 1261 (word64 18446744073708568560 0) (D 1260 (word64 18446744073708564720 18446744073708564720) (D 1259 (word64 18446744073708503040 18446744073708503040) E E) E) (D 1263 (word64 18446744073708568560 18446744073708568560) (D 1262 (word64 18446744073708568560 18374966859414961920) E E) E)) (D 1267 (word64 18446744073709486080 18446479160126668800) (D 1266 (word64 18446744073709486080 18446462603027742720) (D 1265 (word64 18446744073709486080 14757395258967588864) E E) E) (D 1268 (word64 18446744073709486080 18446687779573137408) E E)))) (D 1281 (word64 18446744073709527200 18446462603027742720) (D 1275 (word64 18446744073709486080 18446744073692774400) (D 1272 (word64 18446744073709486080 18446744072277852160) (D 1271 (word64 18446744073709486080 18446744069414584320) (D 1270 (word64 18446744073709486080 18446743854666153984) E E) E) (D 1274 (word64 18446744073709486080 18446744073456844800) (D 1273 (word64 18446744073709486080 18446744072850505728) E E) E)) (D 1278 (word64 18446744073709499187 18446687779573137408) (D 1277 (word64 18446744073709499187 18446462603027742720) (D 1276 (word64 18446744073709486080 18446744073709486080) E E) E) (D 1280 (word64 18446744073709499187 18446744073709499187) (D 1279 (word64 18446744073709499187 18446744073709486080) E E) E))) (D 1287 (word64 18446744073709529770 18446744073709529770) (D 1284 (word64 18446744073709527200 18446744073709527200) (D 1283 (word64 18446744073709527200 18446744073709486080) (D 1282 (word64 18446744073709527200 18446687779573170304) E E) E) (D 1286 (word64 18446744073709529770 18446462603027742720) (D 1285 (word64 18446744073709529770 0) E E) E)) (D 1290 (word64 18446744073709547520 18446744073709547520) (D 1289 (word64 18446744073709538508 18446744073709538508) (D 1288 (word64 18446744073709535424 18446744073709535424) E E) E) (D 1291 (word64 18446744073709547760 0) E E))))))) (D 1384 (word64 18446744073709551615 14974415777481871311) (D 1338 (word64 18446744073709551615 6124988953138320640) (D 1315 (word64 18446744073709551615 225176545447116) (D 1304 (word64 18446744073709547760 18446744073709547760) (D 1298 (word64 18446744073709547760 18446743854666215616) (D 1295 (word64 18446744073709547760 18446687779573137408) (D 1294 (word64 18446744073709547760 18446479160126668800) (D 1293 (word64 18446744073709547760 18446462603027742720) E E) E) (D 1297 (word64 18446744073709547760 18446742978492887040) (D 1296 (word64 18446744073709547760 18446687779573186752) E E) E)) (D 1301 (word64 18446744073709547760 18446744073709486080) (D 1300 (word64 18446744073709547760 18446744073456906480) (D 1299 (word64 18446744073709547760 18446744069414584320) E E) E) (D 1303 (word64 18446744073709547760 18446744073709547520) (D 1302 (word64 18446744073709547760 18446744073709535424) E E) E))) (D 1310 (word64 18446744073709551615 4278255360) (D 1307 (word64 18446744073709551615 252645135) (D 1306 (word64 18446744073709551615 0) (D 1305 (word64 18446744073709551360 18446744073709551360) E E) E) (D 1309 (word64 18446744073709551615 3435973836) (D 1308 (word64 18446744073709551615 1431655765) E E) E)) (D 1313 (word64 18446744073709551615 16557098929935) (D 1312 (word64 18446744073709551615 4294967295) (D 1311 (word64 18446744073709551615 4294901760) E E) E) (D 1314 (word64 18446744073709551615 93823560602965) E E)))) (D 1327 (word64 18446744073709551615 868082074056920076) (D 1321 (word64 18446744073709551615 71776119077928960) (D 1318 (word64 18446744073709551615 4222189076152335) (D 1317 (word64 18446744073709551615 281470681808895) (D 1316 (word64 18446744073709551615 280375465148160) E E) E) (D 1320 (word64 18446744073709551615 57421771435671756) (D 1319 (word64 18446744073709551615 23925738098196565) E E) E)) (D 1324 (word64 18446744073709551615 217020518716346127) (D 1323 (word64 18446744073709551615 217020518514230019) (D 1322 (word64 18446744073709551615 71777214294589695) E E) E) (D 1326 (word64 18446744073709551615 723401728380766730) (D 1325 (word64 18446744073709551615 361700864190383365) E E) E))) (D 1333 (word64 18446744073709551615 3674993371882992384) (D 1330 (word64 18446744073709551615 1085102592318504960) (D 1329 (word64 18446744073709551615 1085086035472220160) (D 1328 (word64 18446744073709551615 1080880403494997760) E E) E) (D 1332 (word64 18446744073709551615 1229782938247303441) (D 1331 (word64 18446744073709551615 1085102592571150095) E E) E)) (D 1336 (word64 18446744073709551615 4919131752989213764) (D 1335 (word64 18446744073709551615 3689348814741910323) (D 1334 (word64 18446744073709551615 3689292520605548544) E E) E) (D 1337 (word64 18446744073709551615 5787213827046133840) E E))))) (D 1361 (word64 18446744073709551615 12297829382473034410) (D 1350 (word64 18446744073709551615 11574427654092267680) (D 1344 (word64 18446744073709551615 9799982325021313024) (D 1341 (word64 18446744073709551615 6148914691236517205) (D 1340 (word64 18446744073709551615 6148914689804861440) (D 1339 (word64 18446744073709551615 6148820867675914240) E E) E) (D 1343 (word64 18446744073709551615 9259542123273814144) (D 1342 (word64 18446744073709551615 6872316419617283935) E E) E)) (D 1347 (word64 18446744073709551615 9838263505978427528) (D 1346 (word64 18446744073709551615 9838263503687778304) (D 1345 (word64 18446744073709551615 9838113388281462784) E E) E) (D 1349 (word64 18446744073709551615 11574251045037015040) (D 1348 (word64 18446744073709551615 11529390970613309440) E E) E))) (D 1356 (word64 18446744073709551615 12297641735351828480) (D 1353 (word64 18446744073709551615 12249977906276641280) (D 1352 (word64 18446744073709551615 12249977903424471040) (D 1351 (word64 18446744073709551615 12249790989299875840) E E) E) (D 1355 (word64 18446744073709551615 12297641732488560640) (D 1354 (word64 18446744073709551615 12288259087233755784) E E) E)) (D 1359 (word64 18446744073709551615 12297828652328593920) (D 1358 (word64 18446744073709551615 12297791853048793224) (D 1357 (word64 18446744073709551615 12297791853048758272) E E) E) (D 1360 (word64 18446744073709551615 12297829379609722880) E E)))) (D 1373 (word64 18446744073709551615 14757170082422194176) (D 1367 (word64 18446744073709551615 14699749187159851008) (D 1364 (word64 18446744073709551615 13889313181676863488) (D 1363 (word64 18446744073709551615 13889101254044418048) (D 1362 (word64 18446744073709551615 13835269164735971328) E E) E) (D 1366 (word64 18446744073709551615 14468034567615334600) (D 1365 (word64 18446744073709551615 13889313184910721216) E E) E)) (D 1370 (word64 18446744073709551615 14738254668489084040) (D 1369 (word64 18446744073709551615 14699973487531969536) (D 1368 (word64 18446744073709551615 14699973484109365248) E E) E) (D 1372 (word64 18446744073709551615 14757170078986272768) (D 1371 (word64 18446744073709551615 14754017507706719424) E E) E))) (D 1379 (word64 18446744073709551615 14757395258765525184) (D 1376 (word64 18446744073709551615 14757394382794312704) (D 1375 (word64 18446744073709551615 14757382013288497344) (D 1374 (word64 18446744073709551615 14757320200119158920) E E) E) (D 1378 (word64 18446744073709551615 14757395257822316680) (D 1377 (word64 18446744073709551615 14757395255531667456) E E) E)) (D 1382 (word64 18446744073709551615 14757395258967638208) (D 1381 (word64 18446744073709551615 14757395258967588864) (D 1380 (word64 18446744073709551615 14757395258954271744) E E) E) (D 1383 (word64 18446744073709551615 14757395258967641292) E E)))))) (D 1430 (word64 18446744073709551615 18422818335611355050) (D 1407 (word64 18446744073709551615 18216212550151634124) (D 1396 (word64 18446744073709551615 17361376567555522560) (D 1390 (word64 18446744073709551615 17216961135462248174) (D 1387 (word64 18446744073709551615 17207390840222969548) (D 1386 (word64 18446744073709551615 17149969068787297792) (D 1385 (word64 18446744073709551615 15987178197214944733) E E) E) (D 1389 (word64 18446744073709551615 17216923606038006988) (D 1388 (word64 18446744073709551615 17216698429492559872) E E) E)) (D 1393 (word64 18446744073709551615 17294086455919964160) (D 1392 (word64 18446744073709551615 17294086451893370880) (D 1391 (word64 18446744073709551615 17293822573129236480) E E) E) (D 1395 (word64 18446744073709551615 17361376563513262080) (D 1394 (word64 18446744073709551615 17348130476094714048) E E) E))) (D 1402 (word64 18446744073709551615 18014673391583296000) (D 1399 (word64 18446744073709551615 17361640450346250240) (D 1398 (word64 18446744073709551615 17361588498421825728) (D 1397 (word64 18446744073709551615 17361588498421776384) E E) E) (D 1401 (word64 18446744073709551615 17361641481138401520) (D 1400 (word64 18446744073709551615 17361641477096079360) E E) E)) (D 1405 (word64 18446744073709551615 18158790778514632704) (D 1404 (word64 18446744073709551615 18085043209519168250) (D 1403 (word64 18446744073709551615 18084767257870336000) E E) E) (D 1406 (word64 18446744073709551615 18158790778715962368) E E)))) (D 1419 (word64 18446744073709551615 18374966855136706560) (D 1413 (word64 18446744073709551615 18374686479671623680) (D 1410 (word64 18446744073709551615 18229670572478745804) (D 1409 (word64 18446744073709551615 18229445395933298688) (D 1408 (word64 18446744073709551615 18229445395731185664) E E) E) (D 1412 (word64 18446744073709551615 18229723555195321596) (D 1411 (word64 18446744073709551615 18229723554993205488) E E) E)) (D 1416 (word64 18446744073709551615 18374910784321880064) (D 1415 (word64 18446744073709551615 18374873400926579200) (D 1414 (word64 18446744073709551615 18374686483949813760) E E) E) (D 1418 (word64 18446744073709551615 18374950366740541440) (D 1417 (word64 18446744073709551615 18374910784321932288) E E) E))) (D 1425 (word64 18446744073709551615 18379189048491114255) (D 1422 (word64 18446744073709551615 18374966859163299840) (D 1421 (word64 18446744073709551615 18374966858559310848) (D 1420 (word64 18446744073709551615 18374966857988876800) E E) E) (D 1424 (word64 18446744073709551615 18374966859414961920) (D 1423 (word64 18446744073709551615 18374966859414896640) E E) E)) (D 1428 (word64 18446744073709551615 18422537230001766400) (D 1427 (word64 18446744073709551615 18413248040372076424) (D 1426 (word64 18446744073709551615 18398892597513158485) E E) E) (D 1429 (word64 18446744073709551615 18422817605466914560) E E))))) (D 1453 (word64 18446744073709551615 18446650250148948650) (D 1442 (word64 18446744073709551615 18446462598732840960) (D 1436 (word64 18446744073709551615 18432388629994982604) (D 1433 (word64 18446744073709551615 18432332555757604044) (D 1432 (word64 18446744073709551615 18432107379212156928) (D 1431 (word64 18446744073709551615 18429010879589711808) E E) E) (D 1435 (word64 18446744073709551615 18432388626559008768) (D 1434 (word64 18446744073709551615 18432387754677305088) E E) E)) (D 1439 (word64 18446744073709551615 18442240478376099840) (D 1438 (word64 18446744073709551615 18432388630850633676) (D 1437 (word64 18446744073709551615 18432388630837264128) E E) E) (D 1441 (word64 18446744073709551615 18442521884633399280) (D 1440 (word64 18446744073709551615 18442520853841248000) E E) E))) (D 1448 (word64 18446744073709551615 18446479160126668800) (D 1445 (word64 18446744073709551615 18446462602775101440) (D 1444 (word64 18446744073709551615 18446462602168762368) (D 1443 (word64 18446744073709551615 18446462601596108800) E E) E) (D 1447 (word64 18446744073709551615 18446462603027742720) (D 1446 (word64 18446744073709551615 18446462603011031040) E E) E)) (D 1451 (word64 18446744073709551615 18446612720724707464) (D 1450 (word64 18446744073709551615 18446556426588345685) (D 1449 (word64 18446744073709551615 18446479160126672655) E E) E) (D 1452 (word64 18446744073709551615 18446649520004508160) E E)))) (D 1465 (word64 18446744073709551615 18446742978492825600) (D 1459 (word64 18446744073709551615 18446687779573186752) (D 1456 (word64 18446744073709551615 18446687775278235648) (D 1455 (word64 18446744073709551615 18446686903399861248) (D 1454 (word64 18446744073709551615 18446674533894045888) E E) E) (D 1458 (word64 18446744073709551615 18446687779573137408) (D 1457 (word64 18446744073709551615 18446687778714209484) E E) E)) (D 1462 (word64 18446744073709551615 18446727516610621680) (D 1461 (word64 18446744073709551615 18446726485818470400) (D 1460 (word64 18446744073709551615 18446687779573189836) E E) E) (D 1464 (word64 18446744073709551615 18446742978476179200) (D 1463 (word64 18446744073709551615 18446742974197923840) E E) E))) (D 1471 (word64 18446744073709551615 18446744072277895850) (D 1468 (word64 18446744073709551615 18446743854666219264) (D 1467 (word64 18446744073709551615 18446743854666153984) (D 1466 (word64 18446744073709551615 18446742978492890880) E E) E) (D 1470 (word64 18446744073709551615 18446744069414584320) (D 1469 (word64 18446744073709551615 18446743854666219468) E E) E)) (D 1474 (word64 18446744073709551615 18446744073692839680) (D 1473 (word64 18446744073709551615 18446744073456906480) (D 1472 (word64 18446744073709551615 18446744072850558156) E E) E) (D 1475 (word64 18446744073709551615 18446744073709486080) E E))))))))))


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





def projectGrouped (plan : List (Nat × Nat)) (w : Nat) : Nat :=
  plan.foldl (fun acc p => if w.testBit p.1 then acc ||| p.2 else acc) 0

def projectionPlanOK (rs : List Nat) (plan : List (Nat × Nat)) : Bool :=
  plan.all (fun p => decide (p.2 &&& maskP rs.length = p.2) &&
    (List.range rs.length).all (fun i => !p.2.testBit i || decide (rs[i]? = some p.1))) &&
  (List.range rs.length).all (fun i =>
    plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)))

theorem projectGrouped_testBit (plan : List (Nat × Nat)) (w i : Nat) :
    (projectGrouped plan w).testBit i =
      plan.any (fun p => w.testBit p.1 && p.2.testBit i) := by
  have hf : (fun (acc : Nat) (p : Nat × Nat) => if w.testBit p.1 then acc ||| p.2 else acc) =
      (fun acc p => acc ||| (if w.testBit p.1 then p.2 else 0)) := by
    funext acc p
    cases w.testBit p.1 <;> simp
  rw [projectGrouped, hf, foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
  apply List.any_congr rfl
  intro p
  cases w.testBit p.1 <;> simp

set_option maxHeartbeats 0 in
theorem projectGrouped_eq (rs : List Nat) (plan : List (Nat × Nat))
    (h : projectionPlanOK rs plan = true) (w : Nat) :
    projectGrouped plan w = projBit rs w := by
  have hs :
      (∀ p ∈ plan, (p.2 &&& maskP rs.length = p.2) ∧
        ∀ i ∈ List.range rs.length, (!p.2.testBit i || decide (rs[i]? = some p.1)) = true) ∧
      (∀ i ∈ List.range rs.length,
        plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)) = true) := by
    simpa only [projectionPlanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [projectGrouped_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp only [hi, dite_true]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ho
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
      have hw : w.testBit p.1 = true := (Bool.and_eq_true_iff.mp hb).1
      have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
      have hr := (hs.1 p hp).2 i (List.mem_range.mpr hi)
      have hr' : rs[i]? = some p.1 := by simpa only [hm, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] using hr
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hr'
      simpa only [he] using hw
    · intro hw
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp (hs.2 i (List.mem_range.mpr hi))
      have hh : p.2.testBit i = true ∧ rs[i]? = some p.1 := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hh.2
      exact List.any_eq_true.mpr ⟨p, hp, by simpa only [hh.1, Bool.and_true, he] using hw⟩
  · simp only [hi, dite_false]
    apply Bool.eq_false_iff.mpr
    intro ho
    obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
    have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
    have he := congrArg (fun x : Nat => x.testBit i) (hs.1 p hp).1
    simp only [Nat.testBit_and, maskP, Nat.testBit_two_pow_sub_one, hi, decide_false,
      Bool.and_false] at he
    rw [hm] at he
    cases he


def decorateGrouped (left right : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projectGrouped left w, projectGrouped right w)

theorem decorateGrouped_eq (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) :
    decorateGrouped left right = decorate pairs := by
  funext w
  simp only [decorateGrouped, decorate, PEqualNP.Outside.V_meta_96794__k11_aux.decorate, PEqualNP.Outside.V_meta_96794__k11_aux.CombinedMemo7.decorate,
    projectGrouped_eq (pairs.map Prod.fst) left hl,
    projectGrouped_eq (pairs.map Prod.snd) right hr]

def staticCheckGrouped (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorateGrouped left right)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

theorem staticCheckGrouped_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) (code : Nat) :
    staticCheckGrouped dict roots tree dm goal pairs left right code =
      staticCheckStream dict roots tree dm goal pairs code := by
  simp only [staticCheckGrouped, staticCheckStream, decorateGrouped_eq pairs left right hl hr]

theorem staticTreeGrouped_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm T : Nat} (hdm : dm &&& mask256 = dm) (pairs left right : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true)
    (h : tree.all (staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have he : staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right =
      staticCheckStream dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckGrouped_eq dict roots tree dm (T &&& dm) pairs left right hl hr code
  rw [he] at h
  exact staticTreeStream_sound hdm pairs hp h

def leftPlan : List (Nat × Nat) := [(7, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 98304 9570149208162304) 0) 15) 17293822569102704640) 0) 1024) 0) 0) 29360128) 0)), (13, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2560 1152925902653358080) 0) 4064) 578738940396175360) 0) 0) 0) 0) 17408) 4611686018427387904)), (14, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16416 11529496521045180416) 0) 0) 69775007898664960) 0) 0) 0) 0) 4398046511105) 9223372036854775808)), (15, (word64 (word64 (word64 (word64 (word64 (word64 (word64 30786325577744 504403158265495552) 0) 0) 0) 0) 549755813888) 0)), (19, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8198 4611721202799476736) 0) 4395899027456) 0) 0) 0) 0) 0) 0) 738197504)), (21, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1049 0) 0) 1077932032) 0) 0) 0) 0) 0) 0) 22528)), (23, (word64 (word64 (word64 (word64 (word64 (word64 (word64 532676608 17179869184) 0) 0) 0) 0) 0) 1152921504606846976)), (26, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4096 450500700225404928) 0) 0) 14) 18410715276690587648) 0) 0) 0) 0) 94575592174780416)), (27, (word64 (word64 (word64 (word64 (word64 (word64 240 148983825563648) 0) 0) 0) 0) 2336462209024)), (29, (word64 (word64 (word64 (word64 (word64 8857940551270400 0) 0) 0) 0) 566935683072)), (30, (word64 (word64 (word64 (word64 (word64 (word64 8522825729 27021597764222976) 0) 0) 0) 0) 45035996273704960)), (31, (word64 (word64 (word64 (word64 (word64 (word64 111702704128 0) 0) 0) 0) 0) 0)), (35, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 131072 108095187149914112) 0) 0) 4260607720960) 0) 0) 0) 0) 0) 393248)), (39, (word64 (word64 (word64 (word64 (word64 (word64 8225024 0) 0) 0) 0) 73014444032) 0)), (42, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 448 576478344489476080) 4096) 0) 25165824) 0) 0) 0) 0) 66064) 0)), (43, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2080768 1157425104234217472) 0) 0) 0) 0) 0) 0) 32770) 0)), (45, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8192 7991637538768945152) 0) 0) 0) 0) 0) 0) 0) 302514176)), (46, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 3161098027023 9223372036854775808) 0) 0) 0) 0) 0) 0) 0) 576460752303423492)), (47, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1228360646656 0) 0) 0) 0) 0) 0) 0) 0) 0)), (51, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 6438256640 0) 0) 0) 0) 0) 0) 0) 0) 103079215104)), (53, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2147483648 72057594037928191) 9223372036854775808) 0) 0) 0) 0) 0) 0) 2533276937879552)), (55, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8796093083136 0) 0) 0) 0) 0) 0) 0) 8)), (58, (word64 (word64 (word64 (word64 (word64 (word64 (word64 72022409665839104 0) 0) 0) 0) 0) 0) 640)), (59, (word64 (word64 (word64 (word64 (word64 (word64 (word64 9151314442816847872 0) 0) 0) 0) 0) 0) 4194304)), (61, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8778913153280 0) 0) 0) 0) 0) 0) 335544320) 0)), (62, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2234207661326336 0) 0) 0) 0) 0) 0) 309237645312) 0)), (63, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1835008 0) 0) 0) 0) 0) 0) 0) 0)), (69, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 7951668092076032 8554348544) 0) 0) 0) 0) 0) 0) 416) 0)), (71, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8589934592 536870912) 0) 0) 0) 0) 545460846592) 655360) 0)), (77, (word64 (word64 279827860963328 72) 0)), (78, (word64 (word64 62889984 10996190019584) 0)), (79, (word64 (word64 1101592002560 0) 2097152)), (83, (word64 (word64 (word64 14332 0) 0) 321)), (85, (word64 (word64 (word64 507904 17451448556060672) 17592186044416) 432345564227567616)), (87, (word64 (word64 2143994897605066752 0) 8796093022208)), (90, (word64 (word64 (word64 2051 16140901064495859728) 75153818781745152) 35197256990720)), (91, (word64 (word64 421 17293822569102704640) 32784)), (93, (word64 (word64 1546 770116635926200320) 0)), (94, (word64 (word64 (word64 (word64 (word64 536870912 562949953421312) 0) 4160) 307616965208309760) 0)), (95, (word64 (word64 (word64 (word64 16888498602639360 0) 0) 0) 0)), (99, (word64 (word64 (word64 (word64 (word64 1 18284895962100924416) 0) 0) 19327352836) 0)), (101, (word64 (word64 (word64 (word64 (word64 2 1094142918656) 0) 144115188075855872) 0) 1091567616)), (103, (word64 (word64 (word64 (word64 139638513598464 0) 0) 0) 65536)), (106, (word64 (word64 (word64 (word64 (word64 1609564160 144255925564211200) 0) 0) 0) 89060441849856)), (107, (word64 (word64 (word64 (word64 (word64 272730425352 0) 0) 0) 0) 4672924418048)), (109, (word64 (word64 (word64 (word64 (word64 14324 0) 0) 0) 0) 1688849860263936)), (110, (word64 (word64 (word64 (word64 (word64 1032192 1048576) 3848290697216) 0) 0) 2305843009213693954)), (111, (word64 (word64 (word64 65970697666560 0) 0) 0)), (115, (word64 (word64 (word64 71846762683301888 0) 0) 9216)), (117, (word64 (word64 (word64 1073217536 0) 0) 140737496743936)), (119, (word64 (word64 (word64 67645734912 0) 137438953472) 0)), (122, (word64 (word64 (word64 (word64 1044480 140943646785536) 0) 9126805504) 0)), (123, (word64 (word64 (word64 (word64 132122624 0) 0) 4096) 0)), (125, (word64 (word64 (word64 (word64 402653188 9079256848778919936) 0) 10240) 0)), (126, (word64 (word64 (word64 (word64 251 9295429630892703744) 0) 1310720) 0)), (127, (word64 (word64 (word64 (word64 4294968064 0) 0) 0) 0))]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def leftPlan_ok : projectionPlanOK (pairsG.map Prod.fst) leftPlan = true := by decide +kernel

def rightPlan : List (Nat × Nat) := [(1, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2097152 2200096997376) 576460889742376960) 0) 1024) 0) 0) 0) 0)), (2, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1099511627776 1152956963865231360) 72057594037927936) 0) 0) 0) 0) 0)), (3, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4294983680 0) 541065216) 72057594037960720) 0) 18014398509481984) 8) 0) 16777216) 536870944)), (4, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4194304 2097184) 2305913377957871616) 0) 0) 0) 0) 0) 0)), (5, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2147483648 9007207844675584) 8388608) 144115188075921408) 8796093022210) 0) 16384) 549755813888) 8405024) 16384)), (6, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9223372036854775808 16777216) 288230376151712000) 9007199254740992) 0) 0) 4295000064) 4194305) 0)), (8, (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 140737505132544) 144115188075855872) 0) 0) 0) 0) 0)), (9, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 32768 18014398509481984) 16) 32) 17592186044416) 0) 0) 2147483648) 0) 4611686018427387904)), (10, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 65537 0) 18031990695526400) 64) 18014398509481984) 140737488355328) 0) 2305843009213759488) 16) 9295429630892703744)), (11, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 68719476736 4096) 72058143793741952) 4611968051749847040) 288230378299195392) 0) 0) 67108992) 549755846656) 2199023255552)), (12, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2 36028797018963968) 8796093022208) 1) 35184372088832) 0) 0) 2199023386624) 4398046512128) 0)), (16, (word64 (word64 (word64 (word64 (word64 (word64 (word64 274877915136 0) 576460752303423488) 0) 0) 0) 0) 0)), (17, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1073741824 72057594037927936) 33554432) 128) 70368744177664) 0) 32784) 0) 0) 134221824)), (18, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 134217728 0) 70368811286528) 67108864) 140737488355328) 0) 32) 4611686018427387904) 0) 18014398576590848)), (20, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 134217728) 134217728) 274877906944) 0) 65536) 0) 0) 2048)), (22, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17592186044928 137438969856) 9223934986841751552) 1152921504606846976) 0) 0) 18014398509481984) 288230376151711744) 1161928703861587968)), (24, (word64 (word64 (word64 (word64 (word64 (word64 (word64 140737488355328 268435456) 282024732524544) 0) 0) 9223372036854775808) 0) 4503599627370496)), (25, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 256 144115256795365632) 34359738368) 2305843009213693952) 0) 0) 544) 0) 154618822656)), (28, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 35218731827200 66048) 1125968626319360) 4611686018427387904) 0) 0) 64) 9007199254740992) 36029346774777856)), (32, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 32 0) 0) 1099511627776) 0) 0) 0) 0) 0) 0)), (33, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 67248128 2) 0) 262144) 0) 36029346774777856) 0) 0) 0) 131072)), (34, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17039364 0) 281474976710656) 524288) 0) 216172782113783808) 0) 0) 512) 262144)), (36, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8 144115188075855876) 0) 1048576) 0) 1073741824) 0) 0) 0) 0)), (37, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4130 576460786663161856) 68727866368) 132097) 2199023255552) 16) 536870912) 536870912) 0) 68719476736) 3489660928)), (38, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17179869248 70368744179712) 2) 4398046642176) 16384) 1099511627776) 0) 0) 4294967296) 4)), (40, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2621440 288230376151711744) 562949953421312) 0) 2097152) 0) 0) 0) 65536) 0)), (41, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1099511627904 137438953472) 288230376151713792) 512) 4294967328) 0) 0) 0) 2) 33554432)), (44, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8589934848 141012366262272) 0) 6755399441055744) 32832) 0) 0) 0) 0) 576460752303947776)), (48, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8388608 8) 1125899906842624) 0) 0) 0) 0) 0) 0) 0)), (49, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9345848836096 576460786663424000) 1024) 0) 0) 70368745226240) 0) 0) 281509336449024)), (50, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 512 281474976718848) 1152921521786716160) 2048) 9223372036854775808) 0) 343597383680) 0) 0) 68719476864)), (52, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 564049465065472 524288) 0) 0) 0) 2097152) 0) 0) 2251799813685248)), (54, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2199027449856 262160) 2251800082120704) 538968064) 0) 0) 9223372037928517632) 0) 34359738368) 8)), (56, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 1128098930098176) 2305843009213693952) 0) 36028797018963968) 0) 137438953472) 0) 0) 512)), (57, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 34603008 576460752303947808) 4503599627370496) 0) 564049465049088) 134219776) 0) 0) 67108864) 4194304)), (60, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 549755813888 2251799814733888) 9007199254740992) 1073741824) 1125899906842624) 268435457) 0) 0) 275146342400) 0)), (64, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16777216 0) 0) 0) 0) 0) 0) 0) 0)), (65, (word64 (word64 (word64 (word64 281477124194304 131136) 4406636445696) 128) 0)), (66, (word64 (word64 (word64 (word64 (word64 4194304 288230376151711744) 129) 17180131328) 0) 0)), (67, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 65536 8589934596) 4096) 8589934592) 2199023255552) 281474976710656) 36028797153181700) 524292) 1)), (68, (word64 (word64 (word64 262144 144124018529140736) 256) 0)), (70, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 67108864 8) 9007199254740992) 65536) 4398046511104) 0) 72057594306367488) 1073872896) 0)), (72, (word64 (word64 (word64 (word64 (word64 8388608 0) 2) 17592187092992) 0) 0)), (73, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 134217728 0) 8796093022208) 17179869312) 0) 0) 536870921) 64) 0)), (74, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2048 0) 0) 18014398509481986) 34359869440) 0) 140737488355328) 1073741824) 9223514973366386688) 70373039144960)), (75, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 1121501860331520) 1152921504606846976) 4398046511104) 0) 2199040032768) 577586652212363264) 4398046513408) 35253093662720) 0) 274880004112)), (76, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 268435456 0) 36046389205008384) 262400) 0) 0) 1099511627776) 144159168540966920) 0)), (80, (word64 (word64 (word64 512 0) 72075186223972352) 0)), (81, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 536870912 4296015872) 0) 0) 0) 562949957615616) 281474976710656) 2341871806232657920) 288230376151712000)), (82, (word64 (word64 (word64 (word64 (word64 (word64 (word64 2147483648 4) 0) 4096) 1125899906842624) 288230376151711744) 1152991873351024640) 8589934656)), (84, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1073741824 4096) 0) 0) 0) 8388608) 576460752303423488) 5629499534213120) 144115188075855872)), (86, (word64 (word64 (word64 (word64 (word64 (word64 19327352832 0) 2251799813685250) 2147484672) 563087392382976) 562949955518464) 8796093022208)), (88, (word64 (word64 (word64 (word64 (word64 (word64 8 0) 8192) 0) 1024) 4629700416936869888) 35184372088832)), (89, (word64 (word64 (word64 (word64 (word64 2256197860196352 4503599631564804) 4) 1196268651020288) 282574488338432) 32768)), (92, (word64 (word64 (word64 (word64 (word64 (word64 4294967296 4503599627370496) 9007199254740992) 216172782113783808) 2392537310429200) 167772160) 0)), (96, (word64 (word64 (word64 (word64 (word64 33554432 1152921513196781568) 0) 0) 0) 0)), (97, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2147483648 0) 8192) 68719477248) 8796093022208) 2251799830462464) 0) 17179869184) 16777216)), (98, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4096 0) 0) 16384) 137439477760) 17592186060800) 4503599627370496) 0) 2147483648) 17592186044416)), (100, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4294967296 0) 0) 1024) 35184373137408) 33554432) 0) 0) 1048576)), (102, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 274877906944 0) 0) 4194304) 67108864) 2305843026393563144) 8800387989504) 274894684160) 0) 2305843009213759488)), (104, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16 0) 0) 0) 2052) 32768) 549755813888) 0) 0) 1099511627776)), (105, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2310346608841064448 0) 0) 134217728) 4611686052795514880) 288247968337756160) 4194304) 0) 567347999932416)), (108, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 137438953472 4611686018427387904) 0) 0) 268435456) 68719476752) 576495936675512320) 33570816) 0) 1125899906842626)), (112, (word64 (word64 (word64 (word64 65536 9007199321849856) 0) 0) 0)), (113, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 268435456 128) 0) 0) 0) 9223372174310506496) 1152921513196785664) 4503599627370496) 0) 8389632)), (114, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 536870912 0) 35184372088832) 0) 1048577) 33554464) 17179877376) 2048) 536870912) 8192)), (116, (word64 (word64 (word64 (word64 (word64 (word64 (word64 9223372036854775808 0) 0) 274877907008) 2305843043573432320) 9007199254740992) 0) 140737488355328)), (118, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2309 9449677918130143232) 33587200) 0) 0) 536870912) 70368744308992) 18015498155327488) 1152921504606846976) 137439215616) 0)), (120, (word64 (word64 (word64 (word64 (word64 (word64 (word64 36028797018963968 0) 1073741824) 67108992) 4611686018427387904) 0) 2251808403619840) 0)), (121, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 49288 6091118496018595840) 4398046511104) 4611686018427387904) 0) 4104) 262656) 36028797287399424) 256) 576460752303429632) 0)), (124, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 205392 2328361007350546432) 17180000256) 0) 0) 8192) 562954248912896) 2199023779840) 2) 1056768) 0))]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rightPlan_ok : projectionPlanOK (pairsG.map Prod.snd) rightPlan = true := by decide +kernel

def K := CodeTree.node
def Z := CodeTree.empty
noncomputable def t0 : CodeTree := (K 239607 (K 124919 (K 67575 (K 42999 (K 18423 (K 10231 Z Z) (K 34807 Z Z)) (K 51192 (K 51191 Z Z) (K 59383 Z Z))) (K 92152 (K 83959 (K 75767 Z Z) (K 92151 Z Z)) (K 108535 (K 100343 Z Z) Z))) (K 174071 (K 157687 (K 141303 (K 133111 Z Z) (K 149495 Z Z)) (K 165879 (K 157688 Z Z) Z)) (K 215031 (K 190455 (K 182263 Z Z) (K 206839 Z Z)) (K 231415 (K 223223 Z Z) Z)))) (K 370680 (K 305143 (K 264184 (K 255991 (K 239608 Z Z) (K 264183 Z Z)) (K 288759 (K 272375 Z Z) Z)) (K 354295 (K 329719 (K 313335 Z Z) (K 337911 Z Z)) (K 370679 (K 362487 Z Z) Z))) (K 722935 (K 493046 (K 394485 (K 370681 Z Z) (K 403190 Z Z)) (K 559095 (K 501751 Z Z) Z)) (K 804598 (K 788214 (K 746741 Z Z) (K 796406 Z Z)) (K 804855 (K 804599 Z Z) Z)))))
noncomputable def t1 : CodeTree := (K 1337335 (K 1124343 (K 1042423 (K 911094 (K 894967 (K 829431 Z Z) (K 903159 Z Z)) (K 952054 (K 919543 Z Z) (K 968695 Z Z))) (K 1083383 (K 1050615 (K 1042424 Z Z) (K 1058807 Z Z)) (K 1116151 (K 1107959 Z Z) Z))) (K 1214326 (K 1173367 (K 1165174 (K 1156982 Z Z) (K 1173366 Z Z)) (K 1181687 (K 1173495 Z Z) Z)) (K 1320951 (K 1255286 (K 1230839 Z Z) (K 1271799 Z Z)) (K 1329143 (K 1320952 Z Z) Z)))) (K 1681399 (K 1517559 (K 1419255 (K 1386487 (K 1361911 Z Z) (K 1411063 Z Z)) (K 1501175 (K 1443318 Z Z) Z)) (K 1648631 (K 1632247 (K 1598966 Z Z) (K 1640439 Z Z)) (K 1656824 (K 1656823 Z Z) Z))) (K 1910775 (K 1796054 (K 1746935 (K 1722359 Z Z) (K 1755127 Z Z)) (K 1837047 (K 1812471 Z Z) Z)) (K 1976311 (K 1918967 (K 1910776 Z Z) (K 1927159 Z Z)) (K 2009079 (K 1983990 Z Z) Z)))))
noncomputable def t2 : CodeTree := (K 2770935 (K 2410488 (K 2222071 (K 2181111 (K 2099191 (K 2066423 Z Z) (K 2172919 Z Z)) (K 2197495 (K 2189303 Z Z) (K 2197496 Z Z))) (K 2361335 (K 2279415 (K 2238455 Z Z) (K 2295799 Z Z)) (K 2410487 (K 2369527 Z Z) Z))) (K 2574327 (K 2508791 (K 2426871 (K 2418679 Z Z) (K 2435063 Z Z)) (K 2566135 (K 2516983 Z Z) Z)) (K 2656247 (K 2598903 (K 2590711 Z Z) (K 2648055 Z Z)) (K 2705399 (K 2697207 Z Z) Z)))) (K 2918391 (K 2852855 (K 2828279 (K 2820088 (K 2820087 Z Z) (K 2820089 Z Z)) (K 2844663 (K 2836471 Z Z) Z)) (K 2877431 (K 2869239 (K 2861047 Z Z) (K 2869240 Z Z)) (K 2910199 (K 2885623 Z Z) Z))) (K 2967543 (K 2942967 (K 2926584 (K 2926583 Z Z) (K 2934775 Z Z)) (K 2951160 (K 2951159 Z Z) Z)) (K 3033079 (K 2983910 (K 2975735 Z Z) (K 3008503 Z Z)) (K 3114999 (K 3057655 Z Z) Z)))))
noncomputable def t3 : CodeTree := (K 4032503 (K 3704823 (K 3474934 (K 3287031 (K 3196919 (K 3139575 Z Z) (K 3205111 Z Z)) (K 3458550 (K 3377143 Z Z) Z)) (K 3680247 (K 3548662 (K 3483639 Z Z) (K 3672055 Z Z)) (K 3696631 (K 3688439 Z Z) Z))) (K 3852279 (K 3770326 (K 3737591 (K 3704824 Z Z) (K 3745783 Z Z)) (K 3803127 (K 3794935 Z Z) Z)) (K 3934199 (K 3901431 (K 3885047 Z Z) (K 3909623 Z Z)) (K 4007414 (K 3942391 Z Z) Z)))) (K 4294134 (K 4130807 (K 4048854 (K 4040663 (K 4040662 Z Z) (K 4040695 Z Z)) (K 4114423 (K 4057046 Z Z) Z)) (K 4237046 (K 4179959 (K 4138870 Z Z) (K 4188151 Z Z)) (K 4270071 (K 4261879 Z Z) Z))) (K 4360183 (K 4335608 (K 4319224 (K 4319223 Z Z) (K 4335607 Z Z)) (K 4351991 (K 4343799 Z Z) Z)) (K 4450295 (K 4417527 (K 4368375 Z Z) (K 4425719 Z Z)) (K 4515831 (K 4458487 Z Z) Z)))))
noncomputable def t4 : CodeTree := (K 4916726 (K 4761592 (K 4704247 (K 4687863 (K 4556791 (K 4548599 Z Z) (K 4630519 Z Z)) (K 4687865 (K 4687864 Z Z) (K 4696055 Z Z))) (K 4745207 (K 4720631 (K 4712439 Z Z) (K 4737015 Z Z)) (K 4761591 (K 4753399 Z Z) Z))) (K 4827127 (K 4794360 (K 4786167 (K 4777975 Z Z) (K 4794359 Z Z)) (K 4818935 (K 4810743 Z Z) Z)) (K 4859830 (K 4843511 (K 4827128 Z Z) (K 4851703 Z Z)) (K 4909047 (K 4892150 Z Z) Z)))) (K 5220343 (K 5122039 (K 5031927 (K 4974583 (K 4933110 Z Z) (K 5007351 Z Z)) (K 5089271 (K 5081079 Z Z) Z)) (K 5179383 (K 5154807 (K 5130231 Z Z) (K 5162999 Z Z)) (K 5212151 (K 5187575 Z Z) Z))) (K 5318647 (K 5285879 (K 5244919 (K 5236727 Z Z) (K 5269495 Z Z)) (K 5302264 (K 5302263 Z Z) Z)) (K 5449719 (K 5343223 (K 5335031 Z Z) (K 5392246 Z Z)) (K 5539831 (K 5457911 Z Z) Z)))))
noncomputable def t5 : CodeTree := (K 6195191 (K 5761016 (K 5645814 (K 5613047 (K 5605367 (K 5564150 Z Z) (K 5613046 Z Z)) (K 5621238 (K 5613559 Z Z) Z)) (K 5752823 (K 5711350 (K 5662198 Z Z) (K 5727477 Z Z)) (K 5761015 (K 5752824 Z Z) Z))) (K 5892087 (K 5801975 (K 5785591 (K 5777399 Z Z) (K 5793783 Z Z)) (K 5850870 (K 5834614 Z Z) Z)) (K 6170615 (K 5941239 (K 5900279 Z Z) (K 6039543 Z Z)) (K 6186999 (K 6178807 Z Z) Z)))) (K 6367094 (K 6309879 (K 6227830 (K 6203384 (K 6203383 Z Z) (K 6219638 Z Z)) (K 6260727 (K 6252535 Z Z) Z)) (K 6358902 (K 6334326 (K 6326134 Z Z) (K 6350839 Z Z)) (K 6359031 (K 6358903 Z Z) Z))) (K 6481782 (K 6465399 (K 6457335 (K 6391799 Z Z) (K 6465398 Z Z)) (K 6473590 (K 6465527 Z Z) Z)) (K 6547447 (K 6514550 (K 6506358 Z Z) (K 6539255 Z Z)) (K 6621046 (K 6571766 Z Z) Z)))))
noncomputable def t6 : CodeTree := (K 7047159 (K 6784886 (K 6752119 (K 6727671 (K 6670327 (K 6662135 Z Z) (K 6711158 Z Z)) (K 6744055 (K 6727672 Z Z) (K 6752118 Z Z))) (K 6760310 (K 6752247 (K 6752120 Z Z) (K 6752248 Z Z)) (K 6776694 (K 6768502 Z Z) Z))) (K 6825846 (K 6801270 (K 6793079 (K 6793078 Z Z) (K 6793207 Z Z)) (K 6817654 (K 6809591 Z Z) Z)) (K 6858614 (K 6825975 (K 6825847 Z Z) (K 6842230 Z Z)) (K 7038967 (K 6998007 Z Z) Z)))) (K 7210999 (K 7161847 (K 7096311 (K 7063543 (K 7055351 Z Z) (K 7088119 Z Z)) (K 7137271 (K 7129079 Z Z) Z)) (K 7186424 (K 7170039 (K 7161848 Z Z) (K 7186423 Z Z)) (K 7202807 (K 7194615 Z Z) Z))) (K 7366647 (K 7308790 (K 7260151 (K 7235318 Z Z) (K 7268343 Z Z)) (K 7358455 (K 7350263 Z Z) Z)) (K 7555063 (K 7407607 (K 7374839 Z Z) (K 7546871 Z Z)) (K 7571447 (K 7563255 Z Z) Z)))))
noncomputable def t7 : CodeTree := (K 8022007 (K 7817207 (K 7726838 (K 7645175 (K 7620342 (K 7579640 Z Z) (K 7636726 Z Z)) (K 7710711 (K 7653367 Z Z) Z)) (K 7759607 (K 7751671 (K 7735030 Z Z) (K 7759606 Z Z)) (K 7767798 (K 7759863 Z Z) Z))) (K 7940087 (K 7874551 (K 7874294 (K 7866359 Z Z) (K 7874295 Z Z)) (K 7890678 (K 7882486 Z Z) Z)) (K 7989240 (K 7980790 (K 7948279 Z Z) (K 7989239 Z Z)) (K 8013815 (K 8005623 Z Z) Z)))) (K 8447734 (K 8299765 (K 8251383 (K 8030199 (K 8022008 Z Z) (K 8038391 Z Z)) (K 8283894 (K 8275702 Z Z) Z)) (K 8390647 (K 8374263 (K 8365301 Z Z) (K 8382455 Z Z)) (K 8439542 (K 8398839 Z Z) Z))) (K 8554487 (K 8529911 (K 8488951 (K 8480759 Z Z) (K 8521462 Z Z)) (K 8538103 (K 8529912 Z Z) Z)) (K 8562679 (K 8562423 (K 8562422 Z Z) (K 8562424 Z Z)) (K 8570614 (K 8562680 Z Z) Z)))))
noncomputable def t8 : CodeTree := (K 8972279 (K 8693751 (K 8627958 (K 8611574 (K 8595190 (K 8586998 Z Z) (K 8603382 Z Z)) (K 8611831 (K 8611575 Z Z) (K 8619766 Z Z))) (K 8668918 (K 8628215 (K 8627959 Z Z) (K 8636150 Z Z)) (K 8685559 (K 8677110 Z Z) Z))) (K 8816374 (K 8815861 (K 8799734 (K 8758774 Z Z) (K 8808182 Z Z)) (K 8816118 (K 8815862 Z Z) Z)) (K 8865783 (K 8840437 (K 8824053 Z Z) (K 8857591 Z Z)) (K 8882167 (K 8873975 Z Z) Z)))) (K 9488375 (K 9144311 (K 9054199 (K 9037815 (K 9029623 Z Z) (K 9046007 Z Z)) (K 9135862 (K 9127670 Z Z) Z)) (K 9184501 (K 9160695 (K 9152503 Z Z) (K 9168887 Z Z)) (K 9406455 (K 9349111 Z Z) Z))) (K 9693175 (K 9668599 (K 9586679 (K 9496054 Z Z) (K 9594358 Z Z)) (K 9684983 (K 9668600 Z Z) Z)) (K 9971703 (K 9857015 (K 9701367 Z Z) (K 9865207 Z Z)) (K 9979382 (K 9971704 Z Z) Z)))))
noncomputable def t9 : CodeTree := (K 10618101 (K 10340343 (K 10044918 (K 10020855 (K 9995767 (K 9995766 Z Z) (K 9996279 Z Z)) (K 10037239 (K 10028534 Z Z) Z)) (K 10266615 (K 10160119 (K 10127351 Z Z) (K 10168311 Z Z)) (K 10332151 (K 10274807 Z Z) Z))) (K 10577911 (K 10503413 (K 10470645 (K 10462966 Z Z) (K 10495734 Z Z)) (K 10536951 (K 10528759 Z Z) Z)) (K 10594295 (K 10594038 (K 10585590 Z Z) (K 10594039 Z Z)) (K 10609909 (K 10601717 Z Z) Z)))) (K 10741751 (K 10700792 (K 10626806 (K 10618358 (K 10618102 Z Z) (K 10618614 Z Z)) (K 10700791 (K 10634485 Z Z) Z)) (K 10717175 (K 10700794 (K 10700793 Z Z) (K 10708983 Z Z)) (K 10733559 (K 10725367 Z Z) Z))) (K 10815479 (K 10782711 (K 10766327 (K 10758135 Z Z) (K 10774519 Z Z)) (K 10807287 (K 10799095 Z Z) Z)) (K 10864631 (K 10840055 (K 10823671 Z Z) (K 10856439 Z Z)) (K 10881015 (K 10872823 Z Z) Z)))))
noncomputable def t10 : CodeTree := (K 11110391 (K 11003895 (K 10954743 (K 10913783 (K 10905591 (K 10897399 Z Z) (K 10905592 Z Z)) (K 10930167 (K 10921975 Z Z) (K 10946551 Z Z))) (K 10987511 (K 10971127 (K 10962935 Z Z) (K 10979319 Z Z)) (K 10995703 (K 10987512 Z Z) Z))) (K 11053047 (K 11036663 (K 11020279 (K 11012087 Z Z) (K 11028471 Z Z)) (K 11044855 (K 11036664 Z Z) Z)) (K 11085816 (K 11077623 (K 11069431 Z Z) (K 11085815 Z Z)) (K 11102199 (K 11094007 Z Z) Z)))) (K 11225079 (K 11184119 (K 11159543 (K 11126775 (K 11110392 Z Z) (K 11134967 Z Z)) (K 11175927 (K 11167735 Z Z) Z)) (K 11208695 (K 11192311 (K 11184120 Z Z) (K 11200503 Z Z)) (K 11216888 (K 11216887 Z Z) Z))) (K 11274231 (K 11249656 (K 11241463 (K 11233271 Z Z) (K 11249655 Z Z)) (K 11266039 (K 11257847 Z Z) Z)) (K 11298807 (K 11282424 (K 11282423 Z Z) (K 11290615 Z Z)) (K 11315191 (K 11306999 Z Z) Z)))))
noncomputable def t11 : CodeTree := (K 11593719 (K 11429879 (K 11372535 (K 11347959 (K 11331577 (K 11331576 Z Z) (K 11339767 Z Z)) (K 11364343 (K 11356151 Z Z) Z)) (K 11413495 (K 11397111 (K 11380727 Z Z) (K 11405303 Z Z)) (K 11421687 (K 11413496 Z Z) Z))) (K 11519991 (K 11462647 (K 11438072 (K 11438071 Z Z) (K 11454455 Z Z)) (K 11495415 (K 11487223 Z Z) Z)) (K 11577335 (K 11544567 (K 11528183 Z Z) (K 11552759 Z Z)) (K 11585528 (K 11585527 Z Z) Z)))) (K 11692023 (K 11651063 (K 11626488 (K 11618295 (K 11610103 Z Z) (K 11626487 Z Z)) (K 11642871 (K 11634679 Z Z) Z)) (K 11667449 (K 11667447 (K 11659255 Z Z) (K 11667448 Z Z)) (K 11683831 (K 11675639 Z Z) Z))) (K 11757559 (K 11732983 (K 11708407 (K 11700215 Z Z) (K 11724791 Z Z)) (K 11749367 (K 11741175 Z Z) Z)) (K 11782136 (K 11773943 (K 11765751 Z Z) (K 11782135 Z Z)) (K 11798519 (K 11790327 Z Z) Z)))))
noncomputable def t12 : CodeTree := (K 1510214648 (K 11929591 (K 11855865 (K 11839479 (K 11823095 (K 11814904 Z Z) (K 11831287 Z Z)) (K 11855863 (K 11847671 Z Z) (K 11855864 Z Z))) (K 11896823 (K 11880439 (K 11872247 Z Z) (K 11888631 Z Z)) (K 11921399 (K 11913207 Z Z) Z))) (K 11995127 (K 11962360 (K 11945975 (K 11937783 Z Z) (K 11962359 Z Z)) (K 11986935 (K 11970551 Z Z) Z)) (K 12036087 (K 12011511 (K 12003319 Z Z) (K 12011512 Z Z)) (K 1510198264 (K 1510190072 Z Z) Z)))) (K 2818943480 (K 2416290295 (K 1711327478 (K 1510271992 (K 1510247416 Z Z) (K 1510296568 Z Z)) (K 1946528247 (K 1711647223 Z Z) Z)) (K 2818812407 (K 2818664951 (K 2818623991 Z Z) (K 2818730487 Z Z)) (K 2818943479 (K 2818836983 Z Z) Z))) (K 4262103543 (K 3523586294 (K 3289024758 (K 2818943992 Z Z) (K 3289106678 Z Z)) (K 4161120759 (K 3524069622 Z Z) Z)) (K 4362234615 (K 4362128119 (K 4262431223 Z Z) (K 4362169079 Z Z)) (K 4362341111 (K 4362316535 Z Z) Z)))))
noncomputable def t13 : CodeTree := (K 5504248824 (K 5502978935 (K 4363119608 (K 4363045623 (K 4362447864 (K 4362447608 Z Z) (K 4362996471 Z Z)) (K 4363119352 (K 4363119351 Z Z) Z)) (K 4799351414 (K 4363135735 (K 4363127543 Z Z) (K 4798974326 Z Z)) (K 5403331319 (K 5402954231 Z Z) Z))) (K 5503298552 (K 5503191927 (K 5503085431 (K 5503019895 Z Z) (K 5503167351 Z Z)) (K 5503298424 (K 5503298423 Z Z) Z)) (K 5504199543 (K 5503970167 (K 5503732342 Z Z) (K 5504158583 Z Z)) (K 5504248696 (K 5504248695 Z Z) Z)))) (K 6644820919 (K 6643936183 (K 6476376567 (K 5504265079 (K 5504256887 Z Z) (K 5872396726 Z Z)) (K 6643870647 (K 6643829687 Z Z) Z)) (K 6644149176 (K 6644042679 (K 6644018103 Z Z) (K 6644149175 Z Z)) (K 6644583094 (K 6644149240 Z Z) Z))) (K 6779570935 (K 6778685943 (K 6645099447 (K 6644951862 Z Z) (K 6778260407 Z Z)) (K 6779341687 (K 6779063031 Z Z) Z)) (K 7819250423 (K 6779620279 (K 6779587063 Z Z) (K 7818873335 Z Z)) (K 7819807671 (K 7819529079 Z Z) Z)))))
noncomputable def t14 : CodeTree := (K 8858741735 (K 7920659415 (K 7919651542 (K 7919111127 (K 7919004631 (K 7918939095 Z Z) (K 7919086551 Z Z)) (K 7919217624 (K 7919217623 Z Z) (K 7919217656 Z Z))) (K 7920102230 (K 7919889367 (K 7919798998 Z Z) (K 7920020310 Z Z)) (K 7920503767 (K 7920167895 Z Z) Z))) (K 8154098167 (K 7920757752 (K 7920757719 (K 7920683991 Z Z) (K 7920757720 Z Z)) (K 7920774103 (K 7920765911 Z Z) Z)) (K 8858528743 (K 8858422247 (K 8155703799 Z Z) (K 8858463207 Z Z)) (K 8858635239 (K 8858610663 Z Z) Z)))) (K 8994524119 (K 8860027879 (K 8859413479 (K 8858741752 (K 8858741736 Z Z) (K 8859175654 Z Z)) (K 8859692007 (K 8859544422 Z Z) Z)) (K 8993655543 (K 8992828391 (K 8860281831 Z Z) (K 8993278455 Z Z)) (K 8994212791 (K 8993934199 Z Z) Z))) (K 9866628023 (K 9865693687 (K 8994753511 (K 8994712439 Z Z) (K 9630493688 Z Z)) (K 9866349431 (K 9866070775 Z Z) Z)) (K 10001632248 (K 9867168743 (K 9866939351 Z Z) (K 9999592440 Z Z)) (K 10337274855 (K 10335136743 Z Z) Z)))))
noncomputable def t15 : CodeTree := (K 11544717815 (K 11543792376 (K 11543316983 (K 11543096312 (K 11274660856 (K 10804898808 Z Z) (K 11542965223 Z Z)) (K 11543202295 (K 11543144951 Z Z) Z)) (K 11543587062 (K 11543415288 (K 11543415287 Z Z) (K 11543415800 Z Z)) (K 11543792375 (K 11543742967 Z Z) Z))) (K 11544308215 (K 11544071032 (K 11543898999 (K 11543792632 Z Z) (K 11544071031 Z Z)) (K 11544160694 (K 11544071160 Z Z) Z)) (K 11544660951 (K 11544349624 (K 11544349623 Z Z) (K 11544349688 Z Z)) (K 11544660984 (K 11544660952 Z Z) Z)))) (K 11545365496 (K 11545078776 (K 11544890360 (K 11544890343 (K 11544849271 Z Z) (K 11544890344 Z Z)) (K 11545070584 (K 11544923128 Z Z) Z)) (K 11545275384 (K 11545168888 (K 11545136120 Z Z) (K 11545250791 Z Z)) (K 11545357304 (K 11545283576 Z Z) Z))) (K 11745676215 (K 11744741879 (K 11545480184 (K 11545471992 Z Z) (K 11577904055 Z Z)) (K 11745397623 (K 11745118967 Z Z) Z)) (K 11979622903 (K 11746216935 (K 11745987543 Z Z) (K 11746495463 Z Z)) (K 11980278647 (K 11979999991 Z Z) Z)))))
noncomputable def t16 : CodeTree := (K 13592521541 (K 12752309175 (K 12081531863 (K 12080286199 (K 11981097959 (K 11980868567 Z Z) (K 12080015606 Z Z)) (K 12080941943 (K 12080663287 Z Z) (K 12081220535 Z Z))) (K 12416207607 (K 12281293816 (K 12081761255 Z Z) (K 12315167223 Z Z)) (K 12552178551 (K 12517149559 Z Z) Z))) (K 13391039480 (K 13055495160 (K 12853283799 (K 12785863607 Z Z) (K 13053045752 Z Z)) (K 13388590072 (K 13388311415 Z Z) Z)) (K 13589916631 (K 13422144375 (K 13391145847 Z Z) (K 13589637974 Z Z)) (K 13592472406 (K 13592366039 Z Z) Z)))) (K 14126787576 (K 14126508535 (K 13760269047 (K 13757688824 (K 13757369079 Z Z) (K 13760138232 Z Z)) (K 14126467575 (K 13791242999 Z Z) Z)) (K 14126680567 (K 14126582263 (K 14126574071 Z Z) (K 14126655991 Z Z)) (K 14126787064 (K 14126787063 Z Z) Z))) (K 14128392695 (K 14127737335 (K 14127458807 (K 14127220982 Z Z) (K 14127589750 Z Z)) (K 14128327159 (K 14128073207 Z Z) Z)) (K 14129236472 (K 14128826871 (K 14128613879 Z Z) (K 14129236471 Z Z)) (K 14129277431 (K 14129236984 Z Z) Z)))))
noncomputable def t17 : CodeTree := (K 15170071031 (K 14766901461 (K 14696892662 (K 14264084983 (K 14129367543 (K 14129342967 Z Z) (K 14193895927 Z Z)) (K 14498335223 (K 14495885815 Z Z) Z)) (K 14764001493 (K 14699661815 (K 14697212407 Z Z) (K 14699792630 Z Z)) (K 14766770646 (K 14764321238 Z Z) Z))) (K 15167949687 (K 15166974968 (K 14800325624 (K 14797876216 Z Z) (K 15166761943 Z Z)) (K 15167671031 (K 15167293943 Z Z) Z)) (K 15169882999 (K 15168539607 (K 15168228279 Z Z) (K 15168768999 Z Z)) (K 15170054647 (K 15169972983 Z Z) Z)))) (K 16544500678 (K 16041839543 (K 15537048439 (K 15335443191 (K 15301888759 Z Z) (K 15436385110 Z Z)) (K 16039390135 (K 15570602871 Z Z) Z)) (K 16543402710 (K 16042920887 (K 16041888678 Z Z) (K 16543025622 Z Z)) (K 16543959958 (K 16543681366 Z Z) Z))) (K 16546326998 (K 16545156055 (K 16544779223 (K 16544746455 Z Z) (K 16544861126 Z Z)) (K 16546253718 (K 16545786326 Z Z) Z)) (K 16978914279 (K 16679373687 (K 16676924279 Z Z) (K 16978635622 Z Z)) (K 16981470054 (K 16981363687 Z Z) Z)))))
noncomputable def t18 : CodeTree := (K 17753885142 (K 17686637047 (K 17485310455 (K 17384016375 (K 17079577335 (K 16982682470 Z Z) (K 17082026743 Z Z)) (K 17417570807 (K 17415121399 Z Z) (K 17451756023 Z Z))) (K 17684810679 (K 17684253431 (K 17683876343 Z Z) (K 17684532087 Z Z)) (K 17685351399 (K 17685122007 Z Z) Z))) (K 17751640951 (K 17687439863 (K 17687260023 (K 17687104439 Z Z) (K 17687358199 Z Z)) (K 17751362295 (K 17750985207 Z Z) Z)) (K 17752648663 (K 17752230871 (K 17751919543 Z Z) (K 17752460263 Z Z)) (K 17753745911 (K 17753115640 Z Z) Z)))) (K 18925071352 (K 18052656120 (K 17920887800 (K 17888102613 (K 17754540535 Z Z) (K 17918438392 Z Z)) (K 17922386936 (K 17920936935 Z Z) Z)) (K 18291616695 (K 18287537079 (K 18055105528 Z Z) (K 18289986487 Z Z)) (K 18457758712 (K 18455309304 Z Z) Z))) (K 19193727479 (K 19193555447 (K 19193400247 (K 18927520760 Z Z) (K 19193506808 Z Z)) (K 19193620983 (K 19193612791 Z Z) Z)) (K 19193940727 (K 19193825784 (K 19193825783 Z Z) (K 19193826296 Z Z)) (K 19194153463 (K 19193997558 Z Z) Z)))))
noncomputable def t19 : CodeTree := (K 19195956216 (K 19195071447 (K 19194710775 (K 19194481528 (K 19194203128 (K 19194202872 Z Z) (K 19194481527 Z Z)) (K 19194571190 (K 19194481656 Z Z) Z)) (K 19194760120 (K 19194726903 (K 19194718711 Z Z) (K 19194760119 Z Z)) (K 19194792952 (K 19194760184 Z Z) Z))) (K 19195489272 (K 19195300839 (K 19195071480 (K 19195071448 Z Z) (K 19195128311 Z Z)) (K 19195300856 (K 19195300840 Z Z) Z)) (K 19195694072 (K 19195579384 (K 19195546616 Z Z) (K 19195661287 Z Z)) (K 19195890680 (K 19195775992 Z Z) Z)))) (K 19197053879 (K 19196586488 (K 19196455895 (K 19196324856 (K 19196316664 Z Z) (K 19196406776 Z Z)) (K 19196586487 (K 19196496888 Z Z) Z)) (K 19196725751 (K 19196668407 (K 19196587000 Z Z) (K 19196676599 Z Z)) (K 19196750840 (K 19196742102 Z Z) Z))) (K 19197537272 (K 19197307639 (K 19197209463 (K 19197176791 Z Z) (K 19197283303 Z Z)) (K 19197512696 (K 19197389303 Z Z) Z)) (K 19197643768 (K 19197602743 (K 19197545464 Z Z) (K 19197635576 Z Z)) (K 19197758456 (K 19197750264 Z Z) Z)))))
noncomputable def t20 : CodeTree := (K 19766921975 (K 19631279063 (K 19497569207 (K 19496471415 (K 19495815671 (K 19465021943 Z Z) (K 19496192759 Z Z)) (K 19497061335 (K 19496750007 Z Z) (K 19497290727 Z Z))) (K 19630410487 (K 19498576375 (K 19497651110 Z Z) (K 19630033399 Z Z)) (K 19630967735 (K 19630689143 Z Z) Z))) (K 19763980534 (K 19632663382 (K 19631786935 (K 19631508455 Z Z) (K 19632614263 Z Z)) (K 19633490790 (K 19632794103 Z Z) Z)) (K 19765185463 (K 19764628215 (K 19764251127 Z Z) (K 19764906871 Z Z)) (K 19765726183 (K 19765496791 Z Z) Z)))) (K 20503104375 (K 20170902007 (K 19867830420 (K 19767150838 (K 19767011831 Z Z) (K 19767167189 Z Z)) (K 20099795447 (K 19965258744 Z Z) Z)) (K 20238232055 (K 20236143095 (K 20233693687 Z Z) (K 20238010871 Z Z)) (K 20405783287 (K 20368607991 Z Z) Z))) (K 21711342519 (K 21710408183 (K 20805913575 (K 20604357591 Z Z) (K 20839468007 Z Z)) (K 21711063927 (K 21710785271 Z Z) Z)) (K 21747960824 (K 21711883239 (K 21711653847 Z Z) (K 21713168887 Z Z)) (K 21911415800 (K 21813201912 Z Z) Z)))))
noncomputable def t21 : CodeTree := (K 22988237303 (K 22821841590 (K 22484290295 (K 22014528375 (K 21916347384 (K 21915732984 Z Z) (K 22012078967 Z Z)) (K 22481840887 (K 22016396151 Z Z) Z)) (K 22819834807 (K 22817065654 (K 22486158071 Z Z) (K 22817385399 Z Z)) (K 22821702583 (K 22819965622 Z Z) Z))) (K 22952667574 (K 22884493815 (K 22822578870 (K 22822554551 Z Z) (K 22855256567 Z Z)) (K 22888810999 (K 22886943223 Z Z) Z)) (K 22986410422 (K 22985853174 (K 22954682871 Z Z) (K 22986131830 Z Z)) (K 22986951142 (K 22986721750 Z Z) Z)))) (K 23220471989 (K 23219931574 (K 23219825078 (K 23219718582 (K 22989474295 Z Z) (K 23219759542 Z Z)) (K 23219906998 (K 23219833270 Z Z) Z)) (K 23220038135 (K 23220038070 (K 23219947958 Z Z) (K 23220038071 Z Z)) (K 23220422837 (K 23220038583 Z Z) Z))) (K 23221643702 (K 23221119414 (K 23220840757 (K 23220709814 Z Z) (K 23220988342 Z Z)) (K 23221578166 (K 23221324214 Z Z) Z)) (K 23222487478 (K 23222077878 (K 23221864886 Z Z) (K 23222151606 Z Z)) (K 23222487543 (K 23222487479 Z Z) Z)))))
noncomputable def t22 : CodeTree := (K 23521708213 (K 23224355767 (K 23223929270 (K 23222618550 (K 23222536630 (K 23222528438 Z Z) (K 23222593974 Z Z)) (K 23223372214 (K 23223151030 Z Z) (K 23223708053 Z Z))) (K 23224355254 (K 23223986614 (K 23223937462 Z Z) (K 23224002998 Z Z)) (K 23224355319 (K 23224355255 Z Z) Z))) (K 23225272759 (K 23224494518 (K 23224428982 (K 23224420790 Z Z) (K 23224461750 Z Z)) (K 23225272758 (K 23224969654 Z Z) Z)) (K 23225289142 (K 23225273271 (K 23225272823 Z Z) (K 23225280950 Z Z)) (K 23225321910 (K 23225305526 Z Z) Z)))) (K 23557147607 (K 23526484149 (K 23525992853 (K 23524477366 (K 23522027958 Z Z) (K 23524608181 Z Z)) (K 23526345142 (K 23526025364 Z Z) Z)) (K 23556279031 (K 23527377077 (K 23527360950 Z Z) (K 23555901943 Z Z)) (K 23556836279 (K 23556557687 Z Z) Z))) (K 23560882614 (K 23560588151 (K 23557737447 (K 23557376999 Z Z) (K 23558662647 Z Z)) (K 23560800759 (K 23560702711 Z Z) Z)) (K 23590390711 (K 23589833463 (K 23589456375 Z Z) (K 23590112119 Z Z)) (K 23590931431 (K 23590702039 Z Z) Z)))))
noncomputable def t23 : CodeTree := (K 25400798071 (K 23794428887 (K 23593454584 (K 23592840022 (K 23592217079 (K 23592037335 Z Z) (K 23592307158 Z Z)) (K 23593143255 (K 23592913862 Z Z) Z)) (K 23693577029 (K 23594437046 (K 23594346999 Z Z) (K 23692700502 Z Z)) (K 23792913400 (K 23790463992 Z Z) Z))) (K 24298097656 (K 24064199094 (K 23794854839 (K 23794781176 Z Z) (K 23795846136 Z Z)) (K 24296229880 (K 24293780472 Z Z) Z)) (K 24998423544 (K 24698883064 (K 24696433656 Z Z) (K 24700750840 Z Z)) (K 25002740728 (K 25000872952 Z Z) Z)))) (K 25939512150 (K 25402870759 (K 25402051447 (K 25401395703 (K 25401076728 Z Z) (K 25401772791 Z Z)) (K 25402641367 (K 25402330039 Z Z) Z)) (K 25603099383 (K 25406376374 (K 25404156407 Z Z) (K 25502435958 Z Z)) (K 25905957718 (K 25636653815 Z Z) Z))) (K 26040175447 (K 26039864118 (K 26038929782 (K 26006621143 Z Z) (K 26039306870 Z Z)) (K 26040175446 (K 26040150903 Z Z) Z)) (K 26041690486 (K 26040175575 (K 26040175479 Z Z) (K 26040404838 Z Z)) (K 26073729878 (K 26043910453 Z Z) Z)))))
noncomputable def t24 : CodeTree := (K 27416791927 (K 26479135607 (K 26476612454 (K 26475137398 (K 26376604535 (K 26374155127 Z Z) (K 26378472311 Z Z)) (K 26476071734 (K 26475514486 Z Z) (K 26476383062 Z Z))) (K 26477898102 (K 26476890999 (K 26476858231 Z Z) (K 26477267831 Z Z)) (K 26478914358 (K 26478488406 Z Z) Z))) (K 26980584311 (K 26743253751 (K 26614335797 (K 26480118069 Z Z) (K 26644745062 Z Z)) (K 26747570935 (K 26745703159 Z Z) Z)) (K 27246569975 (K 27014138743 (K 27011689335 Z Z) (K 27016006519 Z Z)) (K 27250887159 (K 27249019383 Z Z) Z)))) (K 27649272182 (K 27551509463 (K 27549813687 (K 27549256439 (K 27548879351 Z Z) (K 27549535095 Z Z)) (K 27550354407 (K 27550125015 Z Z) Z)) (K 27554720503 (K 27552656311 (K 27551640055 Z Z) (K 27553860022 Z Z)) (K 27649223543 (K 27554843127 Z Z) Z))) (K 27649714293 (K 27649542519 (K 27649444214 (K 27649329526 Z Z) (K 27649542518 Z Z)) (K 27649543031 (K 27649542647 Z Z) Z)) (K 27649919735 (K 27649919606 (K 27649870198 Z Z) (K 27649919607 Z Z)) (K 27650026359 (K 27649919863 Z Z) Z)))))
noncomputable def t25 : CodeTree := (K 27651672951 (K 27651017591 (K 27650788182 (K 27650476855 (K 27650435446 (K 27650287925 Z Z) (K 27650476854 Z Z)) (K 27650476983 (K 27650476919 Z Z) Z)) (K 27650845046 (K 27650788215 (K 27650788183 Z Z) (K 27650788311 Z Z)) (K 27651017575 (K 27651017574 Z Z) Z))) (K 27651378022 (K 27651206007 (K 27651050359 (K 27651017703 Z Z) (K 27651197815 Z Z)) (K 27651296119 (K 27651263351 Z Z) Z)) (K 27651492727 (K 27651410807 (K 27651402615 Z Z) (K 27651484535 Z Z)) (K 27651607415 (K 27651599223 Z Z) Z)))) (K 27652442486 (K 27652172630 (K 27652041591 (K 27651673080 (K 27651672952 Z Z) (K 27651779447 Z Z)) (K 27652164471 (K 27652123511 Z Z) Z)) (K 27652303351 (K 27652303222 (K 27652213623 Z Z) (K 27652303223 Z Z)) (K 27652393334 (K 27652303735 Z Z) Z))) (K 27653097846 (K 27652893526 (K 27652467575 (K 27652458837 Z Z) (K 27652770614 Z Z)) (K 27653024374 (K 27653000038 Z Z) Z)) (K 27653262199 (K 27653188471 (K 27653106038 Z Z) (K 27653229431 Z Z)) (K 27653319478 (K 27653311351 Z Z) Z)))))
noncomputable def t26 : CodeTree := (K 27818249014 (K 27654663031 (K 27654441334 (K 27654179703 (K 27653540727 (K 27653475191 Z Z) (K 27653794166 Z Z)) (K 27654343286 (K 27654204279 Z Z) (K 27654425398 Z Z))) (K 27654523318 (K 27654523190 (K 27654523189 Z Z) (K 27654523254 Z Z)) (K 27654596917 (K 27654523702 Z Z) Z))) (K 27655506294 (K 27655375735 (K 27654884215 (K 27654785911 Z Z) (K 27654957943 Z Z)) (K 27655490423 (K 27655383670 Z Z) Z)) (K 27788740917 (K 27684031286 (K 27655580535 Z Z) (K 27786520950 Z Z)) (K 27817691766 (K 27817314678 Z Z) Z)))) (K 27952466742 (K 27820542757 (K 27819494263 (K 27818789734 (K 27818560342 Z Z) (K 27819068262 Z Z)) (K 27820075382 (K 27819944790 Z Z) Z)) (K 27951261813 (K 27822295349 (K 27821001574 Z Z) (K 27823270262 Z Z)) (K 27951909494 (K 27951532406 Z Z) Z))) (K 27954448468 (K 27954203254 (K 27953007462 (K 27952778070 Z Z) (K 27953793911 Z Z)) (K 27954432117 (K 27954293110 Z Z) Z)) (K 27957373558 (K 27956513077 (K 27956415029 Z Z) (K 27956586548 Z Z)) (K 28051876856 (K 28051598199 Z Z) Z)))))
noncomputable def t27 : CodeTree := (K 29428304631 (K 28624751608 (K 28058258295 (K 28056194040 (K 28054432743 (K 28054432631 Z Z) (K 28054481766 Z Z)) (K 28058233848 (K 28056300407 Z Z) Z)) (K 28358183415 (K 28353866231 (K 28086995798 Z Z) (K 28356315639 Z Z)) (K 28622302200 (K 28360247670 Z Z) Z))) (K 29327919991 (K 28930673527 (K 28628683639 (K 28626619384 Z Z) (K 28762900854 Z Z)) (K 29327641335 (K 29327264247 Z Z) Z)) (K 29330024951 (K 29328509911 (K 29328198583 Z Z) (K 29328739303 Z Z)) (K 29427927543 (K 29332244918 Z Z) Z)))) (K 29564275704 (K 29430688247 (K 29429402599 (K 29428861879 (K 29428583287 Z Z) (K 29429173207 Z Z)) (K 29430557526 (K 29430508407 Z Z) Z)) (K 29432908214 (K 29431647095 (K 29431384934 Z Z) (K 29431925752 Z Z)) (K 29561826296 (K 29434088311 Z Z) Z))) (K 30036887990 (K 29568617464 (K 29566249911 (K 29566143480 Z Z) (K 29568207735 Z Z)) (K 30003333558 (K 29803088759 Z Z) Z)) (K 30306405239 (K 30302473208 (K 30300023800 Z Z) (K 30304340984 Z Z)) (K 30604463096 (K 30602013688 Z Z) Z)))))
noncomputable def t28 : CodeTree := (K 31777958647 (K 31178819958 (K 31039785943 (K 31038540279 (K 31037901559 (K 30608395127 Z Z) (K 31038221304 Z Z)) (K 31039196023 (K 31038917367 Z Z) (K 31039474615 Z Z))) (K 31172438519 (K 31041300983 (K 31040015335 Z Z) (K 31043520950 Z Z)) (K 31176755703 (K 31174887927 Z Z) Z))) (K 31514364021 (K 31507982582 (K 31307631479 (K 31274076790 Z Z) (K 31341185911 Z Z)) (K 31512299766 (K 31510431990 Z Z) Z)) (K 31776737526 (K 31677319894 (K 31643765462 Z Z) (K 31744429015 Z Z)) (K 31777671862 (K 31777393270 Z Z) Z)))) (K 32247974630 (K 31781718197 (K 31777983447 (K 31777983191 (K 31777983190 Z Z) (K 31777983223 Z Z)) (K 31779498230 (K 31778212582 Z Z) Z)) (K 32247155318 (K 31811537622 (K 31782406774 Z Z) (K 32246499574 Z Z)) (K 32247745238 (K 32247433910 Z Z) Z))) (K 32251480245 (K 32249260278 (K 32248253175 (K 32248220407 Z Z) (K 32248630007 Z Z)) (K 32250497783 (K 32249850582 Z Z) Z)) (K 32617728759 (K 32252562038 (K 32252275318 Z Z) (K 32385697973 Z Z)) (K 32716261879 (K 32621660790 Z Z) Z)))))
noncomputable def t29 : CodeTree := (K 32957205367 (K 32852429559 (K 32850209014 (K 32717736935 (K 32717196215 (K 32716917623 Z Z) (K 32717507543 Z Z)) (K 32721242550 (K 32719022583 Z Z) Z)) (K 32851413943 (K 32850856695 (K 32850479607 Z Z) (K 32851135351 Z Z)) (K 32851954663 (K 32851725271 Z Z) Z))) (K 32855460278 (K 32853379318 (K 32853150455 (K 32852610040 Z Z) (K 32853240311 Z Z)) (K 32855362230 (K 32853395669 Z Z) Z)) (K 32953273336 (K 32856542071 (K 32855533749 Z Z) (K 32950823928 Z Z)) (K 32955141112 (K 32953404391 Z Z) Z)))) (K 33453926646 (K 33252813303 (K 33087490807 (K 33055804151 (K 32958442488 Z Z) (K 33085041399 Z Z)) (K 33091422838 (K 33089358583 Z Z) Z)) (K 33453795574 (K 33257130487 (K 33255262711 Z Z) (K 33259194742 Z Z)) (K 33453861110 (K 33453820150 Z Z) Z))) (K 33454140151 (K 33454139638 (K 33454008566 (K 33453934838 Z Z) (K 33454033142 Z Z)) (K 33454139895 (K 33454139639 Z Z) Z)) (K 33455089910 (K 33454811382 (K 33454622966 Z Z) (K 33454942325 Z Z)) (K 33455679734 (K 33455425782 Z Z) Z)))))
noncomputable def t30 : CodeTree := (K 33459374326 (K 33458030838 (K 33456638198 (K 33456589047 (K 33456179446 (K 33455966454 Z Z) (K 33456589046 Z Z)) (K 33456589559 (K 33456589303 Z Z) (K 33456630006 Z Z))) (K 33457252598 (K 33456720118 (K 33456695542 Z Z) (K 33456728310 Z Z)) (K 33457809621 (K 33457473782 Z Z) Z))) (K 33458457335 (K 33458456822 (K 33458088182 (K 33458039030 Z Z) (K 33458104566 Z Z)) (K 33458457079 (K 33458456823 Z Z) Z)) (K 33458596086 (K 33458530550 (K 33458522358 Z Z) (K 33458563318 Z Z)) (K 33459071222 (K 33458604278 Z Z) Z)))) (K 33460562037 (K 33460496630 (K 33459972342 (K 33459521782 (K 33459382518 Z Z) (K 33459529974 Z Z)) (K 33460234357 (K 33460127861 Z Z) Z)) (K 33460521334 (K 33460521078 (K 33460521077 Z Z) (K 33460521206 Z Z)) (K 33460553845 (K 33460521590 Z Z) Z))) (K 33461790966 (K 33460955382 (K 33460602997 (K 33460594805 Z Z) (K 33460930806 Z Z)) (K 33461758198 (K 33461348598 Z Z) Z)) (K 33624361206 (K 33592674550 (K 33495492854 Z Z) (K 33621911798 Z Z)) (K 33628293237 (K 33626228982 Z Z) Z)))))
noncomputable def t31 : CodeTree := (K 34938333430 (K 34532199159 (K 34095638774 (K 33893894838 (K 33760447480 (K 33758579704 Z Z) (K 33762511735 Z Z)) (K 34094123254 (K 33961126101 Z Z) Z)) (K 34498644727 (K 34166581494 (K 34098055285 Z Z) (K 34200135926 Z Z)) (K 34530331383 (K 34527881975 Z Z) Z))) (K 34931510135 (K 34834189047 (K 34565532342 (K 34534263414 Z Z) (K 34601372278 Z Z)) (K 34931231479 (K 34930854391 Z Z) Z)) (K 34933615095 (K 34932100055 (K 34931788727 Z Z) (K 34932329447 Z Z)) (K 34935835062 (K 34933770710 Z Z) Z)))) (K 35065449207 (K 35065071862 (K 35064858870 (K 35064768758 (K 35064752887 Z Z) (K 35064801526 Z Z)) (K 35064973558 (K 35064867062 Z Z) Z)) (K 35065153782 (K 35065072119 (K 35065071863 Z Z) (K 35065072375 Z Z)) (K 35065399542 (K 35065187063 Z Z) Z))) (K 35065972982 (K 35065727863 (K 35065727607 (K 35065727606 Z Z) (K 35065727735 Z Z)) (K 35065964790 (K 35065817269 Z Z) Z)) (K 35066006455 (K 35066006199 (K 35066006198 Z Z) (K 35066006263 Z Z)) (K 35066317526 (K 35066039031 Z Z) Z)))))
noncomputable def t32 : CodeTree := (K 35067971830 (K 35067136759 (K 35066735351 (K 35066546918 (K 35066317783 (K 35066317559 Z Z) (K 35066374390 Z Z)) (K 35066546935 (K 35066546919 Z Z) (K 35066547175 Z Z))) (K 35066940151 (K 35066825463 (K 35066792695 Z Z) (K 35066907366 Z Z)) (K 35067087607 (K 35067022071 Z Z) Z))) (K 35067792119 (K 35067652855 (K 35067562743 (K 35067202295 Z Z) (K 35067570935 Z Z)) (K 35067742967 (K 35067701974 Z Z) Z)) (K 35067833079 (K 35067832567 (K 35067832566 Z Z) (K 35067832823 Z Z)) (K 35067922678 (K 35067914486 Z Z) Z)))) (K 35068889847 (K 35068529382 (K 35068299958 (K 35067988181 (K 35067980022 Z Z) (K 35067996919 Z Z)) (K 35068455542 (K 35068422870 Z Z) Z)) (K 35068791543 (K 35068758775 (K 35068635382 Z Z) (K 35068783351 Z Z)) (K 35068881655 (K 35068848822 Z Z) Z))) (K 35069307126 (K 35069070072 (K 35069004535 (K 35068996343 Z Z) (K 35069070071 Z Z)) (K 35069209335 (K 35069070328 Z Z) Z)) (K 35069758070 (K 35069692663 (K 35069323510 Z Z) (K 35069733623 Z Z)) (K 35069962486 (K 35069954742 Z Z) Z)))))
noncomputable def t33 : CodeTree := (K 35072428791 (K 35070823030 (K 35070126261 (K 35070052598 (K 35070052533 (K 35069995254 Z Z) (K 35070052534 Z Z)) (K 35070053046 (K 35070052790 Z Z) Z)) (K 35070372599 (K 35070192375 (K 35070143223 Z Z) (K 35070315255 Z Z)) (K 35070487287 (K 35070413559 Z Z) Z))) (K 35071305974 (K 35071035638 (K 35070978678 (K 35070847606 Z Z) (K 35071011446 Z Z)) (K 35071232759 (K 35071134326 Z Z) Z)) (K 35071781623 (K 35071568631 (K 35071372023 Z Z) (K 35071601399 Z Z)) (K 35071994102 (K 35071855351 Z Z) Z)))) (K 35268151990 (K 35235604726 (K 35072846583 (K 35072551158 (K 35072502006 Z Z) (K 35072625399 Z Z)) (K 35100101350 (K 35072912119 Z Z) Z)) (K 35267332790 (K 35266398454 (K 35237824693 Z Z) (K 35267054198 Z Z)) (K 35267873510 (K 35267644118 Z Z) Z))) (K 35333507318 (K 35270470391 (K 35269159158 (K 35268233893 Z Z) (K 35269314773 Z Z)) (K 35271518902 (K 35271379125 Z Z) Z)) (K 35334982374 (K 35334441654 (K 35334163062 Z Z) (K 35334752982 Z Z)) (K 35336088182 (K 35335260854 Z Z) Z)))))
noncomputable def t34 : CodeTree := (K 36076685493 (K 35406752374 (K 35402746872 (K 35338487989 (K 35336964709 (K 35336268022 Z Z) (K 35337612023 Z Z)) (K 35399977719 (K 35339668086 Z Z) (K 35400297464 Z Z))) (K 35404753847 (K 35404614648 (K 35402877687 Z Z) (K 35404753655 Z Z)) (K 35406678903 (K 35404778166 Z Z) Z))) (K 35811141878 (K 35442043126 (K 35408456696 (K 35407948535 Z Z) (K 35408489207 Z Z)) (K 35643370231 (K 35502525142 Z Z) Z)) (K 36012075254 (K 35942557942 (K 35941484790 Z Z) (K 36009576886 Z Z)) (K 36074465526 (K 36072450229 Z Z) Z)))) (K 36112738550 (K 36106193077 (K 36076686006 (K 36076685558 (K 36076685494 Z Z) (K 36076685750 Z Z)) (K 36105914485 (K 36076759221 Z Z) Z)) (K 36109256950 (K 36106733797 (K 36106504405 Z Z) (K 36108019958 Z Z)) (K 36110239925 (K 36110182646 Z Z) Z))) (K 36545465079 (K 36381567735 (K 36143794357 (K 36113131766 Z Z) (K 36177348789 Z Z)) (K 36543597303 (K 36541147895 Z Z) Z)) (K 36713237496 (K 36708920312 (K 36547529334 Z Z) (K 36711369720 Z Z)) (K 36717112055 (K 36715301751 Z Z) Z)))))
noncomputable def t35 : CodeTree := (K 38185315320 (K 37782448631 (K 37352835189 (K 37214685430 (K 37084400503 (K 36916668533 Z Z) (K 37212236022 Z Z)) (K 37218617461 (K 37216553206 Z Z) Z)) (K 37652761592 (K 37648444408 (K 37555972855 Z Z) (K 37650893816 Z Z)) (K 37656636151 (K 37654825847 Z Z) Z))) (K 37789084022 (K 37786978807 (K 37785111031 (K 37782661623 Z Z) (K 37785160183 Z Z)) (K 37789043062 (K 37787052535 Z Z) Z)) (K 38118099447 (K 37790902518 (K 37790853366 Z Z) (K 38084438519 Z Z)) (K 38151760375 (K 38118205943 Z Z) Z)))) (K 38964455670 (K 38930901238 (K 38891522518 (K 38521834359 (K 38286674679 Z Z) (K 38857968599 Z Z)) (K 38929500534 (K 38925052407 Z Z) Z)) (K 38961383927 (K 38958606839 (K 38957066743 Z Z) (K 38959516151 Z Z)) (K 38963448182 (K 38963054966 Z Z) Z))) (K 39332260214 (K 39328614903 (K 38966184439 (K 38965258486 Z Z) (K 39328205303 Z Z)) (K 39330482679 (K 39329835478 Z Z) Z)) (K 39359719927 (K 39333669110 (K 39332546934 Z Z) (K 39334357238 Z Z)) (K 39362169335 (K 39361759735 Z Z) Z)))))
noncomputable def t36 : CodeTree := (K 39800245240 (K 39535683830 (K 39466764662 (K 39367223542 (K 39365814646 (K 39364037111 Z Z) (K 39366101366 Z Z)) (K 39368935927 (K 39367911670 Z Z) (K 39462832631 Z Z))) (K 39500319094 (K 39496387063 (K 39493937655 Z Z) (K 39498254839 Z Z)) (K 39502129398 (K 39501588726 Z Z) Z))) (K 39597681143 (K 39595854775 (K 39595297527 (K 39594920439 Z Z) (K 39595576183 Z Z)) (K 39596395495 (K 39596166103 Z Z) Z)) (K 39768755063 (K 39602399478 (K 39599901110 Z Z) (K 39764823032 Z Z)) (K 39798377464 (K 39795928056 Z Z) Z)))) (K 40066943222 (K 39932594679 (K 39900908023 (K 39804119799 (K 39802309495 Z Z) (K 39805225976 Z Z)) (K 39930145271 (K 39904782582 Z Z) Z)) (K 40064043254 (K 39936526710 (K 39934462455 Z Z) (K 39938337014 Z Z)) (K 40066812407 (K 40064362999 Z Z) Z))) (K 40106109174 (K 40070817909 (K 40068819190 (K 40068680183 Z Z) (K 40070744438 Z Z)) (K 40072554742 (K 40072014070 Z Z) Z)) (K 40272071543 (K 40268139512 (K 40265690104 Z Z) (K 40270007288 Z Z)) (K 40504887799 (K 40273881847 Z Z) Z)))))
noncomputable def t37 : CodeTree := (K 40937474294 (K 40836221431 (K 40672659959 (K 40540506486 (K 40536574455 (K 40534125047 Z Z) (K 40538442231 Z Z)) (K 40574060918 (K 40542316790 Z Z) Z)) (K 40706214391 (K 40701897207 (K 40676534518 Z Z) (K 40704346615 Z Z)) (K 40710088950 (K 40708278646 Z Z) Z))) (K 40839195127 (K 40837368759 (K 40836811511 (K 40836434423 Z Z) (K 40837090167 Z Z)) (K 40837909479 (K 40837680087 Z Z) Z)) (K 40843913462 (K 40839350742 (K 40839285239 Z Z) (K 40841415094 Z Z)) (K 40870922678 (K 40843954422 Z Z) Z)))) (K 41175329238 (K 40942217654 (K 40938572262 (K 40938031542 (K 40937752950 Z Z) (K 40938342870 Z Z)) (K 40938932645 (K 40938850742 Z Z) Z)) (K 41172945399 (K 41171659255 (K 41107785941 Z Z) (K 41172093174 Z Z)) (K 41174108663 (K 41173699063 Z Z) Z))) (K 41178474999 (K 41177049591 (K 41175976440 (K 41175976439 Z Z) (K 41175976952 Z Z)) (K 41178040694 (K 41177753974 Z Z) Z)) (K 41179851255 (K 41179850998 (K 41179162870 Z Z) (K 41179850999 Z Z)) (K 41181260279 (K 41179851511 Z Z) Z)))))
noncomputable def t38 : CodeTree := (K 41341929975 (K 41339463926 (K 41339218423 (K 41310333431 (K 41276746231 (K 41247009014 Z Z) (K 41280579830 Z Z)) (K 41339111927 (K 41314068726 Z Z) (K 41339152887 Z Z))) (K 41339431415 (K 41339324919 (K 41339300343 Z Z) (K 41339423223 Z Z)) (K 41339431928 (K 41339431416 Z Z) Z))) (K 41340971511 (K 41340234102 (K 41339865334 (K 41339562487 Z Z) (K 41340103159 Z Z)) (K 41340717559 (K 41340381687 Z Z) Z)) (K 41341880823 (K 41341471223 (K 41341258231 Z Z) (K 41341831671 Z Z)) (K 41341881336 (K 41341880824 Z Z) Z)))) (K 41344362999 (K 41343748599 (K 41343101398 (K 41342011895 (K 41341987319 Z Z) (K 41342765559 Z Z)) (K 41343396343 (K 41343379959 Z Z) Z)) (K 41343855095 (K 41343749112 (K 41343748600 Z Z) (K 41343822327 Z Z)) (K 41343912374 (K 41343887863 Z Z) Z))) (K 41345788407 (K 41345419638 (K 41344821751 (K 41344813559 Z Z) (K 41345264119 Z Z)) (K 41345771894 (K 41345526134 Z Z) Z)) (K 41345813367 (K 41345812855 (K 41345812854 Z Z) (K 41345812983 Z Z)) (K 41345886582 (K 41345853814 Z Z) Z)))))
noncomputable def t39 : CodeTree := (K 41748466038 (K 41347688694 (K 41347082743 (K 41346935030 (K 41346640375 (K 41346247159 Z Z) (K 41346820342 Z Z)) (K 41347049975 (K 41347041526 Z Z) Z)) (K 41347623415 (K 41347623158 (K 41347590647 Z Z) (K 41347623159 Z Z)) (K 41347672310 (K 41347623671 Z Z) Z))) (K 41349097975 (K 41349032952 (K 41349032439 (K 41348729335 Z Z) (K 41349032440 Z Z)) (K 41349081591 (K 41349057015 Z Z) Z)) (K 41742084599 (K 41617590775 (K 41483373047 Z Z) (K 41651145207 Z Z)) (K 41746401783 (K 41744534007 Z Z) Z)))) (K 42482731767 (K 41951603447 (K 41945861112 (K 41783830774 (K 41750276342 Z Z) (K 41943411704 Z Z)) (K 41949793143 (K 41947728888 Z Z) Z)) (K 42322233847 (K 42016974965 (K 41983347062 Z Z) (K 42117565303 Z Z)) (K 42480282359 (K 42355788279 Z Z) Z))) (K 42551707894 (K 42547390710 (K 42486663798 (K 42484599543 Z Z) (K 42547177718 Z Z)) (K 42549889270 (K 42549840118 Z Z) Z)) (K 42648054263 (K 42553772149 (K 42551781622 Z Z) (K 42553813109 Z Z)) (K 42652371447 (K 42650503671 Z Z) Z)))))
noncomputable def t40 : CodeTree := (K 42817382646 (K 42815719927 (K 42815506935 (K 42815490294 (K 42815465718 (K 42656246006 Z Z) (K 42815473910 Z Z)) (K 42815506678 (K 42815498486 Z Z) (K 42815506679 Z Z))) (K 42815613431 (K 42815547895 (K 42815507191 Z Z) (K 42815580406 Z Z)) (K 42815695351 (K 42815662326 Z Z) Z))) (K 42816612469 (K 42816260342 (K 42815826424 (K 42815826423 Z Z) (K 42815826936 Z Z)) (K 42816498167 (K 42816350454 Z Z) Z)) (K 42817087734 (K 42816776695 (K 42816629110 Z Z) (K 42816792822 Z Z)) (K 42817366519 (K 42817112567 Z Z) Z)))) (K 42818406903 (K 42818275832 (K 42817890550 (K 42817653239 (K 42817628406 Z Z) (K 42817866231 Z Z)) (K 42818275831 (K 42818160886 Z Z) Z)) (K 42818382327 (K 42818324983 (K 42818276344 Z Z) (K 42818341110 Z Z)) (K 42818406647 (K 42818406646 Z Z) Z))) (K 42819496406 (K 42818439397 (K 42818423030 (K 42818407159 Z Z) (K 42818431222 Z Z)) (K 42819160567 (K 42819127542 Z Z) Z)) (K 42819815670 (K 42819774967 (K 42819512533 Z Z) (K 42819791351 Z Z)) (K 42820012278 (K 42819823862 Z Z) Z)))))
noncomputable def t41 : CodeTree := (K 42822183415 (K 42820700406 (K 42820282615 (K 42820217335 (K 42820144120 (K 42820143608 Z Z) (K 42820176118 Z Z)) (K 42820282614 (K 42820250103 Z Z) Z)) (K 42820307190 (K 42820283127 (K 42820282871 Z Z) (K 42820298998 Z Z)) (K 42820675830 (K 42820315317 Z Z) Z))) (K 42821626102 (K 42821216759 (K 42820798710 (K 42820758007 Z Z) (K 42821208567 Z Z)) (K 42821257462 (K 42821249270 Z Z) Z)) (K 42821921142 (K 42821814646 (K 42821659127 Z Z) (K 42821822581 Z Z)) (K 42822084725 (K 42821937269 Z Z) Z)))) (K 42822617591 (K 42822265078 (K 42822208375 (K 42822207863 (K 42822207862 Z Z) (K 42822207991 Z Z)) (K 42822256757 (K 42822248822 Z Z) Z)) (K 42822281590 (K 42822281334 (K 42822281333 Z Z) (K 42822281462 Z Z)) (K 42822297717 (K 42822281846 Z Z) Z))) (K 42823330038 (K 42823035383 (K 42822658294 (K 42822642167 Z Z) (K 42822666486 Z Z)) (K 42823215350 (K 42823108854 Z Z) Z)) (K 42823477751 (K 42823477494 (K 42823444983 Z Z) (K 42823477495 Z Z)) (K 42823485686 (K 42823478007 Z Z) Z)))))
noncomputable def t42 : CodeTree := (K 43322378710 (K 42824616182 (K 42824067318 (K 42824018166 (K 42823854326 (K 42823846134 Z Z) (K 42823985655 Z Z)) (K 42824018423 (K 42824018167 Z Z) (K 42824018679 Z Z))) (K 42824337654 (K 42824149238 (K 42824083702 Z Z) (K 42824329462 Z Z)) (K 42824509686 (K 42824501494 Z Z) Z))) (K 42858522870 (K 42825427447 (K 42825124343 (K 42824624374 Z Z) (K 42825156854 Z Z)) (K 42850945750 (K 42825492726 Z Z) Z)) (K 43058211062 (K 42923878646 (K 42884499669 Z Z) (K 42992838902 Z Z)) (K 43161454838 (K 43127900663 Z Z) Z)))) (K 43395934454 (K 43387816662 (K 43386570998 (K 43329227255 (K 43328866807 Z Z) (K 43386358006 Z Z)) (K 43387505334 (K 43387226742 Z Z) Z)) (K 43389487317 (K 43389331702 (K 43388046054 Z Z) (K 43389421814 Z Z)) (K 43395853047 (K 43391551669 Z Z) Z))) (K 43487889525 (K 43395975927 (K 43395975415 (K 43395975414 Z Z) (K 43395975671 Z Z)) (K 43421059253 (K 43396335862 Z Z) Z)) (K 43488987317 (K 43488479445 (K 43488168117 Z Z) (K 43488708837 Z Z)) (K 43490150613 (K 43489069220 Z Z) Z)))))
noncomputable def t43 : CodeTree := (K 43761805429 (K 43662879479 (K 43657021686 (K 43595737591 (K 43496638710 (K 43496540406 Z Z) (K 43530193142 Z Z)) (K 43655121142 (K 43595770102 Z Z) Z)) (K 43662878966 (K 43659143414 (K 43659004407 Z Z) (K 43660945525 Z Z)) (K 43662879223 (K 43662878967 Z Z) Z))) (K 43755350519 (K 43696482550 (K 43663485174 (K 43663198454 Z Z) (K 43664910582 Z Z)) (K 43755030774 (K 43730053366 Z Z) Z)) (K 43759806710 (K 43757930742 (K 43757799927 Z Z) (K 43759667703 Z Z)) (K 43761731958 (K 43759831221 Z Z) Z)))) (K 43822328824 (K 43765573878 (K 43764951543 (K 43763509751 (K 43763001590 Z Z) (K 43763542262 Z Z)) (K 43765557751 (K 43765016822 Z Z) Z)) (K 43822205944 (K 43822140408 (K 43822091256 Z Z) (K 43822181368 Z Z)) (K 43822287864 (K 43822246904 Z Z) Z))) (K 43822459897 (K 43822410744 (K 43822353400 (K 43822337016 Z Z) (K 43822386168 Z Z)) (K 43822459896 (K 43822435320 Z Z) Z)) (K 43822508536 (K 43822500343 (K 43822467575 Z Z) (K 43822508535 Z Z)) (K 43822516727 (K 43822509048 Z Z) Z)))))
noncomputable def t44 : CodeTree := (K 43822754295 (K 43822655991 (K 43822574071 (K 43822557687 (K 43822541816 (K 43822533367 Z Z) (K 43822549495 Z Z)) (K 43822565880 (K 43822565879 Z Z) (K 43822566392 Z Z))) (K 43822623223 (K 43822606839 (K 43822598647 Z Z) (K 43822615544 Z Z)) (K 43822640120 (K 43822631415 Z Z) Z))) (K 43822697464 (K 43822680568 (K 43822672888 (K 43822664183 Z Z) (K 43822680567 Z Z)) (K 43822688759 (K 43822681080 Z Z) Z)) (K 43822729719 (K 43822713848 (K 43822705143 Z Z) (K 43822721527 Z Z)) (K 43822746359 (K 43822738424 Z Z) Z)))) (K 43822869496 (K 43822779385 (K 43822778872 (K 43822770679 (K 43822763000 Z Z) (K 43822778871 Z Z)) (K 43822779384 (K 43822778873 Z Z) Z)) (K 43822820344 (K 43822795768 (K 43822787063 Z Z) (K 43822803190 Z Z)) (K 43822852599 (K 43822828279 Z Z) Z))) (K 43822950903 (K 43822934262 (K 43822910199 (K 43822893815 Z Z) (K 43822926840 Z Z)) (K 43822950647 (K 43822950646 Z Z) Z)) (K 43822975992 (K 43822959095 (K 43822951159 Z Z) (K 43822967543 Z Z)) (K 43823024631 (K 43823016952 Z Z) Z)))))
noncomputable def t45 : CodeTree := (K 43823311735 (K 43823155960 (K 43823106551 (K 43823082231 (K 43823066104 (K 43823049463 Z Z) (K 43823073526 Z Z)) (K 43823098615 (K 43823090680 Z Z) Z)) (K 43823122935 (K 43823107064 (K 43823106552 Z Z) (K 43823114743 Z Z)) (K 43823155959 (K 43823131640 Z Z) Z))) (K 43823221752 (K 43823164408 (K 43823156216 (K 43823155961 Z Z) (K 43823156217 Z Z)) (K 43823188984 (K 43823180792 Z Z) Z)) (K 43823278583 (K 43823238136 (K 43823229431 Z Z) (K 43823262583 Z Z)) (K 43823295223 (K 43823287159 Z Z) Z)))) (K 43823434745 (K 43823393527 (K 43823369208 (K 43823336440 (K 43823328248 Z Z) (K 43823352695 Z Z)) (K 43823385592 (K 43823377271 Z Z) Z)) (K 43823434616 (K 43823410168 (K 43823401976 Z Z) (K 43823434615 Z Z)) (K 43823434744 (K 43823434617 Z Z) Z))) (K 43823524278 (K 43823483896 (K 43823459320 (K 43823442936 Z Z) (K 43823466999 Z Z)) (K 43823516086 (K 43823492088 Z Z) Z)) (K 43823548919 (K 43823524343 (K 43823524279 Z Z) (K 43823524791 Z Z)) (K 43823565559 (K 43823557559 Z Z) Z)))))
noncomputable def t46 : CodeTree := (K 43823827960 (K 43823705080 (K 43823655928 (K 43823623160 (K 43823598584 (K 43823582200 Z Z) (K 43823614455 Z Z)) (K 43823639544 (K 43823631287 Z Z) (K 43823647671 Z Z))) (K 43823672312 (K 43823671799 (K 43823663863 Z Z) (K 43823671800 Z Z)) (K 43823696375 (K 43823679991 Z Z) Z))) (K 43823754232 (K 43823713272 (K 43823713208 (K 43823713207 Z Z) (K 43823713209 Z Z)) (K 43823746040 (K 43823713273 Z Z) Z)) (K 43823794935 (K 43823778808 (K 43823761911 Z Z) (K 43823786935 Z Z)) (K 43823819768 (K 43823802871 Z Z) Z)))) (K 43823983351 (K 43823918055 (K 43823876983 (K 43823860471 (K 43823852023 Z Z) (K 43823868903 Z Z)) (K 43823909880 (K 43823893431 Z Z) Z)) (K 43823959032 (K 43823942583 (K 43823934456 Z Z) (K 43823950775 Z Z)) (K 43823975416 (K 43823967191 Z Z) Z))) (K 43824024569 (K 43824024536 (K 43823999992 (K 43823991800 Z Z) (K 43824024535 Z Z)) (K 43824024568 (K 43824024537 Z Z) Z)) (K 43824056823 (K 43824040406 (K 43824032760 Z Z) (K 43824048631 Z Z)) (K 43824081400 (K 43824081399 Z Z) Z)))))
noncomputable def t47 : CodeTree := (K 43824351735 (K 43824229368 (K 43824163832 (K 43824131064 (K 43824106488 (K 43824089591 Z Z) (K 43824114647 Z Z)) (K 43824146935 (K 43824138999 Z Z) Z)) (K 43824204792 (K 43824180216 (K 43824172024 Z Z) (K 43824196583 Z Z)) (K 43824221047 (K 43824212855 Z Z) Z))) (K 43824253945 (K 43824253928 (K 43824245752 (K 43824237560 Z Z) (K 43824253927 Z Z)) (K 43824253944 (K 43824253929 Z Z) Z)) (K 43824319480 (K 43824294904 (K 43824286712 Z Z) (K 43824302583 Z Z)) (K 43824344039 (K 43824335864 Z Z) Z)))) (K 43824491512 (K 43824425976 (K 43824401400 (K 43824376695 (K 43824360440 Z Z) (K 43824393208 Z Z)) (K 43824417784 (K 43824409592 Z Z) Z)) (K 43824466807 (K 43824442360 (K 43824434168 Z Z) (K 43824442361 Z Z)) (K 43824483320 (K 43824475128 Z Z) Z))) (K 43824565223 (K 43824540599 (K 43824532472 (K 43824499704 Z Z) (K 43824532473 Z Z)) (K 43824556983 (K 43824548343 Z Z) Z)) (K 43824622584 (K 43824614376 (K 43824614375 Z Z) (K 43824614392 Z Z)) (K 43824638968 (K 43824630776 Z Z) Z)))))
noncomputable def t48 : CodeTree := (K 43825015800 (K 43824835576 (K 43824729081 (K 43824704487 (K 43824671736 (K 43824647161 Z Z) (K 43824696312 Z Z)) (K 43824720888 (K 43824712696 Z Z) (K 43824729080 Z Z))) (K 43824802808 (K 43824761335 (K 43824753399 Z Z) (K 43824778232 Z Z)) (K 43824827384 (K 43824819175 Z Z) Z))) (K 43824892920 (K 43824868344 (K 43824843769 (K 43824843768 Z Z) (K 43824851960 Z Z)) (K 43824884728 (K 43824876519 Z Z) Z)) (K 43824958456 (K 43824909304 (K 43824901095 Z Z) (K 43824909305 Z Z)) (K 43824991207 (K 43824983032 Z Z) Z)))) (K 43825220600 (K 43825138551 (K 43825105912 (K 43825081336 (K 43825040376 Z Z) (K 43825089528 Z Z)) (K 43825130488 (K 43825113591 Z Z) Z)) (K 43825179623 (K 43825163256 (K 43825154935 Z Z) (K 43825171431 Z Z)) (K 43825195511 (K 43825187575 Z Z) Z))) (K 43825277945 (K 43825261560 (K 43825245176 (K 43825236984 Z Z) (K 43825253368 Z Z)) (K 43825277944 (K 43825269752 Z Z) Z)) (K 43825327096 (K 43825310199 (K 43825302007 Z Z) (K 43825318647 Z Z)) (K 43825343480 (K 43825335288 Z Z) Z)))))
noncomputable def t49 : CodeTree := (K 43825555959 (K 43825449977 (K 43825408984 (K 43825384311 (K 43825359865 (K 43825359864 Z Z) (K 43825367927 Z Z)) (K 43825408983 (K 43825392119 Z Z) Z)) (K 43825433592 (K 43825417208 (K 43825409016 Z Z) (K 43825425367 Z Z)) (K 43825449976 (K 43825441784 Z Z) Z))) (K 43825523671 (K 43825490936 (K 43825474039 (K 43825457911 Z Z) (K 43825482231 Z Z)) (K 43825515512 (K 43825507320 Z Z) Z)) (K 43825539577 (K 43825539575 (K 43825531896 Z Z) (K 43825539576 Z Z)) (K 43825540089 (K 43825540088 Z Z) Z)))) (K 43825678839 (K 43825629687 (K 43825605111 (K 43825588727 (K 43825580535 Z Z) (K 43825597432 Z Z)) (K 43825621495 (K 43825613303 Z Z) Z)) (K 43825654776 (K 43825630200 (K 43825629688 Z Z) (K 43825646071 Z Z)) (K 43825670647 (K 43825662935 Z Z) Z))) (K 43825703928 (K 43825695191 (K 43825679352 (K 43825678840 Z Z) (K 43825695190 Z Z)) (K 43825695703 (K 43825695223 Z Z) Z)) (K 43825728504 (K 43825712120 (K 43825703929 Z Z) (K 43825720312 Z Z)) (K 43825744888 (K 43825736663 Z Z) Z)))))
noncomputable def t50 : CodeTree := (K 43826112950 (K 43825957367 (K 43825875447 (K 43825818359 (K 43825802232 (K 43825794040 Z Z) (K 43825809911 Z Z)) (K 43825851351 (K 43825843192 Z Z) (K 43825867511 Z Z))) (K 43825925047 (K 43825908663 (K 43825900536 Z Z) (K 43825916407 Z Z)) (K 43825949671 (K 43825933304 Z Z) Z))) (K 43826039800 (K 43826006968 (K 43825982391 (K 43825966072 Z Z) (K 43826006967 Z Z)) (K 43826015207 (K 43826007032 Z Z) Z)) (K 43826072535 (K 43826056151 (K 43826047863 Z Z) (K 43826064119 Z Z)) (K 43826104823 (K 43826088439 Z Z) Z)))) (K 43826244087 (K 43826179047 (K 43826162552 (K 43826154488 (K 43826129879 Z Z) (K 43826162551 Z Z)) (K 43826170615 (K 43826162680 Z Z) Z)) (K 43826236391 (K 43826195431 (K 43826186743 Z Z) (K 43826211815 Z Z)) (K 43826236408 (K 43826236392 Z Z) Z))) (K 43826301431 (K 43826260984 (K 43826260727 (K 43826252792 Z Z) (K 43826260728 Z Z)) (K 43826293239 (K 43826285560 Z Z) Z)) (K 43826342391 (K 43826318328 (K 43826309366 Z Z) (K 43826334199 Z Z)) (K 43826342904 (K 43826342392 Z Z) Z)))))
noncomputable def t51 : CodeTree := (K 43826670584 (K 43826522615 (K 43826465784 (K 43826408440 (K 43826391543 (K 43826375672 Z Z) (K 43826399735 Z Z)) (K 43826424824 (K 43826416632 Z Z) Z)) (K 43826490360 (K 43826473976 (K 43826465785 Z Z) (K 43826482168 Z Z)) (K 43826498553 (K 43826498552 Z Z) Z))) (K 43826580472 (K 43826555896 (K 43826555831 (K 43826531063 Z Z) (K 43826555832 Z Z)) (K 43826572215 (K 43826564088 Z Z) Z)) (K 43826621175 (K 43826596856 (K 43826588664 Z Z) (K 43826596857 Z Z)) (K 43826654200 (K 43826629111 Z Z) Z)))) (K 43826777081 (K 43826727928 (K 43826703352 (K 43826686968 (K 43826678711 Z Z) (K 43826695095 Z Z)) (K 43826711545 (K 43826711544 Z Z) Z)) (K 43826760631 (K 43826744247 (K 43826736120 Z Z) (K 43826752504 Z Z)) (K 43826777080 (K 43826768888 Z Z) Z))) (K 43826957304 (K 43826883576 (K 43826850808 (K 43826818040 Z Z) (K 43826858935 Z Z)) (K 43826916344 (K 43826891703 Z Z) Z)) (K 43827014135 (K 43826973175 (K 43826965496 Z Z) (K 43826989559 Z Z)) (K 43827030520 (K 43827030519 Z Z) Z)))))
noncomputable def t52 : CodeTree := (K 43827416056 (K 43827194807 (K 43827112887 (K 43827071735 (K 43827046903 (K 43827038646 Z Z) (K 43827055095 Z Z)) (K 43827088311 (K 43827080184 Z Z) (K 43827104760 Z Z))) (K 43827153847 (K 43827137015 (K 43827129336 Z Z) (K 43827145591 Z Z)) (K 43827186680 (K 43827162039 Z Z) Z))) (K 43827317752 (K 43827260408 (K 43827227640 (K 43827202999 Z Z) (K 43827235832 Z Z)) (K 43827293176 (K 43827284984 Z Z) Z)) (K 43827383288 (K 43827350520 (K 43827342328 Z Z) (K 43827366904 Z Z)) (K 43827399672 (K 43827391480 Z Z) Z)))) (K 43827562934 (K 43827489271 (K 43827465080 (K 43827440633 (K 43827440632 Z Z) (K 43827465079 Z Z)) (K 43827472822 (K 43827465208 Z Z) Z)) (K 43827522487 (K 43827506168 (K 43827497463 Z Z) (K 43827513782 Z Z)) (K 43827555320 (K 43827530679 Z Z) Z))) (K 43827612664 (K 43827587575 (K 43827579640 (K 43827579639 Z Z) (K 43827579896 Z Z)) (K 43827603702 (K 43827595767 Z Z) Z)) (K 43827661752 (K 43827645367 (K 43827620791 Z Z) (K 43827661751 Z Z)) (K 43827669495 (K 43827661816 Z Z) Z)))))
noncomputable def t53 : CodeTree := (K 43827915639 (K 43827767734 (K 43827759543 (K 43827702263 (K 43827678200 (K 43827677688 Z Z) (K 43827686392 Z Z)) (K 43827759542 (K 43827719095 Z Z) Z)) (K 43827760055 (K 43827759607 (K 43827759544 Z Z) (K 43827759608 Z Z)) (K 43827760120 (K 43827760056 Z Z) Z))) (K 43827833783 (K 43827833270 (K 43827784183 (K 43827775926 Z Z) (K 43827825078 Z Z)) (K 43827833335 (K 43827833271 Z Z) Z)) (K 43827899384 (K 43827850232 (K 43827842040 Z Z) (K 43827858424 Z Z)) (K 43827906998 (K 43827899385 Z Z) Z)))) (K 43828104055 (K 43828022264 (K 43827997688 (K 43827948023 (K 43827931895 Z Z) (K 43827956215 Z Z)) (K 43828014072 (K 43828005880 Z Z) Z)) (K 43828063224 (K 43828038135 (K 43828022265 Z Z) (K 43828046840 Z Z)) (K 43828087800 (K 43828071287 Z Z) Z))) (K 43828161528 (K 43828136952 (K 43828120568 (K 43828112376 Z Z) (K 43828120569 Z Z)) (K 43828153207 (K 43828145144 Z Z) Z)) (K 43828194296 (K 43828177912 (K 43828169591 Z Z) (K 43828185975 Z Z)) (K 43828202488 (K 43828194297 Z Z) Z)))))
noncomputable def t54 : CodeTree := (K 43828554615 (K 43828407159 (K 43828324855 (K 43828243448 (K 43828227064 (K 43828218743 Z Z) (K 43828235127 Z Z)) (K 43828292600 (K 43828251640 Z Z) (K 43828300792 Z Z))) (K 43828374391 (K 43828358136 (K 43828333303 Z Z) (K 43828366199 Z Z)) (K 43828390904 (K 43828382199 Z Z) Z))) (K 43828505079 (K 43828472824 (K 43828448119 (K 43828431735 Z Z) (K 43828464632 Z Z)) (K 43828497271 (K 43828489079 Z Z) Z)) (K 43828530040 (K 43828521847 (K 43828513655 Z Z) (K 43828530039 Z Z)) (K 43828538231 (K 43828530168 Z Z) Z)))) (K 43828742648 (K 43828669303 (K 43828620280 (K 43828620023 (K 43828579320 Z Z) (K 43828620024 Z Z)) (K 43828652278 (K 43828644856 Z Z) Z)) (K 43828685816 (K 43828685687 (K 43828677495 Z Z) (K 43828685688 Z Z)) (K 43828742647 (K 43828702071 Z Z) Z))) (K 43828816888 (K 43828783991 (K 43828767736 (K 43828743160 Z Z) (K 43828775415 Z Z)) (K 43828808183 (K 43828792312 Z Z) Z)) (K 43828841464 (K 43828841335 (K 43828825080 Z Z) (K 43828841336 Z Z)) (K 43828915063 (K 43828882295 Z Z) Z)))))
noncomputable def t55 : CodeTree := (K 43829210104 (K 43829038072 (K 43828997112 (K 43828972023 (K 43828956152 (K 43828939769 Z Z) (K 43828964344 Z Z)) (K 43828988920 (K 43828980215 Z Z) Z)) (K 43829013496 (K 43829012983 (K 43829004791 Z Z) (K 43829012984 Z Z)) (K 43829029367 (K 43829021688 Z Z) Z))) (K 43829095159 (K 43829070840 (K 43829054456 (K 43829045751 Z Z) (K 43829062648 Z Z)) (K 43829079033 (K 43829079032 Z Z) Z)) (K 43829169144 (K 43829119479 (K 43829102838 Z Z) (K 43829160952 Z Z)) (K 43829201912 (K 43829193720 Z Z) Z)))) (K 43829406199 (K 43829308409 (K 43829267448 (K 43829242872 (K 43829234680 Z Z) (K 43829251064 Z Z)) (K 43829308408 (K 43829275640 Z Z) Z)) (K 43829373944 (K 43829332471 (K 43829316343 Z Z) (K 43829340663 Z Z)) (K 43829389815 (K 43829381879 Z Z) Z))) (K 43829521143 (K 43829488633 (K 43829480440 (K 43829472248 Z Z) (K 43829488632 Z Z)) (K 43829513208 (K 43829505016 Z Z) Z)) (K 43829553911 (K 43829537527 (K 43829529592 Z Z) (K 43829545976 Z Z)) (K 43829562361 (K 43829562360 Z Z) Z)))))
noncomputable def t56 : CodeTree := (K 43829873143 (K 43829717751 (K 43829668856 (K 43829603063 (K 43829586679 (K 43829578744 Z Z) (K 43829595128 Z Z)) (K 43829619447 (K 43829611512 Z Z) (K 43829627896 Z Z))) (K 43829701111 (K 43829684727 (K 43829676535 Z Z) (K 43829692919 Z Z)) (K 43829701624 (K 43829701112 Z Z) Z))) (K 43829783031 (K 43829774839 (K 43829758711 (K 43829750776 Z Z) (K 43829766390 Z Z)) (K 43829782775 (K 43829782774 Z Z) Z)) (K 43829832439 (K 43829791736 (K 43829783287 Z Z) (K 43829807863 Z Z)) (K 43829865464 (K 43829848823 Z Z) Z)))) (K 43830045688 (K 43829939192 (K 43829913846 (K 43829889783 (K 43829881591 Z Z) (K 43829898232 Z Z)) (K 43829930743 (K 43829922551 Z Z) Z)) (K 43830004471 (K 43829963511 (K 43829947127 Z Z) (K 43829988344 Z Z)) (K 43830021112 (K 43830012920 Z Z) Z))) (K 43830135801 (K 43830086648 (K 43830062072 (K 43830053623 Z Z) (K 43830078456 Z Z)) (K 43830135800 (K 43830111224 Z Z) Z)) (K 43830168311 (K 43830151927 (K 43830143735 Z Z) (K 43830160119 Z Z)) (K 43830168568 (K 43830168312 Z Z) Z)))))
noncomputable def t57 : CodeTree := (K 43830324216 (K 43830258167 (K 43830217720 (K 43830209015 (K 43830192374 (K 43830184952 Z Z) (K 43830200823 Z Z)) (K 43830209528 (K 43830209016 Z Z) Z)) (K 43830257910 (K 43830241783 (K 43830225399 Z Z) (K 43830250231 Z Z)) (K 43830257912 (K 43830257911 Z Z) Z))) (K 43830290678 (K 43830258680 (K 43830258423 (K 43830258168 Z Z) (K 43830258424 Z Z)) (K 43830282486 (K 43830274294 Z Z) Z)) (K 43830299383 (K 43830298871 (K 43830298870 Z Z) (K 43830299127 Z Z)) (K 43830316024 (K 43830307832 Z Z) Z)))) (K 43830520824 (K 43830413558 (K 43830356214 (K 43830332409 (K 43830332408 Z Z) (K 43830348022 Z Z)) (K 43830405623 (K 43830397174 Z Z) Z)) (K 43830512375 (K 43830496248 (K 43830422007 Z Z) (K 43830504183 Z Z)) (K 43830520568 (K 43830520567 Z Z) Z))) (K 43830635512 (K 43830594295 (K 43830561784 (K 43830545143 Z Z) (K 43830586360 Z Z)) (K 43830619128 (K 43830602744 Z Z) Z)) (K 43830700791 (K 43830651640 (K 43830651639 Z Z) (K 43830651896 Z Z)) (K 43830733816 (K 43830717175 Z Z) Z)))))
noncomputable def t58 : CodeTree := (K 43831159287 (K 43831012087 (K 43830872567 (K 43830823158 (K 43830799352 (K 43830749687 Z Z) (K 43830814966 Z Z)) (K 43830856183 (K 43830839799 Z Z) (K 43830864118 Z Z))) (K 43830987768 (K 43830938103 (K 43830905078 Z Z) (K 43830979576 Z Z)) (K 43831003895 (K 43830995960 Z Z) Z))) (K 43831053304 (K 43831028728 (K 43831012344 (K 43831012088 Z Z) (K 43831020279 Z Z)) (K 43831045112 (K 43831036920 Z Z) Z)) (K 43831085559 (K 43831068918 (K 43831053305 Z Z) (K 43831077110 Z Z)) (K 43831151608 (K 43831110135 Z Z) Z)))) (K 43831314935 (K 43831200760 (K 43831175671 (K 43831175414 (K 43831167222 Z Z) (K 43831175415 Z Z)) (K 43831183606 (K 43831175927 Z Z) Z)) (K 43831290359 (K 43831282680 (K 43831266296 Z Z) (K 43831282681 Z Z)) (K 43831307256 (K 43831298551 Z Z) Z))) (K 43831355895 (K 43831331832 (K 43831315448 (K 43831314936 Z Z) (K 43831323127 Z Z)) (K 43831348216 (K 43831339511 Z Z) Z)) (K 43831388663 (K 43831372792 (K 43831364087 Z Z) (K 43831380471 Z Z)) (K 43831405047 (K 43831396855 Z Z) Z)))))
noncomputable def t59 : CodeTree := (K 43831658999 (K 43831544311 (K 43831478775 (K 43831454712 (K 43831429623 (K 43831421431 Z Z) (K 43831446263 Z Z)) (K 43831470583 (K 43831462391 Z Z) Z)) (K 43831519735 (K 43831503864 (K 43831486967 Z Z) (K 43831511543 Z Z)) (K 43831536119 (K 43831528440 Z Z) Z))) (K 43831602168 (K 43831593463 (K 43831560695 (K 43831552503 Z Z) (K 43831568887 Z Z)) (K 43831601656 (K 43831601655 Z Z) Z)) (K 43831634423 (K 43831618039 (K 43831609847 Z Z) (K 43831626744 Z Z)) (K 43831651320 (K 43831642615 Z Z) Z)))) (K 43831766008 (K 43831716856 (K 43831699960 (K 43831691767 (K 43831667191 Z Z) (K 43831699959 Z Z)) (K 43831708151 (K 43831700472 Z Z) Z)) (K 43831733240 (K 43831732727 (K 43831724535 Z Z) (K 43831732728 Z Z)) (K 43831757816 (K 43831749111 Z Z) Z))) (K 43831839223 (K 43831814647 (K 43831806968 (K 43831798776 Z Z) (K 43831806969 Z Z)) (K 43831831031 (K 43831822839 Z Z) Z)) (K 43831856120 (K 43831839736 (K 43831839224 Z Z) (K 43831847415 Z Z)) (K 43831871991 (K 43831863799 Z Z) Z)))))
noncomputable def t60 : CodeTree := (K 43832142327 (K 43831987192 (K 43831929335 (K 43831905272 (K 43831888375 (K 43831872504 Z Z) (K 43831897080 Z Z)) (K 43831921656 (K 43831913464 Z Z) (K 43831921657 Z Z))) (K 43831978487 (K 43831962616 (K 43831937527 Z Z) (K 43831970295 Z Z)) (K 43831986680 (K 43831986679 Z Z) Z))) (K 43832035831 (K 43832027639 (K 43832011255 (K 43832003063 Z Z) (K 43832019447 Z Z)) (K 43832028152 (K 43832027640 Z Z) Z)) (K 43832084983 (K 43832052215 (K 43832044023 Z Z) (K 43832060920 Z Z)) (K 43832101367 (K 43832093688 Z Z) Z)))) (K 43832207863 (K 43832183287 (K 43832158711 (K 43832142840 (K 43832142328 Z Z) (K 43832150519 Z Z)) (K 43832175095 (K 43832166903 Z Z) Z)) (K 43832183801 (K 43832183289 (K 43832183288 Z Z) (K 43832183800 Z Z)) (K 43832199671 (K 43832191479 Z Z) Z))) (K 43832281592 (K 43832265720 (K 43832232439 (K 43832224760 Z Z) (K 43832240631 Z Z)) (K 43832281591 (K 43832273399 Z Z) Z)) (K 43832314872 (K 43832297975 (K 43832282104 Z Z) (K 43832306680 Z Z)) (K 43832331256 (K 43832323064 Z Z) Z)))))
noncomputable def t61 : CodeTree := (K 43832543736 (K 43832477942 (K 43832437752 (K 43832396792 (K 43832380408 (K 43832347127 Z Z) (K 43832388087 Z Z)) (K 43832412663 (K 43832404471 Z Z) Z)) (K 43832462072 (K 43832453623 (K 43832445944 Z Z) (K 43832462071 Z Z)) (K 43832469750 (K 43832462328 Z Z) Z))) (K 43832502776 (K 43832486647 (K 43832478199 (K 43832477943 Z Z) (K 43832478455 Z Z)) (K 43832502775 (K 43832494326 Z Z) Z)) (K 43832527351 (K 43832510967 (K 43832503288 Z Z) (K 43832519159 Z Z)) (K 43832543735 (K 43832535543 Z Z) Z)))) (K 43832748535 (K 43832642039 (K 43832576503 (K 43832544248 (K 43832543737 Z Z) (K 43832544249 Z Z)) (K 43832634360 (K 43832609271 Z Z) Z)) (K 43832707318 (K 43832658423 (K 43832650744 Z Z) (K 43832683255 Z Z)) (K 43832740343 (K 43832732151 Z Z) Z))) (K 43923343863 (K 43832781816 (K 43832773112 (K 43832773111 Z Z) (K 43832773624 Z Z)) (K 43865737719 (K 43856120311 Z Z) Z)) (K 44034116600 (K 43956996599 (K 43923442167 Z Z) (K 43990551031 Z Z)) (K 44158700279 (K 44125145847 Z Z) Z)))))
noncomputable def t62 : CodeTree := (K 44671044087 (K 44662016759 (K 44528356279 (K 44369660920 (K 44326751095 (K 44293196663 Z Z) (K 44335859958 Z Z)) (K 44431739318 (K 44427504054 Z Z) (K 44494801847 Z Z))) (K 44629019575 (K 44595465143 (K 44561910711 Z Z) (K 44628978167 Z Z)) (K 44661639671 (K 44635089142 Z Z) Z))) (K 44663114727 (K 44662574008 (K 44662532599 (K 44662295415 Z Z) (K 44662574007 Z Z)) (K 44662885335 (K 44662574072 Z Z) Z)) (K 44668643574 (K 44665637815 (K 44664400375 Z Z) (K 44666620342 Z Z)) (K 44670159351 (K 44669118710 Z Z) Z)))) (K 44997561079 (K 44805868536 (K 44729994199 (K 44671404535 (K 44671330550 Z Z) (K 44671650808 Z Z)) (K 44772067574 (K 44763548631 Z Z) Z)) (K 44931550183 (K 44864441319 (K 44830886887 Z Z) (K 44897995751 Z Z)) (K 44997183991 (K 44965104615 Z Z) Z))) (K 44999314407 (K 44998659047 (K 44998118327 (K 44997839735 Z Z) (K 44998429655 Z Z)) (K 44998659064 (K 44998659048 Z Z) Z)) (K 45006588407 (K 45002164662 (K 44999944695 Z Z) (K 45004663030 Z Z)) (K 45007195128 (K 45006948855 Z Z) Z)))))
noncomputable def t63 : CodeTree := (K 45402597879 (K 45207914999 (K 45199756247 (K 45198887671 (K 45172435190 (K 45169936822 Z Z) (K 45198510583 Z Z)) (K 45199444919 (K 45199166327 Z Z) Z)) (K 45203491254 (K 45200174072 (K 45199985639 Z Z) (K 45201271287 Z Z)) (K 45205989622 (K 45204261751 Z Z) Z))) (K 45400492919 (K 45309185016 (K 45208521720 (K 45208275447 Z Z) (K 45275384054 Z Z)) (K 45400214263 (K 45399837175 Z Z) Z)) (K 45401705464 (K 45401082839 (K 45400771511 Z Z) (K 45401312231 Z Z)) (K 45402467158 (K 45402418039 Z Z) Z)))) (K 45501975527 (K 45409848312 (K 45407316214 (K 45404817846 (K 45403294566 Z Z) (K 45405997943 Z Z)) (K 45409602039 (K 45409241591 Z Z) Z)) (K 45501156215 (K 45500500471 (K 45500229878 Z Z) (K 45500877559 Z Z)) (K 45501746135 (K 45501434807 Z Z) Z))) (K 45505481142 (K 45503400182 (K 45503171319 (K 45502450680 Z Z) (K 45503261175 Z Z)) (K 45505383094 (K 45503416533 Z Z) Z)) (K 45508455159 (K 45506407287 (K 45505554613 Z Z) (K 45507979510 Z Z)) (K 45509593334 (K 45509454327 Z Z) Z)))))
noncomputable def t64 : CodeTree := (K 45807471030 (K 45676145399 (K 45577373942 (K 45510265591 (K 45510265079 (K 45510265078 Z Z) (K 45510265335 Z Z)) (K 45510511608 (K 45510494454 Z Z) (K 45541533942 Z Z))) (K 45670403064 (K 45644729336 (K 45610928374 Z Z) (K 45667953656 Z Z)) (K 45674335095 (K 45672270840 Z Z) Z))) (K 45802867447 (K 45773916598 (K 45678283769 (K 45678283768 Z Z) (K 45771696631 Z Z)) (K 45802490359 (K 45776414966 Z Z) Z)) (K 45803965415 (K 45803424695 (K 45803146103 Z Z) (K 45803736023 Z Z)) (K 45805251063 (K 45804989432 Z Z) Z)))) (K 45937953751 (K 45905914359 (K 45811894775 (K 45809969398 (K 45809879799 Z Z) (K 45811550711 Z Z)) (K 45812501496 (K 45812255223 Z Z) Z)) (K 45937085175 (K 45910632694 (K 45908134326 Z Z) (K 45936708087 Z Z)) (K 45937642423 (K 45937363831 Z Z) Z))) (K 45946112503 (K 45940165607 (K 45939289080 (K 45938183143 Z Z) (K 45939468791 Z Z)) (K 45944187126 (K 45941688758 Z Z) Z)) (K 46040132087 (K 45946719224 (K 45946472951 Z Z) (K 45972892631 Z Z)) (K 46044850422 (K 46042352054 Z Z) Z)))))
noncomputable def t65 : CodeTree := (K 46210124279 (K 46205143543 (K 46075808695 (K 46072171479 (K 46071581559 (K 46071302903 Z Z) (K 46071860151 Z Z)) (K 46073596920 (K 46072400871 Z Z) (K 46073686519 Z Z))) (K 46080330231 (K 46078404854 (K 46075906486 Z Z) (K 46080018935 Z Z)) (K 46080936952 (K 46080690679 Z Z) Z))) (K 46206446071 (K 46205888950 (K 46205520631 (K 46205315318 Z Z) (K 46205799287 Z Z)) (K 46206389207 (K 46206077879 Z Z) Z)) (K 46207904760 (K 46207904247 (K 46206618599 Z Z) (K 46207904248 Z Z)) (K 46210124215 (K 46210124214 Z Z) Z)))) (K 46281656823 (K 46214547959 (K 46212622839 (K 46212622582 (K 46210124727 Z Z) (K 46212622583 Z Z)) (K 46213679607 (K 46212623095 Z Z) Z)) (K 46275103223 (K 46214908407 (K 46214842614 Z Z) (K 46215154680 Z Z)) (K 46279772406 (K 46277233078 Z Z) Z))) (K 46406151160 (K 46349126135 (K 46344415670 (K 46342261239 Z Z) (K 46346840310 Z Z)) (K 46405938168 (K 46375832022 Z Z) Z)) (K 46406371831 (K 46406215926 (K 46406199799 Z Z) (K 46406257143 Z Z)) (K 46406470135 (K 46406461943 Z Z) Z)))))
noncomputable def t66 : CodeTree := (K 46408535032 (K 46407404536 (K 46407125879 (K 46406797815 (K 46406478327 (K 46406470648 Z Z) (K 46406641910 Z Z)) (K 46406847224 (K 46406847223 Z Z) (K 46406847480 Z Z))) (K 46407363063 (K 46407126008 (K 46407125880 Z Z) (K 46407215542 Z Z)) (K 46407404472 (K 46407404471 Z Z) Z))) (K 46407945192 (K 46407715832 (K 46407715799 (K 46407691223 Z Z) (K 46407715800 Z Z)) (K 46407945191 (K 46407772663 Z Z) Z)) (K 46408305639 (K 46408133624 (K 46407945208 Z Z) (K 46408223736 Z Z)) (K 46408420344 (K 46408338424 Z Z) Z)))) (K 46409395192 (K 46409141240 (K 46408969208 (K 46408649720 (K 46408600568 Z Z) (K 46408682471 Z Z)) (K 46409100247 (K 46409051128 Z Z) Z)) (K 46409320951 (K 46409230840 (K 46409230839 Z Z) (K 46409231352 Z Z)) (K 46409386454 (K 46409370103 Z Z) Z))) (K 46410033655 (K 46409853815 (K 46409698231 (K 46409485271 Z Z) (K 46409845719 Z Z)) (K 46409951991 (K 46409927655 Z Z) Z)) (K 46410288120 (K 46410189816 (K 46410157048 Z Z) (K 46410247095 Z Z)) (K 46410468344 (K 46410402808 Z Z) Z)))))
noncomputable def t67 : CodeTree := (K 46412770296 (K 46411713528 (K 46411368951 (K 46411156343 (K 46410721783 (K 46410550199 Z Z) (K 46411131896 Z Z)) (K 46411353015 (K 46411270903 Z Z) Z)) (K 46411451319 (K 46411450807 (K 46411450806 Z Z) (K 46411450871 Z Z)) (K 46411590648 (K 46411524534 Z Z) Z))) (K 46412311287 (K 46411910007 (K 46411885560 (K 46411811832 Z Z) (K 46411901944 Z Z)) (K 46412221303 (K 46411926391 Z Z) Z)) (K 46412573559 (K 46412433911 (K 46412376951 Z Z) (K 46412532599 Z Z)) (K 46412704247 (K 46412631032 Z Z) Z)))) (K 46413949431 (K 46413392375 (K 46413270008 (K 46413179896 (K 46412999672 Z Z) (K 46413253624 Z Z)) (K 46413294327 (K 46413277943 Z Z) Z)) (K 46413900279 (K 46413827064 (K 46413474038 Z Z) (K 46413859575 Z Z)) (K 46413949175 (K 46413949174 Z Z) Z))) (K 46414425080 (K 46414211831 (K 46413990134 (K 46413949687 Z Z) (K 46414023672 Z Z)) (K 46414392055 (K 46414342903 Z Z) Z)) (K 46414973944 (K 46414744568 (K 46414703351 Z Z) (K 46414866678 Z Z)) (K 46415006200 (K 46415006199 Z Z) Z)))))
noncomputable def t68 : CodeTree := (K 46416169719 (K 46415776247 (K 46415423991 (K 46415071735 (K 46415030775 (K 46415014391 Z Z) (K 46415055351 Z Z)) (K 46415292919 (K 46415079927 Z Z) (K 46415391223 Z Z))) (K 46415612920 (K 46415530487 (K 46415498232 Z Z) (K 46415563255 Z Z)) (K 46415718903 (K 46415677943 Z Z) Z))) (K 46415972855 (K 46415874551 (K 46415833591 (K 46415792631 Z Z) (K 46415849975 Z Z)) (K 46415875064 (K 46415874552 Z Z) Z)) (K 46416169206 (K 46416144887 (K 46416022520 Z Z) (K 46416153335 Z Z)) (K 46416169463 (K 46416169207 Z Z) Z)))) (K 46510517111 (K 46416398582 (K 46416234999 (K 46416194039 (K 46416185590 Z Z) (K 46416210423 Z Z)) (K 46416235512 (K 46416235000 Z Z) Z)) (K 46416931832 (K 46416481272 (K 46416464375 Z Z) (K 46416481273 Z Z)) (K 46475054055 (K 46440958903 Z Z) Z))) (K 46651993080 (K 46584006902 (K 46577724151 (K 46510590822 Z Z) (K 46583400694 Z Z)) (K 46651362296 (K 46617561334 Z Z) Z)) (K 46742948791 (K 46742391543 (K 46742014455 Z Z) (K 46742670199 Z Z)) (K 46743489511 (K 46743260119 Z Z) Z)))))
noncomputable def t69 : CodeTree := (K 46850156790 (K 46842677751 (K 46749493494 (K 46745734136 (K 46744775159 (K 46744644438 Z Z) (K 46745471846 Z Z)) (K 46748175223 (K 46746995126 Z Z) Z)) (K 46751779319 (K 46751222263 (K 46749756151 Z Z) (K 46751418871 Z Z)) (K 46842407158 (K 46752025592 Z Z) Z))) (K 46845438455 (K 46843923415 (K 46843333495 (K 46843054839 Z Z) (K 46843612087 Z Z)) (K 46845348599 (K 46844152807 Z Z) Z)) (K 46847560374 (K 46845593813 (K 46845577462 Z Z) (K 46846495736 Z Z)) (K 46847731893 (K 46847658422 Z Z) Z)))) (K 46986906616 (K 46852442615 (K 46852082167 (K 46851770614 (K 46850632439 Z Z) (K 46851926519 Z Z)) (K 46852442359 (K 46852442358 Z Z) Z)) (K 46883711222 (K 46852671734 (K 46852442871 Z Z) (K 46852688888 Z Z)) (K 46953105654 (K 46919551222 Z Z) Z))) (K 47020461049 (K 47016512375 (K 47012580344 (K 47010130936 Z Z) (K 47014448120 Z Z)) (K 47020461048 (K 47018322679 Z Z) Z)) (K 47149648310 (K 47087323382 (K 47021091832 Z Z) (K 47121124344 Z Z)) (K 47250311606 (K 47182908279 Z Z) Z)))))
noncomputable def t70 : CodeTree := (K 47617190391 (K 47451638198 (K 47446657527 (K 47288649974 (K 47283939509 (K 47283767990 Z Z) (K 47288338678 Z Z)) (K 47389559800 (K 47322204406 Z Z) (K 47390190584 Z Z))) (K 47447903191 (K 47447313271 (K 47447034615 Z Z) (K 47447591863 Z Z)) (K 47449418231 (K 47448132583 Z Z) Z))) (K 47521245430 (K 47456160247 (K 47454136566 (K 47451900920 Z Z) (K 47456061943 Z Z)) (K 47456668664 (K 47456422391 Z Z) Z)) (K 47615364023 (K 47614806775 (K 47614429687 Z Z) (K 47615085431 Z Z)) (K 47615904743 (K 47615675351 Z Z) Z)))) (K 47782103543 (K 47624440824 (K 47622662903 (K 47619771384 (K 47619410358 Z Z) (K 47621908726 Z Z)) (K 47624194551 (K 47623834103 Z Z) Z)) (K 47781882872 (K 47758412279 (K 47724497399 Z Z) (K 47781604344 Z Z)) (K 47781988855 (K 47781931511 Z Z) Z))) (K 47782578936 (K 47782373622 (K 47782201848 (K 47782201847 Z Z) (K 47782202360 Z Z)) (K 47782578935 (K 47782529527 Z Z) Z)) (K 47782833015 (K 47782660983 (K 47782579192 Z Z) (K 47782759287 Z Z)) (K 47782857592 (K 47782857591 Z Z) Z)))))
noncomputable def t71 : CodeTree := (K 47784782712 (K 47783676903 (K 47783447511 (K 47783136184 (K 47783094775 (K 47782947254 Z Z) (K 47783136183 Z Z)) (K 47783291750 (K 47783136248 Z Z) Z)) (K 47783537494 (K 47783447544 (K 47783447512 Z Z) (K 47783504375 Z Z)) (K 47783627639 (K 47783553911 Z Z) Z))) (K 47784152056 (K 47783955448 (K 47783676920 (K 47783676904 Z Z) (K 47783865336 Z Z)) (K 47784070136 (K 47784037351 Z Z) Z)) (K 47784586103 (K 47784332280 (K 47784266744 Z Z) (K 47784438776 Z Z)) (K 47784782711 (K 47784700920 Z Z) Z)))) (K 47785151480 (K 47784962551 (K 47784831863 (K 47784831830 (K 47784782840 Z Z) (K 47784831831 Z Z)) (K 47784872952 (K 47784831959 Z Z) Z)) (K 47785101815 (K 47784963064 (K 47784962552 Z Z) (K 47785052663 Z Z)) (K 47785126904 (K 47785118166 Z Z) Z))) (K 47785659367 (K 47785659238 (K 47785429943 (K 47785159639 Z Z) (K 47785585527 Z Z)) (K 47785659255 (K 47785659239 Z Z) Z)) (K 47785921528 (K 47785765367 (K 47785683703 Z Z) (K 47785888760 Z Z)) (K 47786019832 (K 47785978807 Z Z) Z)))))
noncomputable def t72 : CodeTree := (K 47788215159 (K 47787322360 (K 47787084727 (K 47786453495 (K 47786306552 (K 47786200056 Z Z) (K 47786314679 Z Z)) (K 47786888055 (K 47786863608 Z Z) (K 47787002615 Z Z))) (K 47787182583 (K 47787182518 (K 47787100663 Z Z) (K 47787182519 Z Z)) (K 47787256246 (K 47787183031 Z Z) Z))) (K 47787715447 (K 47787567991 (K 47787486071 (K 47787445240 Z Z) (K 47787543544 Z Z)) (K 47787633527 (K 47787617272 Z Z) Z)) (K 47788042999 (K 47787953015 (K 47787887479 Z Z) (K 47788002167 Z Z)) (K 47788165623 (K 47788108663 Z Z) Z)))) (K 47789558776 (K 47788731384 (K 47788362744 (K 47788362615 (K 47788264311 Z Z) (K 47788362616 Z Z)) (K 47788502008 (K 47788435959 Z Z) Z)) (K 47789042423 (K 47788985336 (K 47788911608 Z Z) (K 47789034488 Z Z)) (K 47789205750 (K 47789124087 Z Z) Z))) (K 47789721846 (K 47789680887 (K 47789631991 (K 47789591287 Z Z) (K 47789680886 Z Z)) (K 47789681399 (K 47789681143 Z Z) Z)) (K 47790140151 (K 47789943543 (K 47789755384 Z Z) (K 47790074615 Z Z)) (K 47790435063 (K 47790156792 Z Z) Z)))))
noncomputable def t73 : CodeTree := (K 47791958519 (K 47791409655 (K 47791024631 (K 47790771192 (K 47790705656 (K 47790598390 Z Z) (K 47790737911 Z Z)) (K 47790787063 (K 47790778871 Z Z) Z)) (K 47791262199 (K 47791155703 (K 47791122935 Z Z) (K 47791229944 Z Z)) (K 47791344632 (K 47791294967 Z Z) Z))) (K 47791704567 (K 47791606263 (K 47791565303 (K 47791450615 Z Z) (K 47791589879 Z Z)) (K 47791606776 (K 47791606264 Z Z) Z)) (K 47791909623 (K 47791885047 (K 47791754232 Z Z) (K 47791900918 Z Z)) (K 47791925751 (K 47791917302 Z Z) Z)))) (K 47922260727 (K 47792663544 (K 47792196087 (K 47791966712 (K 47791966711 Z Z) (K 47791967224 Z Z)) (K 47792212985 (K 47792212984 Z Z) Z)) (K 47850785767 (K 47792991224 (K 47792843768 Z Z) (K 47816690615 Z Z)) (K 47888616311 (K 47885495126 Z Z) Z))) (K 48157534711 (K 47959738614 (K 47926184182 (K 47925987574 Z Z) (K 47955880823 Z Z)) (K 47994506232 (K 47993539576 Z Z) Z)) (K 48225888502 (K 48221170167 (K 48159697142 Z Z) (K 48223390134 Z Z)) (K 48252340983 (K 48251963895 Z Z) Z)))))
noncomputable def t74 : CodeTree := (K 48386558711 (K 48260499959 (K 48256944566 (K 48254544759 (K 48253209559 (K 48252898231 Z Z) (K 48253438951 Z Z)) (K 48254724599 (K 48254593878 Z Z) (K 48255421286 Z Z))) (K 48258264056 (K 48258124663 (K 48257395575 Z Z) (K 48258198007 Z Z)) (K 48260360438 (K 48259442934 Z Z) Z))) (K 48262605816 (K 48261679350 (K 48261368311 (K 48260549111 Z Z) (K 48261662966 Z Z)) (K 48261975032 (K 48261728759 Z Z) Z)) (K 48362638328 (K 48295282934 (K 48262941688 Z Z) (K 48328837366 Z Z)) (K 48386181623 (K 48363604984 Z Z) Z)))) (K 48489760981 (K 48392891384 (K 48387656679 (K 48387115959 (K 48386837367 Z Z) (K 48387427287 Z Z)) (K 48391162294 (K 48388942327 Z Z) Z)) (K 48395946743 (K 48395586039 (K 48393660662 Z Z) (K 48395946487 Z Z)) (K 48429500662 (K 48396192760 Z Z) Z))) (K 48553674998 (K 48553315320 (K 48496609526 (K 48496249335 Z Z) (K 48496838902 Z Z)) (K 48553642230 (K 48553634808 Z Z) Z)) (K 48553683703 (K 48553683191 (K 48553683190 Z Z) (K 48553683447 Z Z)) (K 48553797878 (K 48553740791 Z Z) Z)))))
noncomputable def t75 : CodeTree := (K 48555215061 (K 48554609528 (K 48554207991 (K 48553954296 (K 48553953783 (K 48553913079 Z Z) (K 48553953784 Z Z)) (K 48554125558 (K 48554044151 Z Z) Z)) (K 48554330872 (K 48554306295 (K 48554281463 Z Z) (K 48554330871 Z Z)) (K 48554609527 (K 48554331128 Z Z) Z))) (K 48554871030 (K 48554732214 (K 48554690741 (K 48554609656 Z Z) (K 48554699190 Z Z)) (K 48554846711 (K 48554830583 Z Z) Z)) (K 48555199447 (K 48554888120 (K 48554888119 Z Z) (K 48554888184 Z Z)) (K 48555199480 (K 48555199448 Z Z) Z)))) (K 48556215288 (K 48555617272 (K 48555428839 (K 48555256311 (K 48555223286 Z Z) (K 48555281143 Z Z)) (K 48555428856 (K 48555428840 Z Z) Z)) (K 48555903992 (K 48555789287 (K 48555707384 Z Z) (K 48555822072 Z Z)) (K 48556084216 (K 48556018680 Z Z) Z))) (K 48556681975 (K 48556624631 (K 48556534776 (K 48556452856 Z Z) (K 48556583895 Z Z)) (K 48556624888 (K 48556624632 Z Z) Z)) (K 48556804599 (K 48556714488 (K 48556714487 Z Z) (K 48556715000 Z Z)) (K 48556853495 (K 48556853494 Z Z) Z)))))
noncomputable def t76 : CodeTree := (K 48558836407 (K 48557640696 (K 48556919800 (K 48556869878 (K 48556869845 (K 48556854007 Z Z) (K 48556869846 Z Z)) (K 48556870358 (K 48556870102 Z Z) (K 48556878840 Z Z))) (K 48557435639 (K 48557337463 (K 48557181879 Z Z) (K 48557411303 Z Z)) (K 48557574390 (K 48557517303 Z Z) Z))) (K 48558147830 (K 48557886456 (K 48557730743 (K 48557673464 Z Z) (K 48557771768 Z Z)) (K 48558091256 (K 48557951992 Z Z) Z)) (K 48558639991 (K 48558254839 (K 48558205431 Z Z) (K 48558615544 Z Z)) (K 48558836406 (K 48558754551 Z Z) Z)))) (K 48559074296 (K 48558934967 (K 48558934454 (K 48558836663 (K 48558836471 Z Z) (K 48558852599 Z Z)) (K 48558934519 (K 48558934455 Z Z) Z)) (K 48559007990 (K 48559007925 (K 48558958838 Z Z) (K 48559007926 Z Z)) (K 48559008438 (K 48559008182 Z Z) Z))) (K 48559860599 (K 48559418360 (K 48559295480 (K 48559197176 Z Z) (K 48559369208 Z Z)) (K 48559794935 (K 48559704951 Z Z) Z)) (K 48560089975 (K 48559982838 (K 48559917559 Z Z) (K 48560016247 Z Z)) (K 48560138999 (K 48560114680 Z Z) Z)))))
noncomputable def t77 : CodeTree := (K 48561908472 (K 48561310712 (K 48560753399 (K 48560663544 (K 48560253944 (K 48560220406 Z Z) (K 48560483320 Z Z)) (K 48560737272 (K 48560687863 Z Z) Z)) (K 48561040119 (K 48560876023 (K 48560843511 Z Z) (K 48560957686 Z Z)) (K 48561236727 (K 48561162999 Z Z) Z))) (K 48561473782 (K 48561432823 (K 48561383927 (K 48561343223 Z Z) (K 48561432822 Z Z)) (K 48561433335 (K 48561433079 Z Z) Z)) (K 48561777399 (K 48561596662 (K 48561507320 Z Z) (K 48561695479 Z Z)) (K 48561908471 (K 48561826551 Z Z) Z)))) (K 48562776567 (K 48562350326 (K 48562186999 (K 48562047222 (K 48561908728 Z Z) (K 48562112758 Z Z)) (K 48562284790 (K 48562228216 Z Z) Z)) (K 48562555383 (K 48562489847 (K 48562457592 Z Z) (K 48562547704 Z Z)) (K 48562694390 (K 48562629367 Z Z) Z))) (K 48563046903 (K 48563014135 (K 48562907639 (K 48562874871 Z Z) (K 48562981880 Z Z)) (K 48563046647 (K 48563046646 Z Z) Z)) (K 48563112182 (K 48563063030 (K 48563047159 Z Z) (K 48563096568 Z Z)) (K 48563202551 (K 48563161591 Z Z) Z)))))
noncomputable def t78 : CodeTree := (K 48563947766 (K 48563693814 (K 48563506168 (K 48563358712 (K 48563358199 (K 48563350007 Z Z) (K 48563358200 Z Z)) (K 48563415286 (K 48563407094 Z Z) (K 48563456503 Z Z))) (K 48563636983 (K 48563562742 (K 48563521782 Z Z) (K 48563628278 Z Z)) (K 48563677687 (K 48563652854 Z Z) Z))) (K 48563718904 (K 48563718647 (K 48563718391 (K 48563718390 Z Z) (K 48563718392 Z Z)) (K 48563718903 (K 48563718648 Z Z) Z)) (K 48563816694 (K 48563751158 (K 48563719160 Z Z) (K 48563783926 Z Z)) (K 48563923190 (K 48563833078 Z Z) Z)))) (K 48664381686 (K 48564595704 (K 48563964920 (K 48563948023 (K 48563947767 Z Z) (K 48563948279 Z Z)) (K 48564415480 (K 48563964921 Z Z) Z)) (K 48621996983 (K 48564931576 (K 48564743160 Z Z) (K 48594512118 Z Z)) (K 48656092135 (K 48630827254 Z Z) Z))) (K 48798599414 (K 48766446584 (K 48731490550 (K 48697936118 Z Z) (K 48765291512 Z Z)) (K 48796224247 (K 48791750869 Z Z) Z)) (K 48863422710 (K 48832153846 (K 48798697718 Z Z) (K 48863373815 Z Z)) (K 48925813239 (K 48923224310 Z Z) Z)))))
noncomputable def t79 : CodeTree := (K 48997591543 (K 48990161399 (K 48930532087 (K 48930531574 (K 48928033206 (K 48925968597 Z Z) (K 48928106677 Z Z)) (K 48930531831 (K 48930531575 Z Z) Z)) (K 48959523029 (K 48932751606 (K 48931211510 Z Z) (K 48932817142 Z Z)) (K 48989890806 (K 48964126966 Z Z) Z))) (K 48992922103 (K 48991407063 (K 48990817143 (K 48990538487 Z Z) (K 48991095735 Z Z)) (K 48992832247 (K 48991636455 Z Z) Z)) (K 48995142070 (K 48993077461 (K 48993061110 Z Z) (K 48995044022 Z Z)) (K 48996961015 (K 48995215541 Z Z) Z)))) (K 48999926519 (K 48999565815 (K 48998697463 (K 48997714936 (K 48997640438 Z Z) (K 48998116087 Z Z)) (K 48999254262 (K 48998762999 Z Z) Z)) (K 48999926006 (K 48999860470 (K 48999835894 Z Z) (K 48999901430 Z Z)) (K 48999926263 (K 48999926007 Z Z) Z))) (K 49033595126 (K 49001327608 (K 49000172536 (K 49000155382 Z Z) (K 49000803320 Z Z)) (K 49033480438 (K 49031457527 Z Z) Z)) (K 49167698166 (K 49068436472 (K 49067281400 Z Z) (K 49166166775 Z Z)) (K 49191487991 (K 49191217398 Z Z) Z)))))
noncomputable def t80 : CodeTree := (K 49233438966 (K 49197648759 (K 49194248695 (K 49192963047 (K 49192422327 (K 49192143735 Z Z) (K 49192733655 Z Z)) (K 49194117974 (K 49194068855 Z Z) (K 49194158839 Z Z))) (K 49196370614 (K 49194404053 (K 49194387702 Z Z) (K 49194945382 Z Z)) (K 49196542133 (K 49196468662 Z Z) Z))) (K 49201252599 (K 49200580854 (K 49199442679 (K 49198967030 Z Z) (K 49199762424 Z Z)) (K 49201252598 (K 49200892407 Z Z) Z)) (K 49201499128 (K 49201253111 (K 49201252855 Z Z) (K 49201481974 Z Z)) (K 49202654200 (K 49202465784 Z Z) Z)))) (K 49336871928 (K 49333578487 (K 49327836152 (K 49301915894 (K 49266075894 Z Z) (K 49325386744 Z Z)) (K 49331768183 (K 49329703928 Z Z) Z)) (K 49335716857 (K 49335388919 (K 49334209528 Z Z) (K 49335716856 Z Z)) (K 49336683512 (K 49336347640 Z Z) Z))) (K 49503489016 (K 49436380152 (K 49402825720 (K 49369271288 Z Z) (K 49403456504 Z Z)) (K 49470901240 (K 49469934584 Z Z) Z)) (K 17871326055671 (K 17869882895607 (K 49504644088 Z Z) (K 17871225072887 Z Z)) (K 22542807313783 (K 17871326383351 Z Z) Z)))))
noncomputable def t81 : CodeTree := (K 47283362761975 (K 32441097269079 (K 27218416086839 (K 27215731731895 (K 22545391324535 (K 22544351489655 Z Z) (K 22545391701623 Z Z)) (K 27217275907767 (K 27217275236023 Z Z) Z)) (K 32439955467991 (K 27219389164983 (K 27218417037111 Z Z) (K 32438411963863 Z Z)) (K 32441096318807 (K 32439956139735 Z Z) Z))) (K 36288246165223 (K 32443412549463 (K 32443411893719 (K 32442237169559 Z Z) (K 32443412270807 Z Z)) (K 36286702661095 (K 32443412828055 Z Z) Z)) (K 36290527866791 (K 36289387016039 (K 36288246836967 Z Z) (K 36289387966311 Z Z)) (K 36291804475335 (K 36291802935239 Z Z) Z)))) (K 47287859711847 (K 47285645356471 (K 47285644463543 (K 47284503612791 (K 47283363089655 Z Z) (K 47284503989879 Z Z)) (K 47285645119287 (K 47285644840631 Z Z) Z)) (K 47286920466327 (K 47286919909079 (K 47286919531991 Z Z) (K 47286920187735 Z Z)) (K 47287859433191 (K 47287859056103 Z Z) Z))) (K 57868443561399 (K 57866162531575 (K 47287860301767 (K 47287859990439 Z Z) (K 57866161859831 Z Z)) (K 57867303660919 (K 57867302710647 Z Z) Z)) (K 57873343204599 (K 57869720169943 (K 57869718629847 Z Z) (K 57870658153959 Z Z)) (K 57873343761847 (K 57873343483255 Z Z) Z)))))
noncomputable def t82 : CodeTree := (K 95115675020694 (K 78623940824807 (K 78621726510903 (K 78620585004407 (K 78619444153591 (K 57873344302567 Z Z) (K 78619444481271 Z Z)) (K 78621725855159 (K 78620585381495 Z Z) (K 78621726232247 Z Z))) (K 78623001579351 (K 78623000923607 (K 78621726748087 Z Z) (K 78623001300695 Z Z)) (K 78623940447719 (K 78623001857943 Z Z) Z))) (K 78629209738711 (K 78629208870135 (K 78623941382055 (K 78623941103463 Z Z) (K 78623941693383 Z Z)) (K 78629209427383 (K 78629209148791 Z Z) Z)) (K 95112118922422 (K 80415379771141 (K 78629209968103 Z Z) (K 95112118250678 Z Z)) (K 95113260051766 (K 95113259101494 Z Z) Z)))) (K 95130708102326 (K 95121882590647 (K 95119299874102 (K 95116614544806 (K 95115676560790 Z Z) (K 95119299595446 Z Z)) (K 95119300693414 (K 95119300464022 Z Z) Z)) (K 95126950874518 (K 95126950005942 (K 95121885040055 Z Z) (K 95126950284598 Z Z)) (K 95126952390071 (K 95126951103910 Z Z) Z))) (K 106660548366102 (K 95130710486455 (K 95130708970902 (K 95130708380982 Z Z) (K 95130709200294 Z Z)) (K 106660547808854 (K 106660547431766 Z Z) Z)) (K 106675849497877 (K 106661488201542 (K 106660548652887 Z Z) (K 106666756246870 Z Z)) (K 113254060756086 (K 113254060428406 Z Z) Z)))))
noncomputable def t83 : CodeTree := (K 129074372070582 (K 113261242552167 (K 113258557099622 (K 113257617575510 (K 113256343022902 (K 113256342507062 Z Z) (K 113257617198422 Z Z)) (K 113258556722534 (K 113257618132758 Z Z) Z)) (K 113261241454199 (K 113258557968198 (K 113258557656870 Z Z) (K 113261241077111 Z Z)) (K 113261242322775 (K 113261242011447 Z Z) Z))) (K 113272919264533 (K 113263826242918 (K 113263825702198 (K 113263825144950 Z Z) (K 113263826013526 Z Z)) (K 113272918395957 (K 113263826898295 Z Z) Z)) (K 114918596890406 (K 113272920149302 (K 113272919493925 Z Z) (K 113272920780086 Z Z)) (K 129066721660086 (K 129061821459638 Z Z) Z)))) (K 137034557369558 (K 130168817290454 (K 130162609409686 (K 130162608475350 (K 129082827787317 Z Z) (K 130162609131094 Z Z)) (K 130163549245126 (K 130162609696471 Z Z) Z)) (K 137032140860534 (K 130180729114198 (K 130177910541461 Z Z) (K 137032139910262 Z Z)) (K 137034555829462 (K 137033280761014 Z Z) Z))) (K 137040765848823 (K 137038181272790 (K 137038180682870 (K 137035495353574 Z Z) (K 137038180961462 Z Z)) (K 137040763399415 (K 137038181502182 Z Z) Z)) (K 137045831912678 (K 137045831371958 (K 137045831093366 Z Z) (K 137045831683286 Z Z)) (K 137049856650422 (K 137045833198839 Z Z) Z)))))
noncomputable def t84 : CodeTree := (K 143642901679847 (K 143631626571350 (K 137054288915574 (K 137054287088693 (K 137049861885110 (K 137049860967606 Z Z) (K 137052676787285 Z Z)) (K 137054287629413 (K 137054287400021 Z Z) (K 137054288284790 Z Z))) (K 143630351502902 (K 143629209996406 (K 137054291135541 Z Z) (K 143630350847158 Z Z)) (K 143631625915606 (K 143630351740086 Z Z) Z))) (K 143637834419382 (K 143632566374054 (K 143632565439718 (K 143631626849942 Z Z) (K 143632566095462 Z Z)) (K 143637834140790 (K 143632566685382 Z Z) Z)) (K 143642900860535 (K 143637834960102 (K 143637834730710 Z Z) (K 143642900204791 Z Z)) (K 143642901450455 (K 143642901139127 Z Z) Z)))) (K 159437106785751 (K 144736809995780 (K 143646928211109 (K 143646927391797 (K 143642902965495 Z Z) (K 143646927981717 Z Z)) (K 143646930734262 (K 143646929497270 Z Z) Z)) (K 147770096815269 (K 147770095995957 (K 144751271956005 Z Z) (K 147770096585877 Z Z)) (K 147770100255926 (K 147770098101430 Z Z) Z))) (K 159592665156950 (K 159574545739223 (K 159460964011222 (K 159455226203478 Z Z) (K 159574544199127 Z Z)) (K 159585820052951 (K 159578169642455 Z Z) Z)) (K 159605482950103 (K 159598402964694 (K 159594275769686 Z Z) (K 159601691299030 Z Z)) (K 168656790392183 (K 168656790113527 Z Z) Z)))))
noncomputable def t85 : CodeTree := (K 169341335457174 (K 169332711435735 (K 168672664980727 (K 168672661916854 (K 168656791211495 (K 168656790982103 Z Z) (K 168672661638262 Z Z)) (K 168672662457574 (K 168672662228182 Z Z) Z)) (K 169330294926711 (K 169329153797367 (K 169329153125623 Z Z) (K 169330293976439 Z Z)) (K 169332709895639 (K 169331434827191 Z Z) Z))) (K 169336334749047 (K 169335125814694 (K 169334790270391 (K 169333649419751 Z Z) (K 169334792310199 Z Z)) (K 169336334470391 (K 169335127952806 Z Z) Z)) (K 169336335846839 (K 169336335338967 (K 169336335027639 Z Z) (K 169336335568359 Z Z)) (K 169336537173414 (K 169336335928742 Z Z) Z)))) (K 169348586524087 (K 169343986257335 (K 169343985438135 (K 169343984880887 (K 169341335539077 Z Z) (K 169343985159543 Z Z)) (K 169343985978855 (K 169343985749463 Z Z) Z)) (K 169348583591351 (K 169348348415398 (K 169343986339238 Z Z) (K 169348581141943 Z Z)) (K 169348585459127 (K 169348585106838 Z Z) Z))) (K 169352441695590 (K 169352440597622 (K 169351267568950 (K 169350830853462 Z Z) (K 169351435423013 Z Z)) (K 169352441466198 (K 169352441154870 Z Z) Z)) (K 169352445340982 (K 169352442055973 (K 169352441974070 Z Z) (K 169352442350967 Z Z)) (K 169356568661206 (K 169352609746213 Z Z) Z)))))
noncomputable def t86 : CodeTree := (K 175380025404630 (K 169365628947878 (K 169359860870326 (K 169359857224934 (K 169359856684214 (K 169359856405622 Z Z) (K 169359856995542 Z Z)) (K 169359857585317 (K 169359857503414 Z Z) (K 169359859748087 Z Z))) (K 169365628358103 (K 169365627768183 (K 169365627489527 Z Z) (K 169365628046775 Z Z)) (K 169365628865975 (K 169365628587495 Z Z) Z))) (K 175377608879479 (K 175376467750135 (K 175373614902519 (K 169365632232887 Z Z) (K 175376467078391 Z Z)) (K 175377607929207 (K 175377607609462 Z Z) Z)) (K 175380023528662 (K 175378748460214 (K 175377608895606 Z Z) (K 175378748779959 Z Z)) (K 175380025388503 (K 175380023848407 Z Z) Z)))) (K 175385697152068 (K 175383649291735 (K 175383648423159 (K 175380963372519 (K 175380963052774 Z Z) (K 175382909529335 Z Z)) (K 175383648980407 (K 175383648701815 Z Z) Z)) (K 175384185851062 (K 175383649996023 (K 175383649521127 Z Z) (K 175384185572470 Z Z)) (K 175384186391782 (K 175384186162390 Z Z) Z))) (K 175391299931623 (K 175391299112311 (K 175390562389239 (K 175390559939831 Z Z) (K 175391298833655 Z Z)) (K 175391299702231 (K 175391299390903 Z Z) Z)) (K 175391869815990 (K 175391302274295 (K 175391300406519 Z Z) (K 175391869537398 Z Z)) (K 175391870356710 (K 175391870127318 Z Z) Z)))))
noncomputable def t87 : CodeTree := (K 175405867142262 (K 175400057637989 (K 175399755418966 (K 175399120637046 (K 175399116319862 (K 175398178360405 Z Z) (K 175399118769270 Z Z)) (K 175399755107638 (K 175399754550390 Z Z) Z)) (K 175399757991030 (K 175399756123254 (K 175399755648358 Z Z) (K 175399756303735 Z Z)) (K 175400057408597 (K 175400057097269 Z Z) Z))) (K 175404956355798 (K 175403882613974 (K 175400159112293 (K 175400058424438 Z Z) (K 175403445816438 Z Z)) (K 175404956044470 (K 175404955765878 Z Z) Z)) (K 175405860760823 (K 175404957240567 (K 175404956585190 Z Z) (K 175404961172598 Z Z)) (K 175405865078007 (K 175405863210231 Z Z) Z)))) (K 177749907524790 (K 175408816000247 (K 175407171177702 (K 175407170636982 (K 175407170358390 Z Z) (K 175407170948310 Z Z)) (K 175408813550839 (K 175407173700855 Z Z) Z)) (K 175548502215894 (K 175408819932278 (K 175408817868023 Z Z) (K 175409189031030 Z Z)) (K 177749907246198 (K 175816199474390 Z Z) Z))) (K 178843144195190 (K 177749908425893 (K 177749908065510 (K 177749907836118 Z Z) (K 177749908343990 Z Z)) (K 177749915872503 (K 177749911710902 Z Z) Z)) (K 178843147537655 (K 178843144785110 (K 178843144473782 Z Z) (K 178843145014502 Z Z)) (K 179498092391928 (K 179498092178936 Z Z) Z)))))
noncomputable def t88 : CodeTree := (K 179500776852856 (K 179499636256504 (K 179499635903735 (K 179498092482040 (K 179498092432888 (K 179498092416504 Z Z) (K 179498092457464 Z Z)) (K 179499635731703 (K 179499635683064 Z Z) (K 179499635789047 Z Z))) (K 179499636002552 (K 179499636002040 (K 179499636002039 Z Z) (K 179499636002296 Z Z)) (K 179499636247799 (K 179499636240120 Z Z) Z))) (K 179499636346103 (K 179499636329720 (K 179499636313848 (K 179499636289272 Z Z) (K 179499636329719 Z Z)) (K 179499636330232 (K 179499636329976 Z Z) Z)) (K 179500776639863 (K 179500776533880 (K 179499636354808 Z Z) (K 179500776582519 Z Z)) (K 179500776852855 (K 179500776754551 Z Z) Z)))) (K 179500777484152 (K 179500777230072 (K 179500777180535 (K 179500776853368 (K 179500776852984 Z Z) (K 179500777024630 Z Z)) (K 179500777229944 (K 179500777229943 Z Z) Z)) (K 179500777443192 (K 179500777402232 (K 179500777230200 Z Z) (K 179500777410424 Z Z)) (K 179500777475960 (K 179500777459576 Z Z) Z))) (K 179501917490615 (K 179501750586743 (K 179501146606902 (K 179501146328246 Z Z) (K 179501750308087 Z Z)) (K 179501917433271 (K 179501917384632 Z Z) Z)) (K 179501917703672 (K 179501917703607 (K 179501917605303 Z Z) (K 179501917703608 Z Z)) (K 179501917875382 (K 179501917704120 Z Z) Z)))))
noncomputable def t89 : CodeTree := (K 179503192772568 (K 179501918580664 (K 179501918359352 (K 179501918080760 (K 179501918080695 (K 179501918031287 Z Z) (K 179501918080696 Z Z)) (K 179501918359351 (K 179501918080952 Z Z) Z)) (K 179501918539191 (K 179501918359480 (K 179501918359416 Z Z) (K 179501918523320 Z Z)) (K 179501918564280 (K 179501918547896 Z Z) Z))) (K 179503192453080 (K 179501918597048 (K 179501918596536 (K 179501918596535 Z Z) (K 179501918596600 Z Z)) (K 179501918629816 (K 179501918621111 Z Z) Z)) (K 179503192772055 (K 179503192559063 (K 179503192501719 Z Z) (K 179503192673751 Z Z)) (K 179503192772088 (K 179503192772056 Z Z) Z)))) (K 179503193706392 (K 179503193427799 (K 179503193149144 (K 179503193099735 (K 179503192943830 Z Z) (K 179503193149143 Z Z)) (K 179503193149400 (K 179503193149176 Z Z) Z)) (K 179503193517462 (K 179503193427832 (K 179503193427800 Z Z) (K 179503193427928 Z Z)) (K 179503193706391 (K 179503193664983 Z Z) Z))) (K 179503193984984 (K 179503193927640 (K 179503193706456 (K 179503193706424 Z Z) (K 179503193903064 Z Z)) (K 179503193968600 (K 179503193952216 Z Z) Z)) (K 179503428308343 (K 179503427554775 (K 179503193993176 Z Z) (K 179503428029687 Z Z)) (K 179503428816311 (K 179503428586935 Z Z) Z)))))
noncomputable def t90 : CodeTree := (K 179504133541864 (K 179504132673512 (K 179504132296184 (K 179504132083175 (K 179504131977192 (K 179503428898263 Z Z) (K 179504132025831 Z Z)) (K 179504132296167 (K 179504132197863 Z Z) (K 179504132296168 Z Z))) (K 179504132673255 (K 179504132467942 (K 179504132296680 Z Z) (K 179504132623847 Z Z)) (K 179504132673272 (K 179504132673256 Z Z) Z))) (K 179504133230503 (K 179504132952040 (K 179504132951912 (K 179504132951911 Z Z) (K 179504132951928 Z Z)) (K 179504133189095 (K 179504133041574 Z Z) Z)) (K 179504133541831 (K 179504133230520 (K 179504133230504 Z Z) (K 179504133230568 Z Z)) (K 179504133541848 (K 179504133541832 Z Z) Z)))) (K 179505272933815 (K 179504133763048 (K 179504133722088 (K 179504133689320 (K 179504133598695 Z Z) (K 179504133697512 Z Z)) (K 179504133754856 (K 179504133746664 Z Z) Z)) (K 179504904982456 (K 179504904425208 (K 179504904048120 Z Z) (K 179504904703864 Z Z)) (K 179504905523176 (K 179504905293784 Z Z) Z))) (K 179505274810344 (K 179505274081208 (K 179505273523960 (K 179505273146872 Z Z) (K 179505273802616 Z Z)) (K 179505274621928 (K 179505274392536 Z Z) Z)) (K 179505608478118 (K 179505374187191 (K 179505306701239 Z Z) (K 179505408020327 Z Z)) (K 179505609068263 (K 179505608691175 Z Z) Z)))))
noncomputable def t91 : CodeTree := (K 179506818125800 (K 179506079698904 (K 179505744154584 (K 179505743286008 (K 179505609936839 (K 179505609625511 Z Z) (K 179505742908920 Z Z)) (K 179505743843256 (K 179505743564664 Z Z) Z)) (K 179506078830328 (K 179506078182647 (K 179505744383976 Z Z) (K 179506078453240 Z Z)) (K 179506079387576 (K 179506079108984 Z Z) Z))) (K 179506549460952 (K 179506548592376 (K 179506179116279 (K 179506079928296 Z Z) (K 179506548215288 Z Z)) (K 179506549149624 (K 179506548871032 Z Z) Z)) (K 179506817306488 (K 179506816650744 (K 179506549690344 Z Z) (K 179506817027832 Z Z)) (K 179506817896408 (K 179506817585080 Z Z) Z)))) (K 179508327845848 (K 179507991989687 (K 179507857493880 (K 179507655888119 (K 179507621957112 Z Z) (K 179507722997496 Z Z)) (K 179507958435511 (K 179507924881319 Z Z) Z)) (K 179508326977272 (K 179508160073688 (K 179508092653496 Z Z) (K 179508326600184 Z Z)) (K 179508327534520 (K 179508327255928 Z Z) Z))) (K 179508663078840 (K 179508662144504 (K 179508328353720 (K 179508328075240 Z Z) (K 179508328435623 Z Z)) (K 179508662800248 (K 179508662521592 Z Z) Z)) (K 179508664012664 (K 179508663619560 (K 179508663390168 Z Z) (K 179508663807960 Z Z)) (K 179508863471063 (K 179508763184759 Z Z) Z)))))
noncomputable def t92 : CodeTree := (K 179509401275896 (K 179509400243671 (K 179509031620344 (K 179508865224647 (K 179508864405399 (K 179508864126807 Z Z) (K 179508864946119 Z Z)) (K 179508866084311 (K 179508865339223 Z Z) (K 179509031243256 Z Z))) (K 179509032718312 (K 179509032177592 (K 179509031899000 Z Z) (K 179509032488920 Z Z)) (K 179509400022520 (K 179509033193208 Z Z) Z))) (K 179509400997239 (K 179509400718584 (K 179509400513783 (K 179509400342008 Z Z) (K 179509400718583 Z Z)) (K 179509400719096 (K 179509400718840 Z Z) Z)) (K 179509401087415 (K 179509400997368 (K 179509400997240 Z Z) (K 179509400997752 Z Z)) (K 179509401275832 (K 179509401275831 Z Z) Z)))) (K 179509402004984 (K 179509401587672 (K 179509401587159 (K 179509401505207 (K 179509401276344 Z Z) (K 179509401545975 Z Z)) (K 179509401587192 (K 179509401587160 Z Z) Z)) (K 179509401816568 (K 179509401816551 (K 179509401644536 Z Z) (K 179509401816552 Z Z)) (K 179509401988600 (K 179509401817064 Z Z) Z))) (K 179509402824184 (K 179509402291704 (K 179509402176999 (K 179509402095096 Z Z) (K 179509402209784 Z Z)) (K 179509402471928 (K 179509402406392 Z Z) Z)) (K 179509402971607 (K 179509402906104 (K 179509402840568 Z Z) (K 179509402922488 Z Z)) (K 179509403012600 (K 179509402996216 Z Z) Z)))))
noncomputable def t93 : CodeTree := (K 179510072364984 (K 179509972241895 (K 179509771193783 (K 179509770374583 (K 179509769817335 (K 179509403094520 Z Z) (K 179509770095991 Z Z)) (K 179509770915303 (K 179509770685911 Z Z) Z)) (K 179509971422583 (K 179509772111319 (K 179509771275686 Z Z) (K 179509971143927 Z Z)) (K 179509972012503 (K 179509971701175 Z Z) Z))) (K 179510039629206 (K 179510038531414 (K 179509973265879 (K 179509972716791 Z Z) (K 179510038252758 Z Z)) (K 179510039350726 (K 179510038810006 Z Z) Z)) (K 179510071430648 (K 179510039825622 (K 179510039686533 Z Z) (K 179510039997894 Z Z)) (K 179510072086392 (K 179510071807736 Z Z) Z)))) (K 179511113092583 (K 179510642233080 (K 179510474083832 (K 179510072905704 (K 179510072676312 Z Z) (K 179510074191352 Z Z)) (K 179510543953143 (K 179510508014839 Z Z) Z)) (K 179510944779703 (K 179510776728951 (K 179510743174775 Z Z) (K 179510877392760 Z Z)) (K 179511011889080 (K 179510980160951 Z Z) Z))) (K 179511314419623 (K 179511313321655 (K 179511214911366 (K 179511146647528 Z Z) (K 179511312944567 Z Z)) (K 179511314190231 (K 179511313600311 Z Z) Z)) (K 179511950855799 (K 179511315705271 (K 179511314608039 Z Z) (K 179511950478711 Z Z)) (K 179511951724375 (K 179511951413047 Z Z) Z)))))
noncomputable def t94 : CodeTree := (K 179512689610167 (K 179512255852391 (K 179512253403047 (K 179512087457255 (K 179511953239415 (K 179511952142167 Z Z) (K 179511953706807 Z Z)) (K 179512252845799 (K 179512252468711 Z Z) (K 179512253124455 Z Z))) (K 179512255098823 (K 179512254336871 (K 179512253714375 Z Z) (K 179512255049704 Z Z)) (K 179512255672231 (K 179512255229415 Z Z) Z))) (K 179512354606823 (K 179512353787511 (K 179512255876583 (K 179512255860455 Z Z) (K 179512353131767 Z Z)) (K 179512354377431 (K 179512354066103 Z Z) Z)) (K 179512590912726 (K 179512356359863 (K 179512355892471 Z Z) (K 179512356515447 Z Z)) (K 179512689331575 (K 179512689052919 Z Z) Z)))) (K 179513193656296 (K 179513191992824 (K 179512692059511 (K 179512690150887 (K 179512689921495 Z Z) (K 179512691903927 Z Z)) (K 179512792100344 (K 179512692157687 Z Z) Z)) (K 179513193238488 (K 179513192648568 (K 179513192369912 Z Z) (K 179513192927160 Z Z)) (K 179513193656280 (K 179513193467880 Z Z) Z))) (K 179513326587640 (K 179513195474680 (K 179513195220920 (K 179513194753528 Z Z) (K 179513195376504 Z Z)) (K 179513326210552 (K 179513195556344 Z Z) Z)) (K 179513327685608 (K 179513327144888 (K 179513326866296 Z Z) (K 179513327456216 Z Z)) (K 179513328791416 (K 179513327964088 Z Z) Z)))))
noncomputable def t95 : CodeTree := (K 179514201386488 (K 179513729798072 (K 179513562566567 (K 179513561468599 (K 179513329667943 (K 179513328971256 Z Z) (K 179513561091511 Z Z)) (K 179513562337175 (K 179513561747255 Z Z) Z)) (K 179513728863736 (K 179513563852215 (K 179513563721623 Z Z) (K 179513728593143 Z Z)) (K 179513729519480 (K 179513729240824 Z Z) Z))) (K 179513829526775 (K 179513731624440 (K 179513730338792 (K 179513730109400 Z Z) (K 179513731534584 Z Z)) (K 179513731779798 (K 179513731763447 Z Z) Z)) (K 179514199560120 (K 179514199002872 (K 179514198625784 Z Z) (K 179514199281528 Z Z)) (K 179514200100840 (K 179514199871448 Z Z) Z)))) (K 179515508723175 (K 179514469821944 (K 179514467995576 (K 179514467438328 (K 179514467061240 Z Z) (K 179514467716984 Z Z)) (K 179514468536296 (K 179514468306904 Z Z) Z)) (K 179515507903863 (K 179515507248632 (K 179515507035575 Z Z) (K 179515507625207 Z Z)) (K 179515508493783 (K 179515508182455 Z Z) Z))) (K 179515911147480 (K 179515608288503 (K 179515541179574 (K 179515511090423 Z Z) (K 179515574734071 Z Z)) (K 179515809894264 (K 179515708952312 Z Z) Z)) (K 179516146257896 (K 179516012040103 (K 179515978485607 Z Z) (K 179516045594535 Z Z)) (K 179517184970232 (K 179516214652343 Z Z) Z)))))
noncomputable def t96 : CodeTree := (K 179517925928375 (K 179517288394103 (K 179517253889317 (K 179517186445288 (K 179517185904568 (K 179517185625976 Z Z) (K 179517186215896 Z Z)) (K 179517186723816 (K 179517186723768 Z Z) (K 179517187730936 Z Z))) (K 179517286879063 (K 179517286010487 (K 179517285633399 Z Z) (K 179517286567735 Z Z)) (K 179517287468903 (K 179517287108455 Z Z) Z))) (K 179517756329655 (K 179517690916246 (K 179517456863046 (K 179517455986519 Z Z) (K 179517556829623 Z Z)) (K 179517756051063 (K 179517755395319 Z Z) Z)) (K 179517758156023 (K 179517756870375 (K 179517756640983 Z Z) (K 179517757230823 Z Z)) (K 179517760081527 (K 179517758246102 Z Z) Z)))) (K 179518158982583 (K 179518093610936 (K 179518092185495 (K 179518091316919 (K 179518090939831 Z Z) (K 179518091595575 Z Z)) (K 179518092889783 (K 179518092414887 Z Z) Z)) (K 179518095740599 (K 179518093856150 (K 179518093700535 Z Z) (K 179518094757559 Z Z)) (K 179518158703991 (K 179518158425335 Z Z) Z))) (K 179518493273527 (K 179518162734455 (K 179518159523303 (K 179518159293911 Z Z) (K 179518159883751 Z Z)) (K 179518328581559 (K 179518162849015 Z Z) Z)) (K 179518493969591 (K 179518493764790 (K 179518493593015 Z Z) (K 179518493969590 Z Z)) (K 179518493969847 (K 179518493969655 Z Z) Z)))))
noncomputable def t97 : CodeTree := (K 179518495657399 (K 179518494895543 (K 179518494526903 (K 179518494248375 (K 179518494248247 (K 179518494248246 Z Z) (K 179518494248311 Z Z)) (K 179518494338487 (K 179518494248759 Z Z) Z)) (K 179518494838199 (K 179518494838166 (K 179518494796982 Z Z) (K 179518494838167 Z Z)) (K 179518494838679 (K 179518494838231 Z Z) Z))) (K 179518495255991 (K 179518495067623 (K 179518495067559 (K 179518495067558 Z Z) (K 179518495067575 Z Z)) (K 179518495239607 (K 179518495068071 Z Z) Z)) (K 179518495460791 (K 179518495395255 (K 179518495346103 Z Z) (K 179518495428006 Z Z)) (K 179518495624614 (K 179518495542711 Z Z) Z)))) (K 179518496443831 (K 179518496247223 (K 179518496157111 (K 179518496075191 (K 179518495722935 Z Z) (K 179518496091575 Z Z)) (K 179518496222614 (K 179518496173495 Z Z) Z)) (K 179518496353720 (K 179518496345527 (K 179518496263607 Z Z) (K 179518496353719 Z Z)) (K 179518496354232 (K 179518496353784 Z Z) Z))) (K 179518497074358 (K 179518496976182 (K 179518496517559 (K 179518496509334 Z Z) (K 179518496631990 Z Z)) (K 179518497050022 (K 179518497009062 Z Z) Z)) (K 179518497410487 (K 179518497279415 (K 179518497181111 Z Z) (K 179518497312183 Z Z)) (K 179518497590711 (K 179518497525175 Z Z) Z)))))
noncomputable def t98 : CodeTree := (K 179519066779128 (K 179518799121557 (K 179518796238134 (K 179518498393270 (K 179518498278710 (K 179518498262455 Z Z) (K 179518498385335 Z Z)) (K 179518498508215 (K 179518498491831 Z Z) (K 179518795959478 Z Z))) (K 179518797532342 (K 179518797057446 (K 179518796828054 Z Z) (K 179518797393318 Z Z)) (K 179518798499222 (K 179518798482871 Z Z) Z))) (K 179519064674168 (K 179519063805367 (K 179518800260406 (K 179518799400118 Z Z) (K 179518800383158 Z Z)) (K 179519064395512 (K 179519064018424 Z Z) Z)) (K 179519065853928 (K 179519065264088 (K 179519064952760 Z Z) (K 179519065493480 Z Z)) (K 179519066517464 (K 179519066517432 Z Z) Z)))) (K 179519568809960 (K 179519099047334 (K 179519068819192 (K 179519066869207 (K 179519066869175 Z Z) (K 179519068704632 Z Z)) (K 179519068999095 (K 179519068917240 Z Z) Z)) (K 179519567990648 (K 179519567334904 (K 179519370988983 Z Z) (K 179519567711992 Z Z)) (K 179519568580568 (K 179519568269240 Z Z) Z))) (K 179519970643832 (K 179519874305334 (K 179519570095608 (K 179519569284856 Z Z) (K 179519572315575 Z Z)) (K 179519970365176 (K 179519969988088 Z Z) Z)) (K 179519972052472 (K 179519971233752 (K 179519970922424 Z Z) (K 179519971463144 Z Z)) (K 179519974968759 (K 179519972748792 Z Z) Z)))))
noncomputable def t99 : CodeTree := (K 179521649463143 (K 179521044663735 (K 179520273453032 (K 179520272633720 (K 179520271977976 (K 179520241339734 Z Z) (K 179520272355064 Z Z)) (K 179520273223640 (K 179520272912312 Z Z) Z)) (K 179520809225463 (K 179520276958647 (K 179520274738680 Z Z) (K 179520708185592 Z Z)) (K 179521011109687 (K 179520943443704 Z Z) Z))) (K 179521585581366 (K 179521380519896 (K 179521246302039 (K 179521078218680 Z Z) (K 179521313410903 Z Z)) (K 179521583361399 (K 179521414303720 Z Z) Z)) (K 179521648955223 (K 179521648086647 (K 179521647709559 Z Z) (K 179521648643895 Z Z)) (K 179521649373048 (K 179521649184615 Z Z) Z)))) (K 179522020585143 (K 179522016808183 (K 179521651396455 (K 179521650470263 (K 179521650339671 Z Z) (K 179521650937638 Z Z)) (K 179521653435767 (K 179521652690230 Z Z) Z)) (K 179522018283239 (K 179522017742519 (K 179522017463927 Z Z) (K 179522018053847 Z Z)) (K 179522019568887 (K 179522019438295 Z Z) Z))) (K 179522286718823 (K 179522285620855 (K 179522284973174 (K 179522021788854 Z Z) (K 179522285243767 Z Z)) (K 179522286489431 (K 179522286178103 Z Z) Z)) (K 179522288143478 (K 179522287914615 (K 179522287193976 Z Z) (K 179522288004471 Z Z)) (K 179522290126390 (K 179522288159829 Z Z) Z)))))
noncomputable def t100 : CodeTree := (K 179523328191992 (K 179522924253031 (K 179522522754519 (K 179522520780151 (K 179522291084919 (K 179522290297909 Z Z) (K 179522520501495 Z Z)) (K 179522521370071 (K 179522521058743 Z Z) (K 179522521599463 Z Z))) (K 179522923155063 (K 179522525965559 (K 179522523901367 Z Z) (K 179522922777975 Z Z)) (K 179522924023639 (K 179522923712311 Z Z) Z))) (K 179523326365624 (K 179523325431288 (K 179522925538679 (K 179522924908408 Z Z) (K 179522927758646 Z Z)) (K 179523326087032 (K 179523325808376 Z Z) Z)) (K 179523327299448 (K 179523326906344 (K 179523326676952 Z Z) (K 179523327184872 Z Z)) (K 179523328061400 (K 179523327299560 Z Z) Z)))) (K 179523733065143 (K 179523331395064 (K 179523329208248 (K 179523329118184 (K 179523328659367 Z Z) (K 179523329150840 Z Z)) (K 179523331272440 (K 179523330411959 Z Z) Z)) (K 179523628666327 (K 179523628076407 (K 179523627797751 Z Z) (K 179523628354999 Z Z)) (K 179523730845176 (K 179523628895719 Z Z) Z))) (K 179523898437496 (K 179523896790968 (K 179523896233720 (K 179523895856632 Z Z) (K 179523896512376 Z Z)) (K 179523897331688 (K 179523897102296 Z Z) Z)) (K 179523899314023 (K 179523898486615 (K 179523898437592 Z Z) (K 179523898617336 Z Z)) (K 179523902017400 (K 179523900837303 Z Z) Z)))))
noncomputable def t101 : CodeTree := (K 179525880548791 (K 179525574233976 (K 179524838141432 (K 179524836315064 (K 179524835757816 (K 179524835380728 Z Z) (K 179524836036472 Z Z)) (K 179524836855784 (K 179524836626392 Z Z) Z)) (K 179525343677879 (K 179524839100344 (K 179524839100280 Z Z) (K 179524840361399 Z Z)) (K 179525573955320 (K 179525573578232 Z Z) Z))) (K 179525875568120 (K 179525576338936 (K 179525574823896 (K 179525574512568 Z Z) (K 179525575053288 Z Z)) (K 179525744266454 (K 179525578558903 Z Z) Z)) (K 179525876813784 (K 179525876223864 (K 179525875945208 Z Z) (K 179525876502456 Z Z)) (K 179525878328824 (K 179525877043176 Z Z) Z)))) (K 179526782471351 (K 179526447468007 (K 179526446648695 (K 179526445993464 (K 179526445722871 Z Z) (K 179526446370039 Z Z)) (K 179526447238615 (K 179526446927287 Z Z) Z)) (K 179526782192758 (K 179526715362486 (K 179526647975800 Z Z) (K 179526748917175 Z Z)) (K 179526782471350 (K 179526782430455 Z Z) Z))) (K 179526984109783 (K 179526782782678 (K 179526782471607 (K 179526782471415 Z Z) (K 179526782471863 Z Z)) (K 179526816026552 (K 179526783012070 Z Z) Z)) (K 179527219220199 (K 179527118327768 (K 179527051218647 Z Z) (K 179527185665767 Z Z)) (K 179527388278007 (K 179527252774888 Z Z) Z)))))
noncomputable def t102 : CodeTree := (K 179528527023479 (K 179528359530167 (K 179528226328552 (K 179528225312696 (K 179528224755448 (K 179528224378360 Z Z) (K 179528225034104 Z Z)) (K 179528225853416 (K 179528225624024 Z Z) (K 179528226328312 Z Z))) (K 179528296467638 (K 179528229359031 (K 179528227139064 Z Z) (K 179528294247671 Z Z)) (K 179528359251575 (K 179528358595831 Z Z) Z))) (K 179528361512150 (K 179528360431270 (K 179528360070887 (K 179528359841495 Z Z) (K 179528360349367 Z Z)) (K 179528361356535 (K 179528361094904 Z Z) Z)) (K 179528397130934 (K 179528363716279 (K 179528363576502 Z Z) (K 179528394910967 Z Z)) (K 179528526744823 (K 179528461888726 Z Z) Z)))) (K 179528728350327 (K 179528727694583 (K 179528696900855 (K 179528527613399 (K 179528527302071 Z Z) (K 179528527842791 Z Z)) (K 179528727375095 (K 179528699120822 Z Z) Z)) (K 179528728349815 (K 179528728071415 (K 179528727866615 Z Z) (K 179528728349814 Z Z)) (K 179528728350071 (K 179528728349943 Z Z) Z))) (K 179528728857782 (K 179528728628471 (K 179528728628406 (K 179528728439990 Z Z) (K 179528728628407 Z Z)) (K 179528728628919 (K 179528728628663 Z Z) Z)) (K 179528728939991 (K 179528728939735 (K 179528728939734 Z Z) (K 179528728939767 Z Z)) (K 179528728997111 (K 179528728940247 Z Z) Z)))))
noncomputable def t103 : CodeTree := (K 179528730610902 (K 179528729824503 (K 179528729447671 (K 179528729169639 (K 179528729169143 (K 179528729169127 Z Z) (K 179528729169383 Z Z)) (K 179528729357559 (K 179528729341175 Z Z) Z)) (K 179528729685239 (K 179528729562359 (K 179528729529574 Z Z) (K 179528729644279 Z Z)) (K 179528729758967 (K 179528729726182 Z Z) Z))) (K 179528730365175 (K 179528730275063 (K 179528730193143 (K 179528730176759 Z Z) (K 179528730258679 Z Z)) (K 179528730348791 (K 179528730324182 Z Z) Z)) (K 179528730455544 (K 179528730455287 (K 179528730447095 Z Z) (K 179528730455288 Z Z)) (K 179528730594551 (K 179528730455800 Z Z) Z)))) (K 179528731692279 (K 179528731282679 (K 179528731077750 (K 179528730840246 (K 179528730619127 Z Z) (K 179528730922166 Z Z)) (K 179528731151590 (K 179528731110630 Z Z) Z)) (K 179528731512055 (K 179528731413751 (K 179528731380983 Z Z) (K 179528731471030 Z Z)) (K 179528731626743 (K 179528731577591 Z Z) Z))) (K 179528732634294 (K 179528732445878 (K 179528732355831 (K 179528732118198 Z Z) (K 179528732380278 Z Z)) (K 179528732576950 (K 179528732535990 Z Z) Z)) (K 179528732675511 (K 179528732675255 (K 179528732675254 Z Z) (K 179528732675319 Z Z)) (K 179528732748982 (K 179528732675767 Z Z) Z)))))
noncomputable def t104 : CodeTree := (K 179528900586678 (K 179528734403831 (K 179528733600886 (K 179528733035767 (K 179528732970231 (K 179528732937463 Z Z) (K 179528733011062 Z Z)) (K 179528733428854 (K 179528733109495 Z Z) (K 179528733445238 Z Z))) (K 179528733953271 (K 179528733756534 (K 179528733609078 Z Z) (K 179528733854967 Z Z)) (K 179528734223607 (K 179528733994231 Z Z) Z))) (K 179528896711894 (K 179528735149303 (K 179528735050999 (K 179528734477559 Z Z) (K 179528735124727 Z Z)) (K 179528896400566 (K 179528896121974 Z Z) Z)) (K 179528898317559 (K 179528897219766 (K 179528896941286 Z Z) (K 179528897301669 Z Z)) (K 179528900447414 (K 179528898383062 Z Z) Z)))) (K 179529034567351 (K 179529031159784 (K 179529030340472 (K 179529029684728 (K 179529029414135 Z Z) (K 179529030061816 Z Z)) (K 179529030930392 (K 179529030619064 Z Z) Z)) (K 179529032584439 (K 179529032355800 (K 179529032355576 Z Z) (K 179529032445432 Z Z)) (K 179529032600790 (K 179529032584663 Z Z) Z))) (K 179529506925815 (K 179529037163767 (K 179529034738870 (K 179529034665399 Z Z) (K 179529037114872 Z Z)) (K 179529131822310 (K 179529097727158 Z Z) Z)) (K 179529802682071 (K 179529802092151 (K 179529801436407 Z Z) (K 179529802370743 Z Z)) (K 179529803189943 (K 179529802911463 Z Z) Z)))))
noncomputable def t105 : CodeTree := (K 179530678832567 (K 179530343287990 (K 179530338307319 (K 179529805156088 (K 179529804197111 (K 179529804066390 Z Z) (K 179529804893798 Z Z)) (K 179529807597175 (K 179529806417078 Z Z) Z)) (K 179530339782375 (K 179530339241655 (K 179530338963063 Z Z) (K 179530339552983 Z Z)) (K 179530342305528 (K 179530341068023 Z Z) Z))) (K 179530675605432 (K 179530674786232 (K 179530674228984 (K 179530673851896 Z Z) (K 179530674507640 Z Z)) (K 179530675326952 (K 179530675097560 Z Z) Z)) (K 179530676768215 (K 179530675801848 (K 179530675687335 Z Z) (K 179530676612600 Z Z)) (K 179530677669816 (K 179530677669624 Z Z) Z)))) (K 179531816766711 (K 179531517693367 (K 179530681405176 (K 179530679758455 (K 179530678972344 Z Z) (K 179530681330935 Z Z)) (K 179531349920950 (K 179530980822198 Z Z) Z)) (K 179531815636663 (K 179531814702327 (K 179531520191735 Z Z) (K 179531815358071 Z Z)) (K 179531816177383 (K 179531815947991 Z Z) Z))) (K 179531983130488 (K 179531982204151 (K 179531819682998 (K 179531817463031 Z Z) (K 179531820044024 Z Z)) (K 179531982851832 (K 179531982474744 Z Z) Z)) (K 179531985055608 (K 179531983720408 (K 179531983409080 Z Z) (K 179531983949800 Z Z)) (K 179531985145592 (K 179531985104727 Z Z) Z)))))
noncomputable def t106 : CodeTree := (K 179532929477879 (K 179532486724790 (K 179531987718008 (K 179531987357367 (K 179531985390806 (K 179531985374455 Z Z) (K 179531985932135 Z Z)) (K 179531987528886 (K 179531987455415 Z Z) (K 179531987717880 Z Z))) (K 179532050517174 (K 179531989953783 (K 179531988635512 Z Z) (K 179531990429432 Z Z)) (K 179532486446198 (K 179532088888438 Z Z) Z))) (K 179532922375928 (K 179532492090615 (K 179532487265510 (K 179532487036118 Z Z) (K 179532492025079 Z Z)) (K 179532921998840 (K 179532560379127 Z Z) Z)) (K 179532923473896 (K 179532922933176 (K 179532922654584 Z Z) (K 179532923244504 Z Z)) (K 179532926979511 (K 179532924759544 Z Z) Z)))) (K 179533929566136 (K 179533057691111 (K 179533056871799 (K 179532990041527 (K 179532955929847 Z Z) (K 179533056593143 Z Z)) (K 179533057461719 (K 179533057150391 Z Z) Z)) (K 179533761514871 (K 179533627019000 (K 179533526355191 Z Z) (K 179533727960439 Z Z)) (K 179533896011191 (K 179533828624248 Z Z) Z))) (K 179534231276919 (K 179534097649111 (K 179534030540247 (K 179533996985815 Z Z) (K 179534064094679 Z Z)) (K 179534230998263 (K 179534198312407 Z Z) Z)) (K 179534231866872 (K 179534231866839 (K 179534231555511 Z Z) (K 179534231866840 Z Z)) (K 179534232096231 (K 179534231867352 Z Z) Z)))))
noncomputable def t107 : CodeTree := (K 179535204076791 (K 179534768967143 (K 179534634520023 (K 179534633651447 (K 179534299205095 (K 179534265650663 Z Z) (K 179534332760040 Z Z)) (K 179534634208695 (K 179534633930103 Z Z) Z)) (K 179534768147831 (K 179534635027960 (K 179534634749415 Z Z) (K 179534767869175 Z Z)) (K 179534768737751 (K 179534768426423 Z Z) Z))) (K 179535070728152 (K 179535069859576 (K 179534773398903 (K 179534769442296 Z Z) (K 179535069482488 Z Z)) (K 179535070416824 (K 179535070138232 Z Z) Z)) (K 179535072243192 (K 179535071546872 (K 179535070957544 Z Z) (K 179535071547368 Z Z)) (K 179535076961527 (K 179535074463159 Z Z) Z)))) (K 179535339392487 (K 179535206198776 (K 179535205174759 (K 179535204634039 (K 179535204355447 Z Z) (K 179535204945367 Z Z)) (K 179535205535142 (K 179535205453239 Z Z) Z)) (K 179535338573175 (K 179535211089143 (K 179535208820151 Z Z) (K 179535338294519 Z Z)) (K 179535339163095 (K 179535338851767 Z Z) Z))) (K 179535346191607 (K 179535342800311 (K 179535340588536 (K 179535339867383 Z Z) (K 179535341735159 Z Z)) (K 179535345470711 (K 179535343823990 Z Z) Z)) (K 179535540178872 (K 179535539621624 (K 179535539244536 Z Z) (K 179535539900280 Z Z)) (K 179535540719592 (K 179535540490200 Z Z) Z)))))
noncomputable def t108 : CodeTree := (K 179536612773368 (K 179535975828727 (K 179535808613815 (K 179535576026551 (K 179535544225207 (K 179535542005720 Z Z) (K 179535546723575 Z Z)) (K 179535808056567 (K 179535609834743 Z Z) (K 179535808335223 Z Z))) (K 179535811399160 (K 179535809154535 (K 179535808925143 Z Z) (K 179535809433015 Z Z)) (K 179535878565303 (K 179535815421175 Z Z) Z))) (K 179536445869431 (K 179535976926695 (K 179535976385975 (K 179535976107383 Z Z) (K 179535976697303 Z Z)) (K 179536445590775 (K 179535979269624 Z Z) Z)) (K 179536449211896 (K 179536446459351 (K 179536446148023 Z Z) (K 179536446688743 Z Z)) (K 179536612666872 (K 179536453086455 Z Z) Z)))) (K 179536613920184 (K 179536613641592 (K 179536613363192 (K 179536613362935 (K 179536612986360 Z Z) (K 179536613362936 Z Z)) (K 179536613641591 (K 179536613363448 Z Z) Z)) (K 179536613805495 (K 179536613642104 (K 179536613641720 Z Z) (K 179536613698999 Z Z)) (K 179536613920183 (K 179536613879223 Z Z) Z))) (K 179536614232024 (K 179536614231511 (K 179536613920696 (K 179536613920248 Z Z) (K 179536614141367 Z Z)) (K 179536614231544 (K 179536614231512 Z Z) Z)) (K 179536614461416 (K 179536614460904 (K 179536614460903 Z Z) (K 179536614460920 Z Z)) (K 179536614567351 (K 179536614550950 Z Z) Z)))))
noncomputable def t109 : CodeTree := (K 179536616369527 (K 179536615083495 (K 179536614821303 (K 179536614739896 (K 179536614739384 (K 179536614739383 Z Z) (K 179536614739448 Z Z)) (K 179536614821287 (K 179536614821286 Z Z) Z)) (K 179536614936056 (K 179536614821799 (K 179536614821351 Z Z) (K 179536614854136 Z Z)) (K 179536615075320 (K 179536615050744 Z Z) Z))) (K 179536615747064 (K 179536615566840 (K 179536615116280 (K 179536615108071 Z Z) (K 179536615484920 Z Z)) (K 179536615656952 (K 179536615615959 Z Z) Z)) (K 179536616140215 (K 179536615902679 (K 179536615837176 Z Z) (K 179536615910904 Z Z)) (K 179536616361399 (K 179536616213943 Z Z) Z)))) (K 179536617393591 (K 179536616861111 (K 179536616705528 (K 179536616467703 (K 179536616443367 Z Z) (K 179536616672760 Z Z)) (K 179536616803832 (K 179536616762807 Z Z) Z)) (K 179536616984056 (K 179536616918968 (K 179536616918520 Z Z) (K 179536616934839 Z Z)) (K 179536617237943 (K 179536617024951 Z Z) Z))) (K 179536617967031 (K 179536617762231 (K 179536617647608 (K 179536617434551 Z Z) (K 179536617672055 Z Z)) (K 179536617868727 (K 179536617786615 Z Z) Z)) (K 179536618106360 (K 179536618106295 (K 179536618065335 Z Z) (K 179536618106296 Z Z)) (K 179536618229240 (K 179536618106808 Z Z) Z)))))
noncomputable def t110 : CodeTree := (K 179536622128632 (K 179536619769336 (K 179536619048311 (K 179536618401272 (K 179536618376567 (K 179536618368504 Z Z) (K 179536618392951 Z Z)) (K 179536618826999 (K 179536618737015 Z Z) (K 179536618892663 Z Z))) (K 179536619695608 (K 179536619286008 (K 179536619146744 Z Z) (K 179536619515384 Z Z)) (K 179536619744503 (K 179536619736568 Z Z) Z))) (K 179536620858615 (K 179536620506359 (K 179536620375287 (K 179536620342776 Z Z) (K 179536620465399 Z Z)) (K 179536620727543 (K 179536620539384 Z Z) Z)) (K 179536621260280 (K 179536621219063 (K 179536620940792 Z Z) (K 179536621227255 Z Z)) (K 179536622013944 (K 179536621489656 Z Z) Z)))) (K 179537023913207 (K 179537016016119 (K 179536819113207 (K 179536647785943 (K 179536622267896 Z Z) (K 179536790162936 Z Z)) (K 179536957935096 (K 179536852749751 Z Z) Z)) (K 179537017114087 (K 179537016573367 (K 179537016294775 Z Z) (K 179537016884695 Z Z)) (K 179537020882424 (K 179537017588983 Z Z) Z))) (K 179537219726840 (K 179537217900472 (K 179537217343224 (K 179537216966136 Z Z) (K 179537217621880 Z Z)) (K 179537218441192 (K 179537218211800 Z Z) Z)) (K 179537224445175 (K 179537222307320 (K 179537221946807 Z Z) (K 179537222307704 Z Z)) (K 179537226370552 (K 179537225198839 Z Z) Z)))))
noncomputable def t111 : CodeTree := (K 179538089381368 (K 179537821879478 (K 179537755311847 (K 179537754492535 (K 179537662578168 (K 179537289981046 Z Z) (K 179537753836791 Z Z)) (K 179537755082455 (K 179537754771127 Z Z) Z)) (K 179537763241207 (K 179537758817462 (K 179537756597495 Z Z) (K 179537762340600 Z Z)) (K 179537821600886 (K 179537788325046 Z Z) Z))) (K 179537922854359 (K 179537921985783 (K 179537822420198 (K 179537822190806 Z Z) (K 179537829481719 Z Z)) (K 179537922543031 (K 179537922264439 Z Z) Z)) (K 179538089012471 (K 179537928392184 (K 179537923083751 Z Z) (K 179538088742135 Z Z)) (K 179538089111032 (K 179538089061880 Z Z) Z)))) (K 179538090036728 (K 179538089757944 (K 179538089667831 (K 179538089528567 (K 179538089422071 Z Z) (K 179538089618679 Z Z)) (K 179538089757943 (K 179538089708791 Z Z) Z)) (K 179538089987319 (K 179538089758456 (K 179538089758200 Z Z) (K 179538089888886 Z Z)) (K 179538090036600 (K 179538090036599 Z Z) Z))) (K 179538090577143 (K 179538090315256 (K 179538090315191 (K 179538090037112 Z Z) (K 179538090315192 Z Z)) (K 179538090380535 (K 179538090315704 Z Z) Z)) (K 179538090627032 (K 179538090626520 (K 179538090626519 Z Z) (K 179538090626552 Z Z)) (K 179538090855912 (K 179538090855911 Z Z) Z)))))
noncomputable def t112 : CodeTree := (K 179538092674262 (K 179538091494904 (K 179538091330807 (K 179538091085047 (K 179538090921207 (K 179538090856424 Z Z) (K 179538091044344 Z Z)) (K 179538091216359 (K 179538091134456 Z Z) (K 179538091249144 Z Z))) (K 179538091379959 (K 179538091331064 (K 179538091330808 Z Z) (K 179538091331320 Z Z)) (K 179538091445752 (K 179538091429111 Z Z) Z))) (K 179538092051960 (K 179538091879928 (K 179538091511288 (K 179538091503079 Z Z) (K 179538091642103 Z Z)) (K 179538092010967 (K 179538091961848 Z Z) Z)) (K 179538092305912 (K 179538092281336 (K 179538092142072 Z Z) (K 179538092297687 Z Z)) (K 179538092608951 (K 179538092444919 Z Z) Z)))) (K 179538093313528 (K 179538093157815 (K 179538092920055 (K 179538092838375 (K 179538092764535 Z Z) (K 179538092862711 Z Z)) (K 179538093100536 (K 179538093067768 Z Z) Z)) (K 179538093199096 (K 179538093198584 (K 179538093198583 Z Z) (K 179538093198840 Z Z)) (K 179538093288695 (K 179538093272311 Z Z) Z))) (K 179538094181623 (K 179538093894903 (K 179538093379064 (K 179538093370872 Z Z) (K 179538093518071 Z Z)) (K 179538094067063 (K 179538094042616 Z Z) Z)) (K 179538094435767 (K 179538094263735 (K 179538094214391 Z Z) (K 179538094362039 Z Z)) (K 179538094624248 (K 179538094501368 Z Z) Z)))))
noncomputable def t113 : CodeTree := (K 179538096196855 (K 179538095303798 (K 179538095139958 (K 179538094959863 (K 179538094787959 (K 179538094779896 Z Z) (K 179538094796280 Z Z)) (K 179538095132023 (K 179538095033462 Z Z) Z)) (K 179538095287543 (K 179538095287414 (K 179538095222007 Z Z) (K 179538095287415 Z Z)) (K 179538095287927 (K 179538095287671 Z Z) Z))) (K 179538095910392 (K 179538095681016 (K 179538095516790 (K 179538095443319 Z Z) (K 179538095541752 Z Z)) (K 179538095803639 (K 179538095770871 Z Z) Z)) (K 179538096131319 (K 179538096090872 (K 179538096090616 Z Z) (K 179538096106743 Z Z)) (K 179538096172279 (K 179538096164344 Z Z) Z)))) (K 179538096934392 (K 179538096737784 (K 179538096540919 (K 179538096393463 (K 179538096303351 Z Z) (K 179538096499959 Z Z)) (K 179538096712951 (K 179538096614647 Z Z) Z)) (K 179538096925943 (K 179538096786679 (K 179538096770295 Z Z) (K 179538096860407 Z Z)) (K 179538096934136 (K 179538096934135 Z Z) Z))) (K 179538097655031 (K 179538097335800 (K 179538097122551 (K 179538096934648 Z Z) (K 179538097253623 Z Z)) (K 179538097646839 (K 179538097614071 Z Z) Z)) (K 179538097802487 (K 179538097655288 (K 179538097655032 Z Z) (K 179538097655544 Z Z)) (K 179538098408952 (K 179538097884664 Z Z) Z)))))
noncomputable def t114 : CodeTree := (K 179539037179127 (K 179539030150615 (K 179538535353848 (K 179538099064055 (K 179538098933240 (K 179538098785784 Z Z) (K 179538099047928 Z Z)) (K 179538468244984 (K 179538224844247 Z Z) (K 179538499423479 Z Z))) (K 179539029282039 (K 179538669210871 (K 179538566884599 Z Z) (K 179538936114423 Z Z)) (K 179539029839287 (K 179539029560695 Z Z) Z))) (K 179539032722679 (K 179539030854903 (K 179539030658487 (K 179539030380007 Z Z) (K 179539030740390 Z Z)) (K 179539031821783 (K 179539031027175 Z Z) Z)) (K 179539035655415 (K 179539034312055 (K 179539034025399 Z Z) (K 179539034811510 Z Z)) (K 179539036859896 (K 179539036458231 Z Z) Z)))) (K 182937892433335 (K 181599674338422 (K 180363729735160 (K 179539038670328 (K 179539038309880 Z Z) (K 179539072224760 Z Z)) (K 181050934267127 (K 181050924879608 Z Z) Z)) (K 182937891540407 (K 182800453479863 (K 181738119925624 Z Z) (K 182825317354678 Z Z)) (K 182937892196151 (K 182937891917495 Z Z) Z))) (K 182972587756983 (K 182962756308150 (K 182940107067303 (K 182939167543191 Z Z) (K 182945375112631 Z Z)) (K 182968963878327 (K 182964702465206 Z Z) Z)) (K 183386381323478 (K 182974064151991 (K 182973762161846 Z Z) (K 182975070785464 Z Z)) (K 184314495667687 (K 183524826910680 Z Z) Z)))))
noncomputable def t115 : CodeTree := (K 187098248220152 (K 186410039004407 (K 184346977832423 (K 184319765188071 (K 184314496602023 (K 184314496323431 Z Z) (K 184314496913351 Z Z)) (K 184339092540646 (K 184328858439078 Z Z) Z)) (K 186410037988534 (K 184349460860904 (K 184348454227431 Z Z) (K 186410037709942 Z Z)) (K 186410038529254 (K 186410038299862 Z Z) Z))) (K 187098239700952 (K 187098238832376 (K 186411053452535 (K 186410042961014 Z Z) (K 187098238455288 Z Z)) (K 187098239389624 (K 187098239111032 Z Z) Z)) (K 187098243435959 (K 187098240585704 (K 187098239930344 Z Z) (K 187098241215992 Z Z)) (K 187098247859704 (K 187098245934327 Z Z) Z)))) (K 189286894865638 (K 189276659944758 (K 189267567283671 (K 189267566693751 (K 189267566415095 Z Z) (K 189267566972343 Z Z)) (K 189276659666102 (K 189267567513063 Z Z) Z)) (K 189286894046326 (K 189276660764070 (K 189276660534678 Z Z) (K 189276662050231 Z Z)) (K 189286894636246 (K 189286894324918 Z Z) Z))) (K 190082435747063 (K 189297266691511 (K 189286898371766 (K 189286896151799 Z Z) (K 189297264471544 Z Z)) (K 190082435419383 (K 189297269189879 Z Z) Z)) (K 190084717498039 (K 190083576647287 (K 190083576270199 Z Z) (K 190084717120951 Z Z)) (K 190084718013879 (K 190084717776695 Z Z) Z)))))
noncomputable def t116 : CodeTree := (K 190115856879063 (K 190101293665590 (K 190086932959175 (K 190086931713511 (K 190085992845143 (K 190085992566487 Z Z) (K 190085993123735 Z Z)) (K 190086932369255 (K 190086932090599 Z Z) (K 190086932647847 Z Z))) (K 190092201004503 (K 190092200414583 (K 190092200135927 Z Z) (K 190092200693175 Z Z)) (K 190101293386934 (K 190092201233895 Z Z) Z))) (K 190111528357078 (K 190109581888694 (K 190101294484902 (K 190101294255510 Z Z) (K 190101295771063 Z Z)) (K 190111528045750 (K 190111527767158 Z Z) Z)) (K 190115856010487 (K 190111529872631 (K 190111528586470 Z Z) (K 190111532092598 Z Z)) (K 190115856567735 (K 190115856289143 Z Z) Z)))) (K 190120621608150 (K 190119413878247 (K 190119413058935 (K 190117031284183 (K 190115857108455 Z Z) (K 190119412780279 Z Z)) (K 190119413648855 (K 190119413337527 Z Z) Z)) (K 190119417523639 (K 190119414238630 (K 190119414156727 Z Z) (K 190119415778710 Z Z)) (K 190120621296822 (K 190120621018230 Z Z) Z))) (K 190120890273255 (K 190120889453943 (K 190120628899063 (K 190120621837542 Z Z) (K 190120889175287 Z Z)) (K 190120890043863 (K 190120889732535 Z Z) Z)) (K 190120896351479 (K 190120892615927 (K 190120890748151 Z Z) (K 190120894704758 Z Z)) (K 190121895431672 (K 190120897072375 Z Z) Z)))))
noncomputable def t117 : CodeTree := (K 192595804073207 (K 191907596127414 (K 190121900412343 (K 190121896906728 (K 190121896366008 (K 190121896087416 Z Z) (K 190121896677336 Z Z)) (K 190121898356696 (K 190121898192376 Z Z) Z)) (K 190121905130743 (K 190121903967736 (K 190121902910711 Z Z) (K 190121904836088 Z Z)) (K 191907595848822 (K 190121905196536 Z Z) Z))) (K 192595797249912 (K 191908611591415 (K 191907596668134 (K 191907596438742 Z Z) (K 191907599011063 Z Z)) (K 192595796971256 (K 192595796594168 Z Z) Z)) (K 192595799354872 (K 192595797839832 (K 192595797528504 Z Z) (K 192595798069224 Z Z)) (K 192595801574839 (K 192595800592312 Z Z) Z)))) (K 195720989937495 (K 195718573739639 (K 195717432511735 (K 192595806359032 (K 192595805998584 Z Z) (K 193970191109559 Z Z)) (K 195718573362551 (K 195717432839415 Z Z) Z)) (K 195719715106231 (K 195719714590391 (K 195719714213303 Z Z) (K 195719714869047 Z Z)) (K 195720989658839 (K 195720989281751 Z Z) Z))) (K 195721930231655 (K 195721929461607 (K 195721928805863 (K 195720990216087 Z Z) (K 195721929182951 Z Z)) (K 195721930051527 (K 195721929740199 Z Z) Z)) (K 195726459899735 (K 195726459031159 (K 195726458654071 Z Z) (K 195726459588407 Z Z)) (K 195726460317527 (K 195726460129127 Z Z) Z)))))
noncomputable def t118 : CodeTree := (K 195736291577254 (K 195730049355366 (K 195727197785527 (K 195726661734214 (K 195726660914966 (K 195726660357718 Z Z) (K 195726661455686 Z Z)) (K 195727197228279 (K 195726662593878 Z Z) (K 195727197506935 Z Z))) (K 195727199481174 (K 195727198326247 (K 195727198096855 Z Z) (K 195727199432055 Z Z)) (K 195730048978278 (K 195729011420933 Z Z) Z))) (K 195730052370022 (K 195730051608390 (K 195730050223942 (K 195730049912614 Z Z) (K 195730051559271 Z Z)) (K 195730052181798 (K 195730051738982 Z Z) Z)) (K 195736290479286 (K 195731360231190 (K 195730052386150 Z Z) (K 195735487425813 Z Z)) (K 195736291347862 (K 195736290757942 Z Z) Z)))) (K 195741124177767 (K 195740319264086 (K 195736293559589 (K 195736292732181 (K 195736292683062 Z Z) (K 195736292863415 Z Z)) (K 195739815947862 (K 195739177029463 Z Z) Z)) (K 195741123186519 (K 195741122317943 (K 195741121940855 Z Z) (K 195741122875191 Z Z)) (K 195741123694439 (K 195741123415911 Z Z) Z))) (K 195741127782007 (K 195741125627751 (K 195741124701559 (K 195741124570967 Z Z) (K 195741125168934 Z Z)) (K 195741126921526 (K 195741125717815 Z Z) Z)) (K 195746524859510 (K 195744578981046 (K 195741127904631 Z Z) (K 195746258398293 Z Z)) (K 195746525449430 (K 195746525138102 Z Z) Z)))))
noncomputable def t119 : CodeTree := (K 195755889347942 (K 195754411330982 (K 195752028376535 (K 195746527661157 (K 195746526833749 (K 195746526784630 Z Z) (K 195746526964983 Z Z)) (K 195746530364534 (K 195746529184950 Z Z) Z)) (K 195754410741207 (K 195754410151287 (K 195754409872631 Z Z) (K 195754410429879 Z Z)) (K 195754411249079 (K 195754410970599 Z Z) Z))) (K 195755886546295 (K 195754414615991 (K 195754412125526 (K 195754412076407 Z Z) (K 195754412952934 Z Z)) (K 195755886267639 (K 195754415656311 Z Z) Z)) (K 195755887840503 (K 195755887136215 (K 195755886824887 Z Z) (K 195755887365607 Z Z)) (K 195755888520534 (K 195755888471415 Z Z) Z)))) (K 195756895284728 (K 195756892901112 (K 195755893443831 (K 195755891797110 (K 195755889708279 Z Z) (K 195755892051319 Z Z)) (K 195756892524024 (K 195755894164727 Z Z) Z)) (K 195756893999080 (K 195756893458360 (K 195756893179768 Z Z) (K 195756893769688 Z Z)) (K 195756895154007 (K 195756895104888 Z Z) Z))) (K 195756902288888 (K 195756898684792 (K 195756897504695 (K 195756895981415 Z Z) (K 195756897939320 Z Z)) (K 195756901928440 (K 195756900003063 Z Z) Z)) (K 198878528769271 (K 198876984896759 (K 196443086564470 Z Z) (K 198878528441591 Z Z)) (K 198879669292407 (K 198879669021814 Z Z) Z)))))
noncomputable def t120 : CodeTree := (K 198888295451895 (K 198883025112807 (K 198882084941014 (K 198880810798903 (K 198880810143159 (K 198880809872566 Z Z) (K 198880810520247 Z Z)) (K 198880811036087 (K 198880811019959 Z Z) (K 198880811060406 Z Z))) (K 198882086145943 (K 198882085588695 (K 198882085211607 Z Z) (K 198882085867351 Z Z)) (K 198883024735719 (K 198883024465126 Z Z) Z))) (K 198887924928215 (K 198887923682551 (K 198883025670055 (K 198883025391463 Z Z) (K 198883025981383 Z Z)) (K 198887924616887 (K 198887924338295 Z Z) Z)) (K 198888293715383 (K 198888293158135 (K 198887925157607 Z Z) (K 198888293436791 Z Z)) (K 198888294256103 (K 198888294026711 Z Z) Z)))) (K 198896146328612 (K 198888865705174 (K 198888864140470 (K 198888664550614 (K 198888295509206 Z Z) (K 198888863861878 Z Z)) (K 198888864681190 (K 198888864451798 Z Z) Z)) (K 198888932068501 (K 198888931249301 (K 198888930970709 Z Z) (K 198888931790021 Z Z)) (K 198888932437189 (K 198888932125828 Z Z) Z))) (K 198896986295445 (K 198896984854182 (K 198896984034870 (K 198896983379126 Z Z) (K 198896984624790 Z Z)) (K 198896986139830 (K 198896986050231 Z Z) Z)) (K 198897387507110 (K 198897386687798 (K 198897386409142 Z Z) (K 198897387277718 Z Z)) (K 198897388793271 (K 198897388702902 Z Z) Z)))))
noncomputable def t121 : CodeTree := (K 198909571271862 (K 198907621379286 (K 198897692699701 (K 198897689832613 (K 198897689267349 (K 198897688677429 Z Z) (K 198897689496741 Z Z)) (K 198897690938517 (K 198897690922166 Z Z) Z)) (K 198906010767063 (K 198899133779029 (K 198899132984421 Z Z) (K 198905674910902 Z Z)) (K 198907621067958 (K 198907620789366 Z Z) Z))) (K 198909567536855 (K 198909566291191 (K 198907622894839 (K 198907621608678 Z Z) (K 198907625114806 Z Z)) (K 198909567225527 (K 198909566946935 Z Z) Z)) (K 198909569051895 (K 198909568044727 (K 198909567766247 Z Z) (K 198909568126630 Z Z)) (K 198909570428599 (K 198909569207510 Z Z) Z)))) (K 198915506671063 (K 198914231602390 (K 198913124306391 (K 198910410132662 (K 198909571411639 Z Z) (K 198912788450486 Z Z)) (K 198914231291062 (K 198914231012470 Z Z) Z)) (K 198915505802487 (K 198914233027831 (K 198914231831782 Z Z) (K 198914235239606 Z Z)) (K 198915506359735 (K 198915506081143 Z Z) Z))) (K 198915510545847 (K 198915508096247 (K 198915507178935 (K 198915506900455 Z Z) (K 198915507260838 Z Z)) (K 198915510308022 (K 198915508341974 Z Z) Z)) (K 198916981501175 (K 198915745189046 (K 198915513380087 Z Z) (K 198916981181687 Z Z)) (K 198916981820663 (K 198916981550327 Z Z) Z)))))
noncomputable def t122 : CodeTree := (K 198916983950583 (K 198916983066327 (K 198916982754551 (K 198916982476151 (K 198916982475895 (K 198916982475894 Z Z) (K 198916982476023 Z Z)) (K 198916982754486 (K 198916982476407 Z Z) (K 198916982754487 Z Z))) (K 198916983065815 (K 198916982754999 (K 198916982754743 Z Z) (K 198916983065814 Z Z)) (K 198916983066071 (K 198916983065847 Z Z) Z))) (K 198916983573751 (K 198916983295463 (K 198916983295207 (K 198916983295206 Z Z) (K 198916983295223 Z Z)) (K 198916983483639 (K 198916983295719 Z Z) Z)) (K 198916983885047 (K 198916983688439 (K 198916983655654 Z Z) (K 198916983770359 Z Z)) (K 198916983942374 (K 198916983934199 Z Z) Z)))) (K 198916985507063 (K 198916984720631 (K 198916984450262 (K 198916984319223 (K 198916984081655 Z Z) (K 198916984401143 Z Z)) (K 198916984581367 (K 198916984491255 Z Z) Z)) (K 198916985048246 (K 198916984745207 (K 198916984736982 Z Z) (K 198916984786167 Z Z)) (K 198916985277670 (K 198916985203830 Z Z) Z))) (K 198916985957623 (K 198916985752823 (K 198916985597110 (K 198916985539831 Z Z) (K 198916985638135 Z Z)) (K 198916985818359 (K 198916985810167 Z Z) Z)) (K 198916986801334 (K 198916986506358 (K 198916986481911 Z Z) (K 198916986703030 Z Z)) (K 198916986940663 (K 198916986875062 Z Z) Z)))))
noncomputable def t123 : CodeTree := (K 198917360684279 (K 198916988603639 (K 198916987726966 (K 198916987235575 (K 198916987219191 (K 198916987161847 Z Z) (K 198916987227254 Z Z)) (K 198916987571318 (K 198916987284727 Z Z) Z)) (K 198916988120311 (K 198916987956342 (K 198916987882614 Z Z) (K 198916987981047 Z Z)) (K 198916988529911 (K 198916988349687 Z Z) Z))) (K 198916990848247 (K 198916990094583 (K 198916989373687 (K 198916989177079 Z Z) (K 198916989775095 Z Z)) (K 198916990414071 (K 198916990323959 Z Z) Z)) (K 198916991487223 (K 198916991225079 (K 198916990962935 Z Z) (K 198916991372535 Z Z)) (K 198917117283542 (K 198916991503607 Z Z) Z)))) (K 198917931109623 (K 198917923179685 (K 198917922589910 (K 198917921999990 (K 198917427793143 Z Z) (K 198917922278582 Z Z)) (K 198917923097782 (K 198917922819302 Z Z) Z)) (K 198917926751350 (K 198917924261078 (K 198917923466470 Z Z) (K 198917926464694 Z Z)) (K 198917930749175 (K 198917929299191 Z Z) Z))) (K 198917989699544 (K 198917988830968 (K 198917988183287 (K 198917964664055 Z Z) (K 198917988453880 Z Z)) (K 198917989388216 (K 198917989109624 Z Z) Z)) (K 198917991353591 (K 198917991124728 (K 198917989928936 Z Z) (K 198917991214584 Z Z)) (K 198917993336503 (K 198917991369942 Z Z) Z)))))
noncomputable def t124 : CodeTree := (K 200703689149622 (K 198921185889527 (K 198917998218487 (K 198917996408568 (K 198917995237112 (K 198917993508022 Z Z) (K 198917995932919 Z Z)) (K 198917997858296 (K 198917997546743 Z Z) (K 198917998177527 Z Z))) (K 198917998447863 (K 198917998218744 (K 198917998218488 Z Z) (K 198917998219000 Z Z)) (K 198920581909751 (K 198919843712247 Z Z) Z))) (K 200419449556150 (K 199329300155622 (K 199043113864374 (K 198921957641463 Z Z) (K 199191860661430 Z Z)) (K 200419449277558 (K 199747363114231 Z Z) Z)) (K 200419453602998 (K 200419450096870 (K 200419449867478 Z Z) (K 200419451383031 Z Z)) (K 200703688871030 (K 200429824421111 Z Z) Z)))) (K 201528325393509 (K 200984313695479 (K 200704704613623 (K 200703689690342 (K 200703689460950 Z Z) (K 200703695768823 Z Z)) (K 200709435788535 (K 200707288304887 Z Z) Z)) (K 201528323411174 (K 201528322870454 (K 201528322591862 Z Z) (K 201528323181782 Z Z)) (K 201528324566101 (K 201528324516982 Z Z) Z))) (K 202079084760824 (K 201533297757431 (K 201528330210551 (K 201528328096886 Z Z) (K 201529338334455 Z Z)) (K 202079084383736 (K 201534069509367 Z Z) Z)) (K 202079085858792 (K 202079085318072 (K 202079085039480 Z Z) (K 202079085629400 Z Z)) (K 202079089364407 (K 202079087144440 Z Z) Z)))))
noncomputable def t125 : CodeTree := (K 735248928555946599 (K 735239857585017399 (K 202766288915960 (K 202079094148600 (K 202079093788152 (K 202079092887032 Z Z) (K 202079094066423 Z Z)) (K 202491410648568 (K 202083825323255 Z Z) Z)) (K 735239856443789495 (K 735235183519371383 (K 202771020090615 Z Z) (K 735235183519699063 Z Z)) (K 735239857584640311 (K 735239856444117175 Z Z) Z))) (K 735245081405723031 (K 735245079124349143 (K 735239858558374199 (K 735239858558095543 Z Z) (K 735245079124021463 Z Z)) (K 735245080265249367 (K 735245080264872279 Z Z) Z)) (K 735248927414718695 (K 735245081406378775 (K 735245081406100119 Z Z) (K 735245081406615959 Z Z)) (K 735248928555569511 (K 735248927415046375 Z Z) Z)))) (K 735270508888117655 (K 735248930972144455 (K 735248929697313191 (K 735248929696797351 (K 735248929696420263 Z Z) (K 735248929697076007 Z Z)) (K 735248930971865799 (K 735248930971488711 Z Z) Z)) (K 735270507612770615 (K 735270506471641207 (K 735248930972423047 Z Z) (K 735270507612491959 Z Z)) (K 735270508887839063 (K 735270508887560407 Z Z) Z))) (K 735307754843951254 (K 735270509827953095 (K 735270509827363175 (K 735270509827084519 Z Z) (K 735270509827641767 Z Z)) (K 735307752428032054 (K 735286594917192454 Z Z) Z)) (K 735307755784343942 (K 735307755783475366 (K 735307754844229910 Z Z) (K 735307755783754022 Z Z)) (K 735307761051799863 (K 735307761051521207 Z Z) Z)))))
noncomputable def t126 : CodeTree := (K 735381970604036407 (K 735349679933198551 (K 735349673725038678 (K 735341700990906551 (K 735327556188066599 (K 735307761052619175 Z Z) (K 735341700990668854 Z Z)) (K 735341703205540006 (K 735341702266015894 Z Z) (K 735349672449970230 Z Z))) (K 735349674665152710 (K 735349674664562790 (K 735349673725317270 Z Z) (K 735349674664841382 Z Z)) (K 735349679932887223 (K 735349679932608631 Z Z) Z))) (K 735354091905307174 (K 735349689026678950 (K 735349689025859638 (K 735349679933427943 Z Z) (K 735349689026449558 Z Z)) (K 735354077443346949 (K 735349689027965111 Z Z) Z)) (K 735372214653522375 (K 735372213713408343 (K 735372213713129687 Z Z) (K 735372213713686935 Z Z)) (K 735381970603757751 (K 735381969462906999 Z Z) Z)))) (K 735381974294745254 (K 735381972818907559 (K 735381971879604631 (K 735381971879104855 (K 735381971878826199 Z Z) (K 735381971879383447 Z Z)) (K 735381972818628967 (K 735381972818350311 Z Z) Z)) (K 735381973960069527 (K 735381973959200951 (K 735381972819218887 Z Z) (K 735381973959479607 Z Z)) (K 735381973960487335 (K 735381973960298919 Z Z) Z))) (K 735381987750072503 (K 735381984831934887 (K 735381974295613830 (K 735381974295023910 Z Z) (K 735381977550901638 Z Z)) (K 735381986442907814 (K 735381985973145894 Z Z) Z)) (K 735381987751530919 (K 735381987750941079 (K 735381987750351159 Z Z) (K 735381987751170471 Z Z)) (K 735381987754381623 (K 735381987752546711 Z Z) Z)))))
noncomputable def t127 : CodeTree := (K 735388042815656119 (K 735388020133171655 (K 735388019192778967 (K 735388016777089143 (K 735381992012861863 (K 735381990335140134 Z Z) (K 735388016776859767 Z Z)) (K 735388017917989175 (K 735388017917710519 Z Z) Z)) (K 735388020132303079 (K 735388019193336215 (K 735388019193057623 Z Z) (K 735388019193598167 Z Z)) (K 735388020132860327 (K 735388020132581735 Z Z) Z))) (K 735388029729738967 (K 735388022079557863 (K 735388022079017143 (K 735388022078738551 Z Z) (K 735388022079328471 Z Z)) (K 735388029729427639 (K 735388029729149047 Z Z) Z)) (K 735388038286118998 (K 735388037245931606 (K 735388029729968359 Z Z) (K 735388038285807670 Z Z)) (K 735388038286823543 (K 735388038286348390 Z Z) Z)))) (K 735388047987503223 (K 735388047982760055 (K 735388045030559959 (K 735388045029970039 (K 735388043252404455 Z Z) (K 735388045030248631 Z Z)) (K 735388045032214743 (K 735388045030789351 Z Z) Z)) (K 735388047984685175 (K 735388047983349975 (K 735388047983038647 Z Z) (K 735388047983579367 Z Z)) (K 735388047985561702 (K 735388047984734294 Z Z) Z))) (K 814763963564986470 (K 814763961350393910 (K 801810072054616325 (K 735388047988265079 Z Z) (K 801810086516576550 Z Z)) (K 814763962625740950 (K 814763962625462358 Z Z) Z)) (K 814768120690954423 (K 814763963565576390 (K 814763963565265062 Z Z) (K 814768120690675831 Z Z)) (K 814768120691495143 (K 814768120691265751 Z Z) Z)))))
noncomputable def n6 : CodeTree := K 813047 t0 t1
noncomputable def n7 : CodeTree := K 3123191 t2 t3
noncomputable def n5 : CodeTree := K 2033655 n6 n7
noncomputable def n9 : CodeTree := K 5548023 t4 t5
noncomputable def n10 : CodeTree := K 7579639 t6 t7
noncomputable def n8 : CodeTree := K 6629238 n9 n10
noncomputable def n4 : CodeTree := K 4524023 n5 n8
noncomputable def n13 : CodeTree := K 9987574 t8 t9
noncomputable def n14 : CodeTree := K 11331575 t10 t11
noncomputable def n12 : CodeTree := K 10889207 n13 n14
noncomputable def n16 : CodeTree := K 4362447607 t12 t13
noncomputable def n17 : CodeTree := K 10469354488 t14 t15
noncomputable def n15 : CodeTree := K 7918898135 n16 n17
noncomputable def n11 : CodeTree := K 11814903 n12 n15
noncomputable def n3 : CodeTree := K 8578806 n4 n11
noncomputable def n21 : CodeTree := K 14129285623 t16 t17
noncomputable def n22 : CodeTree := K 19194202871 t18 t19
noncomputable def n20 : CodeTree := K 16982658023 n21 n22
noncomputable def n24 : CodeTree := K 21913865208 t20 t21
noncomputable def n25 : CodeTree := K 23591955415 t22 t23
noncomputable def n23 : CodeTree := K 23222487991 n24 n25
noncomputable def n19 : CodeTree := K 19228855271 n20 n23
noncomputable def n28 : CodeTree := K 27650198391 t24 t25
noncomputable def n29 : CodeTree := K 28054326264 t26 t27
noncomputable def n27 : CodeTree := K 27653360503 n28 n29
noncomputable def n31 : CodeTree := K 32716638967 t28 t29
noncomputable def n32 : CodeTree := K 33756130296 t30 t31
noncomputable def n30 : CodeTree := K 33455745270 n31 n32
noncomputable def n26 : CodeTree := K 30606330872 n27 n30
noncomputable def n18 : CodeTree := K 26343050103 n19 n26
noncomputable def n2 : CodeTree := K 11980557239 n3 n18
noncomputable def n37 : CodeTree := K 35069970678 t32 t33
noncomputable def n38 : CodeTree := K 36883073654 t34 t35
noncomputable def n36 : CodeTree := K 35336137301 n37 n38
noncomputable def n40 : CodeTree := K 40508762358 t36 t37
noncomputable def n41 : CodeTree := K 41346222583 t38 t39
noncomputable def n39 : CodeTree := K 41243159031 n40 n41
noncomputable def n35 : CodeTree := K 39363389910 n36 n39
noncomputable def n44 : CodeTree := K 42820143607 t40 t41
noncomputable def n45 : CodeTree := K 43492354229 t42 t43
noncomputable def n43 : CodeTree := K 42823493878 n44 n45
noncomputable def n47 : CodeTree := K 43823033336 t44 t45
noncomputable def n48 : CodeTree := K 43824081912 t46 t47
noncomputable def n46 : CodeTree := K 43823573879 n47 n48
noncomputable def n42 : CodeTree := K 43822524662 n43 n46
noncomputable def n34 : CodeTree := K 42654435702 n35 n42
noncomputable def n52 : CodeTree := K 43825351672 t48 t49
noncomputable def n53 : CodeTree := K 43826367480 t50 t51
noncomputable def n51 : CodeTree := K 43825753080 n52 n53
noncomputable def n55 : CodeTree := K 43827677687 t52 t53
noncomputable def n56 : CodeTree := K 43828939768 t54 t55
noncomputable def n54 : CodeTree := K 43828210680 n55 n56
noncomputable def n50 : CodeTree := K 43827031032 n51 n54
noncomputable def n59 : CodeTree := K 43830176503 t56 t57
noncomputable def n60 : CodeTree := K 43831413752 t58 t59
noncomputable def n58 : CodeTree := K 43830733817 n59 n60
noncomputable def n62 : CodeTree := K 43832331257 t60 t61
noncomputable def n63 : CodeTree := K 45167716855 t62 t63
noncomputable def n61 : CodeTree := K 44201888760 n62 n63
noncomputable def n57 : CodeTree := K 43831871992 n58 n61
noncomputable def n49 : CodeTree := K 43829570552 n50 n57
noncomputable def n33 : CodeTree := K 43824647160 n34 n49
noncomputable def n1 : CodeTree := K 35066317527 n2 n33
noncomputable def n69 : CodeTree := K 46070925815 t64 t65
noncomputable def n70 : CodeTree := K 46410542072 t66 t67
noncomputable def n68 : CodeTree := K 46406470136 n69 n70
noncomputable def n72 : CodeTree := K 46744595319 t68 t69
noncomputable def n73 : CodeTree := K 47782857720 t70 t71
noncomputable def n71 : CodeTree := K 47283686135 n72 n73
noncomputable def n67 : CodeTree := K 46415006712 n68 n71
noncomputable def n76 : CodeTree := K 47790476280 t72 t73
noncomputable def n77 : CodeTree := K 48553855479 t74 t75
noncomputable def n75 : CodeTree := K 48252619639 n76 n77
noncomputable def n79 : CodeTree := K 48560187895 t76 t77
noncomputable def n80 : CodeTree := K 48925952246 t78 t79
noncomputable def n78 : CodeTree := K 48563317239 n79 n80
noncomputable def n74 : CodeTree := K 48556853751 n75 n78
noncomputable def n66 : CodeTree := K 47786134520 n67 n74
noncomputable def n84 : CodeTree := K 22544350817911 t80 t81
noncomputable def n85 : CodeTree := K 113256342129974 t82 t83
noncomputable def n83 : CodeTree := K 57873344073175 n84 n85
noncomputable def n87 : CodeTree := K 168656790670775 t84 t85
noncomputable def n88 : CodeTree := K 175398144806230 t86 t87
noncomputable def n86 : CodeTree := K 169357038931126 n87 n88
noncomputable def n82 : CodeTree := K 137049859099830 n83 n86
noncomputable def n91 : CodeTree := K 179501917998262 t88 t89
noncomputable def n92 : CodeTree := K 179505609346919 t90 t91
noncomputable def n90 : CodeTree := K 179503428857079 n91 n92
noncomputable def n94 : CodeTree := K 179509403069911 t92 t93
noncomputable def n95 : CodeTree := K 179513328840535 t94 t95
noncomputable def n93 : CodeTree := K 179511951953767 n94 n95
noncomputable def n89 : CodeTree := K 179508863848151 n90 n93
noncomputable def n81 : CodeTree := K 179498092400120 n82 n89
noncomputable def n65 : CodeTree := K 49191865079 n66 n81
noncomputable def n100 : CodeTree := K 179518493970103 t96 t97
noncomputable def n101 : CodeTree := K 179520240545126 t98 t99
noncomputable def n99 : CodeTree := K 179518498254263 n100 n101
noncomputable def n103 : CodeTree := K 179523902090744 t100 t101
noncomputable def n104 : CodeTree := K 179528729169126 t102 t103
noncomputable def n102 : CodeTree := K 179527390497974 n103 n104
noncomputable def n98 : CodeTree := K 179522290224438 n99 n102
noncomputable def n107 : CodeTree := K 179529804017271 t104 t105
noncomputable def n108 : CodeTree := K 179534233382359 t106 t107
noncomputable def n106 : CodeTree := K 179531985235448 n107 n108
noncomputable def n110 : CodeTree := K 179536614649336 t108 t109
noncomputable def n111 : CodeTree := K 179537289915639 t110 t111
noncomputable def n109 : CodeTree := K 179536618327544 n110 n111
noncomputable def n105 : CodeTree := K 179535542005240 n106 n109
noncomputable def n97 : CodeTree := K 179528732814583 n98 n105
noncomputable def n115 : CodeTree := K 179538094722552 t112 t113
noncomputable def n116 : CodeTree := K 184314496044775 t114 t115
noncomputable def n114 : CodeTree := K 179538098523640 n115 n116
noncomputable def n118 : CodeTree := K 190121895808760 t116 t117
noncomputable def n119 : CodeTree := K 195746525678822 t118 t119
noncomputable def n117 : CodeTree := K 195726659980630 n118 n119
noncomputable def n113 : CodeTree := K 190085992189399 n114 n117
noncomputable def n122 : CodeTree := K 198897388948629 t120 t121
noncomputable def n123 : CodeTree := K 198916987063543 t122 t123
noncomputable def n121 : CodeTree := K 198916982197495 n122 n123
noncomputable def n125 : CodeTree := K 202079091862775 t124 t125
noncomputable def n126 : CodeTree := K 735381987754496183 t126 t127
noncomputable def n124 : CodeTree := K 735307761052389783 n125 n126
noncomputable def n120 : CodeTree := K 198917993434551 n121 n124
noncomputable def n112 : CodeTree := K 198879669669495 n113 n120
noncomputable def n96 : CodeTree := K 179538090855928 n97 n112
noncomputable def n64 : CodeTree := K 179517185347320 n65 n96
noncomputable def certTree : CodeTree := K 45509904887 n1 n64
noncomputable def lc : Nat → Bool := staticCheckGrouped certDict basis certTree dom_127 goalM pairsG leftPlan rightPlan
def pivotCodes : List Nat := [45509904887, 35066317527, 11980557239, 8578806, 4524023, 2033655, 813047, 3123191, 6629238, 5548023, 7579639, 11814903, 10889207, 9987574, 11331575, 7918898135, 4362447607, 10469354488, 26343050103, 19228855271, 16982658023, 14129285623, 19194202871, 23222487991, 21913865208, 23591955415, 30606330872, 27653360503, 27650198391, 28054326264, 33455745270, 32716638967, 33756130296, 43824647160, 42654435702, 39363389910, 35336137301, 35069970678, 36883073654, 41243159031, 40508762358, 41346222583, 43822524662, 42823493878, 42820143607, 43492354229, 43823573879, 43823033336, 43824081912, 43829570552, 43827031032, 43825753080, 43825351672, 43826367480, 43828210680, 43827677687, 43828939768, 43831871992, 43830733817, 43830176503, 43831413752, 44201888760, 43832331257, 45167716855, 179517185347320, 49191865079, 47786134520, 46415006712, 46406470136, 46070925815, 46410542072, 47283686135, 46744595319, 47782857720, 48556853751, 48252619639, 47790476280, 48553855479, 48563317239, 48560187895, 48925952246, 179498092400120, 137049859099830, 57873344073175, 22544350817911, 113256342129974, 169357038931126, 168656790670775, 175398144806230, 179508863848151, 179503428857079, 179501917998262, 179505609346919, 179511951953767, 179509403069911, 179513328840535, 179538090855928, 179528732814583, 179522290224438, 179518498254263, 179518493970103, 179520240545126, 179527390497974, 179523902090744, 179528729169126, 179535542005240, 179531985235448, 179529804017271, 179534233382359, 179536618327544, 179536614649336, 179537289915639, 198879669669495, 190085992189399, 179538098523640, 179538094722552, 184314496044775, 195726659980630, 190121895808760, 195746525678822, 198917993434551, 198916982197495, 198897388948629, 198916987063543, 735307761052389783, 202079091862775, 735381987754496183]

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
    (h8 : t8.all lc = true)
    (h9 : t9.all lc = true)
    (h10 : t10.all lc = true)
    (h11 : t11.all lc = true)
    (h12 : t12.all lc = true)
    (h13 : t13.all lc = true)
    (h14 : t14.all lc = true)
    (h15 : t15.all lc = true)
    (h16 : t16.all lc = true)
    (h17 : t17.all lc = true)
    (h18 : t18.all lc = true)
    (h19 : t19.all lc = true)
    (h20 : t20.all lc = true)
    (h21 : t21.all lc = true)
    (h22 : t22.all lc = true)
    (h23 : t23.all lc = true)
    (h24 : t24.all lc = true)
    (h25 : t25.all lc = true)
    (h26 : t26.all lc = true)
    (h27 : t27.all lc = true)
    (h28 : t28.all lc = true)
    (h29 : t29.all lc = true)
    (h30 : t30.all lc = true)
    (h31 : t31.all lc = true)
    (h32 : t32.all lc = true)
    (h33 : t33.all lc = true)
    (h34 : t34.all lc = true)
    (h35 : t35.all lc = true)
    (h36 : t36.all lc = true)
    (h37 : t37.all lc = true)
    (h38 : t38.all lc = true)
    (h39 : t39.all lc = true)
    (h40 : t40.all lc = true)
    (h41 : t41.all lc = true)
    (h42 : t42.all lc = true)
    (h43 : t43.all lc = true)
    (h44 : t44.all lc = true)
    (h45 : t45.all lc = true)
    (h46 : t46.all lc = true)
    (h47 : t47.all lc = true)
    (h48 : t48.all lc = true)
    (h49 : t49.all lc = true)
    (h50 : t50.all lc = true)
    (h51 : t51.all lc = true)
    (h52 : t52.all lc = true)
    (h53 : t53.all lc = true)
    (h54 : t54.all lc = true)
    (h55 : t55.all lc = true)
    (h56 : t56.all lc = true)
    (h57 : t57.all lc = true)
    (h58 : t58.all lc = true)
    (h59 : t59.all lc = true)
    (h60 : t60.all lc = true)
    (h61 : t61.all lc = true)
    (h62 : t62.all lc = true)
    (h63 : t63.all lc = true)
    (h64 : t64.all lc = true)
    (h65 : t65.all lc = true)
    (h66 : t66.all lc = true)
    (h67 : t67.all lc = true)
    (h68 : t68.all lc = true)
    (h69 : t69.all lc = true)
    (h70 : t70.all lc = true)
    (h71 : t71.all lc = true)
    (h72 : t72.all lc = true)
    (h73 : t73.all lc = true)
    (h74 : t74.all lc = true)
    (h75 : t75.all lc = true)
    (h76 : t76.all lc = true)
    (h77 : t77.all lc = true)
    (h78 : t78.all lc = true)
    (h79 : t79.all lc = true)
    (h80 : t80.all lc = true)
    (h81 : t81.all lc = true)
    (h82 : t82.all lc = true)
    (h83 : t83.all lc = true)
    (h84 : t84.all lc = true)
    (h85 : t85.all lc = true)
    (h86 : t86.all lc = true)
    (h87 : t87.all lc = true)
    (h88 : t88.all lc = true)
    (h89 : t89.all lc = true)
    (h90 : t90.all lc = true)
    (h91 : t91.all lc = true)
    (h92 : t92.all lc = true)
    (h93 : t93.all lc = true)
    (h94 : t94.all lc = true)
    (h95 : t95.all lc = true)
    (h96 : t96.all lc = true)
    (h97 : t97.all lc = true)
    (h98 : t98.all lc = true)
    (h99 : t99.all lc = true)
    (h100 : t100.all lc = true)
    (h101 : t101.all lc = true)
    (h102 : t102.all lc = true)
    (h103 : t103.all lc = true)
    (h104 : t104.all lc = true)
    (h105 : t105.all lc = true)
    (h106 : t106.all lc = true)
    (h107 : t107.all lc = true)
    (h108 : t108.all lc = true)
    (h109 : t109.all lc = true)
    (h110 : t110.all lc = true)
    (h111 : t111.all lc = true)
    (h112 : t112.all lc = true)
    (h113 : t113.all lc = true)
    (h114 : t114.all lc = true)
    (h115 : t115.all lc = true)
    (h116 : t116.all lc = true)
    (h117 : t117.all lc = true)
    (h118 : t118.all lc = true)
    (h119 : t119.all lc = true)
    (h120 : t120.all lc = true)
    (h121 : t121.all lc = true)
    (h122 : t122.all lc = true)
    (h123 : t123.all lc = true)
    (h124 : t124.all lc = true)
    (h125 : t125.all lc = true)
    (h126 : t126.all lc = true)
    (h127 : t127.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 45509904887 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 35066317527 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 11980557239 (by decide +kernel)) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 8578806 (by decide +kernel)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 4524023 (by decide +kernel)) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 2033655 (by decide +kernel)) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 813047 (by decide +kernel)) h0 h1) (an (t := n7) (f := lc) rfl (List.all_eq_true.mp hp 3123191 (by decide +kernel)) h2 h3)) (an (t := n8) (f := lc) rfl (List.all_eq_true.mp hp 6629238 (by decide +kernel)) (an (t := n9) (f := lc) rfl (List.all_eq_true.mp hp 5548023 (by decide +kernel)) h4 h5) (an (t := n10) (f := lc) rfl (List.all_eq_true.mp hp 7579639 (by decide +kernel)) h6 h7))) (an (t := n11) (f := lc) rfl (List.all_eq_true.mp hp 11814903 (by decide +kernel)) (an (t := n12) (f := lc) rfl (List.all_eq_true.mp hp 10889207 (by decide +kernel)) (an (t := n13) (f := lc) rfl (List.all_eq_true.mp hp 9987574 (by decide +kernel)) h8 h9) (an (t := n14) (f := lc) rfl (List.all_eq_true.mp hp 11331575 (by decide +kernel)) h10 h11)) (an (t := n15) (f := lc) rfl (List.all_eq_true.mp hp 7918898135 (by decide +kernel)) (an (t := n16) (f := lc) rfl (List.all_eq_true.mp hp 4362447607 (by decide +kernel)) h12 h13) (an (t := n17) (f := lc) rfl (List.all_eq_true.mp hp 10469354488 (by decide +kernel)) h14 h15)))) (an (t := n18) (f := lc) rfl (List.all_eq_true.mp hp 26343050103 (by decide +kernel)) (an (t := n19) (f := lc) rfl (List.all_eq_true.mp hp 19228855271 (by decide +kernel)) (an (t := n20) (f := lc) rfl (List.all_eq_true.mp hp 16982658023 (by decide +kernel)) (an (t := n21) (f := lc) rfl (List.all_eq_true.mp hp 14129285623 (by decide +kernel)) h16 h17) (an (t := n22) (f := lc) rfl (List.all_eq_true.mp hp 19194202871 (by decide +kernel)) h18 h19)) (an (t := n23) (f := lc) rfl (List.all_eq_true.mp hp 23222487991 (by decide +kernel)) (an (t := n24) (f := lc) rfl (List.all_eq_true.mp hp 21913865208 (by decide +kernel)) h20 h21) (an (t := n25) (f := lc) rfl (List.all_eq_true.mp hp 23591955415 (by decide +kernel)) h22 h23))) (an (t := n26) (f := lc) rfl (List.all_eq_true.mp hp 30606330872 (by decide +kernel)) (an (t := n27) (f := lc) rfl (List.all_eq_true.mp hp 27653360503 (by decide +kernel)) (an (t := n28) (f := lc) rfl (List.all_eq_true.mp hp 27650198391 (by decide +kernel)) h24 h25) (an (t := n29) (f := lc) rfl (List.all_eq_true.mp hp 28054326264 (by decide +kernel)) h26 h27)) (an (t := n30) (f := lc) rfl (List.all_eq_true.mp hp 33455745270 (by decide +kernel)) (an (t := n31) (f := lc) rfl (List.all_eq_true.mp hp 32716638967 (by decide +kernel)) h28 h29) (an (t := n32) (f := lc) rfl (List.all_eq_true.mp hp 33756130296 (by decide +kernel)) h30 h31))))) (an (t := n33) (f := lc) rfl (List.all_eq_true.mp hp 43824647160 (by decide +kernel)) (an (t := n34) (f := lc) rfl (List.all_eq_true.mp hp 42654435702 (by decide +kernel)) (an (t := n35) (f := lc) rfl (List.all_eq_true.mp hp 39363389910 (by decide +kernel)) (an (t := n36) (f := lc) rfl (List.all_eq_true.mp hp 35336137301 (by decide +kernel)) (an (t := n37) (f := lc) rfl (List.all_eq_true.mp hp 35069970678 (by decide +kernel)) h32 h33) (an (t := n38) (f := lc) rfl (List.all_eq_true.mp hp 36883073654 (by decide +kernel)) h34 h35)) (an (t := n39) (f := lc) rfl (List.all_eq_true.mp hp 41243159031 (by decide +kernel)) (an (t := n40) (f := lc) rfl (List.all_eq_true.mp hp 40508762358 (by decide +kernel)) h36 h37) (an (t := n41) (f := lc) rfl (List.all_eq_true.mp hp 41346222583 (by decide +kernel)) h38 h39))) (an (t := n42) (f := lc) rfl (List.all_eq_true.mp hp 43822524662 (by decide +kernel)) (an (t := n43) (f := lc) rfl (List.all_eq_true.mp hp 42823493878 (by decide +kernel)) (an (t := n44) (f := lc) rfl (List.all_eq_true.mp hp 42820143607 (by decide +kernel)) h40 h41) (an (t := n45) (f := lc) rfl (List.all_eq_true.mp hp 43492354229 (by decide +kernel)) h42 h43)) (an (t := n46) (f := lc) rfl (List.all_eq_true.mp hp 43823573879 (by decide +kernel)) (an (t := n47) (f := lc) rfl (List.all_eq_true.mp hp 43823033336 (by decide +kernel)) h44 h45) (an (t := n48) (f := lc) rfl (List.all_eq_true.mp hp 43824081912 (by decide +kernel)) h46 h47)))) (an (t := n49) (f := lc) rfl (List.all_eq_true.mp hp 43829570552 (by decide +kernel)) (an (t := n50) (f := lc) rfl (List.all_eq_true.mp hp 43827031032 (by decide +kernel)) (an (t := n51) (f := lc) rfl (List.all_eq_true.mp hp 43825753080 (by decide +kernel)) (an (t := n52) (f := lc) rfl (List.all_eq_true.mp hp 43825351672 (by decide +kernel)) h48 h49) (an (t := n53) (f := lc) rfl (List.all_eq_true.mp hp 43826367480 (by decide +kernel)) h50 h51)) (an (t := n54) (f := lc) rfl (List.all_eq_true.mp hp 43828210680 (by decide +kernel)) (an (t := n55) (f := lc) rfl (List.all_eq_true.mp hp 43827677687 (by decide +kernel)) h52 h53) (an (t := n56) (f := lc) rfl (List.all_eq_true.mp hp 43828939768 (by decide +kernel)) h54 h55))) (an (t := n57) (f := lc) rfl (List.all_eq_true.mp hp 43831871992 (by decide +kernel)) (an (t := n58) (f := lc) rfl (List.all_eq_true.mp hp 43830733817 (by decide +kernel)) (an (t := n59) (f := lc) rfl (List.all_eq_true.mp hp 43830176503 (by decide +kernel)) h56 h57) (an (t := n60) (f := lc) rfl (List.all_eq_true.mp hp 43831413752 (by decide +kernel)) h58 h59)) (an (t := n61) (f := lc) rfl (List.all_eq_true.mp hp 44201888760 (by decide +kernel)) (an (t := n62) (f := lc) rfl (List.all_eq_true.mp hp 43832331257 (by decide +kernel)) h60 h61) (an (t := n63) (f := lc) rfl (List.all_eq_true.mp hp 45167716855 (by decide +kernel)) h62 h63)))))) (an (t := n64) (f := lc) rfl (List.all_eq_true.mp hp 179517185347320 (by decide +kernel)) (an (t := n65) (f := lc) rfl (List.all_eq_true.mp hp 49191865079 (by decide +kernel)) (an (t := n66) (f := lc) rfl (List.all_eq_true.mp hp 47786134520 (by decide +kernel)) (an (t := n67) (f := lc) rfl (List.all_eq_true.mp hp 46415006712 (by decide +kernel)) (an (t := n68) (f := lc) rfl (List.all_eq_true.mp hp 46406470136 (by decide +kernel)) (an (t := n69) (f := lc) rfl (List.all_eq_true.mp hp 46070925815 (by decide +kernel)) h64 h65) (an (t := n70) (f := lc) rfl (List.all_eq_true.mp hp 46410542072 (by decide +kernel)) h66 h67)) (an (t := n71) (f := lc) rfl (List.all_eq_true.mp hp 47283686135 (by decide +kernel)) (an (t := n72) (f := lc) rfl (List.all_eq_true.mp hp 46744595319 (by decide +kernel)) h68 h69) (an (t := n73) (f := lc) rfl (List.all_eq_true.mp hp 47782857720 (by decide +kernel)) h70 h71))) (an (t := n74) (f := lc) rfl (List.all_eq_true.mp hp 48556853751 (by decide +kernel)) (an (t := n75) (f := lc) rfl (List.all_eq_true.mp hp 48252619639 (by decide +kernel)) (an (t := n76) (f := lc) rfl (List.all_eq_true.mp hp 47790476280 (by decide +kernel)) h72 h73) (an (t := n77) (f := lc) rfl (List.all_eq_true.mp hp 48553855479 (by decide +kernel)) h74 h75)) (an (t := n78) (f := lc) rfl (List.all_eq_true.mp hp 48563317239 (by decide +kernel)) (an (t := n79) (f := lc) rfl (List.all_eq_true.mp hp 48560187895 (by decide +kernel)) h76 h77) (an (t := n80) (f := lc) rfl (List.all_eq_true.mp hp 48925952246 (by decide +kernel)) h78 h79)))) (an (t := n81) (f := lc) rfl (List.all_eq_true.mp hp 179498092400120 (by decide +kernel)) (an (t := n82) (f := lc) rfl (List.all_eq_true.mp hp 137049859099830 (by decide +kernel)) (an (t := n83) (f := lc) rfl (List.all_eq_true.mp hp 57873344073175 (by decide +kernel)) (an (t := n84) (f := lc) rfl (List.all_eq_true.mp hp 22544350817911 (by decide +kernel)) h80 h81) (an (t := n85) (f := lc) rfl (List.all_eq_true.mp hp 113256342129974 (by decide +kernel)) h82 h83)) (an (t := n86) (f := lc) rfl (List.all_eq_true.mp hp 169357038931126 (by decide +kernel)) (an (t := n87) (f := lc) rfl (List.all_eq_true.mp hp 168656790670775 (by decide +kernel)) h84 h85) (an (t := n88) (f := lc) rfl (List.all_eq_true.mp hp 175398144806230 (by decide +kernel)) h86 h87))) (an (t := n89) (f := lc) rfl (List.all_eq_true.mp hp 179508863848151 (by decide +kernel)) (an (t := n90) (f := lc) rfl (List.all_eq_true.mp hp 179503428857079 (by decide +kernel)) (an (t := n91) (f := lc) rfl (List.all_eq_true.mp hp 179501917998262 (by decide +kernel)) h88 h89) (an (t := n92) (f := lc) rfl (List.all_eq_true.mp hp 179505609346919 (by decide +kernel)) h90 h91)) (an (t := n93) (f := lc) rfl (List.all_eq_true.mp hp 179511951953767 (by decide +kernel)) (an (t := n94) (f := lc) rfl (List.all_eq_true.mp hp 179509403069911 (by decide +kernel)) h92 h93) (an (t := n95) (f := lc) rfl (List.all_eq_true.mp hp 179513328840535 (by decide +kernel)) h94 h95))))) (an (t := n96) (f := lc) rfl (List.all_eq_true.mp hp 179538090855928 (by decide +kernel)) (an (t := n97) (f := lc) rfl (List.all_eq_true.mp hp 179528732814583 (by decide +kernel)) (an (t := n98) (f := lc) rfl (List.all_eq_true.mp hp 179522290224438 (by decide +kernel)) (an (t := n99) (f := lc) rfl (List.all_eq_true.mp hp 179518498254263 (by decide +kernel)) (an (t := n100) (f := lc) rfl (List.all_eq_true.mp hp 179518493970103 (by decide +kernel)) h96 h97) (an (t := n101) (f := lc) rfl (List.all_eq_true.mp hp 179520240545126 (by decide +kernel)) h98 h99)) (an (t := n102) (f := lc) rfl (List.all_eq_true.mp hp 179527390497974 (by decide +kernel)) (an (t := n103) (f := lc) rfl (List.all_eq_true.mp hp 179523902090744 (by decide +kernel)) h100 h101) (an (t := n104) (f := lc) rfl (List.all_eq_true.mp hp 179528729169126 (by decide +kernel)) h102 h103))) (an (t := n105) (f := lc) rfl (List.all_eq_true.mp hp 179535542005240 (by decide +kernel)) (an (t := n106) (f := lc) rfl (List.all_eq_true.mp hp 179531985235448 (by decide +kernel)) (an (t := n107) (f := lc) rfl (List.all_eq_true.mp hp 179529804017271 (by decide +kernel)) h104 h105) (an (t := n108) (f := lc) rfl (List.all_eq_true.mp hp 179534233382359 (by decide +kernel)) h106 h107)) (an (t := n109) (f := lc) rfl (List.all_eq_true.mp hp 179536618327544 (by decide +kernel)) (an (t := n110) (f := lc) rfl (List.all_eq_true.mp hp 179536614649336 (by decide +kernel)) h108 h109) (an (t := n111) (f := lc) rfl (List.all_eq_true.mp hp 179537289915639 (by decide +kernel)) h110 h111)))) (an (t := n112) (f := lc) rfl (List.all_eq_true.mp hp 198879669669495 (by decide +kernel)) (an (t := n113) (f := lc) rfl (List.all_eq_true.mp hp 190085992189399 (by decide +kernel)) (an (t := n114) (f := lc) rfl (List.all_eq_true.mp hp 179538098523640 (by decide +kernel)) (an (t := n115) (f := lc) rfl (List.all_eq_true.mp hp 179538094722552 (by decide +kernel)) h112 h113) (an (t := n116) (f := lc) rfl (List.all_eq_true.mp hp 184314496044775 (by decide +kernel)) h114 h115)) (an (t := n117) (f := lc) rfl (List.all_eq_true.mp hp 195726659980630 (by decide +kernel)) (an (t := n118) (f := lc) rfl (List.all_eq_true.mp hp 190121895808760 (by decide +kernel)) h116 h117) (an (t := n119) (f := lc) rfl (List.all_eq_true.mp hp 195746525678822 (by decide +kernel)) h118 h119))) (an (t := n120) (f := lc) rfl (List.all_eq_true.mp hp 198917993434551 (by decide +kernel)) (an (t := n121) (f := lc) rfl (List.all_eq_true.mp hp 198916982197495 (by decide +kernel)) (an (t := n122) (f := lc) rfl (List.all_eq_true.mp hp 198897388948629 (by decide +kernel)) h120 h121) (an (t := n123) (f := lc) rfl (List.all_eq_true.mp hp 198916987063543 (by decide +kernel)) h122 h123)) (an (t := n124) (f := lc) rfl (List.all_eq_true.mp hp 735307761052389783 (by decide +kernel)) (an (t := n125) (f := lc) rfl (List.all_eq_true.mp hp 202079091862775 (by decide +kernel)) h124 h125) (an (t := n126) (f := lc) rfl (List.all_eq_true.mp hp 735381987754496183 (by decide +kernel)) h126 h127)))))))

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
noncomputable def v8 : t8.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v9 : t9.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v10 : t10.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v11 : t11.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v12 : t12.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v13 : t13.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v14 : t14.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v15 : t15.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v16 : t16.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v17 : t17.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v18 : t18.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v19 : t19.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v20 : t20.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v21 : t21.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v22 : t22.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v23 : t23.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v24 : t24.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v25 : t25.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v26 : t26.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v27 : t27.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v28 : t28.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v29 : t29.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v30 : t30.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v31 : t31.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v32 : t32.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v33 : t33.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v34 : t34.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v35 : t35.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v36 : t36.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v37 : t37.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v38 : t38.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v39 : t39.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v40 : t40.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v41 : t41.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v42 : t42.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v43 : t43.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v44 : t44.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v45 : t45.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v46 : t46.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v47 : t47.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v48 : t48.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v49 : t49.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v50 : t50.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v51 : t51.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v52 : t52.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v53 : t53.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v54 : t54.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v55 : t55.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v56 : t56.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v57 : t57.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v58 : t58.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v59 : t59.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v60 : t60.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v61 : t61.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v62 : t62.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v63 : t63.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v64 : t64.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v65 : t65.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v66 : t66.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v67 : t67.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v68 : t68.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v69 : t69.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v70 : t70.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v71 : t71.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v72 : t72.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v73 : t73.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v74 : t74.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v75 : t75.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v76 : t76.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v77 : t77.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v78 : t78.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v79 : t79.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v80 : t80.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v81 : t81.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v82 : t82.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v83 : t83.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v84 : t84.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v85 : t85.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v86 : t86.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v87 : t87.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v88 : t88.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v89 : t89.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v90 : t90.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v91 : t91.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v92 : t92.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v93 : t93.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v94 : t94.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v95 : t95.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v96 : t96.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v97 : t97.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v98 : t98.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v99 : t99.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v100 : t100.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v101 : t101.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v102 : t102.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v103 : t103.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v104 : t104.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v105 : t105.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v106 : t106.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v107 : t107.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v108 : t108.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v109 : t109.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v110 : t110.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v111 : t111.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v112 : t112.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v113 : t113.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v114 : t114.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v115 : t115.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v116 : t116.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v117 : t117.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v118 : t118.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v119 : t119.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v120 : t120.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v121 : t121.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v122 : t122.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v123 : t123.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v124 : t124.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v125 : t125.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v126 : t126.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v127 : t127.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 v80 v81 v82 v83 v84 v85 v86 v87 v88 v89 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact staticTreeGrouped_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG leftPlan rightPlan (by decide +kernel) leftPlan_ok rightPlan_ok cta

end PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_96794__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certTree 9 xsM &&
  PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certTree 10 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 9 xsM) : False := by
  exact PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 9) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 10 xsM) : False := by
  exact PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 10) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_96794__k11_aux.CodeReplay7.allTreeSound code hc)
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
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s+1 at hl; omega
  interval_cases s
  · exact nineImpossible (padFull (padFull h))
  · exact eightImpossible (padFull h)
  · exact nineImpossible (padFull h)
  · exact eightImpossible h
  · exact nineImpossible h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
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
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [16]⟩], 17⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 11 ≤ t := lower_to_circuit7 target goal_127 11 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_96794__k11_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_96794__k11 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_96794__k11_aux.word64 1393603874402017119 1393604011840970623).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_96794__k11_aux.word64 1393603874402017119 1393604011840970623).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_96794__k11_aux.upper, PEqualNP.Outside.V_meta_96794__k11_aux.lower⟩
