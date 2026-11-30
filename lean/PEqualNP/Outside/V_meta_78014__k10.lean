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

namespace PEqualNP.Outside.V_meta_78014__k10_aux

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
end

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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

theorem closeLower {dm T L : Nat} {roots : List Nat} (pairs : List (Nat × Nat))
    (hNo : ∀ s < L, ¬ RunD dm (T &&& dm) s (roots.map (· &&& dm)))
    (hd : dm &&& mask256 = dm) (hncB : isConstB dm T = false)
    (hndRoots : (roots.map (· &&& dm)).Nodup)
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dm)).sublists,
      zs ≠ roots.map (· &&& dm) → unorientedCov pairs zs = false) :
    Lower dm roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dm T := by
    intro hc
    have ht := (isConstB_iff dm T).2 hc
    rw [hncB] at ht
    contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  let xs := roots.map (· &&& dm)
  have hperm_sub : ∃ zs, zs.Sublist xs ∧ ws.Perm zs := by
    refine ⟨xs.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndRoots)).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xs
  · subst zs
    exact hNo s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

theorem closeRoot {dm T L : Nat} {ws : List Nat}
    {S : Nat → Nat → List Nat} {N : Nat → Nat} {idx : Nat → List Nat → Nat}
    {cutHit : Nat → List Nat → Bool} (pairs : List (Nat × Nat))
    (hd : dm &&& mask256 = dm)
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hbar : ∀ s < L, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i))
    (hroot : ∀ s < L, ws.length ≤ s + 1 →
      (!coversP pairs s ws || cutHit s ws || found S N idx s ws) = true)
    (hcutsound : ∀ {s ys}, cutHit s ys = true → ¬ RunD dm (T &&& dm) s ys) :
    ∀ s < L, ¬ RunD dm (T &&& dm) s ws := by
  intro s hs hrun
  have hc := coversP_ok hd pairs hpairs hrun
  have hr := hroot s hs (run_len hrun)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact hcutsound hcut hrun
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact hbar s hs _ hf.1 (Run.perm hf.2 hrun)

theorem projZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

def wireEntry (tab : Nat → Nat × Nat × Nat) (limit i : Nat) : Nat × Nat × Nat :=
  if i < limit then tab i else (0, 0, 0)

def wireAudit (tab : Nat → Nat × Nat × Nat) (as₁ as₂ : List Nat) (i : Nat) : Bool :=
  let e := tab i
  e.2.1 == projBit as₁ e.1 && e.2.2 == projBit as₂ e.1

theorem wireEntryOk {tab : Nat → Nat × Nat × Nat} {as₁ as₂ : List Nat} {n : Nat}
    (h : span (wireAudit tab as₁ as₂) n 0 = true) (i : Nat) :
    wireEntry tab n i = ((wireEntry tab n i).1, projBit as₁ (wireEntry tab n i).1, projBit as₂ (wireEntry tab n i).1) := by
  by_cases hi : i < n
  · have hw := span_ok h i (Nat.zero_le i) (by omega)
    simp only [wireAudit, Bool.and_eq_true, beq_iff_eq] at hw
    simp [wireEntry, hi, hw.1.symm, hw.2.symm]
  · simp [wireEntry, hi, projZero]

theorem mapEntryOk {tab : Nat → Nat × Nat × Nat} {as₁ as₂ : List Nat} {n : Nat}
    (h : span (wireAudit tab as₁ as₂) n 0 = true) (ids : List Nat) :
    ids.map (wireEntry tab n) = (ids.map (fun i => (wireEntry tab n i).1)).map
        (fun w => (w, projBit as₁ w, projBit as₂ w)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact wireEntryOk h i

namespace Dom0
def dm : Nat := 0xcccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (6, 14), (10, 11), (3, 11), (6, 7), (10, 14)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x25ad4781
  | 3, 0 => 0x25ad4781
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x8888, 0x9, 0x1d)
  | 1 => (0xc0c0, 0x12, 0x33)
  | 2 => (0xcc00, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom0

namespace Dom1
def dm : Nat := 0xcccc0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(19, 23), (22, 30), (26, 27), (19, 27), (22, 23), (26, 30)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf3ec7472
  | 3, 0 => 0xf3ec7472
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x88880000, 0x9, 0x1d)
  | 1 => (0xc0c00000, 0x12, 0x33)
  | 2 => (0xcc000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom1

namespace Dom2
def dm : Nat := 0xf0f00000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(21, 23), (22, 30), (28, 29), (21, 29), (22, 23), (28, 30)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2b3d9b74
  | 3, 0 => 0x2b3d9b74
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa0a00000, 0x9, 0x1d)
  | 1 => (0xc0c00000, 0x12, 0x33)
  | 2 => (0xf0000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom2

namespace Dom3
def dm : Nat := 0xcccc00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(35, 39), (38, 46), (42, 43), (35, 43), (38, 39), (42, 46)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcee0398e
  | 3, 0 => 0xcee0398e
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x888800000000, 0x9, 0x1d)
  | 1 => (0xc0c000000000, 0x12, 0x33)
  | 2 => (0xcc0000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom3

namespace Dom4
def dm : Nat := 0xf0f000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(37, 39), (38, 46), (44, 45), (37, 45), (38, 39), (44, 46)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x501ff582
  | 3, 0 => 0x501ff582
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa0a000000000, 0x9, 0x1d)
  | 1 => (0xc0c000000000, 0x12, 0x33)
  | 2 => (0xf00000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom4

namespace Dom5
def dm : Nat := 0xcc000000cc0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(19, 23), (22, 54), (50, 51), (19, 51), (22, 23), (50, 54)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xada99462
  | 3, 0 => 0xada99462
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x88000000880000, 0x9, 0x1d)
  | 1 => (0xc0000000c00000, 0x12, 0x33)
  | 2 => (0xcc000000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom5

namespace Dom6
def dm : Nat := 0xcc00cc00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(35, 39), (38, 54), (50, 51), (35, 51), (38, 39), (50, 54)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe4bae933
  | 3, 0 => 0xe4bae933
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x88008800000000, 0x9, 0x1d)
  | 1 => (0xc000c000000000, 0x12, 0x33)
  | 2 => (0xcc000000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom6

namespace Dom7
def dm : Nat := 0xf0000000f00000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(21, 23), (22, 54), (52, 53), (21, 53), (22, 23), (52, 54)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x34754a2b
  | 3, 0 => 0x34754a2b
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa0000000a00000, 0x9, 0x1d)
  | 1 => (0xc0000000c00000, 0x12, 0x33)
  | 2 => (0xf0000000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom7

namespace Dom8
def dm : Nat := 0xf000f000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(37, 39), (38, 54), (52, 53), (37, 53), (38, 39), (52, 54)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcfa90513
  | 3, 0 => 0xcfa90513
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa000a000000000, 0x9, 0x1d)
  | 1 => (0xc000c000000000, 0x12, 0x33)
  | 2 => (0xf0000000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom8

namespace Dom9
def dm : Nat := 0x202020202020202
def roots : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(9, 25), (17, 49), (33, 41), (9, 41), (17, 25), (33, 49)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe9d5d613
  | 3, 0 => 0xe9d5d613
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x200020002000200, 0x9, 0x1d)
  | 1 => (0x202000002020000, 0x12, 0x33)
  | 2 => (0x202020200000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom9

namespace Dom10
def dm : Nat := 0x2020202020202020
def roots : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(13, 29), (21, 53), (37, 45), (13, 45), (21, 29), (37, 53)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaeb86e37
  | 3, 0 => 0xaeb86e37
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x2000200020002000, 0x9, 0x1d)
  | 1 => (0x2020000020200000, 0x12, 0x33)
  | 2 => (0x2020202000000000, 0x24, 0x2e)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 2, 0 => [0,1,2]
  | 3, 0 => [0,1,2]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 3 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 3)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 3 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2x0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom10

namespace Dom11
def dm : Nat := 0xffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x57e3d3b0
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom11

namespace Dom12
def dm : Nat := 0xaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (9, 11), (21, 29), (13, 29), (3, 11), (21, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8a055743
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x88888888, 0x11, 0x33)
  | 1 => (0xa0a0a0a0, 0x2c, 0x2d)
  | 2 => (0xaa00aa00, 0xa, 0x1e)
  | 3 => (0xaaaa0000, 0x24, 0x2c)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [0,1,2,3]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 4 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 4 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom12

namespace Dom13
def dm : Nat := 0xf0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(5, 7), (6, 7), (6, 14), (13, 29)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa2365c77
  | 4, 0 => 0xa2365c77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom2.dm Dom2.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom13

namespace Dom14
def dm : Nat := 0xff00ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(9, 11), (10, 14), (28, 29), (13, 29), (10, 11), (28, 30)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8299b27f
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xaa00aa00, 0x9, 0x1d)
  | 1 => (0xcc00cc00, 0x12, 0x33)
  | 2 => (0xf000f000, 0x2c, 0x2e)
  | 3 => (0xff000000, 0x24, 0x2c)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [0,1,2,3]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 4 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 4 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom14

namespace Dom15
def dm : Nat := 0xffff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(17, 25), (19, 23), (21, 23), (22, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe9e6f74a
  | 4, 0 => 0xe9e6f74a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom15

namespace Dom16
def dm : Nat := 0xaaaa0000aaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (9, 11), (37, 45), (13, 45), (3, 11), (37, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9dfd4ec
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x888800008888, 0x11, 0x33)
  | 1 => (0xa0a00000a0a0, 0x2c, 0x2d)
  | 2 => (0xaa000000aa00, 0xa, 0x1e)
  | 3 => (0xaaaa00000000, 0x24, 0x2c)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [0,1,2,3]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 4 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 4 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom16

namespace Dom17
def dm : Nat := 0xf0f00000f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(5, 7), (6, 7), (6, 14), (13, 45)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbdb5564
  | 4, 0 => 0xbdb5564
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom4.dm Dom4.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom17

namespace Dom18
def dm : Nat := 0xff000000ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(9, 11), (10, 14), (44, 45), (13, 45), (10, 11), (44, 46)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4c5f8c2
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xaa000000aa00, 0x9, 0x1d)
  | 1 => (0xcc000000cc00, 0x12, 0x33)
  | 2 => (0xf0000000f000, 0x2c, 0x2e)
  | 3 => (0xff0000000000, 0x24, 0x2c)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [0,1,2,3]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 4 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 4 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 1 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 4) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 4, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 4, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom18

namespace Dom19
def dm : Nat := 0xffff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(33, 41), (35, 39), (37, 39), (38, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xca58d992
  | 4, 0 => 0xca58d992
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom3.dm Dom3.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom19

namespace Dom20
def dm : Nat := 0xcc00cc00cc00cc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (6, 7), (19, 51), (35, 51)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x32a0c701
  | 4, 0 => 0x32a0c701
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom5.dm Dom5.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom20

namespace Dom21
def dm : Nat := 0xf000f000f000f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(5, 7), (6, 7), (21, 53), (37, 53)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x751df93
  | 4, 0 => 0x751df93
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom21

namespace Dom22
def dm : Nat := 0xff000000ff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(17, 49), (19, 23), (21, 23), (22, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2b5ba5c9
  | 4, 0 => 0x2b5ba5c9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom5.dm Dom5.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom22

namespace Dom23
def dm : Nat := 0xff00ff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(33, 49), (35, 39), (37, 39), (38, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x27e14a88
  | 4, 0 => 0x27e14a88
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom23

namespace Dom24
def dm : Nat := 0x303030303030303
def roots : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(9, 25), (9, 41), (17, 25), (24, 25)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4b3af45d
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom24

namespace Dom25
def dm : Nat := 0xa0a0a0a0a0a0a0a
def roots : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (9, 41)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2b02ffc9
  | 4, 0 => 0x2b02ffc9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom25

namespace Dom26
def dm : Nat := 0x3030303030303030
def roots : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(13, 29), (13, 45), (21, 29), (28, 29)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4948d49b
  | 4, 0 => 0x4948d49b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom10.dm Dom10.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom26

namespace Dom27
def dm : Nat := 0xa0a0a0a0a0a0a0a0
def roots : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(5, 7), (13, 29), (13, 45), (21, 29)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfb23a7d2
  | 4, 0 => 0xfb23a7d2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom10.dm Dom10.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom27

namespace Dom28
def dm : Nat := 0xcccc0000cccc0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(19, 23), (19, 27), (19, 51), (22, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7c39ca9
  | 4, 0 => 0x7c39ca9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom28

namespace Dom29
def dm : Nat := 0xcccccccc00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(35, 39), (35, 43), (35, 51), (38, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x148a57b5
  | 4, 0 => 0x148a57b5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom3.dm Dom3.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom29

namespace Dom30
def dm : Nat := 0xf0f00000f0f00000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(21, 23), (21, 29), (21, 53), (22, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xca267db7
  | 4, 0 => 0xca267db7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom2.dm Dom2.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom30

namespace Dom31
def dm : Nat := 0xf0f0f0f000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(37, 39), (37, 45), (37, 53), (38, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7e81f9ce
  | 4, 0 => 0x7e81f9ce
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom4.dm Dom4.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom31

namespace Dom32
def dm : Nat := 0xffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(6, 7), (6, 14), (5, 7), (17, 25), (24, 25), (3, 7), (13, 29), (28, 30), (9, 11), (26, 30), (9, 25)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x1f16380d
  | 5, 0 => 0xea902df234b0cb8f14e17f6b
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xff00ff, 0x2f, 0x25)
  | 1 => (0x55555555, 0x293, 0x282)
  | 2 => (0xaa00aa00, 0x540, 0x558)
  | 3 => (0xaaaaaaaa, 0x56c, 0x57d)
  | 4 => (0xcccccccc, 0x223, 0x3a7)
  | 5 => (0xf0f0f0f0, 0xc7, 0x2e7)
  | 6 => (0xff00ff00, 0x7d0, 0x7da)
  | 7 => (0xffff0000, 0x298, 0x6d8)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,5,6,7]
  | 5, 0 => [1,4,5,6,7]
  | 5, 1 => [2,3,4,5,6,7]
  | 5, 2 => [0,3,4,5,7]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 8 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 8)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 8 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 4
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb14ea057989ce8d779238a6e1f16380d
  | 5, 0 => 0xe39fa026e269044ae0fa09f4d5d7a2ceceef2316c730a122c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b8fd54a877f5dffb962f72036599be9b2569c8b90564c935634c45f932c35619126fc623b258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x299
  | 5, 0 => 0x2498194490c105b7590c1213
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 2 => checkCutEntry Dom12.dm Dom12.roots 4 s ws hint
  | 3 => checkCutEntry Dom13.dm Dom13.roots 5 s ws hint
  | 4 => checkCutEntry Dom14.dm Dom14.roots 4 s ws hint
  | 5 => checkCutEntry Dom15.dm Dom15.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 3 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom15.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := z5x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6x0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 7) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 7, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 7, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 7 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom32

namespace Dom33
def dm : Nat := 0xffff0000ffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(6, 7), (6, 14), (5, 7), (33, 41), (40, 41), (3, 7), (13, 45), (44, 46), (9, 11), (42, 46), (9, 41)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x3b576e79
  | 5, 0 => 0xe2354b11ddfd62df058fe465
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xff000000ff, 0x2f, 0x25)
  | 1 => (0x555500005555, 0x293, 0x282)
  | 2 => (0xaa000000aa00, 0x540, 0x558)
  | 3 => (0xaaaa0000aaaa, 0x56c, 0x57d)
  | 4 => (0xcccc0000cccc, 0x223, 0x3a7)
  | 5 => (0xf0f00000f0f0, 0xc7, 0x2e7)
  | 6 => (0xff000000ff00, 0x7d0, 0x7da)
  | 7 => (0xffff00000000, 0x298, 0x6d8)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,5,6,7]
  | 5, 0 => [1,4,5,6,7]
  | 5, 1 => [0,3,4,5,7]
  | 5, 2 => [2,3,4,5,6,7]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 8 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 8)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 8 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 4
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xae73dcb9897abd0278fd1a203b576e79
  | 5, 0 => 0xfd188c86ec19ac9ce9475e4ddb303c9fd975ad84d37ae575d0d157b6cec1e1d5cb56f506bcaa8a54aeeb5503a7be4e76a2db35a49836724196aaf7858151f4be7f3856a27bde9db26f36f0fe6bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x651
  | 5, 0 => 0x2cb2536c42e82094010490d9
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 2 => checkCutEntry Dom16.dm Dom16.roots 4 s ws hint
  | 3 => checkCutEntry Dom17.dm Dom17.roots 5 s ws hint
  | 4 => checkCutEntry Dom18.dm Dom18.roots 4 s ws hint
  | 5 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 3 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom17.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom18.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := z5x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6x0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 7) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 7, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 7, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 7 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom33

namespace Dom34
def dm : Nat := 0xff00ff00ff00ff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (17, 49), (33, 49)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa5e2e6eb
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom34

namespace Dom35
def dm : Nat := 0xf0f0f0f0f0f0f0f
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (9, 41), (10, 11)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0260ba
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom24.dm Dom24.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom24.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom35

namespace Dom36
def dm : Nat := 0xaaaaaaaaaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(17, 25), (33, 49), (9, 41), (13, 15), (19, 23), (21, 23), (35, 39), (37, 45), (19, 51), (13, 29), (37, 39), (3, 11), (9, 11), (3, 7), (13, 45), (21, 29), (35, 51), (19, 11), (35, 11)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x5e605c4a
  | 5, 0 => 0xfe98e010f7c60b5ccef65dff8fde83055cb37c43434117361c411839
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xaaaaaaaa, 0x2fb3d, 0x6ba39)
  | 1 => (0xaaaa0000aaaa, 0x57ece, 0x67ccc)
  | 2 => (0xaa00aa00aa00aa, 0x7adf3, 0x12572)
  | 3 => (0x8888888888888888, 0x72950, 0x73d78)
  | 4 => (0xa0a0a0a0a0a0a0a0, 0xc6a8, 0xe6f8)
  | 5 => (0xaa00aa00aa00aa00, 0x520c, 0x6da8d)
  | 6 => (0xaaaa0000aaaa0000, 0x28131, 0x18333)
  | 7 => (0xaaaaaa00aaaaaa00, 0x2d33d, 0x7dbbf)
  | 8 => (0xaaaaaaaa00000000, 0x504c2, 0x145c6)
  | 9 => (0xaaaaaaaaaa00aa00, 0x556ce, 0x7dfcf)
  | 10 => (0xaaaaaaaaaaaa0000, 0x785f3, 0x1c7f7)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,5,6,8]
  | 5, 0 => [0,3,4,5,6]
  | 5, 1 => [2,3,4,6,8]
  | 5, 2 => [2,3,4,5,6,8]
  | 5, 3 => [3,4,5,6,8,9]
  | 5, 4 => [1,3,4,5,8]
  | 5, 5 => [3,4,5,6,7,8]
  | 5, 6 => [3,4,5,6,8,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 11 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 11)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 11 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 5
  | 5 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc6feeeea964e148d7bbd43b15e605c4a16474cc8
  | 5, 0 => 0xf38b611fec2bae2ee76c0702e485b15fe128ae5cdac949decde6f350ccde467bc8e49a4cb681e789b55aeff3a4b38a289f43274498ac46c5758192a35e605c4a5b1a3bce4f85b9324b414c7a42c74d7529a1cf9b209a85a71dc256ee1161fe3608bc17b400e1cd8e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2d8
  | 5, 0 => 0x1b29b0a30d96d368b410
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom12.dm Dom12.roots 4 s ws hint
  | 1 => checkCutEntry Dom16.dm Dom16.roots 4 s ws hint
  | 2 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | 3 => checkCutEntry Dom25.dm Dom25.roots 5 s ws hint
  | 4 => checkCutEntry Dom27.dm Dom27.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 3 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom25.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom27.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 6 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := (range_split z5x0 z5x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6x0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 7) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 7, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 7, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 7 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom36

namespace Dom37
def dm : Nat := 0xcccccccccccccccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (19, 51), (35, 51)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd4898dc3
  | 5, 0 => 0xd4898dc3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom37

namespace Dom38
def dm : Nat := 0xf0f0f0f0f0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(12, 14), (6, 7), (6, 14), (60, 61), (52, 54), (13, 29), (13, 45), (22, 54), (38, 54), (60, 54), (13, 15), (21, 29), (38, 46), (52, 53), (21, 53), (22, 30), (37, 53)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf365959ecca289b1861a6dd83535cb89346ad26e1e70901d049440b4
  | 7, 0 => 0x1e70901d
  | 5, 0 => 0x7a0454a36c3e1e6f5b0f73591b597c201a8e83050a2ad10a095fd7ef
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xf0f0f0f0, 0xcce7, 0x8c27)
  | 1 => (0xf0f00000f0f0, 0x11567, 0x1447)
  | 2 => (0x30003000300030, 0x16810, 0x16000)
  | 3 => (0xf000f000f000f0, 0x1f996, 0x16392)
  | 4 => (0x3030303030303030, 0x16e79, 0x16868)
  | 5 => (0x5050505050505050, 0xb39f, 0x9395)
  | 6 => (0xa0a0a0a0a0a0a0a0, 0x14c60, 0x16c6a)
  | 7 => (0xc0c0c0c0c0c0c0c0, 0x9186, 0x9797)
  | 8 => (0xf000f000f000f000, 0x669, 0x9c6d)
  | 9 => (0xf0c0f0c0f0c0f0c0, 0x97ef, 0x9fff)
  | 10 => (0xf0f00000f0f00000, 0xea98, 0x1ebb8)
  | 11 => (0xf0f0f0f000000000, 0x13318, 0x173d8)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [5,7,8,10,11]
  | 6, 1 => [6,7,8,10,11]
  | 6, 2 => [3,6,7,10,11]
  | 6, 3 => [1,6,7,8,11]
  | 6, 4 => [0,6,7,8,10]
  | 6, 5 => [6,7,8,9,10,11]
  | 6, 6 => [4,6,8,10,11]
  | 7, 0 => [6,7,8,10,11]
  | 5, 0 => [3,4,6,10,11]
  | 5, 1 => [1,4,6,8,11]
  | 5, 2 => [3,5,7,10,11]
  | 5, 3 => [1,5,7,8,11]
  | 5, 4 => [0,4,6,8,10]
  | 5, 5 => [0,5,7,8,10]
  | 5, 6 => [2,6,7,8,10,11]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 12 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 12 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 43
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1e70901d
  | 5, 0 => 0xf365959ef075592de272d509d9894635cec4f5cbcca289b1cbe20219b080e670a138e22f9cdfa9449c14b029993e22a596ce178c935c918991655375913b5c7c8f3eb4a28d9f52368ca3e2b2861a6dd87aaa898c6c7b21b3683ed97a64c3bdfb5f535b175b9ee7b650ea7df44ea613dc4b300dda3c0674b63535cb89346ad26e2f3b07872d9ab0822808a56b26f6f00b1e70901d1b2139c113cc6e780f95ed050ae44b06099b52b6049440b4
  | 6, 0 => 0xf075592dcec4f5cbb080e670a138e22f993e22a596ce178c935c918991655375913b5c7c8f3eb4a28ca3e2b27aaa898c64c3bdfb5f535b175b9ee7b650ea7df43c0674b62f3b07872d9ab0821b2139c113cc6e780f95ed050ae44b06099b52b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x200080010005000a000400480010002001400400010002001400100010004000c0008002000a0020001000a000c00040008001000400080038008
  | 5, 1 => 0x1c0008005000c001c002d1080004001c0000004
  | 6, 0 => 0x2001c0010007001400240010005000a0004004800800020014001000a001000200040001000200080048008
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom2.dm Dom2.roots 4 s ws hint
  | 1 => checkCutEntry Dom13.dm Dom13.roots 5 s ws hint
  | 2 => checkCutEntry Dom17.dm Dom17.roots 5 s ws hint
  | 3 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | 4 => checkCutEntry Dom8.dm Dom8.roots 4 s ws hint
  | 5 => checkCutEntry Dom21.dm Dom21.roots 5 s ws hint
  | 6 => checkCutEntry Dom10.dm Dom10.roots 4 s ws hint
  | 7 => checkCutEntry Dom26.dm Dom26.roots 5 s ws hint
  | 8 => checkCutEntry Dom27.dm Dom27.roots 5 s ws hint
  | 9 => checkCutEntry Dom30.dm Dom30.roots 5 s ws hint
  | 10 => checkCutEntry Dom31.dm Dom31.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 15 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom17.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom21.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom26.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom27.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom30.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom31.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 6 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := (range_split z5x0 z5x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x6 : ∀ i, 6 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 6 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := (range_split z6x0 z6x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7x0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 8) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 8, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 8, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 8 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom38

namespace Dom39
def dm : Nat := 0xff00ff00ff00ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(9, 11), (9, 25), (9, 41), (10, 11), (10, 14)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9129671
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom14.dm Dom14.roots 4 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 5) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 5, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 5, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom39

namespace Dom40
def dm : Nat := 0xffff0000ffff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(17, 25), (17, 49), (19, 23), (21, 23), (22, 23)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6eb47690
  | 5, 0 => 0x6eb47690
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom15.dm Dom15.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom15.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom40

namespace Dom41
def dm : Nat := 0xffffffff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(33, 41), (33, 49), (35, 39), (37, 39), (38, 39)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbe37fa2f
  | 5, 0 => 0xbe37fa2f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom41

namespace Dom42
def dm : Nat := 0xffffffffffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 16927599988836452480
def pairs : List (Nat × Nat) := [(56, 57), (3, 7), (22, 30), (38, 54), (13, 45), (52, 54), (6, 7), (35, 43), (9, 11), (9, 25), (58, 62), (19, 51), (17, 25), (12, 14), (28, 29), (48, 49), (35, 51), (42, 41), (37, 39), (37, 45), (21, 23), (17, 49), (38, 46), (60, 62), (19, 25), (58, 25), (44, 45), (60, 53), (9, 41), (10, 14), (19, 23), (22, 54), (35, 39), (50, 54), (19, 49), (22, 7), (35, 49), (38, 7), (56, 41), (3, 11), (10, 11), (13, 29), (33, 49), (2, 11), (19, 11), (35, 11), (50, 49), (58, 54)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 9 => 1
  | 8 => 17
  | 7 => 44
  | 6 => 30
  | _ => 0
def HT : Nat → Nat → Nat
  | 9, 0 => 0x69904ec9
  | 8, 0 => 0xf61649e1ee12c54deab44034dc21e8aec0a94172bc1d1430b749d50ab40748eeb158ad0fb03b1c5fa42346308302b3d662a89ff75d017f51448b58423ef2c9303e51fe3b
  | 7, 0 => 0xfdf4a2a0f46969dad80e38fad111535acdef7705cad7f953c90dcec6c2d474bfbf75efa6b0e39820aef482159b0e758490dec3a28c0b847c8b3625d888c8f86087dc106a861a5c8184fccbd17b901b097a98c06579200ff078e4f5a268a7e3c667e36ec2664a2e4d60a45f32589696e443cfd0223f6a22b13cc117773bcc4b8e34bd92e331c32ec32ceb381e29db6eef24344e4922ccb644213fea0113ec0a3313b478a20bbe273a0625982802f5fddb
  | 6, 0 => 0xf8f5fdbbf78e65b6e872b8f9e5752c6cdb1ed92bdae7479ad4aee5e5d2b65212cbf01dc9c3ec9935c1438dfbb3e3cae79f4107f29844225295259173952245fd90409dbe877c884c8614f047696dd22b5268f4d04f5a6fd73d69933835660ea430c364f818917f941182c6e9108dfb0009bde8e1097f4255
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffffffff, 0x1b8cf1307b56, 0x3ba863107346)
  | 1 => (0xffff0000ffff, 0x2fb1344f23da, 0x39e9344e21d2)
  | 2 => (0x3f003f003f003f, 0x7c97413d98a2, 0x441408218800)
  | 3 => (0xaa00aa00aa00aa, 0x3495413d1882, 0x443d48358842)
  | 4 => (0xff00ff00ff00ff, 0x7cbfc17d98ee, 0xc43fc835886a)
  | 5 => (0x3333333333333333, 0x6401cbcf331, 0x46541f2ad211)
  | 6 => (0x3f3f3f3f3f3f3f3f, 0xffd77fbfffb3, 0x7fd41f2bdb91)
  | 7 => (0x5555555555555555, 0xc96aaec2e46d, 0x8002a0c0242c)
  | 8 => (0x5555555555ff55ff, 0xd9eeeff2fc6f, 0x802ae0d0246e)
  | 9 => (0x5555555577777777, 0xcb6abef2f77d, 0x8202a3c0762c)
  | 10 => (0x555555ff555555ff, 0xedfbaecfe4ef, 0x802ba0c4246e)
  | 11 => (0x5555777755557777, 0xcf6abecee77d, 0x8042b4ca243c)
  | 12 => (0x5577557755775577, 0xcd6aaefef46d, 0xc416a8e0a42c)
  | 13 => (0x8888888888888888, 0x309541010882, 0x39a9401509c2)
  | 14 => (0xaa00aa00aa00aa00, 0x20010000310, 0x3bc0170a5391)
  | 15 => (0xaa88aa88aa88aa88, 0x329551010b92, 0x3be9571f5bd3)
  | 16 => (0xaaaa8888aaaa8888, 0x309541311882, 0x7fbd4b35dbc3)
  | 17 => (0xaaaaaa00aaaaaa00, 0x120451301b10, 0x7fd45f3bdb91)
  | 18 => (0xaaaaaaaa88888888, 0x3495410d0882, 0x7dfd5c3f89d3)
  | 19 => (0xaaaaaaaaaa00aa00, 0x2611100d0390, 0x7fd51f2fdb91)
  | 20 => (0xaaaaaaaaaaaaaaaa, 0x3695513d1b92, 0x7ffd5f3fdbd3)
  | 21 => (0xc0c0c0c0c0c0c0c0, 0x288040004c, 0x802be0d4246e)
  | 22 => (0xcc00cc00cc00cc00, 0x810022020400, 0x398020c02584)
  | 23 => (0xcccccccccccccccc, 0xf9bfe3430cce, 0xb9abe0d52dee)
  | 24 => (0xf0c0f0c0f0c0f0c0, 0x2288cc0605c, 0x822be4dc647e)
  | 25 => (0xf0f0c0c0f0f0c0c0, 0x2888d0406c, 0x822be8d4646e)
  | 26 => (0xf0f0f0f0c0c0c0c0, 0x288ccc006c, 0x802becdc247e)
  | 27 => (0xf0f0f0f0f0f0f0f0, 0x2288cdc607c, 0x822becdc647e)
  | 28 => (0xff00ff00ff00ff00, 0x83403e826711, 0x3bc037ca7795)
  | 29 => (0xff88ff88ff88ff88, 0xb3d57f836f93, 0x3be977df7fd7)
  | 30 => (0xffc0ffc0ffc0ffc0, 0x8368bec2675d, 0xbbebf7de77ff)
  | 31 => (0xffccffccffccffcc, 0xfbffffc36fdf, 0xbbebf7df7fff)
  | 32 => (0xffff0000ffff0000, 0xd04ecbb0dc25, 0xc616cbb1de2d)
  | 33 => (0xffffcc00ffffcc00, 0xd14eebb2dc25, 0xff96ebf1ffad)
  | 34 => (0xffffccccffffcccc, 0xf9ffebf3dcef, 0xffbfebf5ffef)
  | 35 => (0xffffff00ffffff00, 0xd34effb2ff35, 0xffd6fffbffbd)
  | 36 => (0xffffffff00000000, 0xe4730ecf84a9, 0xc4579cef8cb9)
  | 37 => (0xffffffffcc00cc00, 0xe5732ecf84a9, 0xfdd7bcefadbd)
  | 38 => (0xffffffffcccccccc, 0xfdffefcf8cef, 0xfdfffcffadff)
  | 39 => (0xffffffffff00ff00, 0xe7733ecfe7b9, 0xffd7bfefffbd)
  | 40 => (0xffffffffffff0000, 0xf47fcfffdcad, 0xc657dfffdebd)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 9, 0 => [20,23,27,28,32,36]
  | 8, 0 => [7,23,27,28,32,36]
  | 8, 1 => [20,23,27,28,32,34,36]
  | 8, 2 => [13,20,23,27,28,32,36]
  | 8, 3 => [20,23,27,28,32,36,38]
  | 8, 4 => [5,20,23,27,28,32,36]
  | 8, 5 => [14,20,23,27,28,32,36]
  | 8, 6 => [20,23,27,28,32,35,36]
  | 8, 7 => [1,20,23,27,28,36]
  | 8, 8 => [4,20,23,27,28,32,36]
  | 8, 9 => [20,23,27,28,32,36,39]
  | 8, 10 => [5,20,27,28,32,36]
  | 8, 11 => [20,23,27,28,32,36,40]
  | 8, 12 => [20,22,23,27,28,32,36]
  | 8, 13 => [20,21,23,28,32,36]
  | 8, 14 => [20,23,27,28,31,32,36]
  | 8, 15 => [0,20,23,27,28,32]
  | 8, 16 => [4,20,23,27,32,36]
  | 7, 0 => [17,20,23,27,28,32,36]
  | 7, 1 => [20,21,28,32,34,36]
  | 7, 2 => [13,20,21,28,32,36]
  | 7, 3 => [7,23,27,28,32,34,36]
  | 7, 4 => [18,20,23,27,28,32,36]
  | 7, 5 => [20,23,27,28,33,36]
  | 7, 6 => [1,20,21,23,28,36]
  | 7, 7 => [20,21,28,32,36,38]
  | 7, 8 => [5,20,21,28,32,36]
  | 7, 9 => [20,23,27,28,29,32,36]
  | 7, 10 => [7,23,27,28,32,36,38]
  | 7, 11 => [0,1,20,23,27,28]
  | 7, 12 => [0,5,20,27,28,32]
  | 7, 13 => [1,4,20,23,27,36]
  | 7, 14 => [6,20,23,28,32,36]
  | 7, 15 => [4,5,20,27,32,36]
  | 7, 16 => [20,21,23,28,30,32,36]
  | 7, 17 => [0,20,21,23,28,32]
  | 7, 18 => [15,20,23,27,28,32,36]
  | 7, 19 => [3,20,23,27,28,32,36]
  | 7, 20 => [4,20,21,23,32,36]
  | 7, 21 => [7,23,27,28,32,35,36]
  | 7, 22 => [20,23,25,28,32,36]
  | 7, 23 => [0,4,20,23,27,32]
  | 7, 24 => [20,23,26,28,32,36]
  | 7, 25 => [1,7,23,27,28,36]
  | 7, 26 => [4,7,23,27,28,32,36]
  | 7, 27 => [20,21,22,28,32,36]
  | 7, 28 => [7,23,27,28,32,36,39]
  | 7, 29 => [1,13,20,23,27,28,36]
  | 7, 30 => [5,7,27,28,32,36]
  | 7, 31 => [7,23,27,28,32,36,40]
  | 7, 32 => [19,20,23,27,28,32,36]
  | 7, 33 => [20,23,24,28,32,36]
  | 7, 34 => [7,21,23,28,32,36]
  | 7, 35 => [7,23,27,28,31,32,36]
  | 7, 36 => [0,7,23,27,28,32]
  | 7, 37 => [0,13,20,23,27,28,32]
  | 7, 38 => [4,7,23,27,32,36]
  | 7, 39 => [20,23,27,28,32,37]
  | 7, 40 => [4,13,20,23,27,32,36]
  | 7, 41 => [16,20,23,27,28,32,36]
  | 7, 42 => [3,4,20,23,27,32,36]
  | 7, 43 => [1,5,20,27,28,36]
  | 6, 0 => [0,1,7,23,27,28]
  | 6, 1 => [9,20,23,27,28,32,36]
  | 6, 2 => [0,5,7,27,28,32]
  | 6, 3 => [1,4,7,23,27,36]
  | 6, 4 => [4,5,7,27,32,36]
  | 6, 5 => [2,20,21,23,28,32,36]
  | 6, 6 => [0,7,21,23,28,32]
  | 6, 7 => [4,7,21,23,32,36]
  | 6, 8 => [0,4,7,23,27,32]
  | 6, 9 => [1,13,20,21,28,36]
  | 6, 10 => [6,20,28,32,34,36]
  | 6, 11 => [1,6,20,23,28,36]
  | 6, 12 => [6,20,28,32,36,38]
  | 6, 13 => [0,13,20,21,28,32]
  | 6, 14 => [20,21,28,32,37]
  | 6, 15 => [11,20,23,27,28,32,36]
  | 6, 16 => [4,13,20,21,32,36]
  | 6, 17 => [16,20,21,28,32,36]
  | 6, 18 => [8,20,23,27,28,32,36]
  | 6, 19 => [0,1,4,20,23,27]
  | 6, 20 => [0,6,20,23,28,32]
  | 6, 21 => [4,6,20,23,32,36]
  | 6, 22 => [1,5,7,27,28,36]
  | 6, 23 => [12,20,23,27,28,32,36]
  | 6, 24 => [7,21,28,32,34,36]
  | 6, 25 => [18,20,21,28,32,36]
  | 6, 26 => [10,20,23,27,28,32,36]
  | 6, 27 => [20,21,28,33,36]
  | 6, 28 => [1,7,21,23,28,36]
  | 6, 29 => [7,21,28,32,36,38]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 41 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 41)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 41 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 5 => 83
  | 6 => 547
  | 7 => 808
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc5bbc1a1bd34686bba86bd90b471ee9fb29a3cc8ae94ab0aadf68bcea8ca94c3a7a7ad61985a2acd984b90ef867b593d860b941c829235f774f8b41173905f9b6cf52f7d6b3b0b0b69e3f56f69904ec967364a9464e7672f5eeb7eec5e3ca4495b3d85585ab322435a5bca5c5940dd7e5481a8c854573a654fbc6c144de41f014bbaf2fc45eb3fd644fb1df34448174343367cd44210b3513d936f293314765832e9b31e321f004f30a90c84303b173f27329c50271a532926dd732a24344e492305b06021c1333e21a841151fa034331f04d23c197a15b4191414d617ea980f15a6effd1196f4330bbe273a07ed125c0798588e06259828030f72e901e51e06
  | 5, 1 => 0xff6f2144ff39d523f86a8000f722db94f4cb3b4befcdb799e8c4217ce6e5b59edf994022dd9c447bdceaa443dbcd1393d3c9e02dd2ccaa5dcfb53d64cd136e4ecccf412ccaf28b62c5c3a1da
  | 6, 0 => 0x24879a1a23ea46f4228c8ae222804cc52192888d219152841fb2e6a61f97fd351ea6c9741d7f92e71d69801d1d0d40781ba8fd461b2e5fab1ac982de1a583b2f19ec66bd1972832318f27a6a1866712a1669758315e4b64a15b7d54b14b11a89149a449b14620b82142bd223114f85951096e6f2101f00150f18310f0e7b5b730e01657f0da00f690c6d08f20c5e86ee0bef031c0bbbbeee0b99db650b5513b10aa4627c0a10d63b099ff3b108e5089808d5039e08826e6c08161621080ece3a07f8a01806b420b2069d4912060d74be05e09f5605a60b08059c72340544cdf60450bea002d9ded002828f6e01d87ca301bda4240181477c017d56f10012918d
  | 6, 1 => 0x451f45964501caca44cd3258448b5842442c5ec643ec9f734276368140b88f8f409de96e408110ea406589963f8baba23ef2c9303eb97abd3e51fe3b3da6b3563cc125723cb7b16b3c5f83173ba453603b7a7d2d3b1bf6993ad1fa313ab24f0e3899aedb384956683807062b37b4e86037a2c9b236c6f405362a412035f047413582312934ca7dbe34ae5bd433ba36073376f89931e1e8f431ceea5331b0b551301873802ff00c9c2f7b6cba2f33f4072d7eac952ceb381e2b69304b2b68f2ff2b56d4512ae9f80c29f77cbb29a451e029a256b92974afef28f8e7e628e6c93828d0b9a8289ae8a1287e885d273446c726dd732a260e7d4425308c47250869ae
  | 6, 2 => 0x5ebb3b5d5e4aeca15e3900465e0fed725dc0c5455db46fad5d8cf9d55d45da195d08b8ec5d017f515cb8464b5c9dbfdc5be2ef695bd2e1685aaea9d15a8e64465a75721d59f01501598f6cca58d923b158b25d8f589122cd586d653b57d2034456ef7b36568b2482566918985635215f54d5aa2654ad80c654aaacd3547f701d541b196953db46105386858052859c2a524746bc51407f4150f29570509c924d508bf3155051ca7b4fa8b1b24f1368704eb658b74e828a574e7421054e31041e4dedf66e4de1bf624da41fa04cd065be4be6b0d44bd0eb074b4962f24b3414874a9fd2df4a65c16a490e5b7247aac611478f50af473b00e6466028f546511ea1
  | 6, 3 => 0x7adde4597a093c5379c3821679a890de78f064877858dcaa76f3bcad76c113b07660a03175f7d78c75b1cd9b758797c0752742f074a86c3774a382597238611e7216aeb771f73c7071cfa26f71c5b78b71c45d7b70863c85701f7d856fd3bb1e6f68384d6f06613d6f014b916ef970426eab486e6c9140786c7cc5bf6bfcac8f6be1a7606bb6e4266aec31576adf1bdf6a5be2d369f621f769c05aee69904ec9698ea82c6936ae1769084847689eda76686021f667e36ec267553704667d2304666998d6664a2e4d65819eda65251912639e1f056301684462dbe8796287a97661485a9360d109c46030d05e601bb43c5faaa4325fa2262d5ecd5a0b5ec745b0
  | 6, 4 => 0x9ca6bdbc9af256799a25efa49835ee7b97b8aff49724c77e9709d55196ff1aa896aa60da95028016950272ce94c9d1f293d183e69395376a9380534b9328fb6492ab9340929274fd920b519791e37c4f910ae56d8e86794c8d81b37d8d6bc5038d437f5d8d246b6d8d23a8f28c3d8abd8bfac0a48bea21d78b1b39fd8aa80eac8a7a9db88a53e24289ef8b8e8910560288edea3a88e02dbf88899d1c8832d570867da4188498e7e7847c15f58456fc7c83b631878302b3d6829a465e8277192481acd526819b4b08810886ac7fe457a97edfbfe57eb870de7e88f3997e3a6b087dc84efb7d15484b7c9266867c8c4bbf7c03addc7bc583277b34756d7af3b7bb
  | 6, 5 => 0xb6cf96beb6616a07b646b5eab644a49cb6231270b5fe701eb5faab07b5ec5170b4d890c6b439ceffb40748eeb3b30757b314057cb2e153d5b193fd03b158ad0fb0dd6cd1b0ba4961b07148bcb03b1c5faf52b15cae7a07f8ae5de573adf72673add89294adc5e519ad1760b6ac5d90a3aafbbee0aa6a444da94ed732a8f3590aa8ea807ea8b6c4cda8a83ea4a80cd343a76b4f4da74f2cc8a6fca05ba6768364a63eab4ba5cf4b60a5c26085a56907d9a4234630a351f16ca3393052a2b12677a2822014a265b29da263db6ca1f4e361a1ef7bb3a1677523a14e7577a0a8fc7fa0037b9c9fa775d89f892c1d9f7cd2039f67cab99ed140a09dce7d8d9da25e40
  | 6, 6 => 0xd40d263fd3fb0791d3cb818cd2c07953d2a90db2d2824f4dd2530a8fd2488520d224cdced21de50dd122bb9dd118c1f7d0a665b9d0390299cfaa061bcfa46eb0cf783f5bcf19108fce9009b3ce86de00ce1ce070cc476d78cbacd557c9d7625fc949a14ac8de0601c866e722c85246a6c83d4d94c707c833c6d99631c683aa9ac6584d51c607152ec480003ec43bc065c42e7276c3970a15c358794fc26f07d1c25e1dd1c23ae89fc160a78dc0e86e36c0bfbe3fbfcadd86bee7712cbec8c63dbebfc926bdd673c9bcf98975bc1d1430bb96ff30bb84e082bae9f11fba3692ecb9d25e11b96af156b8ac948eb87d6c47b7c51bbdb77ae203b749d50ab6e872d6
  | 6, 7 => 0xf3ea8deaf353ee98f05edc8ff03383eff0251865efa703a7ee3df9a3ee12c54dede8d821ed3f1fa7ed2a5a4aec3b38a6ec01a134ebda579eeb676dd0eb244a6deac64d7deab44034ea9e13d3e987797ce9430aa7e9072fe2e8a56a91e8a202a5e85ea42ae761dc12e6e5daafe6c3bcd6e645bae1e60c1249e5de7765e5b41e25e5549747e542f83be399e8fbe36ea0d0e2878206e268fe58e246bba8e1ad3903e197c5cbe1469ddee07fd6ace074de69dfeee7a6df2a05d4dece7460de7fa84dddd22bd1dcf6274ddc2af9bedc21e8aeda7508a7da74efd1da68d5d1da254edcd908a1e6d8dbc832d8399cbfd7c8ad1bd7bd5ce0d69896cdd63b8ca5d53a39dc
  | 6, 8 => 0xffabd484fe9d1e61fe88f2a9fe365f61fdf00c45fda28674fd948e1dfcb40c74fcae0856fc9f4a2efc3af37afc2978a8faa6dcc9fa44015bf9f2d9eef9a363a4f96b7c3af8c2cb72f8aa34eff8963dd8f7c56fdaf7b3ea65f722db94f6e37eaff6bce05bf6b5bc52f6a26468f6548772f64852e0f61649e1f6019973f59f4fabf4b7e81ff46d265ff4589332
  | 7, 0 => 0x126ac74e11f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510bcd6ce10af5719108a8de8108a262d0f970d4b0f88aeee0ed133ec0ecd7e060eb2ba8a0e62c7b30e532e160de1f81f0db6ae630db3a33c0d359d660cda57470cd4669f0cc838990cc3448b0c9500f20c041eab0b8daa5b0b203b970b15b6280af1fed60aeb16150a9f6c0309efeca509d69a7109c8d28f092808eb08719fb80801277907f0d02407e6419707852a5a075d3abb07540f0806940e550626d89105a02dba04be9b5d0499b2c10451cc9a0426a54103e572760346c6ec0327c5450306fda902c7e1c6020fff7e01c0cf2f019bcd0d011dc73700f26ece002f4827
  | 7, 1 => 0x220a9a9b2205790021f40ce021d460ea214b2741212bd53220bd10b42085ba6f1feab86f1ed943511eb180c41e21c84f1dbf2e791da3c2791d42c60e1d3ebfa81c91f0b51c7f660e1c3bd1d81c1160c61c02e4e51b9b06e31b54b30e1ae554351ac982de1a52295d1a44266019edd2a919e4b47719b15e6819959b0d196939d2196926bf194d07b41917953718b98c20180f157b18097fbf1803566017c2485d179ba5681741648716c885cc16b4e015169f5cd9169ad4dc167ebc1d161ad833155b070714c25be7147be17a147387c814445611140ddc321373217a134220d9133606d9131d3b5412fd05a512c7ac7e12b5374512a036a6128177ed126f593f
  | 7, 2 => 0x3860df7e38495668380b1a5e37fc88ca376a4f6936cd5a4a36209e1535db2393352b3a5934bca48e33e83ed833c0c90033ac494933740dd13357dd27333adb5732db8bcc32c96d1e327c9e7a3263f9b8315f0dca3116eaad30a941483092a0e230797d6f3069bd2d30187380300d39e92ff1212a2ff00c9c2f21b87a2f1583e82eaeae152ea7d59d2dbb214e2d7c3bfb2d6782ad2cfda1512cd93b1d2c9d909e2b5379482aa950482a5066c529ac83962974afef292c0d972900b4f728f2496d28a5bcb427d93e0026dddbc726c74c0626b609292698e2d32547379b250869ae24c4815c24bad1af244d7067241a19e723ea46f423937e852358f6eb226d9e5f
  | 7, 3 => 0x4c8d80f44c50a0f34be20cd84bba97004b0d46544a1cb69d49c137dd490e14d748be36e948a30f48482cc71147e5621747aec13b479295b9477294e64749554c470ecdb246e757da46d9577146ce968746cd9c50465f78f8455fb1d04541e848452bb7f644aae8624488eff64433319843cc419643a4cbbe42de074341cd32dd41a234a6417604ab414c6349411da5b740f62fdf40b9cff8409f8ab4408d44063ff1a89f3fe16c1f3fd89f2f3eca17bc3e22f7d83e0800243da3a9703da141243d9cd9ed3d99f5103d88f5423d41059b3d0bb5b13c5cd0913b8c25f93b6b92a33aa5adab3a9cdd1a3a4a87f9399a6f8b392a12193889bf72387f886f386dc675
  | 7, 4 => 0x608a602b604bbc7e6013f4555faaa4325f6ce3e65eea3ac05ebd6c475e6214035e4e7aea5e471a635dfdbd4f5db7a25f5d45da195c5597f65bcd8fcd5a910ab55a5fb9955a24f22f59bf3e1358bcfd2358871ddb58652e3d57c4634856cff38d567ab1f4564cc3ef563d6c9d5619d07f560409b255fdc57d55da718055b00d5b555e780a5516b86d53fc1e2653fb90b353ebb6ee53e9ff78538ed0be533d435d5310cae852c6dafb52b2351452377d0751bfab7251bbbb7551529dc45123e0195111b38450c1bb7d509f8ca3506e3a1a5046c4424f85907a4f1c75a54f01e97c4eecb50d4eb1e7524e828a574d2f3c8a4d2e4be94cfebf194cf00d334cae6cf6
  | 7, 5 => 0x75a337077584e273752fd481748bed8273e927a1739f2b397278be2071e3fb2170e422b070821968706ffaba70227bd66f36b6b86f321f156f014b916ef35e706ee55b736ebd78496ea16f056e323f016e04382c6d97aec66d7b8cdc6d6ed5cb6c96dad26c8cdfa26bf5ec266bf2d3266be6e1566be3cd786bd02c766b3d020a6afb3f026af4746f6a866f276a314b076999900369904ec9690b8184690b0d396874221a686021f667a3692b679e3ab86722ad006716b47367108e526608c413655e0be1655be55d64ede01564bb1a686438425e63e033f763e020e463ce023662a89ff7621b7fc562125aeb61318505611f665760f5b64260c081b76091d258
  | 7, 6 => 0x8b9a7c8c8b1d15ca8ac1d3288a361f858969c355895dd9a18911bc248910560288c3fb8588a3b6dc8899f1fd8875e2ba881c49d687a84624878389bf877f470c86bb2776868acfaf861b4d8585db428985b3ccb1859d96c6857f37778513d73f84d0ab2d841693fa83b31a7d836cb1a6836a9b7e83490ab082fc9636824f20f681d28703816c4ed88130b34b8077f71980067e947fbb0c1d7f82a65d7f2d59fd7f1e4fa97dd7bdf57dcefbd27db0481d7d57e2b57c3a52057c1b05047bdc910e7b84bff87b7c8fb07b4367897a7938dc7a51c30479ff8fe979fc07f67985c0977858dcaa779b444e773a3b4c76b73a4776abcfae7673e45e764401fc76374ac7
  | 7, 7 => 0x9b237b579b0132a19a8d182a9a7af97c99f9d8c399d4553f999e3acc99661cd898e639c898c8770b98a7fe43988b180e97a2ad88979476b897941ecf977c745d97181da996f519d996bc0ec5967edfc8966e67f096608734960bbbd995f96264958aec45956af0e495546bd09542aab194ea215094e3c1b294dbd1b494acc9529492ddb29452b81d94213f9092bd460992a935379244de839242763791ffdd07917f8e9791505196913e368f9097011990943691906c6bd98faa1b9f8f9730f68f95124e8f66a91b8f0252678ea1b5b78e3118c78d8425078d4f66ca8d452c7b8d29a2818d0214918cb80d3c8cac4f718ca877188c53b6888bfac0a48be8a1f6
  | 7, 8 => 0xaf359018ae35ed45ae08364cadf473f8adcd7c31adcd0e94adb8d1c0ada97aa9ad7136f2ad70b361ad1f9a1cacd99b96ac584a90ab8e1314ab7128a0aaea7c7eaabb0592aa7319c3aa70fe3da99d0106a96bd003a9536d8da8fdcabba8fc3611a8aceb64a888922ba8211e54a7de7870a7787976a70cc526a6ea9da8a5ef21d7a5dd0329a558841ea54e664ba549f6c7a4c9dd97a42a80b8a3dc3944a3ac4ce7a304b735a203df1fa1f4e361a185d949a0bdc985a04f7c21a022680c9f36c9de9df24a1a9deb9d439de491ff9d3b975e9cee05e09c6b500d9c4dfd449c26fc249c0a3ca09c08a19f9bed4a379bea8a5f9bce994c9bca85189ba44aeb9b4c7f42
  | 7, 9 => 0xc638f60bc613a061c5af49adc58557c3c5825014c4cca2acc3e57ed0c3753fb4c242cba7c2157f87c1ad5ec7c18ac36bc0edcc81c0c29e03c088584ac026c9e4c02126d4c016ba9bbfa320febf942fc8bea1bb17be769f18be2c3e52bd95ab3dbd880469bd541193bd4e9e51bd4946fdbcc844cbbb67486ebb5f66ffbb553d6fbab4727aba7a062eba53eca2ba2b822db9fc0058b9c192a0b96af156b940c30cb8b93da7b7f96484b7acf0edb7794bf6b750509fb71cf227b6e02c80b6b375dab535655eb41a71fab401a675b399a266b35ff266b275c1e6b25ec8e9b1846315b158ad0fb14a7c74b0b06ff8b0316723aff87daeafd73875afabcd08af8e44b8
  | 7, 10 => 0xdb747efcdae1e332dabcacbbdab6ff36da70651bda1ba67fda067d68da025fd3d99ad6ebd992242bd982c8fbd963f390d916e5cfd7cf11d9d7c3a15ed7c1c93cd753c3f4d6363344d5f72ec6d58f793dd53a39dcd4d37adcd45050ead428db12d3f99519d3ba0645d35f5289d358ca24d304bc80d2c7c583d271ba71d1c37e0ed175aa0ed0bc3a17cff609b7cf931936cf7791e2cf54f589cee4c42bceca0d03ceb7c1d8ce904c00ce16f6e3cdef810bcd9702facd79adfbcd52d7cdcb78c448cacb121ccab0ad57ca8c625dca5896e9ca1e5d15c9d81675c9ad816cc98e47ffc972257ac8f91191c82a4e78c7fd48dcc7abb727c753aa54c73f73a1c66c1ee5
  | 7, 11 => 0xef2e9b0feecba126eeb98278ee9b0dd6ee9a4055ee18b783edacebaced6973f8ed070007ece046c1ecc677f9ec9f0221ec663512ec58a0dbec4ae460ebf3dd49ebeba476ebe13684ebc5bbfbeb5881baeb500845eb406b8feace13c6eac36ef1eaac3b0bea5d0618e9e3dfc4e9877a69e8f3ed30e8a9e5dbe78c552be76e1fb8e72b167be7125d9fe6c3db03e6a45857e68136c5e5856fa9e50d18f3e45de151e4386609e3cc9162e286305de2182b15e1f09bdde1edd638e183f5d5e07b3ab3e010dfbadffd34dddfcb65f5df5c7d15df0b1436deae0fc1de9c7c68de2570bcddb2f137ddae2572dd44ebefdc851221dc5b1b28dc06615adbff73e2dbbb29ae
  | 7, 12 => 0xfffdfc59ff652815ff33d146ff257e59ff123350feceb7ccfc4e4806fbcfa734fbadfa39fb3c38d9fabb6945fab21684fa4e329af98cef47f8efc2edf87f3071f8037aa5f7fa7a3ef7af6be0f78cfa2ef6b00b97f5944dbbf4da989ff4643038f452118af36e4cfcf303c3f4f29f8f19f29bf981f28c5bebf2894adcf26d989ff24622c7f2084b3af1dccc71f179c596f0a9d6b2f0715766f071128befb5a3de
  | 8, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c02871deba47a138a0e187959437159c8ff96af68f8b65ae77cbd18269904ec94e31041e46d9577144efaef63d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1a0012042da202107000481160009021600120410002408b00048117000902164801080c22021080004810b8a89041ed512083e2a0210a00051114000902160012045c00240858004811600090216000000200000006c544820f0009022e0012042c000208a0004810b0009021600134450aa0810a0004810b
  | 5, 1 => 0x9020400000030002408580048102000902160012042c002408b120042010009022c0012045d2202107000481168a89041e5502885000240858004811600090204d512083c000000600000014000902160012042c002408b8004810b0009021648010804002408b3544820f6a89041e0012045c002408200048104
  | 5, 2 => 0x55030850002408b0000000d6a8084280d0108400024082120042050009022e0012042c00000040004810b000902091512083c002408b8004810b000902040012045c00240810000000d
  | 6, 0 => 0x902160000004928269018004810a0009222800000050000000ba50512050009021e0000004d282690280048105000902060000002c00000040504d2140000000a00144450002408b0004810b8a89840600000020000000ba5402214000902160000004400000018000000d0000001e00120424002408180048103
  | 6, 1 => 0x8a89042800028450002888a05091214260904061414480c000000b800000088a8104204c120815aa2410a000000130000001011010840000308a0008d1132609040a54024850a2241028000000b000000100012045c00000058008d113000000080012042c00000070004810b000a22280000003c002408580000003
  | 6, 2 => 0x10144284c120814000000980048105000000240013445000000040000001300092228d5010851aa2410a000000030102442895010850002488a1501121000090207151208500000007a50512056a89042800018450a806908250512030000001b151308152828902800481050009022e0012041400020880000000b
  | 6, 3 => 0x2a01a4200012042c0026887800041140000000a14144850100210800048105000902120000002000000058004810b0009a22894134814000108a000000080000001e0000004c000208800009114000000100000004c00240828000000b8a890428d5020851aa0410802004210260904060d010840a80890813048205
  | 6, 4 => 0x260801084000000040508d21400000010d51208500000009800481020a09a42800000038a2241018000000b0009022c00134450000000b800101140000001000000038a808908000481056a8904280000003c10021081500d210000000260001043c00000068000001300090206d5120850000208800000011
  | 6, 5 => 0x4a09a40600000044000000b000511144a0a2407151308162a2410a000491144a09a40a00144450002688a0000000c4a09a40a0000002c0024085c540821000000016080108400000002800481030009020b1513080c000000b0000000b000a22280000004d282890180000012088084200012045000000078004d114
  | 6, 6 => 0x2e0000002c00020818004810400090214540448400002088000000142a0124204801080c00000058180e2142a810428140288500024085c54482142400840a14124850000000993048203288904060d010840002888780000015000082200012041400240818000000f8a80842800000020a80490800048102
  | 6, 7 => 0x8a89840a001244512a0210a000481170009a21e0000002ca224101800481030000002c00000050000308a000000110009022c0000004c0000009800000130a092428d50208412a0810a0000001400000026000000440c0710a0504d2030000001c00000034002888a00000008000902060000004c982410180000008
  | 6, 8 => 0xc0012445000000098000e1140009a21e0000004e2a041080000000d00000026000084140000009800000130000001c00020450000000400000000000902060000840ca804908254042142889040b1513080c0002087b54482148a81042000000058000000b120042038a89840a0000003c002408195009210
  | 6, 9 => 0x2a820428000000480000007800481058a89840a0000005000000058005110f0000002600000020002408192004205000000109413480c28289028000001600000010000000200048888000000080000002600010450000000b800000130000001e0000005c000308a2504d20300004228d5120850000488800048102
  | 6, 10 => 0x100012040c000000a000000130501c42800000000002888781812214000000160012042c0000001454482140011a2280024444c00240858000000c0000002e0000004c0000005c540821400090207151208500024085800000088a81042000120414002688a0000000807024428000000589002102b5448214
  | 6, 11 => 0x600000021aa2410a14448205000902040d0108400c0510a144482030000001e00120414004888a000481050009020a0012040c280510a0000a1146a8904280000002128289018000e1140000000c060288500000009018122144a8084200000002c000000b800000160000002e0000005e2a2410a00000014
  | 6, 12 => 0x82200012040c00000068000c1140000001e0000000800000040004810b00090206000000100048889800000080009020a00120414002688a0000000324008406000000580000006800d1114000082204801080c000208a0004810b2400840a00048450900210282004210000000280000003c000308a0004810b
  | 6, 13 => 0x88084200012040c00240828000000d00000026000000140024085944482050680842000000034a224102b54082100000002c0000004c00000070004810b0000001e00000034000000980048109000902065404484000240829500d21000000026540248400024085800000072a01a4200024444c00000098004810f
  | 6, 14 => 0x260904060a0488500000007944482032609040a00000050002488a250512030a0a2406142348500002088000000160000002894134814220210800048117000082200012040a2a2410a00000014000000100012045800240848000000f000902060000004c1a0210800002103000082209414480d282890280006114
  | 6, 15 => 0x8a890428d502084090021018004810300000026020388500000006800121140009022ed502084000000038004810b000000280000003c00000058000000d2889040600124450284890a000000084a8184284801080c00240811540c214000902160000002d2828902c544c2034a09a4060012042c282690285051214
  | 6, 16 => 0x100c42915120850000000100000014000000260000004daa2410a000000080000000a0012045000000098008d11000000010000000212826901930482038a89042800000034000000780048116000000280012042c040310a0008d1132889040611010840000508a0000000c00000022d5120850000000445448214
  | 6, 17 => 0x5402484000000064544c203
  | 7, 0 => 0x1a22000000034004888a00051105000000220000000400000058000000b000042200002845000000068000000a000000260000002400000018000000d000000060024444000030818000a114000000160000002400000018000000b0000000600000014000508800000012001a22060023445000070880000000d
  | 7, 1 => 0x9a22800018414000108a0000000300010220001244500006888000911140000c20a001244500000008000000160000c20a0000002c00070818008d114001a220a00000020000508a00006114000000100004840c000708a00011110001a22200000000c00020880000a1140001c20a00000034000000580051105
  | 7, 2 => 0x422800000040006888a00012114001a222800020450000208a0004911400022220001204500000002800000110000002000000050000708a00000005000922280001840c000908a000000050000c22800048450002408180000016000000120000000c000308a0000c105001a222800020450000108800006103
  | 7, 3 => 0x260013440c000308a00004103000142200000002c000508a0008d114000082280000002c004888a0004c1030000000a00120450000108800000017000000060002845000288818000a114000142280000840c00260828000e1140000001e001344500000009800000130000c22800008450000000180000017
  | 7, 4 => 0x2200008440000508a0004d1030001c2060000004000020880000e114000902280000840c006888a000491140000c2280001040c000000180000013000000040000002c000000b000d11140000002e0000004800000040000000b0000001600020450000508a0000e103000000100014440c000000280004114
  | 7, 5 => 0xa2228000000580000009800000130000001800120414000308a0000000a000000100000844000000028008d1140000c22800120450000000100000008000000200003040c000000580000013000000220003041400000048000000d000a2228002444500000009800081140001820a00000058002888180011110
  | 7, 6 => 0x600000040002488a0000e105000142280000005800000018000000a0000c2060000000c000708a000121100000001a000184500000009800061140000002000000058000000b0000000900090228000000400000001800091100000001a000000580000001800481030011a2280000000c006888a00000013
  | 7, 7 => 0x4228000184500000002800d1114000242280000002c0000000800911140002420a0000002400268818000000b000922280000000c000000a000061030000c20a00018450000908a0000000b000142200002845000268828000e1140000001400048450000000a00000003001a220a0024445000000098000000b
  | 7, 8 => 0x9222800000040004688800011110000000260034440c0007081800061050001422800010450000000800000005000a220a0000002c000508a000d11140000000a0003841400000080004c1050009022800008450000108a000000100000001e0000005c00000098000000b0009a2280000000c00240818000a114
  | 7, 9 => 0x200003040c0007088000000170001c20a0000003c0000002800081140000000a00038414000000800000008000000260000005800000018000210500098206000000140000001800121140000000a0000002000000080000001300010228001304140000001800000130011a2280004840c000000980048114
  | 7, 10 => 0x2000010450000208a000000050009a2280000005000000028000a1140000000a0000004c000608180006114000042200012445000030818000a1100000c20a00134450002688a000021140000c20a0000005c0048888000000030000c2280034441400000058000a1100001c20600344414000508a000d1105
  | 7, 11 => 0x42060000004c000000b000041140000002600000014000508a000021100000c2280002044000260818008d110000000240001045000000098004d11400000026001304140048888000481050000002600130414000000980000013000000160000002c00688880000a1100009020a0000000c002688280051114
  | 7, 12 => 0x160034440c0000004000000130000000600124450004688a0000001000000022000484140000005800121140001422000038440000000400004103000000160000001400040880004d10500092228000000400000002800000050000001600234450000000400000005000000260000002000288818008d110
  | 7, 13 => 0x1c22800028450000308a000481050000000400008440000308a00048105001a220600018450000000b800511030000000600144450000000b00091114000000100000004c00488880000e10500014228000000140000008000000170001422800020440000708a0000a110000a222800008440002888a0000e110
  | 7, 14 => 0xc2060000000c002408a000081100000c22800000034000308a0000e1140000000a0000000c000408a0008d1140000000600000058000688800002110001a22280024445000000090000e103001a22200004840c000308a0008d1100000002c00144450000508a000000130001022000000020000208800048103
  | 7, 15 => 0x82280004841400048880004d1030000c2060000004000000028000000300092228001344140000001800000050009a20a000000080000001800d11140000002200000014000208800000010000000160034440c00000098000e1030009a22800000030000000a000000100000422800000044000908180000014
  | 7, 16 => 0x1c2060013445000048880004c10300000010000384140000002800000040001c20a0001040c000000b8000411400000006000384140000005800041050009820600048440000000580000008000000060014440c000000b000121050012222800120450002688a000061030001a2200000840c000000400002114
  | 7, 17 => 0x8228000104400000008000000160000002e000000500008888000081140000002c0000004c000000400000003000000060000004c000000400051114000000260002045000000040004d1140001022800000044000408a000021140002422000000050000208800006105000000060000004c00000028000a110
  | 7, 18 => 0x42280000000c000608180000010000a22280000004c00240818000611400000006000000500028882800000140009a22800000034000000180009110000000220000004c000000180051114000042200000005c004688a00000013000142280000002c0005088000000050000c20600000014000000580000003
  | 7, 19 => 0x26001244500000009800061140000002800000050000408a000000020012222800028440000000980012114000082280012040c0000001800121100000c2060000004c000308a0000a1140000002400038450002488a0000000b001a222000018414000608280000013000122200000002c00000058004d114
  | 7, 20 => 0x1422800000020000000a00000013000000260013440c002408a0008d1140000000a001344500001082800021140000820a0000002c000308a000000080000001600000020004688a000d11140011a2280000004c00000048000a114000242280000002c00050880004d103000a222800010450000408a00000010
  | 7, 21 => 0x1a22060003845000000018000e103001222280000002c00000080009111400010228000104500000008000511140000000600144450006888a0000a1140001422800038450000000b0000000900000026000184500002082800041140009a228000000400007081800021140000002c0000004c000000180009110
  | 7, 22 => 0x2400120450006888a00048114001222280000005c000708280051114000042200000004c006888a000d11140000c2280013445000000018000c1030000001600020450004888a0000e1030000c228002444500000005800000130000c22800030414000308a0000a114000902280000002c000508a00000014
  | 7, 23 => 0x1000034440002888180006103000000040000840c000408a0000e1140000000a0000004c0028882800511140000420a000104500000009800000050000001600000014002408a0000000300090228000084140000002800121140000000a00000040000000800000008000000060003840c000908180000013
  | 7, 24 => 0x1a0000002c004688a000000040000002e00000014002488a00091110000000120013040c000308a000041030000000a00000020004688800000010000082060000000c0000005800041050000000a002344500006081800061050000c228001444500000008800041050009022800000058000908a0000000b
  | 7, 25 => 0x2c000204500000002800000100000001000000014000908a0000000b
  | 8, 0 => 0x5000000028000001400000028000000500000001800000140000000a000000500000008000000030000002800000050000000a00000014000000280000000c0000001800000140000002800000040000000800000010000000200000000c000000280000005
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 2 => checkCutEntry Dom15.dm Dom15.roots 5 s ws hint
  | 3 => checkCutEntry Dom32.dm Dom32.roots 7 s ws hint
  | 4 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | 5 => checkCutEntry Dom33.dm Dom33.roots 7 s ws hint
  | 6 => checkCutEntry Dom5.dm Dom5.roots 4 s ws hint
  | 7 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | 8 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | 9 => checkCutEntry Dom22.dm Dom22.roots 5 s ws hint
  | 10 => checkCutEntry Dom23.dm Dom23.roots 5 s ws hint
  | 11 => checkCutEntry Dom34.dm Dom34.roots 6 s ws hint
  | 12 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | 13 => checkCutEntry Dom24.dm Dom24.roots 5 s ws hint
  | 14 => checkCutEntry Dom25.dm Dom25.roots 5 s ws hint
  | 15 => checkCutEntry Dom35.dm Dom35.roots 6 s ws hint
  | 16 => checkCutEntry Dom36.dm Dom36.roots 7 s ws hint
  | 17 => checkCutEntry Dom28.dm Dom28.roots 5 s ws hint
  | 18 => checkCutEntry Dom29.dm Dom29.roots 5 s ws hint
  | 19 => checkCutEntry Dom37.dm Dom37.roots 6 s ws hint
  | 20 => checkCutEntry Dom38.dm Dom38.roots 8 s ws hint
  | 21 => checkCutEntry Dom39.dm Dom39.roots 5 s ws hint
  | 22 => checkCutEntry Dom40.dm Dom40.roots 6 s ws hint
  | 23 => checkCutEntry Dom41.dm Dom41.roots 6 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 31 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom15.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom32.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom33.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom22.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom23.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom34.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom24.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom25.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom35.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom36.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom28.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom29.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom37.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom38.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom39.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom40.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom41.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x6 : ∀ i, 6 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x12 : ∀ i, 12 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x18 : ∀ i, 18 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x24 : ∀ i, 24 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split (range_split z6x0 z6x6) (range_split z6x12 (range_split z6x18 z6x24)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x0 : ∀ i, 0 ≤ i → i < 6 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x6 : ∀ i, 6 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x12 : ∀ i, 12 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x18 : ∀ i, 18 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x24 : ∀ i, 24 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x30 : ∀ i, 30 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x36 : ∀ i, 36 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x42 : ∀ i, 42 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 42 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split (range_split (range_split z7x0 z7x6) (range_split z7x12 z7x18)) (range_split (range_split z7x24 z7x30) (range_split z7x36 z7x42)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x0 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x6 : ∀ i, 6 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x12 : ∀ i, 12 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := (range_split z8x0 (range_split z8x6 z8x12))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9x0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9x0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 10) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 10, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 10, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 10 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom42

def dom_63 : Nat := Dom42.dm
def roots_63 : List Nat := Dom42.roots
def goal_63 : Nat := Dom42.tar
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := Dom42.lower

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

private def upperWitness78014 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [10, 14]⟩], 15⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper78014 : PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x => (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  refine ⟨upperWitness78014, ?_, by decide, ?_⟩
  · simp [upperWitness78014, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78014__k10_aux

theorem PEqualNP.Outside.V_meta_78014__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599988836452480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78014__k10_aux.upper78014, PEqualNP.Outside.V_meta_78014__k10_aux.lower⟩
