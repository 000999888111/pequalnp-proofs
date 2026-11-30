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

namespace PEqualNP.Outside.V_meta_75421__k10_aux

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
def dm : Nat := 0x88008800880088
def roots : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(23, 7), (23, 19), (39, 7), (39, 35), (51, 19), (51, 35)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb98bfc1a22edf29314e38f4110becfb5
  | 4, 0 => 0x10becfb5
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x880088, 0x3, 0x17)
  | 1 => (0x8800000088, 0xc, 0x2d)
  | 2 => (0x8000800080008, 0x30, 0x3a)
  | 3 => (0x80008000800080, 0xf, 0x5)
  | 4 => (0x88000000880000, 0x33, 0x12)
  | 5 => (0x88008800000000, 0x3c, 0x28)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [3,4,5]
  | 3, 1 => [0,3,4]
  | 3, 2 => [1,3,5]
  | 3, 3 => [2,4,5]
  | 4, 0 => [3,4,5]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 6 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 6 0 = true := by decide +kernel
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
private theorem z3x0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4x0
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
end Dom0

namespace Dom1
def dm : Nat := 0xaa00aa00aa00aa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (21, 17), (39, 7), (39, 37)]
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
  | 4, 0 => 0x12268aed
  | 5, 0 => 0x12268aed
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 5 s ws hint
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
end Dom1

namespace Dom2
def dm : Nat := 0x2222222222222222
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (49, 17), (41, 33), (29, 25), (29, 13), (45, 13), (49, 33)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1565e45e
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x2020202020202020, 0x39, 0x31)
  | 1 => (0x2200220022002200, 0x3c, 0x38)
  | 2 => (0x2222000022220000, 0x5b, 0xa)
  | 3 => (0x2222222200000000, 0x66, 0x44)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 4, 0 => [0,1,2,3]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4x0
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
end Dom2

namespace Dom3
def dm : Nat := 0x4444444444444444
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(38, 6), (58, 26), (30, 14), (42, 34), (42, 14), (50, 18), (38, 34), (50, 34), (54, 22), (30, 22), (30, 26), (42, 10), (46, 14), (38, 14), (38, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 4 => 26
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeb873687e4a425b4e47fb1d8d9ae9778d82e20d3d14b1000b0cf80f0af21c6de9f3ff5a49d766b3c96935a69960762a87be709ec75de2d04752aa8a7482d9f6d46bd1955467a4385352e402827bf62c3154b1be114664d0f1141cd6b0d833c3c06aa75920545005f
  | 5, 0 => 0xf7618d59f267ec44eb873687deeae29adddb2879dc5b9c8fd82e20d3d14b1000ba354bf9b8eaa9c4ac9bc7539d766b3c88112d8f688423fb52bc28aa29635f161874575a14664d0f0ff340460d5c92a701e2be29
  | 6, 0 => 0xd82e20d3
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x44444444, 0x604, 0x7f37)
  | 1 => (0x444400004444, 0x7859, 0x38dd)
  | 2 => (0x44004400440044, 0x61e1, 0x43e9)
  | 3 => (0x404040404040404, 0x8ba, 0xcea)
  | 4 => (0x4000400040004000, 0x1604, 0x3014)
  | 5 => (0x4040000040400000, 0x704, 0x4300)
  | 6 => (0x4040404000000000, 0x7141, 0x0)
  | 7 => (0x4040404040004000, 0x7745, 0x3014)
  | 8 => (0x4040404040400000, 0x7745, 0x4300)
  | 9 => (0x4040404040404040, 0x7745, 0x7315)
  | 10 => (0x4400000044000000, 0x606, 0x402)
  | 11 => (0x4400440000000000, 0x181a, 0x0)
  | 12 => (0x4400440040004000, 0x1e1e, 0x3014)
  | 13 => (0x4400440044000000, 0x1e1e, 0x402)
  | 14 => (0x4400440044004400, 0x1e1e, 0x3c16)
  | 15 => (0x4440444040404040, 0x7f5f, 0x7315)
  | 16 => (0x4440444044004400, 0x7f5f, 0x3c16)
  | 17 => (0x4440444044404440, 0x7f5f, 0x7f17)
  | 18 => (0x4444000000000000, 0x1a2, 0x0)
  | 19 => (0x4444000040400000, 0x7a6, 0x4300)
  | 20 => (0x4444000044000000, 0x7a6, 0x402)
  | 21 => (0x4444000044440000, 0x7a6, 0x4722)
  | 22 => (0x4444404040404040, 0x77e7, 0x7315)
  | 23 => (0x4444404044440000, 0x77e7, 0x4722)
  | 24 => (0x4444404044444040, 0x77e7, 0x7737)
  | 25 => (0x4444440044004400, 0x1fbe, 0x3c16)
  | 26 => (0x4444440044440000, 0x1fbe, 0x4722)
  | 27 => (0x4444440044444400, 0x1fbe, 0x7f36)
  | 28 => (0x4444444400000000, 0x79fb, 0xc8)
  | 29 => (0x4444444440404040, 0x7fff, 0x73dd)
  | 30 => (0x4444444444004400, 0x7fff, 0x3cde)
  | 31 => (0x4444444444440000, 0x7fff, 0x47ea)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 4, 0 => [9,14,26,28]
  | 4, 1 => [9,14,19,28]
  | 4, 2 => [0,2,9,21]
  | 4, 3 => [4,17,21,28]
  | 4, 4 => [0,9,14,21]
  | 4, 5 => [9,14,20,28]
  | 4, 6 => [0,1,9,14]
  | 4, 7 => [9,14,23,28]
  | 4, 8 => [7,14,21,28]
  | 4, 9 => [9,10,27,28]
  | 4, 10 => [14,21,22,28]
  | 4, 11 => [5,14,24,28]
  | 4, 12 => [8,14,21,28]
  | 4, 13 => [9,13,21,28]
  | 4, 14 => [14,15,21,28]
  | 4, 15 => [2,3,21,28]
  | 4, 16 => [3,14,21,28]
  | 4, 17 => [9,16,21,28]
  | 4, 18 => [9,12,21,28]
  | 4, 19 => [1,3,14,28]
  | 4, 20 => [2,9,21,28]
  | 4, 21 => [9,14,21,28]
  | 4, 22 => [0,3,14,21]
  | 4, 23 => [9,21,25,28]
  | 4, 24 => [1,2,9,28]
  | 4, 25 => [1,9,14,28]
  | 5, 0 => [9,14,21,28,30]
  | 5, 1 => [9,14,21,28,31]
  | 5, 2 => [9,14,17,21,28]
  | 5, 3 => [0,9,14,21]
  | 5, 4 => [9,14,21,27,28]
  | 5, 5 => [9,14,18,21,28]
  | 5, 6 => [9,14,21,28,29]
  | 5, 7 => [9,14,21,24,28]
  | 5, 8 => [6,9,14,21,28]
  | 5, 9 => [3,14,21,28]
  | 5, 10 => [9,11,14,21,28]
  | 5, 11 => [2,9,14,21,28]
  | 5, 12 => [3,9,14,21,28]
  | 5, 13 => [2,9,21,28]
  | 5, 14 => [9,14,21,28]
  | 5, 15 => [1,9,14,21,28]
  | 5, 16 => [4,9,14,21,28]
  | 5, 17 => [9,10,14,21,28]
  | 5, 18 => [1,9,14,28]
  | 5, 19 => [5,9,14,21,28]
  | 5, 20 => [0,9,14,21,28]
  | 6, 0 => [9,14,21,28]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 32 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 32 0 = true := by decide +kernel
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x6 : ∀ i, 6 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x12 : ∀ i, 12 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x18 : ∀ i, 18 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x24 : ∀ i, 24 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split (range_split z4x0 z4x6) (range_split z4x12 (range_split z4x18 z4x24)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x12 : ∀ i, 12 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x18 : ∀ i, 18 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 18 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split (range_split z5x0 z5x6) (range_split z5x12 z5x18))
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
end Dom3

namespace Dom4
def dm : Nat := 0x5050505050505050
def roots : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(38, 6), (60, 28), (30, 14), (44, 36), (44, 14), (52, 20), (38, 36), (52, 36), (54, 22), (30, 22), (30, 28), (44, 12), (46, 14), (38, 14), (38, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 4 => 26
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf0264e89ec2d39dbeb503031e99ac2f3e732042ce2fb45e7d66a889ed27173f0c4912897b7c68556ab0b4c2b918fbcc489dd460c701375de6186a4925a795c8d432bddbf40a115543fb49a4919cc865812ee8e0909050aca051e6009050bf61c04e6dec500edca17
  | 5, 0 => 0xf63a5a04f1da4181f14b2189f0264e89ed764edaec2d39dbe4834e01e4753e35dce391b0d4ec69e8d27173f0c72beaf5af433cd09c10469761193b47579495e221cad6d92016daa10667054c050bf61c00edca17
  | 6, 0 => 0xec2d39db
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x50505050, 0x604, 0x7f37)
  | 1 => (0x505000005050, 0x7859, 0x38dd)
  | 2 => (0x50005000500050, 0x61e1, 0x43e9)
  | 3 => (0x1010101010101010, 0x8ba, 0xcea)
  | 4 => (0x4000400040004000, 0x1604, 0x3014)
  | 5 => (0x4040000040400000, 0x704, 0x4300)
  | 6 => (0x4040404000000000, 0x7141, 0x0)
  | 7 => (0x4040404040004000, 0x7745, 0x3014)
  | 8 => (0x4040404040400000, 0x7745, 0x4300)
  | 9 => (0x4040404040404040, 0x7745, 0x7315)
  | 10 => (0x5000000050000000, 0x606, 0x402)
  | 11 => (0x5000500000000000, 0x181a, 0x0)
  | 12 => (0x5000500040004000, 0x1e1e, 0x3014)
  | 13 => (0x5000500050000000, 0x1e1e, 0x402)
  | 14 => (0x5000500050005000, 0x1e1e, 0x3c16)
  | 15 => (0x5040504040404040, 0x7f5f, 0x7315)
  | 16 => (0x5040504050005000, 0x7f5f, 0x3c16)
  | 17 => (0x5040504050405040, 0x7f5f, 0x7f17)
  | 18 => (0x5050000000000000, 0x1a2, 0x0)
  | 19 => (0x5050000040400000, 0x7a6, 0x4300)
  | 20 => (0x5050000050000000, 0x7a6, 0x402)
  | 21 => (0x5050000050500000, 0x7a6, 0x4722)
  | 22 => (0x5050404040404040, 0x77e7, 0x7315)
  | 23 => (0x5050404050500000, 0x77e7, 0x4722)
  | 24 => (0x5050404050504040, 0x77e7, 0x7737)
  | 25 => (0x5050500050005000, 0x1fbe, 0x3c16)
  | 26 => (0x5050500050500000, 0x1fbe, 0x4722)
  | 27 => (0x5050500050505000, 0x1fbe, 0x7f36)
  | 28 => (0x5050505000000000, 0x79fb, 0xc8)
  | 29 => (0x5050505040404040, 0x7fff, 0x73dd)
  | 30 => (0x5050505050005000, 0x7fff, 0x3cde)
  | 31 => (0x5050505050500000, 0x7fff, 0x47ea)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 4, 0 => [0,9,14,21]
  | 4, 1 => [0,2,9,21]
  | 4, 2 => [3,14,21,28]
  | 4, 3 => [5,14,24,28]
  | 4, 4 => [2,3,21,28]
  | 4, 5 => [9,14,26,28]
  | 4, 6 => [0,3,14,21]
  | 4, 7 => [14,21,22,28]
  | 4, 8 => [14,15,21,28]
  | 4, 9 => [9,12,21,28]
  | 4, 10 => [7,14,21,28]
  | 4, 11 => [9,14,23,28]
  | 4, 12 => [9,14,19,28]
  | 4, 13 => [8,14,21,28]
  | 4, 14 => [9,13,21,28]
  | 4, 15 => [9,21,25,28]
  | 4, 16 => [4,17,21,28]
  | 4, 17 => [9,14,20,28]
  | 4, 18 => [1,9,14,28]
  | 4, 19 => [1,2,9,28]
  | 4, 20 => [9,16,21,28]
  | 4, 21 => [0,1,9,14]
  | 4, 22 => [9,10,27,28]
  | 4, 23 => [1,3,14,28]
  | 4, 24 => [9,14,21,28]
  | 4, 25 => [2,9,21,28]
  | 5, 0 => [0,9,14,21]
  | 5, 1 => [3,14,21,28]
  | 5, 2 => [5,9,14,21,28]
  | 5, 3 => [9,11,14,21,28]
  | 5, 4 => [3,9,14,21,28]
  | 5, 5 => [9,14,21,27,28]
  | 5, 6 => [9,10,14,21,28]
  | 5, 7 => [6,9,14,21,28]
  | 5, 8 => [1,9,14,21,28]
  | 5, 9 => [9,14,18,21,28]
  | 5, 10 => [1,9,14,28]
  | 5, 11 => [9,14,17,21,28]
  | 5, 12 => [9,14,21,28,31]
  | 5, 13 => [9,14,21,24,28]
  | 5, 14 => [9,14,21,28,30]
  | 5, 15 => [9,14,21,28]
  | 5, 16 => [0,9,14,21,28]
  | 5, 17 => [2,9,21,28]
  | 5, 18 => [9,14,21,28,29]
  | 5, 19 => [4,9,14,21,28]
  | 5, 20 => [2,9,14,21,28]
  | 6, 0 => [9,14,21,28]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 32 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 32 0 = true := by decide +kernel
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x6 : ∀ i, 6 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x12 : ∀ i, 12 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x18 : ∀ i, 18 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x24 : ∀ i, 24 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split (range_split z4x0 z4x6) (range_split z4x12 (range_split z4x18 z4x24)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x12 : ∀ i, 12 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x18 : ∀ i, 18 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 18 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split (range_split z5x0 z5x6) (range_split z5x12 z5x18))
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
end Dom4

namespace Dom5
def dm : Nat := 0xff00ff00ff00ff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (21, 17), (21, 20), (38, 6), (38, 36)]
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
  | 5 => 1
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 6 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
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
end Dom5

namespace Dom6
def dm : Nat := 0x3333333333333333
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (21, 17), (21, 20), (40, 8), (40, 32)]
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
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom2.dm Dom2.roots 5 s ws hint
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
end Dom6

namespace Dom7
def dm : Nat := 0x5555555555555555
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(30, 14), (30, 22), (30, 26), (30, 28), (38, 6)]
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
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | 6, 0 => 0xc99170a
  | 7, 0 => 0xc99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom3.dm Dom3.roots 7 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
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
end Dom7

namespace Dom8
def dm : Nat := 0xaaaaaaaaaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (21, 17), (39, 7), (39, 37), (41, 33)]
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
  | 5 => 1
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5e605c4a
  | 6, 0 => 0x5e605c4a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 6 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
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
end Dom8

namespace Dom9
def dm : Nat := 0xcccccccccccccccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(23, 7), (23, 19), (23, 22), (30, 22), (38, 6)]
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
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd4898dc3
  | 6, 0 => 0xd4898dc3
  | 7, 0 => 0xd4898dc3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom3.dm Dom3.roots 7 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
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
end Dom9

namespace Dom10
def dm : Nat := 0xf0f0f0f0f0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(21, 5), (21, 20), (30, 22), (30, 28), (38, 6)]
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
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x1e70901d
  | 6, 0 => 0x1e70901d
  | 7, 0 => 0x1e70901d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom4.dm Dom4.roots 7 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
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
end Dom10

namespace Dom11
def dm : Nat := 0xffffffffffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 271109324799
def pairs : List (Nat × Nat) := [(38, 36), (57, 25), (29, 13), (21, 17), (46, 14), (50, 34), (30, 22), (29, 28), (40, 32), (38, 34), (54, 22), (30, 28), (39, 7), (41, 9), (53, 37), (23, 22), (23, 7), (30, 26), (21, 37), (30, 14), (38, 14), (39, 37), (43, 35), (44, 36), (48, 16), (49, 33), (21, 13), (29, 5), (38, 22), (40, 0), (48, 0)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 9 => 1
  | 8 => 10
  | 7 => 60
  | 6 => 36
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 9, 0 => 0x69904ec9
  | 8, 0 => 0xf61649e1ee12c54dbc1d1430b40748eeb03b1c5fa42346305a785beb46d9577119570811167ebc1d
  | 7, 0 => 0xfab21684f0ef3257eace13c6defad26fdd3b2710d5f72ec6d51a3e9fd35f5289cdc8ba32c182a07dc088584abfb0bb14ad7136f2ad052152aa8c938ba6ea9da8a5dd0329a304b735a12329819e626cf09dd97e959cee05e09b0132a192c42ceb906c6bd98d8425077a98c0656ef5db166aae48df60548533603fd0126001d5a75bcd8fcd55fdc57d50d632f748a30f4844333198409f8ab43cc117773c05e1c63b5dde5d3a9cdd1a3889bf7237c16493352ef43834bd92e33357dd2728a5bcb41b96e861196939d2186b8f5c161ad833147387c8131d3b54101b3e7b0f52f7e70a3f15330766c93f05a02dba02c7e1c6
  | 6, 0 => 0xfb7bd62ef378519af1376121e807bb1ee50d3a86e4d6fbb7d96efa81c395e637c1438dfbb913db0bb878f4a0b5a0a8acb1abc601a6ff52c9a634e156a3c7f93d96d5b934715349d8703bd3726324ce135fdde838599cb523513c92554c9daadc434532bf35a3a0cb3003045b2f0f0a0f2ae868082608ac4425a5a00522e4e37419af0e9617744cf81746a36f1214c124
  | 5, 0 => 0xff7671c249ae801a
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffff, 0x0, 0x6c193014)
  | 1 => (0xff00ff, 0x4058008, 0x79019448)
  | 2 => (0xffff0000, 0xc0f88cc, 0x11028cca)
  | 3 => (0xffffffff, 0xc0f88cc, 0x7d1bbcde)
  | 4 => (0xff000000ff, 0x10301201, 0x6ae55321)
  | 5 => (0xff00ff00ff, 0x14359209, 0x7be5d769)
  | 6 => (0xf0f0f0f0f0f0, 0x1cbf9add, 0x1cbddcd5)
  | 7 => (0xffff00000000, 0x30f03311, 0x2e44321)
  | 8 => (0xffff0000ffff, 0x30f03311, 0x6efd7335)
  | 9 => (0xffff5555ffff, 0x30fa3b51, 0x7ffffff5)
  | 10 => (0xffffffffffff, 0x3cffbbdd, 0x7fffffff)
  | 11 => (0xff00ff00ff0000, 0x5735d629, 0x13e4c769)
  | 12 => (0xff00ff00ff00ff, 0x5735d629, 0x7be5d769)
  | 13 => (0xf0f0f0f0f0fffff, 0x63402122, 0x6f5b333e)
  | 14 => (0xaaaaaaaaaaaaaaaa, 0xe65f08e, 0xe65700e)
  | 15 => (0xaaaaffffaaaaffff, 0x3ef5f39f, 0x6efd733f)
  | 16 => (0xc0c0c0c0c0c00000, 0x103b9e51, 0x10008440)
  | 17 => (0xcc00cccccc00cccc, 0x107a1a51, 0x5b1230)
  | 18 => (0xcccccccccc00cc00, 0x107a1e71, 0x5a0230)
  | 19 => (0xcccccccccccc0000, 0x107b9e71, 0x10428660)
  | 20 => (0xcccccccccccccccc, 0x107b9e71, 0x105b9670)
  | 21 => (0xf0f0f0f0f0f00000, 0x1cbfdedd, 0x10a4ccc1)
  | 22 => (0xf0f0f0f0f0f0f000, 0x1cbfdedd, 0x14bcccd5)
  | 23 => (0xf0f0f0f0f0f0f0f0, 0x1cbfdedd, 0x1cbddcd5)
  | 24 => (0xff00ff00ff000000, 0x28ca29d6, 0x20882)
  | 25 => (0xff00ff00ff00ff00, 0x28ca29d6, 0x41a2896)
  | 26 => (0xff00ff00ff00ffff, 0x28ca29d6, 0x6c1b3896)
  | 27 => (0xff00ff00ffffffff, 0x2ccfa9de, 0x7d1bbcde)
  | 28 => (0xff00ffffff00ffff, 0x38fa3bd7, 0x6eff7bb7)
  | 29 => (0xffff000000000000, 0x43004422, 0x0)
  | 30 => (0xffff0000aaaa0000, 0x4f05c4ae, 0xa)
  | 31 => (0xffff0000ff000000, 0x4b0a4ce6, 0x20882)
  | 32 => (0xffff0000ffff0000, 0x4f0fccee, 0x11028cca)
  | 33 => (0xffff0000ffffffff, 0x4f0fccee, 0x7d1bbcde)
  | 34 => (0xffffaaaaaaaaaaaa, 0x4f65f4ae, 0xe65700e)
  | 35 => (0xffffff0000000000, 0x63c06532, 0x0)
  | 36 => (0xffffff00ff00ff00, 0x6bca6df6, 0x41a2896)
  | 37 => (0xffffff00ffaaff00, 0x6fcfedfe, 0x41a289e)
  | 38 => (0xffffff00ffffff00, 0x6fcfedfe, 0x151aacde)
  | 39 => (0xffffffff00000000, 0x73f07733, 0x2e44321)
  | 40 => (0xffffffff0000ffff, 0x73f07733, 0x6efd7335)
  | 41 => (0xffffffffaaaaaaaa, 0x7ff5f7bf, 0xee5732f)
  | 42 => (0xffffffffff00ff00, 0x7bfa7ff7, 0x6fe6bb7)
  | 43 => (0xffffffffffff0000, 0x7fffffff, 0x13e6cfeb)
  | 44 => (0xffffffffffffff00, 0x7fffffff, 0x17feefff)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 9, 0 => [14,20,23,25,32,39]
  | 8, 0 => [8,14,20,23,25,32,39]
  | 8, 1 => [14,20,23,25,29,32,39]
  | 8, 2 => [3,14,20,23,25,32,39]
  | 8, 3 => [20,23,25,32,39,41]
  | 8, 4 => [14,20,23,25,32,38,39]
  | 8, 5 => [8,14,20,23,25,39]
  | 8, 6 => [14,20,23,25,32,39,42]
  | 8, 7 => [14,20,23,25,32,39,43]
  | 8, 8 => [3,14,20,23,25,32]
  | 8, 9 => [12,14,20,23,32,39]
  | 7, 0 => [8,14,20,23,25,39,43]
  | 7, 1 => [14,20,23,25,29,39,43]
  | 7, 2 => [8,20,23,25,32,39,41]
  | 7, 3 => [20,23,25,29,32,39,41]
  | 7, 4 => [7,14,20,23,25,32,39]
  | 7, 5 => [14,20,23,29,32,36,39]
  | 7, 6 => [14,20,23,25,29,32,43]
  | 7, 7 => [8,14,20,23,25,28,39]
  | 7, 8 => [14,20,23,25,31,32,39]
  | 7, 9 => [2,14,20,23,25,32,39]
  | 7, 10 => [1,14,20,23,25,32,39]
  | 7, 11 => [14,20,23,25,32,36,39]
  | 7, 12 => [3,14,20,23,25,32,38]
  | 7, 13 => [14,20,23,32,38,39,42]
  | 7, 14 => [3,8,14,20,23,25]
  | 7, 15 => [14,20,23,24,32,39,43]
  | 7, 16 => [3,20,23,25,32,39,41]
  | 7, 17 => [3,14,20,23,25,32,42]
  | 7, 18 => [14,20,23,25,32,39,44]
  | 7, 19 => [8,15,20,23,25,32,39]
  | 7, 20 => [14,20,23,25,27,32,39]
  | 7, 21 => [8,12,14,20,23,39]
  | 7, 22 => [3,14,20,23,25,32,43]
  | 7, 23 => [3,14,20,23,25,32,33]
  | 7, 24 => [12,14,20,23,32,39,43]
  | 7, 25 => [10,14,20,23,25,32,39]
  | 7, 26 => [7,8,14,20,23,25,39]
  | 7, 27 => [14,20,23,25,32,35,39]
  | 7, 28 => [8,14,20,23,25,29,39]
  | 7, 29 => [14,20,23,25,32,39,40]
  | 7, 30 => [14,20,23,32,36,39]
  | 7, 31 => [20,23,25,29,32,34,39]
  | 7, 32 => [14,20,21,25,32,39]
  | 7, 33 => [3,12,14,20,23,32]
  | 7, 34 => [3,8,14,20,23,25,39]
  | 7, 35 => [14,20,23,25,38,39,43]
  | 7, 36 => [14,18,23,25,32,39]
  | 7, 37 => [3,8,14,20,23,25,32]
  | 7, 38 => [2,3,14,20,23,25,32]
  | 7, 39 => [3,14,20,23,25,29,32]
  | 7, 40 => [14,19,23,25,32,39]
  | 7, 41 => [8,20,23,25,39,41]
  | 7, 42 => [8,12,14,20,23,32,39]
  | 7, 43 => [12,14,20,23,29,32,39]
  | 7, 44 => [8,14,20,23,25,39,40]
  | 7, 45 => [20,23,25,30,32,39]
  | 7, 46 => [20,23,25,32,39,41,43]
  | 7, 47 => [0,14,20,23,25,32,39]
  | 7, 48 => [14,20,23,25,32,33,39]
  | 7, 49 => [3,14,20,23,25,27,32]
  | 7, 50 => [14,20,21,25,32,39,43]
  | 7, 51 => [14,20,23,25,28,32,39]
  | 7, 52 => [3,12,14,20,23,32,39]
  | 7, 53 => [8,15,20,23,25,39]
  | 7, 54 => [4,14,20,23,25,32,39]
  | 7, 55 => [14,18,23,25,32,39,42]
  | 7, 56 => [3,20,23,25,32,41]
  | 7, 57 => [8,14,20,23,25,38,39]
  | 7, 58 => [14,19,23,25,32,39,43]
  | 7, 59 => [8,14,20,23,25,39,42]
  | 6, 0 => [14,18,23,32,38,39]
  | 6, 1 => [3,14,18,23,25,32]
  | 6, 2 => [14,19,23,24,32,39]
  | 6, 3 => [14,20,23,26,32,39]
  | 6, 4 => [3,14,19,23,25,32]
  | 6, 5 => [3,8,20,23,25,41]
  | 6, 6 => [14,20,22,25,32,39]
  | 6, 7 => [12,14,19,23,32,39]
  | 6, 8 => [3,20,23,25,30,32]
  | 6, 9 => [8,14,17,23,25,39]
  | 6, 10 => [6,14,20,25,32,39]
  | 6, 11 => [14,20,21,25,38,39]
  | 6, 12 => [14,20,23,36,39,43]
  | 6, 13 => [20,23,32,36,39,41]
  | 6, 14 => [3,8,15,20,23,25]
  | 6, 15 => [20,21,25,32,39,41]
  | 6, 16 => [20,23,30,32,37,39]
  | 6, 17 => [11,14,20,23,32,39]
  | 6, 18 => [13,14,20,25,32,39]
  | 6, 19 => [20,23,25,30,39,43]
  | 6, 20 => [14,19,21,25,32,39]
  | 6, 21 => [9,20,23,25,32,39]
  | 6, 22 => [8,14,20,23,36,39]
  | 6, 23 => [20,23,32,34,36,39]
  | 6, 24 => [8,14,20,21,25,39]
  | 6, 25 => [14,20,21,25,29,39]
  | 6, 26 => [14,16,21,25,32,39]
  | 6, 27 => [3,8,12,14,20,23]
  | 6, 28 => [5,14,20,23,32,39]
  | 6, 29 => [8,14,18,23,25,39]
  | 6, 30 => [3,14,20,23,32,36]
  | 6, 31 => [8,14,19,23,25,39]
  | 6, 32 => [14,20,21,24,32,39]
  | 6, 33 => [8,20,23,25,30,39]
  | 6, 34 => [3,14,20,21,25,32]
  | 6, 35 => [12,14,20,21,32,39]
  | 5, 0 => [20,21,25,30,39]
  | 5, 1 => [14,20,21,36,39]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 45 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 45)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 45 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 6 => 144
  | 7 => 264
  | 8 => 37
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x6e89a2ed6d70ac7d6cc1acb76b80cd876ab20ffa69904ec96785dc5d6724a55564be282364afc7f86383c83261a039b7605485335fd8c3b25b45a6f85a785beb5185174c4f5a6fd74ed4afe64b1961f049a50a45482ca655476d8aaf471e576f453d38a843b78a88420309253fc476753f6a061b381d549c37128ea3351634a534fa509a34173658338dc01b3342e2e630fa9789309181622fcf65772f6b818d2da924992cf5eb502cb458b02b0af04f29c07ba3294cfc6724f266bc22d3c4e0207a01a21f4a28031e04fa621df6b6081af56c211536cb6112f1e78d125876031182c6e90efb67af0bcd6157097f4255090ca4c6061ec7a9051ad3df01925d2d
  | 6, 1 => 0xe71abdcee542f83be253cb3ae0db269edfe8ce4bdf4942a5da8d28cbd9a8cf76d8d7a20ad6e83ad7d40dec75d38a3bf3d123bec1cafebd09ca523962ca285eb4c85246a6c529e424bd8092a1bcaf6157bc55608fbb37a523b7c5596ab57d0e0db451dbfbb3ae4ebeb334208fb03b1c5fafe42382af1ad1fbae0e0b74ac614bdbab48556baa9955a5a9dbad5ca91c78f8a893362ca7c38a13a76b4f4da5ac6c54a4333b0b9f67cab99ea6c2f29afff91c989e750f973426a296e3c84d9157fd5a90551a738f4a7a128e6f71098c50b5c68a7a9db887552378844d313283baaf4383ac3a0d8277192480a2987a7bb3936c77a5651f755c77a1754b623c73241c62
  | 6, 2 => 0xff3838bffd6e64c1fc27dba3fa2d097df84619ccf65e2a99f61649e1f2b9d874f25d2aa4f1c73106f1630055eedcafc2ee8a242eee12c54dedf20b3fe95836c5
  | 7, 0 => 0x400015073ff9d5ab3fd89f2f3eca17bc3e22f7d83da2639c3bcc4b8e3bb15d483b9517d935db239335d7bc1834d1c21a339b920633513a60315f0dca30fa978930a941482fdad6522fcf65772eb1aa0b2df05a092d6782ad2cf45da32c9d909e27ded55726c74c0626c5dee72616df212563fe19241a19e723b78f4820bd10b41eb180c41e135a8d1dbf2e791c7f660e1c1160c61b9b06e31ae5543518b98c20167ebc1d147be17a140ddc320ecd7e060e43a0310db6ae630db3a33c0d359d660c11c00d0bacb27f0ae68dfb09d69a7109c8d28f093db680088c92c207852a5a07540f0806d33f740626d891041be4ce0396e73d02f5fddb01c0cf2f00f26ece
  | 7, 1 => 0x79fc07f678e4f5a2780e408476d9ecb1768bc93175aa92f9739f2b397278be206f36b6b86da70e656c96dad26bee9c076afb3f026ad542766a75398c69904ec96986998d690b0d3968e6a66068b3dea467108e526640f86d660e5a6c6608c4136448c29f6438425e6271ccbe60c081b76013f4555e4f53365be34c2458bcfd23563d6c9d563a3637560409b254552b865390ad1952b2351451726d4d51529dc450c1bb7d5036a9804def43ed4de98c734cfebf194cae6cf64b8b4c2a4b550f714b0d465449c137dd49579d5148be36e947e56217479295b946d9577146cd9c50467f515d45db640945a5e8304541e848452bb7f644aae86243cfd022408d4406
  | 7, 2 => 0xb8b93da7b7f96484b7f0e2c8b772dcf2b57d0e0db1914e94b1838f47b158ad0fb14a7c74b1107f00b0b06ff8b0316723ae08364cac0f0adea9536d8da8aceb64a831e22ca6bea662a5ef21d7a4ef5610a3ac4ce7a240ba31a06ff0389ef0436e9deb9d439de491ff9c26fc249c0a3ca09b0e758498eb512996f519d99668f5c09613053595feb81b95546bd0950b535294dbd1b49492ddb291ffdd0791c994b790dec3a2909436918e6f71098b9a7c8c8b3625d88b1d15ca8a78f12b88c8f86085db428985b3ccb1859d96c684fccbd184013fe783b31a7d83199136824f20f6813e6f728128f3f380e178188077f7197dd7bdf57db0481d7c3a52057b7c8fb0
  | 7, 3 => 0xf2c5148df1dccc71f071128bef7f27d4ef2e9b0fee18b783edfb11d3ed6973f8ec4ae460ec1da970ebf3dd49eb406b8feac36ef1ea3d5493ea15debbe9877a69e78c552be72b167be6fe5703e50d18f3e407de2ee2a22ed1e183f5d5e03bb19fdce9ce0ddb9c4d56dae1e332dabcacbbdab6ff36d97c8480d7c3a15ed71460e3d6dad02ad6a4388cd6363344d423db70d2c7c583d2b37aa2d271ba71d175aa0ed111535acb78c448cad7f953ca94fea2c9ad816cc98e47ffc972257ac90dcec6c87c4895c66da089c5825014c52293c1c3753fb4c3101f35c2d474bfc2157f87c18ac36bc09467eac08ae272c026c9e4be769f18baf4e799bae78f97ba11faf3
  | 7, 4 => 0xffcabaaeffb3f673fdf4a2a0fc4e4806fb32252bf8037aa5f46969daf3b2e47f
  | 8, 0 => 0xfe971ab2f9554771f92dd199eab44034e92497e1e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871deba47a138b91fed18b749d50ab158ad0fa0e187959990e4099437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0
  | 5, 0 => 0xbd5ad3d5791b11f451360f9c4518036e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x14040550d12060000000c00000060000001844122090003841b509120600028400000a1091104882000000080000001c000e10100048424000a1049534082400501010000001c50d12060002841f50112090004841c50912060a038818441220911038824381220654344824000000900028414000e107
  | 6, 1 => 0x38418000e1070a038824000e100d404482400000061424481800121010e048824000e10714344818000a100953408180000006000000200000006d404482428122060004841a54d020811048824000a1050002841c00000010004442150d12060a048818000a1050004841f54902060000000254d0206
  | 6, 2 => 0x48418281220900000018000c100d404482250d12060a03882454d020800000018381220900000020000e1080000001e54d02090000001c001110995340824000000200038418280e2060a03882000000010e04881800121060003040038122080000001c000000600038418000e1065434481850d1206
  | 6, 3 => 0x38424281220914244818000a10895340818000e107d40448240000003000484200000003d404482000111011103882654d02090000001828122060a04882000000090002841950d12080a038818000a1060004841800121060e04881950d120900048418000e106953408195091209953408200012106
  | 6, 4 => 0x1950912090e0488182812206d4044820000000300028418440e209d404480454d020900038418440e208543448180012106143448180000003
  | 7, 0 => 0x244424001210900038420000a10900028418001210600038424001210600038418001210900048418008d10900048418000a10800038404000e1090000001800d11060003841800d110800000018000000900044404001210600038420000e1090023442000d010800244418000000600244420000e106
  | 7, 1 => 0x38420008d1080003842000121060024442000121060004842000d110600340424001210100044420000000600244418000000100038420000000600000004001110800038418000000600044424000a10800038420000e1090000001800d11090000001c000a10900048420000000100234418000a106
  | 7, 2 => 0x4001210800234424000000800044420008d10600044420000a1090002841800d010900000004001110800048418000a1090004840400000090004842400d110800340424001210600028420001210800048418000a10600038424008d10900028418000e109000484200012109000284200000001
  | 7, 3 => 0x38404008d1060004442400121090000001c000a10600038420000a10900048420001210600000004000000900344418000e10600048424000000600038418000a10900340418001110900340420001210900038418000a10600234424000e10800234418000a10900038418000e1010000001c0012109
  | 7, 4 => 0x3841800d01060000002400000000003841800121080003842400111080034441800121060000001c000e10800038418000a10900044424009110600028420000a10800038420000e10600340424000e10900048424000e10600344418000e10900044424000000800048420001210800038418000e106
  | 7, 5 => 0x4000000900044404001110900048418001110800048424000a10600000004001110900028418000e10600244418001110900038420001210600044420000e1090002841800000000003842000111010000002400000070004841800000010004840400911090000001800d0106000000040012106
  | 7, 6 => 0x44424000e10900038418008d10900000020001210600048404000a10800028418000a10800028418000000100038418000a10900048420001210600048418001210600000024001110900048420000000800048418000a1060004842400d010800000018001210600038424008d1060000001c0012106
  | 7, 7 => 0x1c008d1080004842400111090002842000d010600044420000e1090000002000d110900000004000e10600048424001110800044420000a10800038420001210800000000000000100244424000000100048420000e1090004440400111080003841800121080002841800d0109003444240000008
  | 7, 8 => 0x38418000000800038420001210900044424000e10100028418008d106
  | 8, 0 => 0x240000009000000040000009000000180000008000000240000006000000180000008000000040000008000000240000006000000240000006000000180000009000000180000008000000200000006000000200000006000000200000006000000240000006000000180000006000000180000001
  | 8, 1 => 0x9000000200000008000000200000006
  | 5, 0 => 0xd4044804000000210234811448c204
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 6 s ws hint
  | 1 => checkCutEntry Dom5.dm Dom5.roots 7 s ws hint
  | 2 => checkCutEntry Dom2.dm Dom2.roots 5 s ws hint
  | 3 => checkCutEntry Dom6.dm Dom6.roots 6 s ws hint
  | 4 => checkCutEntry Dom3.dm Dom3.roots 7 s ws hint
  | 5 => checkCutEntry Dom4.dm Dom4.roots 7 s ws hint
  | 6 => checkCutEntry Dom7.dm Dom7.roots 8 s ws hint
  | 7 => checkCutEntry Dom8.dm Dom8.roots 7 s ws hint
  | 8 => checkCutEntry Dom9.dm Dom9.roots 8 s ws hint
  | 9 => checkCutEntry Dom10.dm Dom10.roots 8 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 30 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := z5x0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x30 : ∀ i, 30 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 30 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split (range_split z6x0 (range_split z6x6 z6x12)) (range_split z6x18 (range_split z6x24 z6x30)))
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
private theorem z7x42 : ∀ i, 42 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x48 : ∀ i, 48 ≤ i → i < 54 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x54 : ∀ i, 54 ≤ i → i < 60 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 54 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 60 → Z 7 i = true := (range_split (range_split (range_split z7x0 z7x6) (range_split z7x12 (range_split z7x18 z7x24))) (range_split (range_split z7x30 z7x36) (range_split z7x42 (range_split z7x48 z7x54))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x0 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x6 : ∀ i, 6 ≤ i → i < 10 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 6 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 10 → Z 8 i = true := (range_split z8x0 z8x6)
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
end Dom11

def dom_63 : Nat := Dom11.dm
def roots_63 : List Nat := Dom11.roots
def goal_63 : Nat := Dom11.tar
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := Dom11.lower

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

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.and, [2, 4]⟩,
   ⟨.and, [1, 3]⟩,
   ⟨.or, [0, 11]⟩,
   ⟨.and, [10, 12]⟩,
   ⟨.or, [9, 13]⟩,
   ⟨.not, [14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨circuit, by simp [circuit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_75421__k10_aux

theorem PEqualNP.Outside.V_meta_75421__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271109324799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_75421__k10_aux.upper, PEqualNP.Outside.V_meta_75421__k10_aux.lower⟩
