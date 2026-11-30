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

namespace PEqualNP.Outside.V_meta_78241__k10_aux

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

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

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
  [(0xaaaaaaaaaaaaaaaa + (0xaaaaaaaaaaaaaaaa <<< 64) + (0xaaaaaaaaaaaaaaaa <<< 128) + (0xaaaaaaaaaaaaaaaa <<< 192)),
   (0xcccccccccccccccc + (0xcccccccccccccccc <<< 64) + (0xcccccccccccccccc <<< 128) + (0xcccccccccccccccc <<< 192)),
   (0xf0f0f0f0f0f0f0f0 + (0xf0f0f0f0f0f0f0f0 <<< 64) + (0xf0f0f0f0f0f0f0f0 <<< 128) + (0xf0f0f0f0f0f0f0f0 <<< 192)),
   (0xff00ff00ff00ff00 + (0xff00ff00ff00ff00 <<< 64) + (0xff00ff00ff00ff00 <<< 128) + (0xff00ff00ff00ff00 <<< 192)),
   (0xffff0000ffff0000 + (0xffff0000ffff0000 <<< 64) + (0xffff0000ffff0000 <<< 128) + (0xffff0000ffff0000 <<< 192)),
   (0xffffffff00000000 + (0xffffffff00000000 <<< 64) + (0xffffffff00000000 <<< 128) + (0xffffffff00000000 <<< 192)),
   ((0xffffffffffffffff <<< 64) + (0xffffffffffffffff <<< 192)),
   ((0xffffffffffffffff <<< 128) + (0xffffffffffffffff <<< 192))]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 16908950243825975296
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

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

def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def explore (dm mp target : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ds => ds.map Prod.fst == [target]
  | s+1, ds => nextD_cov dm mp s (s+2-ds.length) ds (explore dm mp target s)

theorem explore_complete {dm T : Nat} (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (s : Nat) (ws : List Nat) (h : RunD dm (T &&& dm) s ws) :
    explore dm (maskP pairs.length) (T &&& dm) s (ws.map (decorate pairs)) = true := by
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  induction s generalizing ws with
  | zero => simp [explore, zero_done h rfl, decorate]
  | succ s ih =>
    simp only [explore, List.length_map]
    rw [nextD_cov_eq]
    change nextD_decor dm (maskP pairs.length) (s+2-ws.length)
      (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
      (fun ds => coversD (maskP pairs.length) s ds && explore dm (maskP pairs.length) (T &&& dm) s ds) = true
    rw [nextD_decor_eq hd pairs hr1 hr2]
    apply nextD_complete h s rfl _ (List.Perm.refl _)
    intro zs hz
    rw [coversD_eq, coversP_ok hd pairs hpairs hz, Bool.true_and]
    exact ih zs hz

def xsM := roots_63.map (· &&& dom_63)
def goalM := goal_63 &&& dom_63
def pairsG : List (Nat × Nat) := [(1,35), (1,37), (2,35), (3,15), (3,27), (3,35), (3,43), (3,51), (5,15), (5,37), (6,15), (7,15), (7,35), (7,37), (7,39), (9,15), (9,27), (10,15), (10,27), (10,30), (11,15), (11,27), (11,30), (11,35), (11,43), (12,15), (13,15), (13,37), (13,45), (14,15), (14,27), (14,30), (19,27), (19,35), (19,51), (21,53), (22,30), (23,15), (23,27), (23,30), (23,31), (23,53), (23,55), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,31), (29,45), (29,53), (29,57), (29,61), (33,35), (33,37), (34,35), (36,37), (38,35), (38,37), (41,35), (41,37), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,37), (46,39), (46,43), (46,45), (46,62), (49,35), (49,37), (49,51), (49,53), (49,57), (50,35), (52,37), (52,53), (54,30), (54,35), (54,39), (54,51), (54,55), (54,62), (56,57), (58,27), (58,30), (58,43), (58,51), (58,57), (58,62), (60,30), (60,45), (60,53), (60,57), (60,61), (60,62)]
def maskG : Nat := (0xffffffffffffffff + (0x7fffffffff <<< 64))
def rootG : List (Nat × Nat × Nat) := [(12297829382473034410,(0xc3ff1fef1df1fbfb + (0x1f007 <<< 64)),(0xfffb3f6f7fb7ffff + (0x3cedeff7bf <<< 64))), (14757395258967641292,(0x340067f7e1fe7cfc + (0x1fbf20fe8 <<< 64)),(0x550fedf7e7ffddfd + (0x437bf25b69 <<< 64))), (17361641481138401520,(0x38ff87f8fe007f00 + (0x7e03fc0ff0 <<< 64)),(0xaabdc7b8be5aef0a + (0x6f135cadf2 <<< 64))), (18374966859414961920,(0xc0fff800ffff8000 + (0x7ffc000fff <<< 64)),(0xdff9f1f77f8d58 + (0x77be110e7f <<< 64))), (18446462603027742720,(0xffffff00000000 + (0x7ffffff000 <<< 64)),(0xeeffddc06d0090 + (0x7bdf99c844 <<< 64))), (18446744069414584320,(0xff00000000000000 + (0x7fffffffff <<< 64)),(0xfff0160e198072e7 + (0x7de7efff9f <<< 64)))]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root_eq : xsM.map (decorate pairsG) = rootG := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mp_eq : maskP pairsG.length = maskG := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def nextOne (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) (da : Nat × Nat × Nat) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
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
theorem root5 : explore dom_63 maskG goalM 5 rootG = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root6 : explore dom_63 maskG goalM 6 rootG = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root7 : explore dom_63 maskG goalM 7 rootG = false := by decide +kernel
def rootOp (j : Nat) := nextOne dom_63 maskG 7 (9-rootG.length) rootG (explore dom_63 maskG goalM 7) (rootG.getD j (0,0,0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp0 : rootOp 0 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp1 : rootOp 1 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp2 : rootOp 2 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp3 : rootOp 3 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp4 : rootOp 4 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp5 : rootOp 5 = false := by decide +kernel
theorem root8 : explore dom_63 maskG goalM 8 rootG = false := by
  change rootG.any (nextOne dom_63 maskG 7 (9-rootG.length) rootG (explore dom_63 maskG goalM 7)) = false
  apply List.any_eq_false.2
  intro w hw hv
  have eqs : rootG = [rootG.getD 0 (0,0,0),rootG.getD 1 (0,0,0),rootG.getD 2 (0,0,0),rootG.getD 3 (0,0,0),rootG.getD 4 (0,0,0),rootG.getD 5 (0,0,0)] := rfl
  rw [eqs] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.false_ne_true (rootOp0.symm.trans hv)
  · exact Bool.false_ne_true (rootOp1.symm.trans hv)
  · exact Bool.false_ne_true (rootOp2.symm.trans hv)
  · exact Bool.false_ne_true (rootOp3.symm.trans hv)
  · exact Bool.false_ne_true (rootOp4.symm.trans hv)
  · exact Bool.false_ne_true (rootOp5.symm.trans hv)
def wordRaw : Nat → Nat × Nat × Nat
  | 0 => (0xffffffff, 0xffffffffffffff, (0xfe9f1e67f8d18 + (0x218100060 <<< 64)))
  | 1 => (0xffff0000ffff, (0xff000000ffffffff + (0xfff <<< 64)), (0xff1100223f92ff6f + (0x4206637bb <<< 64)))
  | 2 => (0xff00ff00ff00ff, (0x3f0007ff00007fff + (0x3fff000 <<< 64)), (0xff20060e088072a7 + (0x841eef180 <<< 64)))
  | 3 => (0xf0f0f0f0f0f0f0f, (0xc700780701ff80ff + (0x1fc03f00f <<< 64)), (0x5542384741a510f5 + (0x10eca3520d <<< 64)))
  | 4 => (0x3333333333333333, (0xcbff98081e018303 + (0x7e040df017 <<< 64)), (0xaaf0120818002202 + (0x3c840da496 <<< 64)))
  | 5 => (0x5555555555555555, (0x3c00e010e20e0404 + (0x7ffffe0ff8 <<< 64)), (0x4c09080480000 + (0x4312100840 <<< 64)))
  | 6 => (0x8888888888888888, 0x7e701f078f8, (0x550b2d6767b7ddfd + (0x69e25329 <<< 64)))
  | 7 => (0xa0a0a0a0a0a0a0a0, 0xff07e81c007b00, (0xaab907283e12ef0a + (0x2c014ca5b2 <<< 64)))
  | 8 => (0xaa00aa00aa00aa00, (0xc0ff18001df18000 + (0x7 <<< 64)), (0xdb396177378d58 + (0x34ac01063f <<< 64)))
  | 9 => (0xaaaa0000aaaa0000, (0xff1fef00000000 + (0x1f000 <<< 64)), (0xea3f4d40250090 + (0x38cd89c004 <<< 64)))
  | 10 => (0xaaaaaaaa00000000, (0xc300000000000000 + (0x1f007 <<< 64)), (0xfff0160e198072e7 + (0x3ce5eff79f <<< 64)))
  | 11 => (0xaaaaaaaaaaaaaaaa, (0xc3ff1fef1df1fbfb + (0x1f007 <<< 64)), (0xfffb3f6f7fb7ffff + (0x3cedeff7bf <<< 64)))
  | 12 => (0xc0c0c0c0c0c0c0c0, (0x300007f0e0007c00 + (0x3f00fe0 <<< 64)), (0xdc5b0a65acd08 + (0x4313500960 <<< 64)))
  | 13 => (0xcc00cc00cc00cc00, (0x6000e1fe0000 + (0x1f8000fe8 <<< 64)), (0xfe9f1e77f8d58 + (0x433a100a69 <<< 64)))
  | 14 => (0xcccc0000cccc0000, (0x67f700000000 + (0x1fbf20000 <<< 64)), (0xeedd5c06d0090 + (0x435b904840 <<< 64)))
  | 15 => (0xcccccccc00000000, (0x3400000000000000 + (0x1fbf20fe8 <<< 64)), (0x55000406018050e5 + (0x4163e25b09 <<< 64)))
  | 16 => (0xcccccccccccccccc, (0x340067f7e1fe7cfc + (0x1fbf20fe8 <<< 64)), (0x550fedf7e7ffddfd + (0x437bf25b69 <<< 64)))
  | 17 => (0xeeeeeeeeeeeeeeee, (0xf7ff7ffffdffffff + (0x1fbf3ffef <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 18 => (0xf000f000f000f000, (0xff8000fe000000 + (0x7e00000ff0 <<< 64)), (0x9dc1b0b65a8d08 + (0x6712100c72 <<< 64)))
  | 19 => (0xf0f00000f0f00000, (0xff87f800000000 + (0x7e03fc0000 <<< 64)), (0xacc79880480000 + (0x6b13188840 <<< 64)))
  | 20 => (0xf0f0f0f000000000, (0x3800000000000000 + (0x7e03fc0ff0 <<< 64)), (0xaab0060818006202 + (0x6d034cad92 <<< 64)))
  | 21 => (0xf0f0f0f0f0f0f0f0, (0x38ff87f8fe007f00 + (0x7e03fc0ff0 <<< 64)), (0xaabdc7b8be5aef0a + (0x6f135cadf2 <<< 64)))
  | 22 => (0xfafafafafafafafa, (0xfbff9ffffff1fffb + (0x7e03fdfff7 <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 23 => (0xfcfcfcfcfcfcfcfc, (0x3cffe7fffffe7ffc + (0x7ffbfe0ff8 <<< 64)), (0xffbfefffffffffff + (0x6f7bfefffb <<< 64)))
  | 24 => (0xff000000ff000000, (0xfff80000000000 + (0x7ffc000000 <<< 64)), (0xcef9d1c06d0010 + (0x739e110844 <<< 64)))
  | 25 => (0xff00ff0000000000, (0xc000000000000000 + (0x7ffc000fff <<< 64)), (0xd0100011000040 + (0x75a6010e1f <<< 64)))
  | 26 => (0xff00ff00ff00ff00, (0xc0fff800ffff8000 + (0x7ffc000fff <<< 64)), (0xdff9f1f77f8d58 + (0x77be110e7f <<< 64)))
  | 27 => (0xffaaffaaffaaffaa, (0xc3ffffeffffffbfb + (0x7ffc01ffff <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 28 => (0xffccffccffccffcc, (0xf4fffff7fffffcfc + (0x7ffff20fff <<< 64)), (0x55dffdf7f7ffddfd + (0x77fff35f7f <<< 64)))
  | 29 => (0xfff0fff0fff0fff0, (0xf8fffff8ffffff00 + (0x7ffffc0fff <<< 64)), (0xaafffff9ff7fef5a + (0x7fbf5dafff <<< 64)))
  | 30 => (0xffff000000000000, (0x0 + (0x7ffffff000 <<< 64)), (0xe0160c00000080 + (0x79c789c804 <<< 64)))
  | 31 => (0xffff0000ffff0000, (0xffffff00000000 + (0x7ffffff000 <<< 64)), (0xeeffddc06d0090 + (0x7bdf99c844 <<< 64)))
  | 32 => (0xffffaaaaffffaaaa, (0xc3ffffff1df1fbfb + (0x7ffffff007 <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 33 => (0xffffccccffffcccc, (0x34ffffffe1fe7cfc + (0x7fffffffe8 <<< 64)), (0x55efffffe7ffddfd + (0x7bfffbdb6d <<< 64)))
  | 34 => (0xfffff0f0fffff0f0, (0x38fffffffe007f00 + (0x7ffffffff0 <<< 64)), (0xaafffffdfe7fef9a + (0x7fdfddedf6 <<< 64)))
  | 35 => (0xffffff00ffffff00, (0xc0ffffffffff8000 + (0x7fffffffff <<< 64)), (0xfffffdf77f8dd8 + (0x7fff99ce7f <<< 64)))
  | 36 => (0xffffffff00000000, (0xff00000000000000 + (0x7fffffffff <<< 64)), (0xfff0160e198072e7 + (0x7de7efff9f <<< 64)))
  | 37 => (0xffffffffaaaaaaaa, (0xffff1fef1df1fbfb + (0x7fffffffff <<< 64)), (0xfffb3f6f7fb7ffff + (0x7defefffbf <<< 64)))
  | 38 => (0xffffffffcccccccc, (0xff0067f7e1fe7cfc + (0x7fffffffff <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 39 => (0xfffffffff0f0f0f0, (0xffff87f8fe007f00 + (0x7fffffffff <<< 64)), (0xfffdd7bebfdaffef + (0x7ff7ffffff <<< 64)))
  | 40 => (0xffffffffff00ff00, (0xfffff800ffff8000 + (0x7fffffffff <<< 64)), (0xffffffffffffffff + (0x7fffffffff <<< 64)))
  | 41 => (0xffffffffffff0000, (0xffffffff00000000 + (0x7fffffffff <<< 64)), (0xfffeffdfd9ed72f7 + (0x7fffffffdf <<< 64)))
  | _ => (0, 0, 0)

def wordD (i : Nat) : Nat × Nat × Nat := if i < 42 then wordRaw i else (0,0,0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wordD_finite : ∀ i : Fin 42, wordD i.val = decorate pairsG (wordD i.val).1 := by decide +kernel
theorem wordD_eq (i : Nat) : wordD i = decorate pairsG (wordD i).1 := by
  by_cases h : i < 42
  · exact wordD_finite ⟨i,h⟩
  · rw [wordD, if_neg h]
    decide +kernel

def childIds : Nat → List Nat
  | 0 => [0, 11, 16, 21, 26, 31]
  | 1 => [0, 11, 16, 21, 26, 31, 36]
  | 2 => [1, 11, 16, 21, 26, 31, 36]
  | 3 => [1, 11, 16, 21, 26, 36]
  | 4 => [2, 11, 16, 21, 26, 31, 36]
  | 5 => [2, 11, 16, 21, 31, 36]
  | 6 => [3, 11, 16, 21, 26, 31, 36]
  | 7 => [3, 11, 16, 26, 31, 36]
  | 8 => [4, 11, 16, 21, 26, 31, 36]
  | 9 => [4, 11, 21, 26, 31, 36]
  | 10 => [5, 11, 16, 21, 26, 31, 36]
  | 11 => [5, 16, 21, 26, 31, 36]
  | 12 => [6, 11, 16, 21, 26, 31, 36]
  | 13 => [7, 11, 16, 21, 26, 31, 36]
  | 14 => [8, 11, 16, 21, 26, 31, 36]
  | 15 => [9, 11, 16, 21, 26, 31, 36]
  | 16 => [10, 11, 16, 21, 26, 31]
  | 17 => [10, 11, 16, 21, 26, 31, 36]
  | 18 => [11, 12, 16, 21, 26, 31, 36]
  | 19 => [11, 13, 16, 21, 26, 31, 36]
  | 20 => [11, 14, 16, 21, 26, 31, 36]
  | 21 => [11, 15, 16, 21, 26, 31, 36]
  | 22 => [11, 16, 17, 21, 26, 31, 36]
  | 23 => [11, 16, 18, 21, 26, 31, 36]
  | 24 => [11, 16, 19, 21, 26, 31, 36]
  | 25 => [11, 16, 20, 21, 26, 31, 36]
  | 26 => [11, 16, 21, 22, 26, 31, 36]
  | 27 => [11, 16, 21, 23, 26, 31, 36]
  | 28 => [11, 16, 21, 24, 26, 31, 36]
  | 29 => [11, 16, 21, 24, 26, 36]
  | 30 => [11, 16, 21, 25, 26, 31, 36]
  | 31 => [11, 16, 21, 26, 27, 31, 36]
  | 32 => [11, 16, 21, 26, 28, 31, 36]
  | 33 => [11, 16, 21, 26, 29, 31, 36]
  | 34 => [11, 16, 21, 26, 30, 31, 36]
  | 35 => [11, 16, 21, 26, 31, 32, 36]
  | 36 => [11, 16, 21, 26, 31, 33, 36]
  | 37 => [11, 16, 21, 26, 31, 34, 36]
  | 38 => [11, 16, 21, 26, 31, 35, 36]
  | 39 => [11, 16, 21, 26, 31, 36, 37]
  | 40 => [11, 16, 21, 26, 31, 36, 38]
  | 41 => [11, 16, 21, 26, 31, 36, 39]
  | 42 => [11, 16, 21, 26, 31, 36, 40]
  | 43 => [11, 16, 21, 26, 31, 36, 41]
  | _ => []

def childD (i : Nat) := (childIds i).map wordD
def childW (i : Nat) := (childD i).map Prod.fst

def part2 (i j : Nat) : Bool := nextOne dom_63 maskG 7 (9 - (childD i).length) (childD i)
  (explore dom_63 maskG goalM 7) (wordD j)

theorem closeParts (i : Nat) (h : ∀ j ∈ childIds i, part2 i j = false) :
    explore dom_63 maskG goalM 8 (childD i) = false := by
  change ((childIds i).map wordD).any (nextOne dom_63 maskG 7 (9-(childD i).length) (childD i)
    (explore dom_63 maskG goalM 7)) = false
  rw [List.any_map]
  apply List.any_eq_false.2
  intro j hj hv
  exact Bool.false_ne_true ((h j hj).symm.trans hv)

theorem child_eq (i : Nat) : (childW i).map (decorate pairsG) = childD i := by
  simp only [childW, childD, List.map_map]
  apply List.map_congr_left
  intro a _
  exact (wordD_eq a).symm

def outsideChildren (ws : List Nat) : Bool := !((List.range 44).any (fun i => ws.isPerm (childW i)))

def cutTest (d T b : Nat) (pairs : List (Nat × Nat)) (pool : List Nat) : Bool :=
  pool.sublists.all (fun zs => !(unorientedCov pairs zs) ||
    (List.range (b+1)).all (fun s => decide (s+1 < zs.length) ||
      !(explore d (maskP pairs.length) (T &&& d) s (zs.map (decorate pairs)))))

theorem cutLower {d T b : Nat} {pool : List Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (hnc : isConstB d T = false)
    (hm : pool.map (· &&& d) = pool) (hndp : pool.Nodup)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (ht : cutTest d T b pairs pool = true) : Lower d pool T (b+1) := by
  intro n bank hr ha
  by_contra! hsmall
  have nc : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd nc hr ha
  rw [hm] at hsub
  let zs := pool.filter (fun w => decide (w ∈ ws))
  have hsub' : zs.Sublist pool := List.filter_sublist
  have hperm : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndp)).2 ?_
    intro x; simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have rz := Run.perm hperm hrun
  have cov := unorientedCov_ok hd pairs hp rz
  have live := run_len rz
  have ex := explore_complete (T := T) hd pairs hp s zs rz
  have test := List.all_eq_true.1 ht zs (List.mem_sublists.2 hsub')
  simp only [cov, Bool.not_true, Bool.false_or] at test
  have fail := List.all_eq_true.1 test s (List.mem_range.2 (by omega))
  have ge : ¬ s+1 < zs.length := by omega
  simp [ge,ex] at fail

theorem cutRun {d dom T s b : Nat} {pool ws : List Nat}
    (hd : d &&& mask256 = d) (hsub : d &&& dom = d) (hnc : isConstB d T = false)
    (hav : ws.all (availB d pool) = true) (hlost : s < b + 1 + ws.countP (isConstB d))
    (hl : Lower d pool T (b+1)) (h : RunD dom T s ws) : False := by
  have nc : ¬ IsConst d T := fun hh => by rw [(isConstB_iff _ _).2 hh] at hnc; contradiction
  have bankok : ∀ w ∈ ws, Avail d pool w := fun w hw => (availB_iff _ _ _).1 (List.all_eq_true.1 hav w hw)
  obtain ⟨n, bank, hr, ha, hn⟩ := contraction hd hsub nc h (p := 0) (roots := pool) (bank := pool) rfl bankok
  have hlim := hl n bank hr ha
  omega
def samples0 : List (Nat × Nat) := [(1,35), (1,37), (3,35), (3,43), (3,51), (5,37), (7,15), (7,35), (7,37), (7,39), (11,15), (11,27), (11,35), (11,43), (13,15), (13,45), (19,27), (19,35), (19,51), (21,53), (23,15), (23,27), (23,31), (25,27), (25,57), (29,15), (29,27), (29,31), (33,35), (33,37), (41,35), (41,37), (41,57), (49,37), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled0 : cutTest 12297829382473034410 goalM 7 samples0 [2863311530, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted0 : Lower 12297829382473034410 [2863311530, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480] goalM (7+1) := by
  exact cutLower (d := 12297829382473034410) (T := goalM) (b := 7) (pool := [2863311530, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480]) samples0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled0

def samples1 : List (Nat × Nat) := [(40,43), (40,45), (40,57), (40,62), (41,43), (41,45), (41,57), (42,43), (44,45), (46,43), (46,45), (46,47), (46,62), (56,57), (58,43), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled1 : cutTest 18374966855136706560 goalM 5 samples1 [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted1 : Lower 18374966855136706560 [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680] goalM (5+1) := by
  exact cutLower (d := 18374966855136706560) (T := goalM) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680]) samples1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled1

def samples2 : List (Nat × Nat) := [(16,30), (19,27), (19,51), (21,53), (22,30), (23,27), (23,30), (23,31), (23,51), (23,53), (23,55), (25,27), (25,57), (26,27), (26,30), (28,30), (29,27), (29,30), (29,31), (29,53), (29,61), (49,51), (49,53), (49,57), (52,53), (54,51), (54,62), (56,57), (58,27), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled2 : cutTest 18446462603027742720 goalM 6 samples2 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted2 : Lower 18446462603027742720 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] goalM (6+1) := by
  exact cutLower (d := 18446462603027742720) (T := goalM) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960]) samples2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled2

def samples3 : List (Nat × Nat) := [(40,43), (40,45), (40,57), (40,62), (41,43), (41,45), (41,57), (41,59), (41,61), (42,43), (44,45), (46,43), (46,45), (46,47), (46,62), (56,57), (58,43), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled3 : cutTest 18374966855136706560 goalM 6 samples3 [280375465082880, 12249977903424471040, 14699973484109365248, 17294086451893370880] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted3 : Lower 18374966855136706560 [280375465082880, 12249977903424471040, 14699973484109365248, 17294086451893370880] goalM (6+1) := by
  exact cutLower (d := 18374966855136706560) (T := goalM) (b := 6) (pool := [280375465082880, 12249977903424471040, 14699973484109365248, 17294086451893370880]) samples3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled3

def samples4 : List (Nat × Nat) := [(11,15), (11,27), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (44,45), (46,15), (46,43), (46,62), (56,57), (58,43), (58,62), (60,30), (60,61)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled4 : cutTest 18374966859414961920 goalM 6 samples4 [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted4 : Lower 18374966859414961920 [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (6+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 6) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled4

def samples5 : List (Nat × Nat) := [(48,51), (48,53), (48,57), (48,62), (49,51), (49,53), (49,57), (49,59), (49,61), (50,51), (52,53), (54,51), (54,53), (54,55), (54,62), (56,57), (58,51), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled5 : cutTest 18446462598732840960 goalM 6 samples5 [71776119061217280, 12297641732488560640, 14757170078986272768, 17361376563513262080] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted5 : Lower 18446462598732840960 [71776119061217280, 12297641732488560640, 14757170078986272768, 17361376563513262080] goalM (6+1) := by
  exact cutLower (d := 18446462598732840960) (T := goalM) (b := 6) (pool := [71776119061217280, 12297641732488560640, 14757170078986272768, 17361376563513262080]) samples5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled5

def samples6 : List (Nat × Nat) := [(8,15), (9,15), (9,45), (10,15), (10,30), (11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled6 : cutTest 18374966859414961920 goalM 7 samples6 [1080880403494997760, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted6 : Lower 18374966859414961920 [1080880403494997760, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [1080880403494997760, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled6

def samples7 : List (Nat × Nat) := [(40,43), (40,45), (40,57), (40,62), (41,43), (41,45), (41,47), (41,57), (41,61), (42,43), (44,45), (46,43), (46,45), (46,47), (46,62), (56,57), (58,43), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled7 : cutTest 18374966855136706560 goalM 6 samples7 [1080880403243335680, 12249977903424471040, 14699973484109365248, 18374686479671623680] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted7 : Lower 18374966855136706560 [1080880403243335680, 12249977903424471040, 14699973484109365248, 18374686479671623680] goalM (6+1) := by
  exact cutLower (d := 18374966855136706560) (T := goalM) (b := 6) (pool := [1080880403243335680, 12249977903424471040, 14699973484109365248, 18374686479671623680]) samples7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled7

def samples8 : List (Nat × Nat) := [(3,35), (7,15), (7,35), (7,39), (11,15), (11,27), (11,35), (11,43), (14,15), (14,30), (19,27), (19,35), (19,51), (22,30), (23,15), (23,27), (23,55), (26,27), (26,30), (34,35), (38,35), (46,15), (46,39), (46,62), (50,35), (54,55), (54,62), (58,51), (58,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled8 : cutTest 14757395258967641292 goalM 6 samples8 [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted8 : Lower 14757395258967641292 [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456] goalM (6+1) := by
  exact cutLower (d := 14757395258967641292) (T := goalM) (b := 6) (pool := [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456]) samples8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled8

def samples9 : List (Nat × Nat) := [(32,35), (32,37), (32,57), (32,62), (33,35), (33,37), (33,39), (33,43), (33,51), (34,35), (36,37), (38,35), (38,37), (38,39), (41,35), (41,37), (41,43), (41,45), (41,57), (41,59), (42,35), (42,43), (44,45), (46,62), (49,35), (49,37), (49,51), (49,53), (49,57), (50,35), (50,51), (52,53), (54,62), (56,57), (58,43), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled9 : cutTest 18446744069414584320 goalM 7 samples9 [3689348813882916864, 12297829379609722880, 17361641477096079360, 18374966855136706560, 18446462598732840960] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted9 : Lower 18446744069414584320 [3689348813882916864, 12297829379609722880, 17361641477096079360, 18374966855136706560, 18446462598732840960] goalM (7+1) := by
  exact cutLower (d := 18446744069414584320) (T := goalM) (b := 7) (pool := [3689348813882916864, 12297829379609722880, 17361641477096079360, 18374966855136706560, 18446462598732840960]) samples9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled9

def samples10 : List (Nat × Nat) := [(3,35), (5,37), (7,15), (7,35), (7,37), (7,39), (11,15), (11,27), (11,35), (11,43), (13,15), (13,45), (19,27), (19,35), (19,51), (21,53), (23,15), (23,27), (23,31), (25,27), (25,57), (29,15), (29,27), (29,31), (33,35), (41,35), (41,37), (41,57), (49,37), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled10 : cutTest 12297829382473034410 goalM 6 samples10 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted10 : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880] goalM (6+1) := by
  exact cutLower (d := 12297829382473034410) (T := goalM) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880]) samples10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled10

def samples11 : List (Nat × Nat) := [(40,43), (40,45), (40,57), (40,62), (41,43), (41,45), (41,57), (42,43), (44,45), (46,43), (46,45), (46,47), (46,62), (56,57), (58,43), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled11 : cutTest 18374966855136706560 goalM 6 samples11 [6124988951712235520, 14699973484109365248, 17294086451893370880, 18374686479671623680] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted11 : Lower 18374966855136706560 [6124988951712235520, 14699973484109365248, 17294086451893370880, 18374686479671623680] goalM (6+1) := by
  exact cutLower (d := 18374966855136706560) (T := goalM) (b := 6) (pool := [6124988951712235520, 14699973484109365248, 17294086451893370880, 18374686479671623680]) samples11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled11

def samples12 : List (Nat × Nat) := [(11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled12 : cutTest 18374966859414961920 goalM 7 samples12 [9799982325021313024, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted12 : Lower 18374966859414961920 [9799982325021313024, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [9799982325021313024, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled12

def samples13 : List (Nat × Nat) := [(11,27), (11,30), (11,43), (14,30), (25,27), (25,30), (25,57), (26,27), (26,30), (28,30), (41,43), (41,57), (42,43), (46,30), (46,43), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled13 : cutTest 6845575888801652480 goalM 6 samples13 [720586935663331840, 5476460711041321984, 5764695485306654720, 6845471435196989440, 6845575887207792640] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted13 : Lower 6845575888801652480 [720586935663331840, 5476460711041321984, 5764695485306654720, 6845471435196989440, 6845575887207792640] goalM (6+1) := by
  exact cutLower (d := 6845575888801652480) (T := goalM) (b := 6) (pool := [720586935663331840, 5476460711041321984, 5764695485306654720, 6845471435196989440, 6845575887207792640]) samples13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled13

def samples14 : List (Nat × Nat) := [(11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled14 : cutTest 18374966859414961920 goalM 7 samples14 [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted14 : Lower 18374966859414961920 [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled14

def samples15 : List (Nat × Nat) := [(8,15), (11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,27), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,31), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled15 : cutTest 18374966859414961920 goalM 7 samples15 [12249790989299875840, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted15 : Lower 18374966859414961920 [12249790989299875840, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [12249790989299875840, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled15

def samples16 : List (Nat × Nat) := [(8,15), (11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,27), (14,30), (25,27), (25,57), (26,15), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (46,43), (46,45), (58,43), (58,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled16 : cutTest 18374966859414961920 goalM 7 samples16 [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted16 : Lower 18374966859414961920 [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760]) samples16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled16

def samples17 : List (Nat × Nat) := [(8,15), (11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,27), (14,30), (25,27), (25,57), (26,15), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled17 : cutTest 18374966859414961920 goalM 7 samples17 [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted17 : Lower 18374966859414961920 [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled17

def samples18 : List (Nat × Nat) := [(11,15), (11,27), (11,30), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,43), (41,45), (41,57), (42,43), (44,45), (46,15), (46,30), (46,43), (46,45), (46,47), (46,62), (56,57), (58,27), (58,30), (58,43), (58,57), (58,62), (60,30), (60,45), (60,57), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled18 : cutTest 18374966859414961920 goalM 7 samples18 [12249977906276641280, 13835269164735971328, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted18 : Lower 18374966859414961920 [12249977906276641280, 13835269164735971328, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560] goalM (7+1) := by
  exact cutLower (d := 18374966859414961920) (T := goalM) (b := 7) (pool := [12249977906276641280, 13835269164735971328, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560]) samples18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled18

def samples19 : List (Nat × Nat) := [(3,35), (5,37), (7,15), (7,35), (7,37), (7,39), (11,15), (11,35), (11,43), (13,15), (13,45), (21,37), (21,53), (25,57), (29,15), (33,35), (33,37), (41,35), (41,37), (41,57), (49,35), (49,37), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled19 : cutTest 2459715994191571626 goalM 6 samples19 [150117696964744, 2315026818062655648, 2450145114836740608, 2459528347070365696, 2459715993618874368] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted19 : Lower 2459715994191571626 [150117696964744, 2315026818062655648, 2450145114836740608, 2459528347070365696, 2459715993618874368] goalM (6+1) := by
  exact cutLower (d := 2459715994191571626) (T := goalM) (b := 6) (pool := [150117696964744, 2315026818062655648, 2450145114836740608, 2459528347070365696, 2459715993618874368]) samples19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled19

def samples20 : List (Nat × Nat) := [(11,15), (11,27), (13,15), (13,45), (14,15), (14,30), (14,45), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (29,57), (29,61), (41,45), (41,57), (44,45), (56,57), (60,30), (60,45), (60,57), (60,61)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled20 : cutTest 3674993375305596672 goalM 6 samples20 [3422604288, 2449995583537064448, 3458817294405267456, 3674937300212514816, 3674993371027341312] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted20 : Lower 3674993375305596672 [3422604288, 2449995583537064448, 3458817294405267456, 3674937300212514816, 3674993371027341312] goalM (6+1) := by
  exact cutLower (d := 3674993375305596672) (T := goalM) (b := 6) (pool := [3422604288, 2449995583537064448, 3458817294405267456, 3674937300212514816, 3674993371027341312]) samples20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled20

def samples21 : List (Nat × Nat) := [(3,35), (5,37), (7,15), (7,27), (7,35), (7,37), (7,39), (11,15), (11,27), (11,35), (11,43), (13,15), (13,45), (19,27), (19,35), (19,51), (25,27), (25,57), (33,35), (33,37), (41,35), (41,37), (41,57), (49,35), (49,37), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled21 : cutTest 723578337436019370 goalM 6 samples21 [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted21 : Lower 723578337436019370 [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160] goalM (6+1) := by
  exact cutLower (d := 723578337436019370) (T := goalM) (b := 6) (pool := [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160]) samples21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled21

def samples22 : List (Nat × Nat) := [(8,15), (11,15), (11,27), (11,43), (13,15), (14,15), (14,30), (25,27), (25,57), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,57), (41,43), (41,57), (42,43), (56,57), (58,27), (58,30), (58,43)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled22 : cutTest 1080880407521591040 goalM 6 samples22 [4026593280, 720586938347727360, 864704326017272832, 1080863914847109120, 1080880403243335680] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted22 : Lower 1080880407521591040 [4026593280, 720586938347727360, 864704326017272832, 1080863914847109120, 1080880403243335680] goalM (6+1) := by
  exact cutLower (d := 1080880407521591040) (T := goalM) (b := 6) (pool := [4026593280, 720586938347727360, 864704326017272832, 1080863914847109120, 1080880403243335680]) samples22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled22

def samples23 : List (Nat × Nat) := [(3,35), (7,15), (7,35), (7,39), (11,15), (11,27), (11,35), (14,15), (14,30), (14,39), (19,27), (19,35), (19,51), (22,30), (23,15), (23,27), (23,30), (23,55), (26,27), (26,30), (26,51), (34,35), (38,35), (50,35), (54,30), (54,55)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled23 : cutTest 57421774858276044 goalM 6 samples23 [3422604288, 38281183238850696, 54044023396024512, 57420898684895232, 57421771422302208] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted23 : Lower 57421774858276044 [3422604288, 38281183238850696, 54044023396024512, 57420898684895232, 57421771422302208] goalM (6+1) := by
  exact cutLower (d := 57421774858276044) (T := goalM) (b := 6) (pool := [3422604288, 38281183238850696, 54044023396024512, 57420898684895232, 57421771422302208]) samples23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled23

def samples24 : List (Nat × Nat) := [(7,15), (7,39), (11,15), (11,27), (11,43), (14,15), (14,30), (22,30), (23,15), (23,27), (23,39), (23,55), (26,27), (26,30), (38,39), (46,15), (46,39), (46,43), (46,62), (54,30), (54,39), (54,55), (54,62), (58,30), (58,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled24 : cutTest 14754017507706719424 goalM 6 samples24 [9836011671804479616, 13889313184910721216, 14699973487531969536, 14753792382700879872, 14754017504271532032] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted24 : Lower 14754017507706719424 [9836011671804479616, 13889313184910721216, 14699973487531969536, 14753792382700879872, 14754017504271532032] goalM (6+1) := by
  exact cutLower (d := 14754017507706719424) (T := goalM) (b := 6) (pool := [9836011671804479616, 13889313184910721216, 14699973487531969536, 14753792382700879872, 14754017504271532032]) samples24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled24

def samples25 : List (Nat × Nat) := [(8,15), (11,15), (11,27), (11,43), (13,15), (13,45), (14,15), (14,30), (25,27), (26,27), (26,30), (28,30), (29,15), (29,27), (29,30), (29,45), (41,43), (41,45), (42,43), (44,45), (46,15), (46,30), (46,43)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled25 : cutTest 280379743338240 goalM 6 samples25 [4278190080, 186919828892160, 224303794670592, 263886817259520, 280375465082880] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted25 : Lower 280379743338240 [4278190080, 186919828892160, 224303794670592, 263886817259520, 280375465082880] goalM (6+1) := by
  exact cutLower (d := 280379743338240) (T := goalM) (b := 6) (pool := [4278190080, 186919828892160, 224303794670592, 263886817259520, 280375465082880]) samples25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled25

def samples26 : List (Nat × Nat) := [(48,51), (48,53), (48,57), (48,62), (49,51), (49,53), (49,57), (50,51), (52,53), (54,51), (54,53), (54,55), (54,62), (56,57), (58,51), (58,59), (58,62), (60,61), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled26 : cutTest 18446462598732840960 goalM 5 samples26 [12297641732488560640, 14757170078986272768, 17361376563513262080, 18374686479671623680] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted26 : Lower 18446462598732840960 [12297641732488560640, 14757170078986272768, 17361376563513262080, 18374686479671623680] goalM (5+1) := by
  exact cutLower (d := 18446462598732840960) (T := goalM) (b := 5) (pool := [12297641732488560640, 14757170078986272768, 17361376563513262080, 18374686479671623680]) samples26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled26

def samples27 : List (Nat × Nat) := [(3,35), (7,15), (7,35), (7,39), (11,15), (11,27), (11,35), (11,43), (19,27), (19,35), (19,51), (21,53), (23,15), (23,27), (23,31), (23,53), (25,27), (25,57), (29,15), (29,27), (29,31), (29,61), (49,35), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled27 : cutTest 12297791853048793224 goalM 6 samples27 [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted27 : Lower 12297791853048793224 [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432] goalM (6+1) := by
  exact cutLower (d := 12297791853048793224) (T := goalM) (b := 6) (pool := [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432]) samples27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled27

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject0 (h : RunD dom_63 goalM 8 (childW 0)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 7) (pool := [2863311530, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject1 (h : RunD dom_63 goalM 8 (childW 1)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject2 (h : RunD dom_63 goalM 8 (childW 2)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted2 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject3 (h : RunD dom_63 goalM 8 (childW 3)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 6) (pool := [280375465082880, 12249977903424471040, 14699973484109365248, 17294086451893370880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted3 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject4 (h : RunD dom_63 goalM 8 (childW 4)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 6) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted4 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject5 (h : RunD dom_63 goalM 8 (childW 5)) : False := by
  exact cutRun (d := 18446462598732840960) (b := 6) (pool := [71776119061217280, 12297641732488560640, 14757170078986272768, 17361376563513262080])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted5 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject6 (h : RunD dom_63 goalM 8 (childW 6)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [1080880403494997760, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted6 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject7 (h : RunD dom_63 goalM 8 (childW 7)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 6) (pool := [1080880403243335680, 12249977903424471040, 14699973484109365248, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted7 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject8 (h : RunD dom_63 goalM 8 (childW 8)) : False := by
  exact cutRun (d := 14757395258967641292) (b := 6) (pool := [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted8 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject9 (h : RunD dom_63 goalM 8 (childW 9)) : False := by
  exact cutRun (d := 18446744069414584320) (b := 7) (pool := [3689348813882916864, 12297829379609722880, 17361641477096079360, 18374966855136706560, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted9 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject10 (h : RunD dom_63 goalM 8 (childW 10)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject11 (h : RunD dom_63 goalM 8 (childW 11)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 6) (pool := [6124988951712235520, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted11 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject12 (h : RunD dom_63 goalM 8 (childW 12)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [9799982325021313024, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted12 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject13 (h : RunD dom_63 goalM 8 (childW 13)) : False := by
  exact cutRun (d := 6845575888801652480) (b := 6) (pool := [720586935663331840, 5476460711041321984, 5764695485306654720, 6845471435196989440, 6845575887207792640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted13 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject14 (h : RunD dom_63 goalM 8 (childW 14)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject15 (h : RunD dom_63 goalM 8 (childW 15)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249790989299875840, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted15 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject16 (h : RunD dom_63 goalM 8 (childW 16)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted16 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject17 (h : RunD dom_63 goalM 8 (childW 17)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977903424471040, 12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted17 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject18 (h : RunD dom_63 goalM 8 (childW 18)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 13835269164735971328, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted18 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject19 (h : RunD dom_63 goalM 8 (childW 19)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject20 (h : RunD dom_63 goalM 8 (childW 20)) : False := by
  exact cutRun (d := 2459715994191571626) (b := 6) (pool := [150117696964744, 2315026818062655648, 2450145114836740608, 2459528347070365696, 2459715993618874368])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted19 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject21 (h : RunD dom_63 goalM 8 (childW 21)) : False := by
  exact cutRun (d := 3674993375305596672) (b := 6) (pool := [3422604288, 2449995583537064448, 3458817294405267456, 3674937300212514816, 3674993371027341312])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted20 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject22 (h : RunD dom_63 goalM 8 (childW 22)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject23 (h : RunD dom_63 goalM 8 (childW 23)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject24 (h : RunD dom_63 goalM 8 (childW 24)) : False := by
  exact cutRun (d := 723578337436019370) (b := 6) (pool := [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted21 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject25 (h : RunD dom_63 goalM 8 (childW 25)) : False := by
  exact cutRun (d := 1080880407521591040) (b := 6) (pool := [4026593280, 720586938347727360, 864704326017272832, 1080863914847109120, 1080880403243335680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted22 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject26 (h : RunD dom_63 goalM 8 (childW 26)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject27 (h : RunD dom_63 goalM 8 (childW 27)) : False := by
  exact cutRun (d := 14757395258967641292) (b := 6) (pool := [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted8 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject28 (h : RunD dom_63 goalM 8 (childW 28)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject29 (h : RunD dom_63 goalM 8 (childW 29)) : False := by
  exact cutRun (d := 18374966859414961920) (b := 7) (pool := [12249977906276641280, 14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject30 (h : RunD dom_63 goalM 8 (childW 30)) : False := by
  exact cutRun (d := 57421774858276044) (b := 6) (pool := [3422604288, 38281183238850696, 54044023396024512, 57420898684895232, 57421771422302208])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted23 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject31 (h : RunD dom_63 goalM 8 (childW 31)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject32 (h : RunD dom_63 goalM 8 (childW 32)) : False := by
  exact cutRun (d := 14757395258967641292) (b := 6) (pool := [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted8 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject33 (h : RunD dom_63 goalM 8 (childW 33)) : False := by
  exact cutRun (d := 14754017507706719424) (b := 6) (pool := [9836011671804479616, 13889313184910721216, 14699973487531969536, 14753792382700879872, 14754017504271532032])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted24 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject34 (h : RunD dom_63 goalM 8 (childW 34)) : False := by
  exact cutRun (d := 280379743338240) (b := 6) (pool := [4278190080, 186919828892160, 224303794670592, 263886817259520, 280375465082880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted25 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject35 (h : RunD dom_63 goalM 8 (childW 35)) : False := by
  exact cutRun (d := 18446462598732840960) (b := 5) (pool := [12297641732488560640, 14757170078986272768, 17361376563513262080, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted26 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject36 (h : RunD dom_63 goalM 8 (childW 36)) : False := by
  exact cutRun (d := 12297791853048793224) (b := 6) (pool := [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted27 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject37 (h : RunD dom_63 goalM 8 (childW 37)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted2 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject38 (h : RunD dom_63 goalM 8 (childW 38)) : False := by
  exact cutRun (d := 18446462598732840960) (b := 5) (pool := [12297641732488560640, 14757170078986272768, 17361376563513262080, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted26 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject39 (h : RunD dom_63 goalM 8 (childW 39)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject40 (h : RunD dom_63 goalM 8 (childW 40)) : False := by
  exact cutRun (d := 14757395258967641292) (b := 6) (pool := [9838263505978427528, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted8 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject41 (h : RunD dom_63 goalM 8 (childW 41)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject42 (h : RunD dom_63 goalM 8 (childW 42)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject43 (h : RunD dom_63 goalM 8 (childW 43)) : False := by
  exact cutRun (d := 18374966855136706560) (b := 5) (pool := [12249977903424471040, 14699973484109365248, 17294086451893370880, 18374686479671623680])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

theorem childImpossible (i : Nat) (hi : i < 44) (h : RunD dom_63 goalM 8 (childW i)) : False := by
  interval_cases i
  · exact cutReject0 h
  · exact cutReject1 h
  · exact cutReject2 h
  · exact cutReject3 h
  · exact cutReject4 h
  · exact cutReject5 h
  · exact cutReject6 h
  · exact cutReject7 h
  · exact cutReject8 h
  · exact cutReject9 h
  · exact cutReject10 h
  · exact cutReject11 h
  · exact cutReject12 h
  · exact cutReject13 h
  · exact cutReject14 h
  · exact cutReject15 h
  · exact cutReject16 h
  · exact cutReject17 h
  · exact cutReject18 h
  · exact cutReject19 h
  · exact cutReject20 h
  · exact cutReject21 h
  · exact cutReject22 h
  · exact cutReject23 h
  · exact cutReject24 h
  · exact cutReject25 h
  · exact cutReject26 h
  · exact cutReject27 h
  · exact cutReject28 h
  · exact cutReject29 h
  · exact cutReject30 h
  · exact cutReject31 h
  · exact cutReject32 h
  · exact cutReject33 h
  · exact cutReject34 h
  · exact cutReject35 h
  · exact cutReject36 h
  · exact cutReject37 h
  · exact cutReject38 h
  · exact cutReject39 h
  · exact cutReject40 h
  · exact cutReject41 h
  · exact cutReject42 h
  · exact cutReject43 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootBoundary : nextD_cov dom_63 maskG 8 (10-rootG.length) rootG (fun ds => outsideChildren (ds.map Prod.fst)) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_63 goalM 9 xsM) : False := by
  have hpairs : pairsG.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 && !goalM.testBit p.1 && goalM.testBit p.2) = true := by decide +kernel
  have hr1 : ∀ r ∈ pairsG.map Prod.fst, dom_63.testBit r = true := by
    intro r hr; obtain ⟨p, hh, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hpairs p hh; simp only [Bool.and_eq_true] at h'; exact h'.1.1.1
  have hr2 : ∀ r ∈ pairsG.map Prod.snd, dom_63.testBit r = true := by
    intro r hr; obtain ⟨p, hh, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hpairs p hh; simp only [Bool.and_eq_true] at h'; exact h'.1.1.2
  have hF (ws : List Nat) (hz : RunD dom_63 goalM 8 ws) : (coversP pairsG 8 ws && outsideChildren ws) = true := by
    rw [coversP_ok (T := goal_63) (by decide +kernel) pairsG hpairs hz, Bool.true_and]
    simp only [outsideChildren, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi
    intro hp
    exact childImpossible i hi (Run.perm (List.isPerm_iff.1 hp) hz)
  have hn := nextD_complete h 8 rfl _ (List.Perm.refl _) _ hF
  have hb := rootBoundary
  rw [← root_eq, ← mp_eq, List.length_map, nextD_cov_eq] at hb
  delta decorate at hb
  rw [nextD_decor_eq (by decide +kernel) pairsG hr1 hr2] at hb
  simp only [coversD_eq, List.map_map, Function.comp_def, List.map_id_fun', id_eq] at hb
  exact Bool.noConfusion (hb.symm.trans hn)

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  by_cases h9 : s = 9
  · subst s; exact nineImpossible h
  have hs8 : s ≤ 8 := by omega
  have hy := explore_complete (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) s xsM h
  rw [root_eq, mp_eq] at hy
  change explore dom_63 maskG goalM s rootG = true at hy
  interval_cases s <;> simp only [root5, root6, root7, root8] at hy <;> exact Bool.noConfusion hy
theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

def target78241 (x : Fin 6 → Bool) : Bool :=
  (16908950243825975296 : ℕ).testBit (tableIndex x)

def witness78241 : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 11]⟩], 15⟩

theorem upper78241 : HasCircuitSize 6 target78241 10 :=
  ⟨witness78241, by simp [witness78241, FanInTwo], by decide, by decide +kernel⟩

theorem ht6 : ∀ r : Fin 64, goal_63.testBit r.val = target78241 (pt6 r.val) := by decide +kernel
theorem lower : ∀ t : ℕ, HasCircuitSize 6 target78241 t → 10 ≤ t :=
  lower_to_circuit6 target78241 goal_63 10 ht6 (by unfold IsConst; decide) noCircuit

end PEqualNP.Outside.V_meta_78241__k10_aux

theorem PEqualNP.Outside.V_meta_78241__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908950243825975296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908950243825975296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78241__k10_aux.upper78241, PEqualNP.Outside.V_meta_78241__k10_aux.lower⟩
