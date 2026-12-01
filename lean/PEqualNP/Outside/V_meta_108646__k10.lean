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

namespace PEqualNP.Outside.V_meta_108646__k10.Helpers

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
  let x := (((w % 170141183460469231731687303715884105727) ^^^ seed) * 0x9e3779b97f4a7c15f39cc0605cedc835) &&& 0xffffffffffffffffffffffffffffffff
  let y := ((x ^^^ (x >>> 61)) * 0xc2b2ae3d27d4eb4f165667b19e3779f9) &&& 0xffffffffffffffffffffffffffffffff
  y >>> 96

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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

theorem lower_of_full {d goal L : Nat} {roots : List Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (h0 : isConstB d goal = false)
    (hnd : (roots.map (· &&& d)).Nodup)
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(goal &&& d).testBit p.1 && (goal &&& d).testBit p.2) = true)
    (hprop : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) → unorientedCov pairs zs = false)
    (hfull : ∀ s, s < L → RunD d (goal &&& d) s (roots.map (· &&& d)) → False) :
    Lower d roots goal L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hprop zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem noRunFull_gen {dm T : Nat} {pairs : List (Nat × Nat)} {r1s r2s : List Nat} {mp : Nat}
    {SD : Nat → Nat → List (Nat × Nat × Nat)} {S : Nat → Nat → List Nat} {N : Nat → Nat}
    {htAt idxH : Nat → Nat → Nat} {ori : List Nat → List Nat} {seed : Nat} {pool : List Nat}
    {cutHitH : Nat → Nat → List Nat → Bool} {cap lo k : Nat} {xs : List Nat}
    {idx : Nat → List Nat → Nat} {R : Nat → Bool}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hR : ∀ s, R s = (scr dm (T &&& dm) s pool xs || cutHitH s (hk seed (ori xs)) (ori xs) || found S N idx s (ori xs)))
    (hroot : span R k lo = true) (hlen : xs.length = lo + 1) (hk' : cap + 1 ≤ lo + k) :
    ∀ s, s ≤ cap → RunD dm (T &&& dm) s xs → False := by
  intro s hs h
  have hmin : lo ≤ s := by have hl := run_len h; omega
  have hrr := span_ok hroot s hmin (by omega)
  rw [hR, scr_no pool h, Bool.false_or, Bool.or_eq_true] at hrr
  rcases hrr with hcut' | hf
  · exact hcut hcut' (hr h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all hd hr1_eq hr2_eq hmp_eq hSD hpairs hr hcut hc s hs _ hf.1 (Run.perm hf.2 (hr h))

def goal_all : Nat := 0xfffffffefffefffcfffffff0fff00000fffffffefffefffcfffffff0fff00000

def dom_x00_20_L7 : Nat := 0x5050505050505050505050505050505
def goal_x00_20_L7 : Nat := goal_all
def roots_x00_20_L7 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x00_20_L7
def pairsG : List (Nat × Nat) := [(2, 66), (8, 24), (8, 40), (8, 72), (10, 26), (10, 42), (10, 74), (16, 24), (16, 48), (18, 26), (18, 50), (18, 82), (32, 40), (32, 48), (34, 42), (34, 50), (34, 98), (64, 66), (64, 72), (80, 82), (80, 88), (80, 112), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 8, 8, 8, 10, 10, 10, 16, 16, 18, 18, 18, 32, 32, 34, 34, 34, 64, 64, 80, 80, 80, 96, 96, 96]
def r2sG : List Nat := [66, 24, 40, 72, 26, 42, 74, 24, 48, 26, 50, 82, 40, 48, 42, 50, 98, 66, 72, 82, 88, 112, 98, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x00_20_L7.map (· &&& dom_x00_20_L7)
def goalM : Nat := goal_x00_20_L7 &&& dom_x00_20_L7
def NN : Nat → Nat
  | 2 => 5
  | 3 => 17
  | 4 => 48
  | 5 => 33
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xda54c78ab73b1bd1a4dd8b6d131a529612752ab6
  | 3, 0 => 0xfb6f4205f1a7e0ecf054a21fe5e63e17e2abff87b9877dc0b880e66cabb2e955a12aeeb19b3cfda477d8cefd6500fe172549b75f1e33b1ee19efb07e130098480792201a
  | 4, 0 => 0xfd666824fb6cd3cff2334e7ee7488584de937b8fdaa1f83bd2df2c06ce07360dc1deb5bdc1714f37bdf796fcb880e66cb788d40bafd7c87da9364f6f9a6d8a4e90c218a78d64ef0d8c925e7189525f22853bd4ba82d2fdf87fb518587f09b0237cc92ebf7a6fb3da72ef0c776954dbb86913868462774be758a1b57b570b8533555044374fd5e6d14c77a1d2469468242ff876752ec3d4c72a19ef6d2875f66a25090fd624c55ccf1f5cd85f1e33b1ee1bd70fc81956e4a1119d2a3b0d34068c
  | 5, 0 => 0xfd666824f625bceef35afb54f238cd1aed6a00c5ea7aad43e8a525bce08b168dd6fd6f47d2263c2bbc98eb49b9e2258a9e3eab7499f0ad8096cf44e87fb518586a176d9760f8ed785e3c66594d13b4f4497b23f12ff876752a471b7e238d323d21ed35b31e9f046d1a37d6181989eb951945ba911517b42a0fdbf91e0c5588ce0921ea9f
  | 6, 0 => 0x2ff87675
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008080000080800000808000100010001000100010001000100010008080808080808080808080808080808050005000500050005000500050005008000800080008000800080008000800014140000141400001414000014140000000282828280000000028282828000000000000000505050505050505
  | 0, 1 => 0xa0000000a0000000a0000000a00000101010101010101014141414141414160202020202020202020202020202024040404040404040404040400000000808080808080808080800000808000101010101010101010001000100010020202020202020200000000000000004040404000000000404040400000000
  | 0, 2 => 0xa080a080a080a080a000a000a000a0141014101410141010101010101010128202820282028200000000000000005040504040404040504050404040404a0808080a0808080a0808080a08080940014001400140014001400140014028002800280028000000000000000005000500000000000500050000000000
  | 0, 3 => 0xa0a08080a0a08080a0a08080a0a080941410101414101014140000141400028282020202020202828202020202025050000050500000505000005050000a0a00000a0a0000000000000000000141400001400000014140000140000028280000000000002828000000000005040504050405040504050405040504
  | 0, 4 => 0xa0a0a0a000000000a0a0a0a0000000141414140000000000000000000000028282820282828202828000028280005050500050505000505050005050500a0a0a000a0a0a000a0a00000a0a000141414001414000014141400141400028282800280028002828280028002805050500000000000505050000000000
  | 0, 5 => 0xa0a0a0a0a0a0a0a000000000000000141414141414000014141414141400028282828282028202828282800000005050505050005000505050505000500a0a0a0a0a000a000a0a0a0a0000000141414141400000014141414140000028282828202020202828282820202025050505040404040505050500000000
  | 0, 6 => 0x141414141414141414141414000000028282828282828282828000028280005050505050505050505000000000000a0a0a0a0a0a0a0a0a000a000a000a0141414141414141414001400000000028282828282828282800000028000005050505050505050404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2b7173b6548e79573b5c5ce78d73
  | 3, 0, 0 => 0x9e34894ce77154bea90d4da77174adc48949dc55249e55524be87924d6771749dc5d14bec88d4bee84d4be77174b5c5524be871749dc5d54
  | 3, 0, 1 => 0xbe77974
  | 4, 0, 0 => 0xbe785c356f9dc48a5be7717256f9da48d5be7712356fb1c40d5bea712356f9e248d5be7715496fa1c48d5d277123540be77174c67712356771548d5be77122d6f9de48d5
  | 4, 0, 1 => 0xbe78d2356f9dc5d25bee652356f9dc4d25be77120d709dc4895be7718496f9dc5cd5be771449759dc4895be9712216f81c48d59dc615497699c48d5beb71235677124495
  | 4, 0, 2 => 0xbe7712256f9dc5925be8712256f9dd7125be7712316f9de4895d676d2356f9dc48e5da771225739dc44d5be77d21d409dc5524cef9dc61729dc48d5be790f356f9dc6065
  | 5, 0, 0 => 0xdaf9dc48d6be7712349602f9d23425be7712345602f9dc48d50277123405be77dc48d6c2f9dc48d6be77123486be791c48d6d6f9dc48d6be99dc48d6be771b48d6bec9dc48d6be77123426be77123446
  | 5, 0, 1 => 0xbe771244d6bee9dc48d6be771240d6be77123cd6be7712347602f9dc4855be771848d6cef9dc48d6be799c48d6be771948d6be77123466be7712341602f9dc3445be7712340602f9dc612502f7123415
  | 5, 0, 2 => 0x2f9dc4895
  | 6, 0, 0 => 0x2f9dc48d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70000001c3fc631dffff8100e700f1fc1fc7c1ffe01ffff
  | 0, 1 => 0x7fffc039ce201c00000070000001c000000001c000
  | 0, 2 => 0x3f00739c400000001ce7100e73880001f8000000000000
  | 0, 3 => 0x1ce7f88e03e00039ce2380f801c0000000000000000001ce7f
  | 0, 4 => 0xe0f8007000000701f00380ffe1c07c00e03e000000fc000000
  | 0, 5 => 0xff00007e7fe0383e001c1f07ee0f800707c00383fce3c1f000
  | 0, 6 => 0x7ffc003fc1f01fe0000ff003f7f80003fc0001ffce71
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4470800109c368631d6bad0125c600b1d41b43c15b600f7b6
  | 0, 1 => 0x8014912fffdc979ce24bcc6125c72892d29c496108241c420
  | 0, 2 => 0x6fad7fb7f39e5be1092cbde752de779a514bf9280090805024
  | 0, 3 => 0xbdf7f9deebf4ed7dee338af929c04004c29e4a414a00dfdeff
  | 0, 4 => 0xf0fa927840003ff5fb7bcfffede57ed6e3fedb69effda0f524
  | 0, 5 => 0xff8424fe7fedbfffadbf5f7fefafab67c7dedbd7feebebfd65
  | 0, 6 => 0x7fff5b7ff5fb7ffad49ffad7fffd61b7fe15b7ffce79
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x00_20_L7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x00_20_L7 goalM u ys) : RunD dom_x00_20_L7 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x00_20_L7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 5 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 5 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 5 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 17 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 z4_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_x00_20_L7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 6 → RunD dom_x00_20_L7 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x00_20_L7 roots_x00_20_L7 goal_x00_20_L7 7 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x00_20_L7

theorem low_x00_20_L7 : Lower dom_x00_20_L7 roots_x00_20_L7 goal_x00_20_L7 7 := S_x00_20_L7.noCircuit

def dom_x01_20_L8 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_x01_20_L8 : Nat := goal_all
def roots_x01_20_L8 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_20_L8
def pairsG : List (Nat × Nat) := [(3, 67), (9, 25), (9, 41), (9, 73), (11, 27), (11, 43), (11, 75), (17, 25), (17, 49), (17, 81), (19, 27), (19, 51), (19, 83), (33, 41), (33, 49), (33, 97), (35, 43), (35, 51), (35, 99), (65, 67), (65, 73), (65, 81), (65, 97)]
def r1sG : List Nat := [3, 9, 9, 9, 11, 11, 11, 17, 17, 17, 19, 19, 19, 33, 33, 33, 35, 35, 35, 65, 65, 65, 65]
def r2sG : List Nat := [67, 25, 41, 73, 27, 43, 75, 25, 49, 81, 27, 51, 83, 41, 49, 97, 43, 51, 99, 67, 73, 81, 97]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_20_L8.map (· &&& dom_x01_20_L8)
def goalM : Nat := goal_x01_20_L8 &&& dom_x01_20_L8
def NN : Nat → Nat
  | 2 => 42
  | 3 => 317
  | 4 => 657
  | 5 => 449
  | 6 => 35
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfaef2f75f2df8dcdeed46b69e96d0d4ae7a01680e7927ee0e11ad830de4ffbebdb6f403ad9289eecc9acdef2c00652d7bd72dbd1b10ff747a6e41154a442e306a0a577619782a225966c1cee8dd52cef8b33bcd1894c9ee987da2402862e07f06555abad5c00771857e2fea151e45ec243d8ba233c174cae2fd2433f24814fa3216e5f1e21613b14206ca8da1821c03416364911136f0a061357d23a10a9b0110a3abe9c016e1207
  | 3, 0 => 0x391705253912f7ff34759797342377e5335a86793279b61a3084fba9305b19fd3035cb352fd2433f2efec4aa2e9aff502e9182f62d82fa3b2c38734c2b7cc10229f1ca4e297743c628e599d32833590a27faf32525c1578c24b7f2bb23b7950e232f350221b6911521b62f841f8651dd1f6c6d571f31aa081f2c22091df989a31dac73831bf3b26e1acf0cef1aa3de9219defa1617bd3855159a15361507fc5114f3f411142606dc135d615912645b7611d3df8210402da80e1da84d0dbdaf320daf24fb0d982d7d0d4419b10d3f3d520d02bdc10c63f1d30b1a5e0506b7e65705df44dc04f27dc504ad113202dcfd370141e47400d3f40f00cc3fa700773220
  | 3, 1 => 0x660ea0bb659e7663658be87964c99a94643753ac642a27df6411f38b63e73a3f63dfafd16348326a62fe2d8462fb014b62c10c34625173cc6025be925ebdcb585e2afcd15dfd76125d99af355c66453f5c24e94f5c0077185acecd9a59e893ed592e9e905888f78157f73140575b15425701dfdf569af6f4562f5886553d9455521f866e51f7a9ee507824b64f2143394e6f3e2b4e6cd0de4e36b68d4e05ba724e04a1ca4c72a68d4bc85b9f4b8bdc0e4a89505249e041cd482d4b1b47ec4e9545192fd7448eeb0d43aac0fc436841e74347dcca42ca4b1141ba9fdd419a67683fee41533e8c82fd3d80b25e3b5e57a13b3ef7973a2e3a72395ba345391dc69b
  | 3, 2 => 0xa33f9980a119d437a0a57761a05e47459ffbf8569fe9a58e9eae44489e3c2ff89df5f9a29cd0bc5a9cb41b1e9c72bf2e9c0cc31f9c00d7f39baca3949ba329a49b8b45849b4a97279aae079c9820befa9782a225976f62b795556748951ac05a943d05f1937bf8f1900d64098fad33b08ed330698c2c8d678b6ff6308b0fd3488ab49dd7898f6eb1884a218d883930b384a6376c83a877f783a24e24825d8c5f8008d7047f9cdf3b7f6524677f1ed83c7eac19b67d97b9db7c7275c17a18f24978baf210787996207651aeb375007f587200e33971f9fef070d110956f5dbcf36f2189b46f19889e6cc3b3426a84eed468d699ce6738048b66eb89eb66e9945d
  | 3, 3 => 0xcf568830cf289e3cced75e15cd8af713cd3fec05ccebe6f2cc9c6764cc0c34d5cac2a9efca0d701bc8602f92c7028ca8c6992e1ac579737cc56720b4c50872a4c4a14f57c44ef2d3c36918f2c2319644c163f022c0861138bfd25dfebf5a7dbcbde51c54bddfb76cbda3c064bd72dbd1bd131bfbbd05845bbb6f2c29ba4aa673ba2f4ee8b9ad8eecb8cbac60b8709119b84c766eb66eee8cb63fb8b6b63e74ddb6239730b6170103b5d05237b47df51eb456ddbbb3b2c38ab1a11475b175692bb16f6d2bb0d8315bb0577e23b03218fdadb8c34aada2a6ebad9d7422abc31b57abba1dbbaaaffc3ba90abf7ba8319121a7bca517a7ab230fa6dfc6e3a66e3efb
  | 3, 4 => 0xffd6d97affd11de0fef2d150fea931c3fe168c65fd159f94fce45ac9fcbf9fb0fb74b18cfb3f3159f9c0521ef955a1f7f8b34f80f7d5027af721787bf5ff0f24f3e86521f2ccea8ff2bd672bf21626e0f17e3faaef8072d3eee09c70ed78c678ed6c66bded6951bfec4504b6ea633986ea433c08e9c6bbf6e90ba121e8a90650e6e676ade687e120e5014c57e3cff118e3b1f983e2eddaebe28dc96be1dbcd53e11e805de10e16d8de9c7f3fde4ffbebde2e77d2ddb89cf3dd6ba54ddce11f29dbcc80addb9f726bdb5678e9d9303eb0d8b8f817d843bec1d7ab61e2d4b1a431d2b211a8d2946587d1f716efd0e76bbbcfad7afa
  | 4, 0 => 0x15e2650215bf135a157616061573693915711ada152069f21507fc5113b63d8f134c5a59131350bb121018e111dd3280118e15b0115456f81120ab5310c507d2108ad0211047c4d10fa13fed0f25ae200ecea8c00e5ca5330e2f210c0df8dfd90dafc6b60d4419b10d438bf40ce0dac40bb3f5b80b1a5e050adaa18b0a603e8109bb283108d5244f08ad47cf08437a5c083821490833746b07ee6cd507ecbb9507db08fe079139930761c7820758d3ae0723c937066a0c0505ebe416053f505b05355c0d053500880524dc0c05226ebf050296d904f3d93503d634b00328446e031d29ff02fc22e601f43c0601b38e3001548a7601378cd3004fcef60040cf03
  | 4, 1 => 0x2bef86dc2bc9c6532bb04df72b85bcc02b79eee92b3892f92ab36dfd2a7f7526292dcbca28be654b28b6811a286c8b99281ccc9f2808a28927ba9d26274a2f1e27320d4e26b915ad26a8e4bd2682c09f261e731725db1c2025d6244a24cf578e24a21ac424961c53246d089f244319a6239349012333d23222a5bd53223c6d8c211c976e20943522208b8736207fd09f201439ed1ffc55cd1fb204551facc2841f3129db1ef8ac2a1e1241aa1e00b9931cc43e9c1c7f37061c013f451bf3b26e1bf041121b4eca4e1a9cd82019b3cb6519913ee1194fe2f1190711ad18db476218c59e2717e9bac1175ebcab172801c31727fb8416db5c7316d88901168db9aa
  | 4, 2 => 0x44625e6f43a4f4a4439197a8438fbcd04381629643503bb84347dcca4320e6ac42710ace4236b8bd41c5712941a9ca2f4128544b40eac924408c61be404fc3bc3fa4f4b23f88a02f3f8138763f35fc523e035d243dc9439a3dbe95fb3d80b25e3b5e57a13b4e7f0e3ab73b013a88114c3a66ee7b3a52e63b3a1352d639ca3a853984f9063965fcbc39228d2c386e06c63694d7a0360d94a4358e67c035109ad034fcedcf34a3294633b3697c32a30bdb3279fba43279b61a3261afeb3177734c317516c3307811713039c87e30342ba0300aea602ff86c8e2fddb9a72f210c842f0f9b6b2f00cd772e8412432e33b4fc2df623a72d6a36bb2c49e5652c2db560
  | 4, 3 => 0x57ef5f6b57df2b1157d9013e575b1542571b636056a909dd5667ffa756641f42563e524355b743a4559d5acb5594bd5f557bdc7f54c7ec0654414cd953e024d5534cdf47530abf56529e6a3f528bc44b5289590b526241755235cf80521e4e74519fa51d515ec3c2505cc2cb502773e0501b63bc4fbff4684f34f2684ed65cdb4e7f6a3d4dbc57b04da2b87f4d511e434d4bc1694d17d7844cf734974cccbe424c50b3f74beff2e44b9b02914b557a484b52e2b74b4172084a8861cd4a7384d34a59574049ea83c549e041cd497982ed48f21fee480e56e847da293b477bccb14756120f46d09ea64683e98a4662d191464774e64636e6ec4588ce4a4582789b
  | 4, 4 => 0x6f814a416f6b44926eebca306e818adb6e72fb456e62c4a06e5514816d22e5216cf3aea76bd31a0f6ba162946b5786f66b3392ff69a4f21169738d29694e6f0f6870b43e682b070c67efaf6266ac1b8f6683492c660ea0bb6546ccbf64984194642a27df6411f38b63ddc7a563bf963463254b7762c10c34626ca35e6187fec861522f726143ec3b610501776101cb3b603ca2495ff7216b5ff6b38b5fe469a15fd061615f5c979d5f2dc0cf5f02742c5e7cb8c55e75f74f5e2afcd15d6e43a35cb4cf0a5ca4708d5c8cbfd35c80d4a75c66453f5bdd4d005bd0564a5b3283175abcc8fe5a76f9ef5a7428945a193ce758d677365838503a5820870158024c54
  | 4, 5 => 0x897791f2893ea1fb87f60f6587e20725871419f086a6862b8680006785586a5e85214c0b84cf8d2d84c7e872848e313d848812188447e9c384422e29841f195d83f589e682fd27318272a1d5826649d081d95a05816a6d1381556b1280ecee6580322cc58000e5487ff0d0d57f4786177eb708507e8f209b7e8d26247e31c6f97de7e9ab7dc8e9687dc10f9c7d679fc57d58bf057d56780c7c9f31d57c6ba1657c4612c37c05c1307be29a9e7b12388579e71e7879a4707878baf21077c035b1768cd9b27592956c7508ea7c74f0570174ef57757432c03e73f1831c73bc70b873b00c0c7395a8b77365453470ec3d1c70eace3870a97248703ec2fc703d5714
  | 4, 6 => 0xa548497da50356b0a4e70613a4c5013da3df3566a38a1e7ba35ab53ca328c73da323de49a268c6d9a23fdbb4a14329f8a0c1d0aba073c62e9fe9a58e9cd0bc5a9cb41b1e9c4c7d619beaef239b7bd9f99ac831d59a8673ca99c877fc99b03b64997b82ce990611aa98916b3497ce71a297a0b6be974f50ee97274772969cf111967d63a79668495e963e3f7d95f916b39509219494e415b393e7c5539255104c9243123a919b93229193365c90fd6f7390d5021c90462fed903611e48fdd05f28f8b6e4e8f1729888e1850d38de43c498dc84c7e8dc1b9578c936fcd8c7f678d8c6bb6028c02638e8bb17a588b20fbe08b1697bf8ab49dd78a90cc668a6f08d2
  | 4, 7 => 0xc0a00022bf5f414fbef2c794be9ede99be79ef22be36274fbd840848bd1e31e4bd167d7cbcd7d0c8bc91ca2abab6e69ebab45972ba93c069ba5f4bebb9f14802b9e5c988b8e6a7e0b8daeb1bb7896f2eb6f13143b5d02f9fb4f0cae2b4cc2a46b40f84bab3c6ead1b3b2c38ab3a86be9b344bca1b2b10cd0b2594b53b18e753ab13c4a3cb111b31eaf71183aaf194cf9aeee472aaed98acbae97bf0bade94e73ade7e32dad9d386aad92e940ad1f32d0acc92418ac051839abdf05b5ab965885ab21b191aa36c031a973050ca9290304a88f428ba833dd8ba8251723a7d3f011a7c13eb1a7be101ba7a0454ba6e73b6aa633d1b9a5f77b3ea5db44b2a5607dd1
  | 4, 8 => 0xde07124cddea7110dd9faed9dc73801ddb8268d4db5678e9da50a7d2da0ba03cd919c3d3d86bcd65d769ae79d6f29170d6cdc2e5d6b3f8bcd6abc53cd6a53506d6220b38d573f0c5d4b3baa4d3ea1400d38ede96d2fc664cd26c6245d23f178dd184aad0d1740769cef0161ccd3fec05cd15f78bccd6a701ccc9d8a1ccc65a70cc6eb03bcc63e0fccc606f46cbeaf3c9cba2e53fcb9e3fafcb770a95cb6df9cacb60545bcb14659ecade00b2cad36ffcca50ae36c9d738e9c942fc82c679788cc65f4190c646bad5c5fe3e64c5de140dc5bd396fc4edae5ec4d3462ec4941201c3fe20e7c3174f8ac30f8d5cc26d4c26c1c1e128c1b82af7c124c9a1c1208b8c
  | 4, 9 => 0xf84811d3f833625cf81993d5f7ae7318f5f96d85f5d02cc3f54220def4e9197cf4db0380f47f786cf4770493f46d9142f436503ff3bddef5f39d014cf2b8c8fdf243d596f12d982ef06674a1f0070f03eed8ce8ced47aa17ed0d0584ebd6dbd2eb3ab495eb0d1ab1eaf56a49eaf12748ea6515a0e9cd3810e934f6e2e92c4f8be6eb6916e6e676ade687e120e5d37edce59f8f35e52fd7a8e4fe8579e496cedbe48ebeb4e46c169ae44530fae42676d5e3f4ab2fe34aaa37e31d50ece2ee112de2e22592e1dd740de1b74c5ce155e5e3e125c4bfe11ffb80e0e951abe0d674a0e0a3a433e0914876e0322689e031d498dfdea1e9df4e08ffdf11896ede95dada
  | 4, 10 => 0xff897f56ff5e9db2ff40254dfe8a0292fe71b48afdd50909fd7b6dbbfd0a540cfcf85104fcc5679ffc78d703fc109fcffa605eddfa0c8bfff9cff460f90bda83f8b34f80
  | 5, 0 => 0x1bb27fcb1a9bf59c1a4d4f6a1a05bc7e19cc836c19913ee117c9d1fe17a363da16e43d7916d88901168c8a581680b19416409d2315c566cb155f07651437c0b61376629f12305ecb10daabb410c507d21093de4c105019720f86631c0f707f510f25ae200efd1aae0eedee1b0ed902370e08d7230d4419b10cb68b100c9b3f680c50bad00c4a5b400bc16ebc0b9d06d40b7338cf0aa4ac8f0aa23b8e0a603e81096b76bb090cec21082c768d07ecbb95076e377a06f38f6106d5d86706b4d80d05ebe41605b001c0053d941304b9ecf40471f59104707b98046f8bb9042f1fa804015f4a0383f13f0291b2bb025a8a7001d974c4018c59a801548a760024f166
  | 5, 1 => 0x3a66ee7b3a52e63b39dcf8f23984f9063949a0dd38ec517837822515373e91d7369b53e0360879aa35cd9498356ca63135109ad0341d3da633e0821132a30bdb328c59623261afeb31c7d66630cf8f8e30ca863e30bd53c8309cbc593039c87e301d72572fe9ff6a2f7fdd3e2f50a2b32e9fab122e6439902e2665bb2dfbf10f2df623a72d4d5eff2d0d31c42c3253332b47009a2abb0f3929f652d729edf6be285b1510285b12fb285045af282c7d19277b162526e60f1326b3f29826b0ebfd25ff32f624a3019122eca01222a5bd5322580fbe21d7c92d213ea53f20505e151f2ee68a1e1241aa1dff10f51d38e70d1d0d65421cc43e9c1c7f37061c68c569
  | 5, 2 => 0x5b1d3c025b1cd5855abcc8fe5a5bdff959d97c2a58e1595f58bec53258a152ff5820870157dc8312576a156556dd728e569cfcea5594bd5f5531315d546e8d95544e378a5443f8f75425578d52ccb4fd528bc44b52331b5f51ff9c825189025d51484f8851376ab950d45d934f3876204e4849324dfb4bf94dd890364db40ccb4d511e434cff64414c3cc8d14aa4be654a3ced0f4a2e49b849a20bd0490e5dcb486203d94730b8fd467b89984661c89f45cd3ab244ac61b044040555439197a8435fabbd42b83df5428f08e4428ae06841de29304174e3453fcaca903dbe95fb3d89b1e03d8416713d0cc02c3c6297523c1f857d3c0a057e3b42e1f13ad50830
  | 5, 3 => 0x7b893c2d7b60c3c17a87966279ec08bb79271e6f78be88c578baf210782f872476fe974776b4e5df75ea35fa7592956c74ef57757432c03e72f93dab715b67dc7156359770eace387096afcd6fb8496a6fabc4de6f982b0d6f66ea176f39e6946ecb2f3b6e30631f6dfe347c6d1f03486cf3aea76cbe07746bf904be6ba162946b5786f66b4a6bc66b091a4a6a9c862c68dd26e368bcc3ce68b90baa687fd8d667f1e81d67cffcf8675ba45666af18a565d9578365c93f46655d1962647bc6d0641bab42635487b562f4f83362ef2663627c9ac46176d2ec5fe20e4d5e76dc925ddf3a5c5d9cd94b5cdccc725c94f0765c66453f5c18cf065bc981ee5b63a1b9
  | 5, 4 => 0xac88614baae0f34daad38ebbaa26da9ca99d1715a901e411a8a0dd0ba7eb00e3a6d3dc6ba69b0ee7a5d27340a54cc66ca4ea1224a36348c7a31ea293a2358671a1fdae7fa1720035a14329f8a111452aa000799b9eb601fd9c7c126d9c696e619c5acb0a9b8a3c759b766f259a14c7279888443997bd6aa297a0b6be96bad92f9693910796449f62958c2d0f940aaa8290eecca78ff8e4688fdd05f28f8b6e4e8d5d58558d4d781e8c1523888a9bb0a88a90cc6688c7d5328864291a87f60f6587ed231485b2152d8556139584cf8d2d84cdb2c183f589e683103de582e2c4d380bbe6d080322cc57fe223ba7fd95b1f7f4786177eff3ef97bf1d2a67b9d446d
  | 5, 5 => 0xd2901595d2886268d271043dd2386d1ad1c52981d18e7d37d14ef0fad05e6e73cfa455c2cef0161ccddd9fa4cccae19ecc5046efcbd44103caca4192ca35434ac92c6557c92b1899c82daacac82bce78c7cef69cc797e081c5bd396fc4d601e6c48db831c41604fbc3a31183c33309fdc30d1c79c30086e1c1d3846cc149e14dc07ddc09bf276a26bea9a0cbbe36274fbdfdcc05bd476a54bd46c314bbdc55d1bbcf7f1abbb8886abb156669bab45972ba8ba2e2b9fc7e4ab9f14802b946b77db795da10b77b2204b6e06acfb62300feb60ef9c0b55f1de2b5217985b451d494b2608c02b221242ab0a595dcb03ad69caecf31b6aec171c8ae1667f9ad1f32d0
  | 5, 6 => 0xff6a9266ff0fe4defd7b6dbbfc535beefc4bbc5bfb4e219bfae18ff8fad2e2effa0c8bfff7b5fb86f6bc973bf6a9e5dbf65a9293f5eb9a33f58fca19f540458bf4770493f436503ff40f921bf2df4821f07fd866efa22012ed52c447ec4405a1ec1a4eb6ebd6dbd2eb5eae9eeb5d308eeaec7799ea08e7f6e9f3042be934f6e2e90e3f06e8865636e74a03d5e6c75c73e4a70629e451b9bee42676d5e1f0bc54e1b74c5ce172a628e159d0f7e0898a06dec432a3de703b07de32e766de2b3371de067619ddbc0a94dc813bf9dc5de5f5dbe95acddb680eb7db3d3b4cd98d3bd8d884856cd78294e7d777745ed70c202fd409e67fd3a602b1d3934d6fd2e5347f
  | 5, 7 => 0xffef3279
  | 6, 0 => 0xfad2e2efeb5d308ee9f3042be1f0bc54c149e14dbbdc55d1b946b77db6e06acfaa26da9c8556139584cf8d2d80322cc576fe974767cffcf866af18a55a5bdff958208701546e8d954a2e49b8467b8998439197a8435fabbd41de293032a30bdb285b15101f2ee68a1d0d654219cc836c168c8a5815c566cb105019720c4a5b4006b4d80d053d941304707b98
  | 7, 0 => 0x32a30bdb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000000000000000000a0a00000a0a00000000000000000000a000a000a000a0000000000000000008080808080808080000000000000000202020202020202000000000000000000a000a000a000a00000000000000000000a0a00000a0a000000000000000000000000a0a0a0a
  | 0, 1 => 0x80808080000000000000000000000002020202000000000a0a0a0a00000000202020200000000020202020000000000a000a00000000000a000a0000000000800080000000000080008000000000000a0a0000000000000a0a00000000000080800000000000008080000000000000000a0a0a0a0a0a0a0a
  | 0, 2 => 0xa0a0808000000000a0a080800000000a0a00000a0a00000a0a000000000000a0a0000000000000a0a000000000000a080a08000000000a080a0800000000a000a000a000a000a000a0000000000a000a00000000000a000a0000000000808080808080808080808080000000080808080000000008080808
  | 0, 3 => 0x80800000808000000000000000000002020000020200000a0a00000a0a0000202000002020000020200000202000000a0000000a0000000a0000000a000000800000008000000080000000800000000a0a0a0a0a0a0a0a0a0a0a0a00000000a0a0a0a000000000a0a0a0a00000000a0a0a0a0000000000000000
  | 0, 4 => 0xa0a0000000000000a0a000000000000a0800000a0800000a0800000a080000a000a000a0000000a000a000a000000a0000000a000a000a000a000a000000a0000000a0000000a0000000a00000080808080808000008080808080800008080000080808080808080808080000808000008080000080800000808
  | 0, 5 => 0x200020002000200020002000200020000a0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a00000000000000000000a0a00000a0a0a0a0a0a0a0a0a0a0000a0a00000a0a00000a0a00000a0a0000a0a00000a0a00000000000000000000a0a0000080800000a0a000008080000a0a000000000a0a0a0a00000000
  | 0, 6 => 0xa0000000a00000a0a00000a0a000000a0000000a0000000a0000000a000000808080008080800080808000808080080008080808080008000808080808008000800080008080808080808080800800080008000800080008000800080080008000800080000000000000000002000200020002000a000a000a000a
  | 0, 7 => 0xa000a000a000a0a0a0a0a0a0a0a0a00a000a000a000a000a000a000a000a00a000a000a000a000000000000000000a000a00080008000a000a0008000800a000a000000000a0a0a0a0000000000a000a00000000000a000a0000000000a0008000a0008000a0008000a000800a00000a0a0000000a00000a0a0000
  | 0, 8 => 0x20200000202000002020000020200002000200020002000a000a000a000a00200020002000200020002000200020000a0a0a000a0a0a000a0a0a000a0a0a00a0a0a000a0a0a000000000000000000a0a0a00000000000a0a0a0000000000a000a0a0a0a0a000a000a0a0a0a0a00a000a0a0a0a0a0000000000000000
  | 0, 9 => 0x2020a0a02020a0a02020a0a02020a0a20202020a0a0a0a020202020a0a0a0a2020202020202020a0a0a0a0a0a0a0a202020202020202020202020202020220202020202020200000000000000002020202000000000a0a0a0a0000000020202020000000002020202000000002020000020200000a0a00000a0a0000
  | 0, 10 => 0x808000000000000080800000000000080008080800080808000808080008088000800080808080800080008080808800080008000800080008000800080080008000800080000000000000000008000800000000000800080000000000800000008000000080000000800000020a020a020a020a020a020a020a020a
  | 0, 11 => 0x80808080000080808080808000008088080808000000000808080800000000808080800000000000000000000000080808000808080008080800080808008080008080800080808000808080008808000008080808080800000808080880800000808000008080000080800008080000080800000000000000000000
  | 0, 12 => 0x80808080808080808000000080000008080808080808080008000800080008808080808080808000008080000080880808080808080800000000080808088080808080808080000000000000000808080808080000080808080808000080808080800080008080808080008008080808000800080808080800080008
  | 0, 13 => 0x80808080808080808080808080800008080808080808080808080808000800808080808080808080808080000000080808080808080808080800080808008080808080808080808000008080000808080808080808080800000000000080808080808080808000800080008008080808080808080800080000000000
  | 0, 14 => 0x8080808080808080a0a0a0a0a0a0a0a8080808080808080a0a0a0a080808088080808080808080a0a08080a0a08088080808080808080a080a080a080a08808080808080808080a080a080a080a80808080808080808080a0a08080a0a808080808080808080808080a0a0a0a8080808080808080808080808080808
  | 0, 15 => 0x80a080a08080808080a080a0808080880a0808080a0808080a0808080a08088080a0a08080a0a08080a0a08080a0a8080a0a0808080808080a0a080808088080a0808080a0808080a0808080a0880808080a0a0a0a080808080a0a0a0a80808080a0a0808080808080a0a080880808080a080a08080808080a080a08
  | 1, 0 => 0xa000a00000000000a000a0000000000a000a00000000000000000000000000a0008000a0008000a0008000a000800a0008000a0008000a0000000a000000a0000000a0000000a0000000a000000a0000000a0000000000000000000000a000000000000000a0000000000000080a080a080a080a080a080a080a080a
  | 1, 1 => 0xa000a000a000a000a000a000a000000a000a000a000a000a000a0000000000a000a000a000a000a0000000a000000a000a000a000a000800080008000800a000a000a000a000000000000000000a000a000a0000000a000a000a000000a000a00080008000a000a0008000800a000a00080008000a000a0000000000
  | 1, 2 => 0xa000a080a000a080a000a080a000a08a000a080a000a080a000a000a000a00a000a000a0a0a0a0a000a000a0a0a0aa000a000a080a080a000a000a080a08a000a000a080a080a000a000a000a00a000a000a000a080a000a000a000a08a000a000a000a000a0a0a0a0a0a0a0aa000a000a000a000a000a000a000a00
  | 1, 3 => 0xa0808080a0808080a0000000a000000a0808080a0808080808080808080808a0808080a0808080000000000000000a080808080808080a08080808080808a0800000a0800000a0800000a080000a0800000a0800000a0000000a000000a020a020a020a020a020a020a020a02a000a0a0a000a0a0a000a0a0a000a0a
  | 1, 4 => 0xa080a08080808080808080808080808a080a08080808080000000000000000a080a08000000000a080a0800000000a080a08000000000a000a0000000000a080a000a080a000a080a000a080a00a080a000a080a000a000a000a000a00a080a000a000a000a080a000a000a00a0808080a0808080a0808080a080808
  | 1, 5 => 0xa080a080a080a080a000a000a000a00a080a080a080a080808080808080808a080a080a080a080000000000000000a080a080a0808080a080a080a080808a080a080a000a000a080a080a000a00a080a080a000a000a000a000a000a00a080a08080808080a080a0808080808a080a08080808080a000a0000000000
  | 1, 6 => 0xa080a080a080a080a080a080a080a08a080a080a080a080a080a080a000a00a080a080a080a080a080a0808080808a080a080a080a080a080a0800000000a080a080a080a080a080a000a080a00a080a080a080a080a080a000a000a00a080a080a080a080a0808080a080808a080a080a080a080a0800000a080000
  | 1, 7 => 0xa0a00000a0a00000808000008080000a0a00000a0a00000000000000000000a0a00000a0000000a0a00000a000000a0a0000080800000a0a000008080000a0a0000080800000a0a000000000000a0a0000000000000a0a000000000000a0a0000000000000000000000000000a080a080a080a080a0a0a0a0a0a0a0a
  | 1, 8 => 0xa0a00000a0a08080a0a00000a0a0808a0a00000a0a08080a0a00000a0a0000a0a00000a0a00080a0a00000a0a0008a0a00000a0a00000a0a0a0a0a0a0a0aa0a00000a0a00000a0a00000a0a0000a0a00000a0a00000a0a00000a000000a0a00000a0a00000a0a000000000000a0a00000a0a00000a0000000a000000
  | 1, 9 => 0xa0a08000a0a08000a0a08000a0a0800a0a08000a0a08000a0a00000a0a0000a0a08000a0a00000a0a08000a0a0000a0a02020a0a02020a0a02020a0a0202a0a000a0a0a000a0a0a000a0a0a000aa0a00080a0a00080a0a00080a0a0008a0a00080a0a00080a0a00000a0a0000a0a00000a0a0a0a0a0a00000a0a0a0a
  | 1, 10 => 0xa0a08080a0a00000a0a00000a0a0000a0a08080a0808080a0a08080a080808a0a0808080808080a0a080808080808a0a0808080808080a0a000000000000a0a0808080808080808080808080808a0a0808080808080000000000000000a0a0808000000000a0a080800000000a0a0808000000000a0a000000000000
  | 1, 11 => 0xa0a08080a0a08080a0a08000a0a0800a0a08080a0a08080a0a08000a0a0000a0a08080a0a08080a0a00000a0a0000a0a08080a0a08080a0808080a080808a0a08080a0a08080a0008000a000800a0a08080a0a08080808080808080808a0a08080a0a08080000000000000000a0a08080a0a00000a0a08080a0a0000
  | 1, 12 => 0xa0a0a000a000a000a0a0a000a000a00a0a0a000a000a000a000a000a000a00a0a0a00000000000a0a0a0000000000a0a08080a0a08080a0a0a0a0a0a0a0aa0a08080a0a08080a0a08080a0a0808a0a08080a0a08080a0a08080a0a0000a0a08080a0a08080a0a080808080808a0a08080a0a08080a0a080800000000
  | 1, 13 => 0xa0a0a000a0a0a000a0a0a000a000a00a0a0a000a0a0a000a0a00000a0a0000a0a0a000a0a0a000a000a000a000a00a0a0a000a0a0a000000000000000000a0a0a000a0a08000a0a0a000a0a0000a0a0a000a0a00000a0a0a000a0a0000a0a0a000a0a00000a0a00000a0a0000a0a0a000a080a000a0a0a000a000a00
  | 1, 14 => 0xa0a0a080a0a00000a0a0a000a0a0000a0a0a080a080a080a0a0a080a080a08a0a0a080a080a080a0a0a000a000a00a0a0a080a080a080a000a000a000a00a0a0a080a000a000a0a0a000a000a00a0a0a08080808080a0a0a0808080808a0a0a000a0a0a000a0a0a000a0a0a00a0a0a000a0a0a000a0a0a000a0a0000
  | 1, 15 => 0xa0a0a080a0a0a080a0a00000a0a0000a0a0a080a0a0a080a080a080a080a08a0a0a080a0a0a080a000a000a000a00a0a0a080a0a0a080808080808080808a0a0a080a0a0a080000000000000000a0a0a080a0a08080a0a0a080a0a0808a0a0a080a0a08080a0a0a000a0a0000a0a0a080a0a08080a0a00000a0a0000
  | 2, 0 => 0xa0a0a0a000000000a0a0a0000000000a0a0a0a000000000a0a000000000000a0a0a0a000000000a000a0000000000a0a0a0a000000000808080800000000a0a0a0a000000000000000000000000a0a0a080a0a0a080a0a0a080a0a0a08a0a0a080a0a0a080a0a0a000a0a0a00a0a0a080a0a0a080a0a08080a0a0808
  | 2, 1 => 0xa0a0a0a000800080a0a0a0a00080008a0a0a0a000800080a0a0a0a00000000a0a0a0a00000a0a0a0a0a0a00000a0aa0a0a0a000008080a0a0a0a00000808a0a0a0a000008080a0a0a0a00000000a0a0a0a000000080a0a0a0a00000008a0a0a0a000000000a0a0a0a0a0a0a0aa0a0a0a000000000a0a0a0a00000000
  | 2, 2 => 0xa0a0a0a080808080000000000000000a0a0a0a080800000a0a0a0a08080000a0a0a0a080800000a0a0a0a00000000a0a0a0a080008000a0a0a0a08000800a0a0a0a080008000a0a0a0a00000000a0a0a0a080000000a0a0a0a08000000a0a0a0a020202020a0a0a0a02020202a0a0a0a000a000a0a0a0a0a000a000a
  | 2, 3 => 0xa0a0a0a080808080a0a0a0a08000800a0a0a0a080808080a0a0a0a08000000a0a0a0a080808080a0a0a0a00000000a0a0a0a080808080a0a080808080808a0a0a0a080808080a0a000008080000a0a0a0a080808080a080a0808080808a0a0a0a080808080a000a0008000800a0a0a0a080808080808080808080808
  | 2, 4 => 0xa0a0a0a0a000a000a000a000a000a00a0a0a0a0a000a000000000000000000a0a0a0a0a0008000a0a0a0a0a000000a0a0a0a0a0000000a0a0a0a0a000000a0a0a0a0a0000000a0a0a0a00000000a0a0a0a080808080a0a0a0a0a0a0a0aa0a0a0a080808080a0a0a0a08080808a0a0a0a080808080a0a0a0a08080000
  | 2, 5 => 0xa0a0a0a0a0808080a0a0a0a0a080808a0a0a0a0a0808080a0a0a0a0a000000a0a0a0a0a0808080a0a0a0a00000000a0a0a0a0a0800000a0a0a0a0a000000a0a0a0a0a000a000a0a0a0a0a000a00a0a0a0a0a000a000a0a0a0a0a000000a0a0a0a0a000a000a0a0a0a00000000a0a0a0a0a000a000a0a0a000a000a00
  | 2, 6 => 0xa0a0a0a0a080a080a0a0a0a0a080a08a0a0a0a0a080a080a0a0a0a0a000a00a0a0a0a0a080a080a0a0a0a08080808a0a0a0a0a080a080a0a0a0a00000000a0a0a0a0a080a080a080a080a080a08a0a0a0a0a080a080a000a000a000a00a0a0a0a0a080a080808080808080808a0a0a0a0a080a080000000000000000
  | 2, 7 => 0xa0a0a0a0a0a08080808080808080808a0a0a0a0a0a08080000000000000000a0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a00000a0a0a0a0a000000a0a0a0a0a0a00000a0a0a0a00000000a0a0a0a0a0a00000a0a0a000a0a0000a0a0a0a0a0a00000a0a00000a0a0000a0a0a0a0a0a00000000000000000000
  | 2, 8 => 0xa0a0a0a0a0a0a000a0a00000a0a0000a0a0a0a0a0a0a000a000a000a000a00a0a0a0a0a0a08080a0a0a0a0a0a0808a0a0a0a0a0a08080a0a0a0a0a0a0000a0a0a0a0a0a08080a0a0a0a08080808a0a0a0a0a0a08080a0a0a0a00000000a0a0a0a0a0a08080a0a08080a0a0808a0a0a0a0a0a08080a0a00000a0a0000
  | 2, 9 => 0xa0a0a0a0a0a0a0a0000000000000000a0a0a0a0a0a0a080a0a0a0a0a0a0a08a0a0a0a0a0a0a080a0a0a0a00000000a0a0a0a0a0a0a080a0a00000a0a0000a0a0a0a0a0a0a080a000a000a000a00a0a0a0a0a0a0a080000000000000000a0a0a0a0a0a0a000a0a0a0a0a0a0a00a0a0a0a0a0a0a000a0a0a0a00000000
  | 2, 10 => 0xa0a0a0a0a0a0a0a0808000000000000a0a0a0a0a0a0a0a0800080008000800a0a0a0a0a0a0a0a0800080000000000a0a0a0a0a0a0a0a0800000008000000a0a0a0a0a0a0a0a0202020202020202a0a0a0a0a0a0a0a000a000a000a000aa0a0a0a0a0a0a0a00000a0a00000a0aa0a0a0a0a0a0a0a000000000a0a0a0a
  | 2, 11 => 0xa0a0a0a0a0a0a0a0a000a000a000a00a0a0a0a0a0a0a0a0a000a000a000000a0a0a0a0a0a0a0a0a000a0000000000a0a0a0a0a0a0a0a0a0000000a000000a0a0a0a0a0a0a0a0a00000000000000a0a0a0a0a0a0a0a0808080808080808a0a0a0a0a0a0a0a0808080800000000a0a0a0a0a0a0a0a0808000008080000
  | 2, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a00000000a0a0a0a0a0a0a0a0a0a0a000a0a0a00a0a0a0a0a0a0a0a0a0a0a0000000000a0a0a0a0a0a0a0a0a0a08080a0a0808a0a0a0a0a0a0a0a0a0a00000a0a0000a0a0a0a0a0a0a0a0a0a00000a000000a0a0a0a0a0a0a0a0a0a000000000000a0a0a0a0a0a0a0a0a080a080a080a08
  | 2, 13 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a0a0a0a000a00a0a0a0a0a0a0a0a0a0a0a0a08080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xaecd98674f973c4e9f2c809d7e99083afcd18675c8ebc4ecf276e9d7211013b0d112075f8ebb8ebf347f9d9e98903afca5ba7639dabce9f36759d3e4b013
  | 2, 0, 1 => 0xb3ce55e74f95be4ecf40481d3e88f33afd358675d95b74ebf087f9d8e84903a7cd9d47619eabce9f24809d8e84fd3b3d0264767a5b0cec71d769d9e64c33
  | 2, 0, 2 => 0x2b91e789d3e6cf73a7d11ce75d95b78e9f3d7a9d867ab23b1d2e10763843f4e9f44741d8e9a903
  | 3, 0, 0 => 0xb3cca2ec34af42186b74a7c7586904aecde56c34aec7586904b1cedc6904b1c21b2904a7c55ba904a7c91e2b74ac42186af4b1d3e10fd4a7c4d86af4a7c91e2634b3c9dc6c34a7c9e10dd4a7c75baaf4
  | 3, 0, 1 => 0xb3cc986704a7d0986904afca586634b0d167a904a7c2986904a7c22029a4a7cf574af4a7c75ba904a7c75e2834b0c7586904b1cfa10904a7cb986904a7c2202834a7c21e6dd4afc2186b04a7d09fac34
  | 3, 0, 2 => 0xa7cd986874b3cc186904b3c9d86634b3ce920704b3ce64e704b3d0210904b1cf120704a7d09ba904b1d0e76904ad421baaf4afc21dcae4b1c21fac34afca586b74a7c4dba904b3d1986704a7c21dcaf4
  | 3, 0, 3 => 0xa7c759c904b1ced6e904b1ced20634ae42186af4a7cea56704a7cf5ce704a7c95ba904b1c21f6904afc75868b40057e68c33b3d0672904b3cca42c34a7d11a0904b3c9d86b74afcd652c34b3ce630904
  | 3, 0, 4 => 0xaecad86a94a7cad86a84afcd186b74a7cf642e74b3c5d86904a7c21feaf4afc21fe904a542186904afc21dc694afd2186704afc21dc704a7cca10c34b3d1d20704b14f520704b0cf5ce704a7d023a904
  | 3, 0, 5 => 0xafcc210c34afca986704ae421ba904b1421e2704afc8610ee4afc2186b44a7c7586aa4a7cadf4ea4a7c21cedd4afc21fead4a7cde56ea4a7c75d4904a7cf5de704ae421e2704a7ca9e2704b3c6586904
  | 3, 0, 6 => 0xaecad86704b1c21da6b4a7d3586904a7c2186af4aec2186af40059e64c33ae48610f14a7ce63a904b1d0920704a7c7520484a7cf5cee34a7c21fe904aecad86684a7cb186af4afd3e68c34a7c21dadd4
  | 3, 0, 7 => 0xafc2186ad4a7cbe48f14a7d2e10c34a7c21f0904b2cad86704a7c21baaf4b0cf520704afd1e10704a7c7586a24b0c2186af4afc21dce34b2cf520704a7c21fac34afc21fe704b1d7e11024afc2200ee4
  | 3, 0, 8 => 0xa7c21ba904aec21ba904a7cadba874b0cf642904b3d7e6ec34ae421e2a04b1d2120704ae421e2e34b3d022e904aecae42c34a7cf5a8904a7c21fadd4b1c21dada4a7d0265084ab421ba904b3c9e30c34
  | 3, 0, 9 => 0xb1c21da704b0cf5c6904af4ad86704a7c219caf4a7cf5ceb74aecadc6c34a7cadd4a94b3d3e64c34a7cf5ce634b0c21ba904b1c21fa904b3d0120704b1d09c6904a7cf5ece74b3c6d86904b1d1a10704
  | 3, 0, 10 => 0xb1c21de704a7cade0704a7c21d4af4afcd210c340058e84903ae421e2634a7c9e3ac34a7ced86af4a7c21f2904a7c7586464b3d0242904afc21dcb74afca5dc704ae42204f14ae491e2704afc21dc634
  | 3, 0, 11 => 0xae421e2674a7cf5ced540057e10ff3b1c757c904b1c21fa704b3ce520704a7cb586904a7c218a904a7c9186af4a7d0210904a7cadd4704aecadd4704ae421e2b74af421e2704afc21ba8b4b1c8610ed4
  | 3, 0, 12 => 0xa7cedba904b3ce642904aecad86b74b1c21dae34a7ca586af4a7cae42ea4a7c75ae904b3d8e8a904aecad86634b1c21fced4a7ce610af4a7d1174904b1c21b6904a7c215e484a7cd986a44a7c2186924
  | 3, 0, 13 => 0xb1ced206b4a7c21baaa4afc21e0704b3cf986904a7c2186964a7c218c904ad47586af4b0cf56e904a7c2186b24b1d09b2904ac47586904afc21feb74a7c2186934a7c91e2704b0cf520634afca586ae4
  | 3, 0, 14 => 0xa7c9242f14b3cca10c34b1cedda704a7cadd4e34b3c0d86af4b0cf5206a4b3ce5206d4a7c75d6904a7c21bc904b1d3e84904aec21bc9040059e80903a7c21eac34b0c2186b24ae47986904a7c91ba904
  | 3, 0, 15 => 0xa7c21baa24a7c75d0c34a7c75dc904a7c21e8c34afca586704a7cd1fe904a7c2d86904a7c2192904a7c3986904a7ca5ba904b3cce4ec34afd3e10ff4acc2186af4b1c21fae34b3ce5c6904b1cedb4904
  | 3, 1, 0 => 0xb3c0dba904a7b0d5e4a4b1c21dab74a7c91e2a04afcd186ad4b3c9d86704a7c91e2e34b1d0986904b1c21da634a7cca3ac34b3ca186704b0cf5aa904ad475ba904a7cd186af4afcd186904afca586694
  | 3, 1, 1 => 0xa7c75dac34a7d167ae74a7cf1e2704b1ced20704a7cd186904ae47586904b3d3e80904a7c7986904acc21ba904a7c75cec34afc21fec34a7cd986884b2c8586904a7cf6507040058e10fd3afca642c34
  | 3, 1, 2 => 0xb1cee42904a7c21eeaf4a7c9204f14b1421c6904a7d3210904afca5c6c34b3ce56e904afcd186704b1c217caf4a7cadd4b74b3ce520634a7d1176904a7c21e29f4b3c9e42c34a7c5586af4a7cadd4634
  | 3, 1, 3 => 0xb1c21c0904b1d0a10904a7c21ba464b3d0186904afc21f6c34b3cc986904b1c21fad94a7c21aeaf4ab47586904b3c9d866d4a7b75204a4a7c2202844a7c7586af4
  | 4, 0, 0 => 0xb3d3e30c3482d3e42c352a4169f21843b920b4f8430d68905a7cae10ea382d9e2ec3481c169f087eb0d20b4f843fd5a905a7d09c6c3482d3e3ac34813169f086ea40a8b67a7c9d86705a7c21c6902cad3d86903192969f0861adc0ab4f8430d5e305
  | 4, 0, 1 => 0xa7c2120701bad3e610861a4169f2a61a40e0b4f93c2186635b3ce61090382d3e10c357ab569f1d61abcc6b4f8439d86705a7c3210c3482d3e7508481c169f086eae920b4f9cc9e10705afc2186ad482d3e10c33191969f0861a40d6b4f843755e905
  | 4, 0, 2 => 0xa7c218690372d3e10e6619c16c50861a40e0b4f843b586705b0c21cec3382d3e83398424169f1561a40c6b4f9948610c35a7c21ba9035a8029f1d61a412c74f9da40e0b4f93c2186b75b3d3e10c357a802c7086ca4129f398c42120b5c8430d20705
  | 4, 0, 3 => 0xb3c862ec3482d3e42c34801d69f1d61a40b0b4f84401dc905aac218690382d3e10c3578ad4014f8eb75208008430d5e084b1c217c9031ad3e7b2b789c16b90878a0ce0b4f84240e0385a7c218690112d3e7ae35d24169f0861a406ab4f8436986905
  | 4, 0, 4 => 0xb3c198690382d72430861a4169f4784240e0b4f843b9c6905a7c2186a9482d7610c354a4169f087fa40e0b4f90c21cec35a7c2186a8482d8e10be5ba4169f0880b0d5eb5f843b916705a7cad86a943ad8e9f088124169f0861ab920b679330d20705
  | 4, 0, 5 => 0xa7c7586b7482d9210d961a4169f086ba40c6b4f8430d5e695a7c8610ed61ad3e10ef619c16cf2781b0ce0b4f99c2186905a7c21bec3482d3e8b085e24169f0861abce0b5fa7c7586905a7c2186ad482d3e3ac34818d69f24843c4e0a00a7d0986904
  | 4, 0, 6 => 0xabc218690382d8210c356a4169f1361a40c6b4f8430d205a5a7cbe48c3482d3e7b06481c169f086eabce0b4f8eb0d7c905a7c2186903e2d3e10c357a0d69f087eb0ce0b4f8eb7520635a7cfe10c3482d9e310361a4169f178430d20b4f843e9d4905
  | 4, 0, 7 => 0xa7c2202c3482d8e10ed481c169f2172b0d20b4f8439186905a7c218690342d7610c3481a169f0861a403eb4f8430d5e9a5ad42186af31ad6210c34818d6cf4f9bb0d20b4f8437520845b1ced8690382d9e9f086ea416bf0861ab4e0b4f8cc2186905
  | 4, 0, 8 => 0xa7c21ba9015ad3e7b0861abd69f2b61a1ce0b67a7d158690500421ba9004257656c3439c16b90871b0d20b4f843f9dac35a7c75e2c3482d3e430861abd69f0871a6d20b4f8430d5e875a7c8586902f2d3e10e771b0d69f4568b0d20b4f8436d86905
  | 4, 0, 9 => 0xb0c218690382d3e7aba4818d69f0861a40eab658430d20705a7c2186a6482d3e10c357a2d6bf298430ce0b4f8430d20695a7c7586901f2d3e10ed71b0d69f0880b7520b4f8430d20705ae42186a04828029f3d739c12bb0861a40e0b63a7c21b2905
  | 4, 0, 10 => 0xb1d7e10f1382d8e9f0861abd69f0874a40e0b5f9342186705a7cf574b7482d3e56ea481c16b50861a40c6a00afc21dc7040053e650861a53e10c34802d69f2b61a38e0b4fa136586905a7c21ba90382d3e10f1419c169f0861abc10b5f8430d5c8b5
  | 4, 0, 11 => 0xa7c3e10c3482d9e4f08619c169f218430d20b4f8438d86af5a7c21e28d382d76430861a41401678bb0d2094f8eb0d204d5a7cae3ac3482d3e10d461a4169f0877240c6b4f8430d206f5a7cae42c343ad3e10dd4820d69f0861a402eb5aa7c2186af5
  | 4, 0, 12 => 0xa7c75869029ad3e10fd71b0d4015c843c4e094f9db6986905a7c2186af0cad3e350861a4169f3b76b0ce0b4f95b0d14705b3d8e42c3482d3e10c35796569f088130d0ab4f843b96e905a7c9e310861ad6e10c3481c169f2977240e0b5a8437520635
  | 4, 0, 13 => 0xa7d022f08482d7e10ec619c14014f842403c94f8430d20105afc21868d382d6a10d961a4169f368430d5eb4f9ec21ba905b1c21b2c3482d7248c3481c169f0861abcbab4f90c21ba905a7c22049b482d3e430878a0d69f086ea410eb6190c2186905
  | 4, 0, 14 => 0xa7c2186b74cad3e10f673b0d69f087f30d20b4f8430d206d5a7c2186b744ad3e10dd4822d69f0866a40e0b4f8430d5e4c5a7c7606c3482d7e9f378430d69ec3481c050b4f84240e0165a7c21c4c3482d3e10c3481c56c73b84240e0b4f9a42186905
  | 4, 0, 15 => 0xae421869031ad7610e361a4169f08752a520a00a7c21fe904a7c218670122d3e10f261a4169f086ea4010b4f8430d6e855a7c75bac3482d3e56e361a1d69f0871afd20b5f8430d16705a7c21cec331ad3e48f1481c16d1178430d20b4f8440186905
  | 4, 1, 0 => 0xa7c21dac331ad6a9f086ea416b90861add20b5e8430d207050053e10c357a58e9f086ea4169f1b8430d20b4f843c514705a7c2186a0482d3e7ad55d24169f0861acd20b4f8439d86b758430d207016ad7e10c3471c169f0871b0d20b5f8430d16695
  | 4, 1, 1 => 0xa7c21dac35bad3e10c3481b169f0861a4066b4f8ec2186af5a7c21b8c3482d3e3ac34817969f0861a40ecb4f8438dba905a7c21e2e341ad3e891d61a4169f0861add18b618438d86905a7d021090382d3e10ce481c14015d95b0ce094f8438d98905
  | 4, 1, 2 => 0xa7c2186902aad3e52c35724169f086ea40bab4f91b0d20705afc8610c345a802bf0861ab529f086ea4032b4f8430d5e5850053e10dd57a002c33d481c12bf4f843b8e0b5c8430d20675a7c21ba902ca8029f087eb0d29f0878a8106b4f9b42186905
  | 4, 1, 3 => 0xa7c21e090382d3e81218424169f438430d20b4f95ba90e705a7c21ba90262d5a10c34818d6bf2961a40e0b5fa7c2186af5a7c2186b72a2d669f2161a4169f0861abcc6b4f9db0d20705a7c21feb7482d9e9f1761a4169f0861a84e0b4f8430d201b5
  | 4, 1, 4 => 0xa7c21ced561ad3e3b0861a414014f61a401c967afc8586905a7c2204c3482d3e48c3481c169f0861af95ea00a7c2186304a7cf5cec3382d3e10c3551c169f086eabcc6b4f8434d86905a7c21d490382d7610ea481c169f0861add5eb5ca7c21e2705
  | 4, 1, 5 => 0xa7c212070242d3e56c34398d69f087b30d20b67afc2186b75a7c21867012ad3e3b086ea4169f08813c506b6793b0d20705a7cee42c3482d9e70c3481c169f2478a0ce0b5f8438d868b5afc2186b756ad3e3ac3480394014f843752094f8430d20605
  | 4, 1, 6 => 0xa7ca58690382d9ec70871a4169f0861a4072b4f95b0d6e875a7c8610ea482d3e7ac1481c169f087eb6586b4f8437520585a7c21869031ad8e10ec481c16bb0861a40c6b4f9cc2120705afc21dcc3382c2186903810169f0861a40e6b4f843c586af5
  | 4, 1, 7 => 0xafd3e10dd482d3e10c3511c169f086ea40c6b4f843c506635b0c21869031ad3e42d161a416bf4f8430d5cb4f8438d7a905a7c9242c3482d3e10c35ba414014f8ea405695d8430d6e905aed3e56c3382d3e10e061a4169f428430d20b4f8430d5e3e5
  | 4, 1, 8 => 0xa7c21b2c3482d3e10c3481a969f0861a7920b4f8438d78905a7c21e2c0382d3e10dd6824169f086eadd20b4f843c56e835afd3e10c356ad3e10c34819d6c30861add20b63a7d1610905ae421e2c3382802c708769c12cf4f90b0d20b61a7cf520705
  | 4, 1, 9 => 0xa7c7586902a2d3e10ea71a4169f1d61a4110b618430d206a5a7c2186901a2d3e532161a414014f8eb0c7c94f9a30d5a905a7c2186af26ad3e6b0861a4169f2b8430d5eb4f8430d200f5a7cedc6c3482d3e10dd5f24169f3990c2120b4f8430d20325
  | 4, 1, 10 => 0x53e56ea38253e48c35024169f1d61ae920b4f8430d20745a7cf610e7382d3e10f16ea4169f1d61abd20b4f9238d86905a7c2186af29ad8e10be481ad69f087fb0d20b4f9f42186905b3c0d8690382d3e10dd6ca4169f0761a40e0b4f84375201e5
  | 4, 1, 11 => 0xb0cf58690382d3e390861a4169f4e8430d20b4f9cc21c6905b1c21b4be482d3e10c34816d69f3761a9520b4f8430d6a905afc21868b31ad3e8b3d5d2416c70876af8e0b4f8435586905a7c2206c357ad3e10dd480f9401679ca40e0800a7d0210904
  | 4, 1, 12 => 0xa7c2186af522d3e10c34ea4169f2971b0d20b4f9e30d20705b3c8606c3482d3e68c3481c16c3086ab0d20b4f8430d6e695afc2186b745ad3e67278430d69f439db0d20b5f94b0d16705a7c21869008ad3e10c3481fd69f0861a4028b4f8437586af5
  | 4, 1, 13 => 0xb1d7e10c35bad8e9f08769c169f378430d12b4f8430d5e5e5a7c21c2c3482d3e56e5619c169f086ea409ab4f8430d3e905a7cae10dd482d3e7ae5481c169f0861a40cab4f8430d20205a7c218690332d3e10ce4818d69f0871a40d6b678bc2186905
  | 4, 1, 14 => 0x8430d207021ad3e76c34818d69f08619c08cb6781b0d206d5a7c218ec3482d3e10dd4814d69f2188b0d20b4f843ed86905a7ca210c3382d3e10c34ba414014f923c4e094f61a40e04a5a7c8608c3482d8e9f086d24169f08619c026b4f8430d20095
  | 4, 1, 15 => 0xa7c558690382d3e10c34819169f1d8bb0d20b4f8432986905a7c21d49031ad3e310861a4169f3b61add20b6781b8d86905a7c2206dd482d3e42c3481b56cf4f8eb0d20b6782b0d20705a7c9e10c3382d3e10c35b24169f1d61abce0b4f8437586905
  | 4, 2, 0 => 0xa7c9186b7482d9e9f39481c169f1d61a4056b4f95c1586705b1c217c90382d3e3f0861a4169f0861ac120a008eb0d20084a7c218694482d3e10ea5ba4169f448430d20b4f8430d20725a7c91869031ad3e830861a4169f0861aa8c6b4f9eb9d74705
  | 4, 2, 1 => 0xa7c21acc3482d3e10c3481e16c33d84240e0b63843b586705a7c9e430861ad3e7abd481c169f084818c90b4f84375205e5a7cc610c3482d3e10c3480f169f0861a9d20b4fa2421ba9058430d206325ad8e10c0481c16cf639ea40e0b5d95c2186705
  | 4, 2, 2 => 0xa7ca586b7482d3e3ac34820d69ec3481c076a00a7c215e2b4a7cf5ce90382d3e10d7481c16c70860a40e0b4f8430d58905a7ca5869031ad3e73085ba4169f1d61a40e0a00afca586704a7c21a4c3482d3e73084818d69f0861add14b638436520705
  | 4, 2, 3 => 0xa7d0210c3482d3e56ea619c169f4261a40e0b4f9942186905a7c2186903f2802cf27619c12b50861ab520b5a8eb0d20635a7c4d8690382d3e10ee5724169f087e30d20b639c42120705a7c2186a231ad3e3add481c16c721842f920b4f9042186905
  | 4, 2, 4 => 0xa7c498690382d3e10c34808569f378430d20b4f9ec7586905a7c7586bb482d9e72c3481c169f0861ae120b548430d207050053d86af0ca53e10f15e9c16b5178430d20b4f93c21c6c35a7c863ac3482d3e6f2b61a1d69f1d61a410eb5f843b920705
  | 4, 2, 5 => 0xa7c75869045a802c73b481c10014f9a30d20958a7c21c6905a7c2186af2a2d9e06c34818d69f0861a7120b5fa7c2204c35a7cbe10c3482d8ebf0871a416cf3981a40e0b4f8430d20775a7c21f4c3482d3e10c3481ed69f0861240e0b4f9aca586905
  | 4, 2, 6 => 0xb1c21c6d9482d6a9f1d61a416c74f8eb0d20b4f8430d20795a7c75869036ad3e10ed6d30d69f328bc2186b4f9eae920705b1c21c6be482d3e10c35d2bd6b90878a40e0b4f8eb0d20085acc21869031ad9e06c35ba4169f458430d20b4f8430d20295
  | 4, 2, 7 => 0xab53e10c35bad3e450861a416cf5f95b0ce0b4f8eb0d20595a7c2186902b2d3e10c3480c569f4861a40e0b4f923c586705a7c21c690032d3e10c358a416bf4f8430d6eb4f8eb8d86905a7c21dc90382d3e10c3479c16bf4f94b0ce0b619eae920705
  | 4, 2, 8 => 0x53e10dd1f257656c3481c169f468430ce0b639daf920705a7cda3ac3482d3e10c357a4169f328430ce0a00a7b7520194a7cf642ba482d3e3ac34817569f0861a40beb4f9a30d6e905b1d3e10e3482d3e3ac34806569ec3481c084a00a7c7586af4
  | 4, 2, 9 => 0x14f8430d20265
  | 5, 0, 0 => 0x53e10c3481ad69f0861a40e02f6a7c8610c3481c1a9f0861a4104706a7c21d8c3481c1a9f0861a410e7060053d8690318656bb0861a410e706a7c218690469c1a9f0871b4586906a7c62110361a41a9f0861a40e0006b3d3e10c3481b5ab14f8430d207060053e10e3481656c75f8430d20706
  | 5, 0, 1 => 0xa7c4610c3481c1a9f0861a4116706a7c8610c34820da9f498430d207060053e10c35b8f969f088230d20706a7c218690380498015c8430d20705a7c218690319518014f61add20195a7c218690381898014f8439d86705b3d3e10e361a41ac70861af9207060053e10c3318f969f3d8430d20706
  | 5, 0, 2 => 0xa7c2186ba5ba41a9f0861a40fa706a7c21c6c3480ad8014f8436986905a7c21869038019a9f0861a40e0086b253e10e361a418010871b0d200850053e10ed619c169f0861a40e0106a7c218690471c1a9f0861ae920636a7c2186b74815180000a7c7586904a7c2186af4818da9f0861a40e0236
  | 5, 0, 3 => 0xa7c218690451c1a9f0861a40e00c6a7c21869038075ad54f8430d20706a7c21c6c3481c18014f8430d52905a7c218690401c1a9f3d90c2186906a7cde570861a418014f8430d5c905ad53e10c3481c18014f8430c7c325a7c21869038071ac74f8430d20706a7c8610c34821da9f0861a40e06d6
  | 5, 0, 4 => 0xa7c218690380f58014f8424056205a7c2186a04820d8014f8bc2186905a7c21869038069a9f0861a40e05d6a7c8610c348021a9f0871b0d20836a7c218690380658014f8430d5e7050042186902602169f218430d208b6a7c218690381658014f8430d5a9050053e3ac34818d69f0861a8120706
  | 5, 0, 5 => 0x53e42c34817969f0861abce0636a7cf586ba481c1a9f3d8438d86906a7c2190c3481c1a9f218438d86906a7c21869038125a9f0871b0d20876a7c21869038131a9f0861a6120706a7c21b4c35f241a9f0861a40e0616ad53e430861a41a9f0861a5520706b1d3e430861a41a9f0876b0d7c706
  | 5, 0, 6 => 0xa7c218690380b18015d8430d20705a7c21c6c34822da9f0861a40e04e60053e10701f0ad6b94f8430d20706a7c2186b756a418014f95b0d0e705a7c8610c348065a9f086ab0d74906b3d3e10c34818dad34f8430d20706a7c2186b7381518014f481c056195a7c2186a3481c1a9f218430d20596
  | 5, 0, 7 => 0x53e10dd481c14014f843c506705a7c2186900c841801618430d20705a7c8610c348131a9f0861a40c62b60042186903182169f1d8430d20706a7c2204c3481c1a9f168430d20706a7c21c6c348021a9f087730d207060053e10c3481a56cf4f8430d6e906a7c2188c3481c18014f8430d20705
  | 5, 0, 8 => 0xafd3e10c3481c1a9f08752410e706a7c2186903d1c1a9f0871b0d20596a7c2186903818da9f0861a40e02a6a7c21c6c3480758015a8430d20635a7c2186b7480ad8014f619c07c195a7c21869038035a9f2461a41067060042186b7480216b54f8438d86906b1d3e10e361a41a9f0861a40e0586
  | 5, 0, 9 => 0x53e10c34804169f0861add20836b3d3e42c3481c18014f88c2186905a7c21869b481c1a9f0861af920706a7c21ba903818da9f0861aad20706a7c2186904198daad4f8430d20706a7c2186b7481c1a9f0861a40e0516afd3e10c3481a5a9f0871b0d201960053e10c3480bd4014f90c2186905
  | 5, 0, 10 => 0xafd3e430861a41a9f3d8430d20636a7cf610ba481c1a9f218430d206360053e10c3481b569f0861a40e0526a7c2186904398da9f0861a40e0326a7c218690380d9a9f086cb0d20706a7c218690409c1a9f0861a40e0056a7c2186c0481c1a9f218430d200d6a7c21c6c348131acf4f9eb0d20706
  | 5, 0, 11 => 0xa7c5210c3481c1a9f218430d7c9060053e10c35024169f0861a40e03e6a7c2186904598da9f3d8430d6e906aed3e10c3481c18014f8430d201d50053e10e361a4169f0861add202f6a7c8610c35ba41a9f0861b0520706a7c2186b74821d8015f8430d16705a7c2186903811da9f0878b0d20706
  | 5, 0, 12 => 0xad53e10c34818dac74f8430d20636b053e10c3481c1a9f086ab0d20706a7c2186b74802180108481c056085b0d3e10c3481c1a9f0861add208b6a7c21869031821a9f2961a4116706a9d3e10c3481c1a9f0861a9520706000029f0861abd29f088138d86906a7c9e10c3481c1a9f388430d20706
  | 5, 0, 13 => 0x53e76c3481c169f218430d203e6a7c21869038055a9f0861a40c6596afd3e10e361a41a9f0861a40e0036ad53e10c35ba41a9f0861a40e04d6b1d3e10c35ba41a9f2b8430d20706a7c21c6c34818d8014f8430d204c5a7c21869015881a9f0861ae520706a7c8610f161a41a9f0861a40e02e6
  | 5, 0, 14 => 0xa7c2186bf481c18014f843a9207050042186701f02169f0861a40e0536a7c21c6c35f241a9f0861a40e0456a7c21869031975a9f0861add20596a7c21869038081800c3481c032085a7c21869038061a9f0861a40e00760053e10c35b95169f0861a40c6196a7c21c6c35ba418014f8430d5e635
  | 5, 0, 15 => 0xa7c21e2c3419c18014f8430d200d5a7c2186b748131a9f0878b8d86906a7c2198c3481c1a9f2b90c2186906000029f086ea4129f098430d20706a7c2206c3481c1a9f0871b6586906a7c218690319318014f8ec21869050053e110261a414014f9230d20705a7c218690380fda9f0861add20196
  | 5, 1, 0 => 0xa7c86110361a41a9f0861a40e0506a7c218690381798014f8430d6e905a7c7610c34818d8014f94b0d20705a7c21cac3481c1a9f3b61af920706a7c3610c3481c18014f8430d20635a7c6210c3481c1a9f0871b0d203e60053e7308481c16a14f8430d20706afd3e10c3459c1a9f086eb0d20706
  | 5, 1, 1 => 0xa7c21cec35d1c1a9f218430d205e6afd3e10c35ba41a9f0861add20636afd3e10c34818da9f0861a40e02760053e10c3480c94014f8436586905a7c218690431c1a9f2b8438d86906b353e10c3481c1ad14f8430d207060059e9f2161a4169f088130d6e906a7c218690319618014f8437520635
  | 5, 1, 2 => 0xa7c21e2c34818da9f0861a41127060053e10d561a4169f0861af520706a7c4210c3481c1acf638430d20706a7c2206e361a41a9f0861add36906a7c2186be5ba41ad14f90c21869060042186903b82169f0882b0d20706a7cae10c3439c1a9f0861af9206360059e06c3481c169f08813c586906
  | 5, 1, 3 => 0xa7c2186b7480f9a9f458430d20706a7c21c6c3481798014f84240e02b5a7c2186bc481c1a9f0873b0d20706b1d3e7b08481c1a9f0861a40c63e60053e10c34813569f0878b0d6e906a7c2186903b9c1a9f0861a410a706a7c218690380e9a9f378430d20706a7c2186903812da9f0861a6520706
  | 5, 1, 4 => 0xa7c2186901f0c98014f84331869050053d8690380656bf4f8430d6e706a7c21869031935a9f2b8430d20636b053e10c35ba41a9f3790c2186906a7c8610c348225a9f087530d20706a7c21869038111a9f0876b0d20706b3d3e56c3481c1a9f0861add4a906a7c218690461c18014f8430d20205
  | 5, 1, 5 => 0xa7ce610c3481c1a9f0861abd20706a7c2186903815d8014f8c42186905b3d3e06c3481c1a9f0861a40c6536a7d167b0861a41a9f0861a40e0546a7d16430861a41ac74f8438d207060053e4308480ad4014f93c2186705a7c8610c35e241a9f2b8430d6e9060053e10dd61a414014f8430ce03e5
  | 5, 1, 6 => 0xa7c21bac34818da9f0881b0d6e906a953e10c3481c1ac30861ae9207060053e42c34806569f0861a40e06b60058e10be481c169f0861a40e04f6a7c2206c34818dabf4f843c586706a7ce61103481c1ab34f8430d20706a7c21869038029a9f0871a40e0596a7c2186903b821a9f0861ae920706
  | 5, 1, 7 => 0xae4218690419c1a9f0861a4520706a7c21b4c3481c1a9f218430d74906a7c218690380058014f61a4032105a7cad8690439c1a9f458438d869060053e10e3480ad4014f8eb0d20705a7c21dc90459c1a9f218430d20546b3d7e10c3481c1a9f0865b0d20706a7c21c6c3482158014f90c21863e5
  | 5, 1, 8 => 0xa7c21a2c3481c1a9f0861a40e0046a7c9210c3481c18014f71b0d20195a8d3e10c3481c1a9f0878a4106706a7c2186a9481c1a9f0867b0d20706a7c2186ae481c1a9f0861add205e6afd3e5708619c1a9f086c30d20706a7c21869038009a9f3b8430d20706a7cf656c3481c1a9f0861a40c65e6
  | 5, 1, 9 => 0xb1d3e10c3481ada9f2b843c586706a7cf610f1481c1a9f0871b0d74906a7c21869038105a9f178430d207060053e10c3481dd6cf4f8430d207060053e6f0861a414014f8430d204b5a7c21c6c3481518014f8430d329050053e10e3618f969f0861ab5207060053e1090260ad69f1d61a40e0636
  | 5, 1, 10 => 0x57e9f0861add4014f843b920705a7c21869038171acf4f90c2186906a7c2186ae4822da9f2161a40e05e60053e10c3260f969f298430d20706b1d3e10be481c18014f9eae920705a7c2186a94821da9f0861a40e02b60053d8690260656c94f8430d20706004218690380214014fa2c2186905
  | 5, 1, 11 => 0xad42186903818da9f278440d867060053e10c357a414014f842dd202b5a7c8610c3480ada9f088330d207060048610c34802169f0861a41067060058e9f0871a414014f84240c62b5a7c218690381a5abf0861a4116706b1d3e10f1481c1a9f268430d20706a7cde10c35ba41a9f218bc2186906
  | 5, 1, 12 => 0x2cf0881b0d20706
  | 6, 0, 0 => 0xa7c2186b7481c18014f90c2186905afd3e10c3481c1a9f0861a40e06360053e10c3481c169f0861a40e04c6a7c21869038065a9f0861a40e0596a7c21c6c3481c1ab54f8430d20706b1d3e10c3481c1a9f0861a40e0086a7c218690459c1a9f3d8430d20706a7c8610c3481c1a9f0861a410e706
  | 6, 0, 1 => 0xb3d3e10c3481c1a9f0861ae920706a7c218690381518014f8430ce03e50053d8690380654014f84240e02b5a7c218690381798014f8430d6e9050053e10c34818d69f0881b0d20706a7cae10c3481c18014f8430d204c5a7c218690380f98014f8438d86905a7c21e2c3481c1a9f0861af920706
  | 6, 0, 2 => 0x29f0861a4106706a7c218690380ad8010861a40e0085
  | 7, 0, 0 => 0x14f8430d20705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000007e000003f071c7101c71c1ffe043f03f801fff
  | 0, 1 => 0x1e07fffc01c7781f81003803e001fc0003887ffff
  | 0, 2 => 0x3fe2007e0000fc0001c7f0000fc0001f838e38801c71
  | 0, 3 => 0x1ff81ffc70077fe0010e0003ffffffc0ffff80000
  | 0, 4 => 0xfc0001c01fc0003f00007e0000fc1c71c438e38870071
  | 0, 5 => 0xf1c701ffffffc00007fffffffc0ffe000003f03887e000
  | 0, 6 => 0x3f00007e0038e38871c710e38e21c7004000007fff81
  | 0, 7 => 0xfffffffffe07c000007fc010fc0001f800038fc0801f80
  | 0, 8 => 0x7000001f8000077ffffff000001f8003ffffff80000
  | 0, 9 => 0xffc7ffe3ffffffffff8e38ef000001f800007000001f80
  | 0, 10 => 0x1c01c400e38800070000000000000000007fff8f
  | 0, 11 => 0xe00e21c000000000001c700e38020071c400e00000000
  | 0, 12 => 0x1c700438038801c710000001c700038038071c01
  | 0, 13 => 0xe38001c01c038000001c7000380000000000038000000
  | 0, 14 => 0xffffe1ff1c438ff8871c7f0fffe21ff1fc38fff871c71
  | 0, 15 => 0xff8e21c7fc7ffe3f87fc710e38fffc7ffc38ff8871c7f
  | 1, 0 => 0x38000000000000000000000007ffff1
  | 1, 1 => 0x7000000000000000038000000
  | 1, 2 => 0xe00fe0001fbc0fff801c7f0000fc0001fc3ffff80007e
  | 1, 3 => 0x1c71c400000071c71003800000003c71ff7fe07f
  | 1, 4 => 0xe38e2000000380000000000038fc0001f80003f071c71
  | 1, 5 => 0xfc1c71c400000071c710e00fc0001f838e38800000
  | 1, 6 => 0xe38fe1c01f838e388700000038fc0001f838e38801c00
  | 1, 7 => 0x380000000000000001c000000000000000000007ffff
  | 1, 8 => 0x3fe2007e0000fc087ffff003f0000000000000000000
  | 1, 9 => 0x3fe0007e0000fc078ff8effff021c7e0400fc0781fff
  | 1, 10 => 0x3f001c71c438e388000000e38e200000038000000000
  | 1, 11 => 0x3fe0007e0000fc0071c710000e01c71c400000071f80
  | 1, 12 => 0xfc0001f80000007ffff0e3fe21c7e0038e38870000
  | 1, 13 => 0xfc007e000003f000000003f00007e0000fc000007e
  | 1, 14 => 0x3f001c71fc0003f00007e0000fc1c71c400fff001f80
  | 1, 15 => 0x3f001c71fc0003f071c710000001c7fc400fc0001f80
  | 2, 0 => 0x700000000001c7ffc00fff071ff1
  | 2, 1 => 0xff8021f8003ff03f87e0710fc0001f80043ffff87e000
  | 2, 2 => 0x1ff0003f00007e0700fc0001f8003ff1c77fff81
  | 2, 3 => 0xfc0e01f80003f000071c710038001c71c400038071c71
  | 2, 4 => 0xfc0000003f00007e0000fc0001ffffc3fe3887fc00
  | 2, 5 => 0xff8e21f80003f00007e0000fc0fc1f80003f00000007e
  | 2, 6 => 0xff8fe1f81f83fe3887e0000e38fe0001f838e38800000
  | 2, 7 => 0xe38e20000003ffc007e0000fc000007e0000fc0000000
  | 2, 8 => 0x3f000001f83fff887ff800ff8e21f800038ff8801f80
  | 2, 9 => 0xf000001ffffc3f000001f800000fc0000003ffff07e000
  | 2, 10 => 0xf00001e001c3c0000780000f1c71dfffe07ff03ff81fff
  | 2, 11 => 0xf000fde00003c0000780000f00001fc71c7f8000781c00
  | 2, 12 => 0xffc001e07ffbc00007f1ff1f03f01e00003c00007f1c7f
  | 2, 13 => 0x1fffe03ff03f7ffc71
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d2480936480925b030c3000c30c09240009012000492
  | 0, 1 => 0x102082c01a698014528120110200260012440020836db6
  | 0, 2 => 0x502da6897e4900b491814db2249fc40136858e38881451
  | 0, 3 => 0x1800834680b2850064c8001180002edfffdc0b6db81249
  | 0, 4 => 0x8b40487481b48927f1124fe2240d83451c4786388d0061
  | 0, 5 => 0xc18601f6dbffe4924dfedffbb40db7201266d032c7e924
  | 0, 6 => 0x44bf24896c0078c308e1c511e386238600460800e2cb00
  | 0, 7 => 0xdfff6fbb6c0764900ced9018fd2491b240172d80a25f92
  | 0, 8 => 0x4087044492f8810477ffb6df924931fa493f6fedfc9249
  | 0, 9 => 0xfbc7dfe3df7f9f7df70e38ee104110fa49207082224f92
  | 0, 10 => 0x410003411c448a38810470000080040080002087efb8f
  | 0, 11 => 0x1e10c21c208020000031c701c382228714410e08001000
  | 0, 12 => 0x1828a2386104688308c14511820821c70c0386380f1821
  | 0, 13 => 0x1e38e23c71c478c308f1c711c38a238610468a388d1061
  | 0, 14 => 0x1efbee3df5d47aef98f3cf71ebae23cf1d478e798f1c71
  | 0, 15 => 0x9fbae2bd7dc6fde3ecfbc753e78fafc7bed78f799f1cfb
  | 1, 0 => 0x24048000000082790004d2000924000000000006fdf71
  | 1, 1 => 0x2249fc4481b08026d1104782000900492d80923a012064
  | 1, 2 => 0x3a49fe7493fdc9b7f9934ff3269fe6493fc9b6ff1124fe
  | 1, 3 => 0x1829a63c71c4608208f1c7104392400524b8f3ff5da4ff
  | 1, 4 => 0x1e38e2304104394120520242679fc44d3f89967f0f1cf3
  | 1, 5 => 0x3a69fe7c71e4e08248f3cf72e59fc5493f879e3a8d3065
  | 1, 6 => 0x3e79fe7cf3fcf9e3e9f386d3e79fe7cf3fcf8e7d9e1cdb
  | 1, 7 => 0x443c20804800126c9025d1004b200092400000001f7dff
  | 1, 8 => 0x54bfa6a97f4d52fc9a37fb644bf24897e4912d80201692
  | 1, 9 => 0x46bfe4897f491afd972ff9eddbf26b97e4d72fc9ba5fdb
  | 1, 10 => 0x4cbf243d77cc7aeb88e59411e38e23041043a490064900
  | 1, 11 => 0x5ebfe6bd7fcd72fe9af1ef35a2de6bc79c560920a75fb2
  | 1, 12 => 0x26dbfc4493f81b4922f7ff75ebfe6bd7fcd7afb8af5b61
  | 1, 13 => 0x66fffcc97f6989b7f30124846ffec8dfed912fc9137dfe
  | 1, 14 => 0x4eff6c7df7fcfbeff9d34ff2edbfc3df5d59bfff337ffe
  | 1, 15 => 0x7cbfb6fcfbfde9b7fbf1e79782492bdffdd7bffbae5fd3
  | 2, 0 => 0x8fd2491b24022d012478820890000fdfffdfbfffbf5ffb
  | 2, 1 => 0x9ff24b3fe496ff4b6cfe9659fd2cb3fa4963f6db47e924
  | 2, 2 => 0x9920831ff4d23fc9247ed748fd2c91fb4d3bf5d76ffb25
  | 2, 3 => 0x9ffaeb3ff5d67fcb2cfdd719dbaa33ef1d66da3acf9c71
  | 2, 4 => 0xab49fd5201223f6fb47edb68fd2493ff7de7febacffd75
  | 2, 5 => 0x9ffbef3ff7de7fcb2c7fdb6afdbfd5fb7fabf4b657edfe
  | 2, 6 => 0xbffbff7ff7feffebedff96dbf79ff76d3fefce3cdc9049
  | 2, 7 => 0xdf3ce3b249073ffdb67ffb6cff6499ffedb36fc9649200
  | 2, 8 => 0xedbfb5d6dbfb7fffbeffff7dffeebbfed977eff9eedfd3
  | 2, 9 => 0xf92493ffffffffdb6fedfdbfb6dfff24927bffff77fb6c
  | 2, 10 => 0xfd3493f659e7ec934fc9659f9e79ffb6d27ed936fc96db
  | 2, 11 => 0xfb6dfff6dbffed936fc96dbf92493fe79e7fcd34fe9e59
  | 2, 12 => 0xfff6dbffffffffdb6ffdffbfdbfb7fb7f6ff6da4ffbeff
  | 2, 13 => 0x1fffffffffffffff7d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 363 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 363 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 363 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 363 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_20_L8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_20_L8 goalM u ys) : RunD dom_x01_20_L8 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_20_L8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_32 : ∀ i, 32 ≤ i → i < 42 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 10 32 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 42 → Z 2 i = true := (range_split z2_0 z2_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_64 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_96 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_128 : ∀ i, 128 ≤ i → i < 160 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_160 : ∀ i, 160 ≤ i → i < 192 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_192 : ∀ i, 192 ≤ i → i < 224 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_224 : ∀ i, 224 ≤ i → i < 256 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_256 : ∀ i, 256 ≤ i → i < 288 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_288 : ∀ i, 288 ≤ i → i < 317 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 29 288 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 317 → Z 3 i = true := (range_split (range_split (range_split z3_0 z3_32) (range_split z3_64 (range_split z3_96 z3_128))) (range_split (range_split z3_160 z3_192) (range_split z3_224 (range_split z3_256 z3_288))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_96 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_128 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_160 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_192 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_224 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_256 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_288 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_320 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_352 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_384 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_416 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_448 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_480 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_512 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_544 : ∀ i, 544 ≤ i → i < 576 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_576 : ∀ i, 576 ≤ i → i < 608 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_608 : ∀ i, 608 ≤ i → i < 640 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_640 : ∀ i, 640 ≤ i → i < 657 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 640 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 657 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_32) (range_split z4_64 (range_split z4_96 z4_128))) (range_split (range_split z4_160 z4_192) (range_split z4_224 (range_split z4_256 z4_288)))) (range_split (range_split (range_split z4_320 z4_352) (range_split z4_384 (range_split z4_416 z4_448))) (range_split (range_split z4_480 (range_split z4_512 z4_544)) (range_split z4_576 (range_split z4_608 z4_640)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_320 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_352 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_384 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_416 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_448 : ∀ i, 448 ≤ i → i < 449 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 448 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 449 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_32 z5_64)) (range_split (range_split z5_96 z5_128) (range_split z5_160 z5_192))) (range_split (range_split (range_split z5_224 z5_256) (range_split z5_288 z5_320)) (range_split (range_split z5_352 z5_384) (range_split z5_416 z5_448))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 32 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 z6_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
def RootG (s : Nat) : Bool :=
  scr dom_x01_20_L8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 7 → RunD dom_x01_20_L8 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_20_L8 roots_x01_20_L8 goal_x01_20_L8 8 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_20_L8

theorem low_x01_20_L8 : Lower dom_x01_20_L8 roots_x01_20_L8 goal_x01_20_L8 8 := S_x01_20_L8.noCircuit

def dom_leaf : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_leaf : Nat := goal_all
def roots_leaf : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_leaf
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (64, 66), (64, 72), (65, 67), (65, 73), (65, 81), (65, 97), (80, 81), (80, 82), (80, 88), (80, 112), (96, 97), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 3, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 64, 64, 65, 65, 65, 65, 80, 80, 80, 80, 96, 96, 96, 96]
def r2sG : List Nat := [66, 67, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 24, 48, 25, 49, 81, 26, 50, 82, 27, 51, 83, 40, 48, 41, 49, 97, 42, 50, 98, 43, 51, 99, 66, 72, 67, 73, 81, 97, 81, 82, 88, 112, 97, 98, 104, 112]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_leaf.map (· &&& dom_leaf)
def goalM : Nat := goal_leaf &&& dom_leaf
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 0 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 0 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 0 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa3fec6
  | 6, 0 => 0xa3fec6
  | 7, 0 => 0xa3fec6
  | 8, 0 => 0xa3fec6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 8, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x00_20_L7 roots_x00_20_L7 7 s ws hint
  | 1 => checkCutEntry dom_x01_20_L8 roots_x01_20_L8 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_leaf goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x00_20_L7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_20_L8 _ hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_leaf goalM u ys) : RunD dom_leaf goalM u (ori ys) := h

def Z (s : Nat) := bar dom_leaf goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
theorem z8 : ∀ i, 0 ≤ i → i < 0 → Z 8 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_leaf goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 8 → RunD dom_leaf goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_leaf roots_leaf goal_leaf 9 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_leaf

theorem low_leaf : Lower dom_leaf roots_leaf goal_leaf 9 := S_leaf.noCircuit

def dom_T : Nat := 0xffffffffffffffffffffffffffffffff
def goal_T : Nat := 0xfffffffefffefffcfffffff0fff00000fffffffefffefffcfffffff0fff00000
def roots_T : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_T : Lower dom_T roots_T goal_T 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_leaf

def target (x : Fin 7 → Bool) : Bool := (340282366841709091967950422923495342080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_T.testBit r.val = true →
    roots_T.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_T.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_T, Avail mask256 roots_T v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_T hfan 0 roots_T roots_T rfl hsup0
  set out := (execN C.gates roots_T).getD C.output 0
  have hout : out &&& dom_T = goal_T &&& dom_T := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_T.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_T < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_T r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_T).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_T)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_T).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_T &&& mask256 = dom_T := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_T = goal_T &&& dom_T := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_T, hd63, hout]
  have hncT : ¬ IsConst dom_T goal_T := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_T (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_T roots_T w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_T, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_T roots_T 0 roots_T from rfl) hwsD
  have hL := low_T q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_108646__k10.Helpers

theorem PEqualNP.Outside.V_meta_108646__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841709091967950422923495342080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841709091967950422923495342080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108646__k10.Helpers.upper, PEqualNP.Outside.V_meta_108646__k10.Helpers.lower⟩
