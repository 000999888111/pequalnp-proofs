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

namespace PEqualNP.Outside.V_meta_78321__k10_aux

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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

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

def sprW (x : Nat) : Nat := (((x >>> 0) &&& 65535) <<< 0) ||| (((x >>> 16) &&& 65535) <<< 32) ||| (((x >>> 32) &&& 65535) <<< 64) ||| (((x >>> 48) &&& 65535) <<< 96)

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xaa88aa8888008800aa88aa8888008800aa88aa8888008800aa88aa8888008800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xeaa8eaa8e8a0e8a0eaa8eaa8e8a0e8a0eaa8eaa8e8a0e8a0eaa8eaa8e8a0e8a0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xee88ee8888008800aa88aa8888008800ee88ee8888008800aa88aa8888008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xe8e8e8e8a0a0a0a0a8a8a8a8a0a0a0a0e8e8e8e8a0a0a0a0a8a8a8a8a0a0a0a0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555000055550000555500005555
def goal_62 : Nat := 0xccc0ccc0c000c000c000c000c000c000ccc0ccc0c000c000c000c000c000c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeee8eee8e8a0e8a0eaa8eaa8e8a0e8a0eee8eee8e8a0e8a0eaa8eaa8e8a0e8a0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S15_pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def S15_r1sG : List Nat := [1, 3, 3, 4, 6, 6, 9, 9, 10, 10, 12, 12]
def S15_r2sG : List Nat := [5, 7, 11, 5, 7, 14, 11, 13, 11, 14, 13, 14]
def S15_mpG : Nat := 0xfff
def S15_pool6G : List Nat := []
def S15_xsM : List Nat := roots_15.map (· &&& dom_15)
def S15_goalM : Nat := goal_15 &&& dom_15
def S15_NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def S15_HT : Nat → Nat → Nat
  | 2, 0 => 0xc0cd479c
  | 3, 0 => 0xc0cd479cb64cd90557e3d3b0
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def S15_dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000cccc000000000000f0f0000000000000cc00000000000000aaaa
  | _, _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0x88388848984
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def S15_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S15_wireAt (i : Nat) : Nat := sprW (fld (S15_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S15_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireAt (fld ids 3 0) :: S15_stateWires n (ids >>> 3)
def S15_S (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWires (packed &&& 15) (packed >>> 4)

def S15_wireSAt (i : Nat) : Nat := if i < 5 then S15_wireAt i else 0
def S15_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S15_wireSAt i; (w, projBit S15_r1sG w, projBit S15_r2sG w)
theorem S15_wireDAt_eq (i : Nat) :
    S15_wireDAt i = (let w := if i < 5 then S15_wireAt i else 0; (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl
def S15_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S15_wireDAt (fld ids 3 0) :: S15_stateWiresD n (ids >>> 3)
def S15_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireSAt (fld ids 3 0) :: S15_stateWiresS n (ids >>> 3)
def S15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresD (packed &&& 15) (packed >>> 4)
def S15_SS (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S15_stateWiresD_eq (n ids : Nat) :
    S15_stateWiresD n ids = (S15_stateWiresS n ids).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S15_stateWiresD, S15_stateWiresS, S15_wireSAt, S15_wireDAt_eq, ih]
theorem S15_SD_eq (s j : Nat) :
    S15_SD s j = (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) :=
  S15_stateWiresD_eq _ _

def S15_htAt (s i : Nat) : Nat := fld (S15_HT s (i / 64)) 32 (i % 64)
def S15_idxH (s h : Nat) : Nat := bsr (S15_htAt s) h 3 0 (S15_NN s)
def S15_idx (s : Nat) (zs : List Nat) : Nat := S15_idxH s (hk 0 zs)
def S15_CN : Nat → Nat
  | _ => 0
def S15_CH : Nat → Nat → Nat
  | _, _ => 0
def S15_CV : Nat → Nat → Nat
  | _, _ => 0
def S15_chAt (s i : Nat) : Nat := fld (S15_CH s (i / 64)) 32 (i % 64)
def S15_cidxH (s h : Nat) : Nat := bsr (S15_chAt s) h 1 0 (S15_CN s)
def S15_cidx (s : Nat) (zs : List Nat) : Nat := S15_cidxH s (hk 0 zs)
def S15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S15_cidxH s h
  decide (i < S15_CN s) && (S15_chAt s i == h) && S15_checkCutByIdx s ws (fld (S15_CV s (i / 32)) 52 (i % 32))

def S15_cutHit (s : Nat) (ws : List Nat) : Bool := S15_cutHitH s (hk 0 ws) ws

theorem S15_cutHitH_sound {u ys} (h : S15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S15_cutHit_sound {u ys} (h : S15_cutHit u ys = true) : ¬ RunD dom_15 S15_goalM u ys := S15_cutHitH_sound h

def S15_symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem S15_symsG_ok : S15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms S15_goalM == S15_goalM)) = true := by decide +kernel
def S15_ori (zs : List Nat) : List Nat := pickMin 0 zs S15_symsG zs (hk 0 zs)
theorem S15_ori_ok {u ys} (h : RunD dom_15 S15_goalM u ys) : RunD dom_15 S15_goalM u (S15_ori ys) :=
  pickMin_runD 0 ys h S15_symsG ys (hk 0 ys) S15_symsG_ok h

def S15_Z (s : Nat) := bar dom_15 S15_goalM S15_pairsG S15_r1sG S15_r2sG S15_mpG S15_SD S15_SS S15_NN S15_htAt S15_idxH S15_ori 0 S15_pool6G S15_cutHitH s
private theorem S15_z0 : ∀ i, 0 ≤ i → i < 0 → S15_Z 0 i = true := by omega
private theorem S15_z1 : ∀ i, 0 ≤ i → i < 0 → S15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z2 : ∀ i, 0 ≤ i → i < 1 → S15_Z 2 i = true := span_ok (by decide +kernel : span (S15_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z3 : ∀ i, 0 ≤ i → i < 3 → S15_Z 3 i = true := span_ok (by decide +kernel : span (S15_Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z4 : ∀ i, 0 ≤ i → i < 1 → S15_Z 4 i = true := span_ok (by decide +kernel : span (S15_Z 4) 1 0 = true)
theorem S15_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S15_NN s, S15_Z s i = true := by
  interval_cases s
  · exact fun i hi => S15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z4 i (Nat.zero_le i) hi
def S15_RootG (s : Nat) : Bool :=
  scr dom_15 S15_goalM s S15_pool6G S15_xsM || S15_cutHit s (S15_ori S15_xsM) || found S15_SS S15_NN S15_idx s (S15_ori S15_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S15_rootChecked : span S15_RootG 2 3 = true := by decide +kernel

theorem S15_proper_failG : ∀ zs ∈ S15_xsM.sublists, zs ≠ S15_xsM → unorientedCov S15_pairsG zs = false := by decide +kernel

theorem S15_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 S15_goalM s S15_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S15_rootChecked s hmin (by omega)
  unfold S15_RootG at hr
  rw [scr_no S15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S15_cutHit_sound hcut (S15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S15_SD_eq (by decide +kernel) S15_ori_ok S15_cutHitH_sound S15_checked s hs _ hf.1 (Run.perm hf.2 (S15_ori_ok h))

theorem S15_noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S15_xsM ∧ ws.Perm zs := by
    refine ⟨S15_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S15_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S15_xsM
  · subst heq; exact S15_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S15_pairsG (by decide +kernel) hrun'
    have hbad := S15_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S15_noCircuit

def S27_pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 41), (10, 11), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43)]
def S27_r1sG : List Nat := [3, 3, 9, 9, 10, 33, 33, 34, 40, 42]
def S27_r2sG : List Nat := [11, 35, 11, 41, 11, 35, 41, 35, 41, 43]
def S27_mpG : Nat := 0x3ff
def S27_pool6G : List Nat := []
def S27_xsM : List Nat := roots_27.map (· &&& dom_27)
def S27_goalM : Nat := goal_27 &&& dom_27
def S27_NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def S27_HT : Nat → Nat → Nat
  | 2, 0 => 0x17880f79
  | 3, 0 => 0x67d9f5dd3869959f
  | 4, 0 => 0x3869959f
  | _, _ => 0
def S27_dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000f0f0000000000000c0c0c0c000000000a0a0a0a000000000f000f00000000000a0a00000000000008080808
  | _, _ => 0
def S27_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0xb1e4aa34
  | 4, 0, 0 => 0xaa34
  | _, _, _ => 0
def S27_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S27_wireAt (i : Nat) : Nat := sprW (fld (S27_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S27_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireAt (fld ids 3 0) :: S27_stateWires n (ids >>> 3)
def S27_S (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWires (packed &&& 15) (packed >>> 4)

def S27_wireSAt (i : Nat) : Nat := if i < 7 then S27_wireAt i else 0
def S27_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S27_wireSAt i; (w, projBit S27_r1sG w, projBit S27_r2sG w)
theorem S27_wireDAt_eq (i : Nat) :
    S27_wireDAt i = (let w := if i < 7 then S27_wireAt i else 0; (w, projBit S27_r1sG w, projBit S27_r2sG w)) := rfl
def S27_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S27_wireDAt (fld ids 3 0) :: S27_stateWiresD n (ids >>> 3)
def S27_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireSAt (fld ids 3 0) :: S27_stateWiresS n (ids >>> 3)
def S27_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresD (packed &&& 15) (packed >>> 4)
def S27_SS (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S27_stateWiresD_eq (n ids : Nat) :
    S27_stateWiresD n ids = (S27_stateWiresS n ids).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S27_stateWiresD, S27_stateWiresS, S27_wireSAt, S27_wireDAt_eq, ih]
theorem S27_SD_eq (s j : Nat) :
    S27_SD s j = (S27_SS s j).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) :=
  S27_stateWiresD_eq _ _

def S27_htAt (s i : Nat) : Nat := fld (S27_HT s (i / 64)) 32 (i % 64)
def S27_idxH (s h : Nat) : Nat := bsr (S27_htAt s) h 3 0 (S27_NN s)
def S27_idx (s : Nat) (zs : List Nat) : Nat := S27_idxH s (hk 0 zs)
def S27_CN : Nat → Nat
  | _ => 0
def S27_CH : Nat → Nat → Nat
  | _, _ => 0
def S27_CV : Nat → Nat → Nat
  | _, _ => 0
def S27_chAt (s i : Nat) : Nat := fld (S27_CH s (i / 64)) 32 (i % 64)
def S27_cidxH (s h : Nat) : Nat := bsr (S27_chAt s) h 1 0 (S27_CN s)
def S27_cidx (s : Nat) (zs : List Nat) : Nat := S27_cidxH s (hk 0 zs)
def S27_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S27_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S27_cidxH s h
  decide (i < S27_CN s) && (S27_chAt s i == h) && S27_checkCutByIdx s ws (fld (S27_CV s (i / 32)) 52 (i % 32))

def S27_cutHit (s : Nat) (ws : List Nat) : Bool := S27_cutHitH s (hk 0 ws) ws

theorem S27_cutHitH_sound {u ys} (h : S27_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 S27_goalM u ys := by
  unfold S27_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S27_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S27_cutHit_sound {u ys} (h : S27_cutHit u ys = true) : ¬ RunD dom_27 S27_goalM u ys := S27_cutHitH_sound h

def S27_symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem S27_symsG_ok : S27_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms S27_goalM == S27_goalM)) = true := by decide +kernel
def S27_ori (zs : List Nat) : List Nat := pickMin 0 zs S27_symsG zs (hk 0 zs)
theorem S27_ori_ok {u ys} (h : RunD dom_27 S27_goalM u ys) : RunD dom_27 S27_goalM u (S27_ori ys) :=
  pickMin_runD 0 ys h S27_symsG ys (hk 0 ys) S27_symsG_ok h

def S27_Z (s : Nat) := bar dom_27 S27_goalM S27_pairsG S27_r1sG S27_r2sG S27_mpG S27_SD S27_SS S27_NN S27_htAt S27_idxH S27_ori 0 S27_pool6G S27_cutHitH s
private theorem S27_z0 : ∀ i, 0 ≤ i → i < 0 → S27_Z 0 i = true := by omega
private theorem S27_z1 : ∀ i, 0 ≤ i → i < 0 → S27_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z2 : ∀ i, 0 ≤ i → i < 1 → S27_Z 2 i = true := span_ok (by decide +kernel : span (S27_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z3 : ∀ i, 0 ≤ i → i < 2 → S27_Z 3 i = true := span_ok (by decide +kernel : span (S27_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z4 : ∀ i, 0 ≤ i → i < 1 → S27_Z 4 i = true := span_ok (by decide +kernel : span (S27_Z 4) 1 0 = true)
theorem S27_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S27_NN s, S27_Z s i = true := by
  interval_cases s
  · exact fun i hi => S27_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z4 i (Nat.zero_le i) hi
def S27_RootG (s : Nat) : Bool :=
  scr dom_27 S27_goalM s S27_pool6G S27_xsM || S27_cutHit s (S27_ori S27_xsM) || found S27_SS S27_NN S27_idx s (S27_ori S27_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S27_rootChecked : span S27_RootG 2 3 = true := by decide +kernel

theorem S27_proper_failG : ∀ zs ∈ S27_xsM.sublists, zs ≠ S27_xsM → unorientedCov S27_pairsG zs = false := by decide +kernel

theorem S27_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 S27_goalM s S27_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S27_rootChecked s hmin (by omega)
  unfold S27_RootG at hr
  rw [scr_no S27_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S27_cutHit_sound hcut (S27_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S27_SD_eq (by decide +kernel) S27_ori_ok S27_cutHitH_sound S27_checked s hs _ hf.1 (Run.perm hf.2 (S27_ori_ok h))

theorem S27_noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S27_xsM ∧ ws.Perm zs := by
    refine ⟨S27_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S27_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S27_xsM
  · subst heq; exact S27_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S27_pairsG (by decide +kernel) hrun'
    have hbad := S27_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S27_noCircuit

def S31_pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (3, 35), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def S31_r1sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 33, 33, 34, 36, 38, 38, 40, 42, 42, 44, 44]
def S31_r2sG : List Nat := [5, 7, 11, 35, 5, 7, 14, 11, 13, 41, 11, 14, 13, 14, 35, 37, 41, 35, 37, 39, 46, 41, 43, 46, 45, 46]
def S31_mpG : Nat := 0x3ffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 3 => 14
  | 4 => 66
  | 5 => 112
  | 6 => 18
  | 7 => 1
  | _ => 0
def S31_HT : Nat → Nat → Nat
  | 3, 0 => 0xc203bae3aa693a946f75a56a6aea7bb063cf62df504017cd412fb58b40e16b26369331e124e83a24225a398312b58d170d3ef4030369cc4c
  | 4, 0 => 0xf042fba6ef5ea6e4e9370295e14a81d3d87e5f8ed51358c8d2bb323fcb17515ec5ea423bc4efad0fc4bbf875ba40534eb7b460ecb22134509d446fa699c9208897a03943948a2d31934bb848918b24c28aa6e66f8a79b953818460cd7f5a0d1a78fd1a2074bf80bf6df8b9b26b9134b169a34aa6665f90e964d33bad63cb0256562cb3674cb0f50d4c5286964c36cc23474aa93d46a8b7194557fea73fb0a4863e2c55fa3bf0cad63a94ae712a8ea8492a05c55e286e4b2e23460c4a230353b72008ff50183d1b9217ee37b1165fe773163312ce15c2191811fb318c110d911510ae03340fa8ef620e76f27008d3c69908bbdaa906f6f7920215b14e0012f3a3
  | 4, 1 => 0xfef6d3e3f04c9de5
  | 5, 0 => 0x6ce020e06bf371d967219c70638a0212605025a9578aea25573077e9537b750150ec74e04f45f8dd4f36a8fa4617139e449ae759443e8d7142be05b73f84ea353f42ac8c3c699caa3c08d0233aad9414396f66ea36dbc10035ad773a34a7db2630e710b82feb7fd12d532f8b2ac1145c2a8e380129d739eb28b930c126e19bf923941d5b237793bd228b45be226161931eb3ccb41e8492181a28bff419fcdcbd19e066be17fa5bd41614cd9614de6d0414abc54611dce5640fa8ef620f49110e0f1d1a690d8eb3d30d8a786309dfeacd0925eb81067ca09706619de20628cfec058fe4650514ee4f04b0da3b0352024a0301517902a1645a0244b86501041541
  | 5, 1 => 0xffc986c7fb6b3818f71d06d6f518ad3cf146d474f08a0cd9e432be98dcbcbfbbd9e1654ed82eccbbd6b34f7ad51358c8d0d157b6d08351f3cc15f4c6cb17515ec4efad0fbfeb6912b56b9880b49d7906b4931f91a522d89fa4461305a3ae2370a238cb5fa145a79a9b011ef598fa57c196690573934b6f31907824a9901184768f6d2d8d8eb098a68e7b60388b6a6caa8b68f1f6819f81f97ffebd7f7df175d97bde9db27bd23fab7b0c15be7ad601e678fd1a207855a13873222f116fe852a8
  | 6, 0 => 0xd975ad84d0d157b6cec1e1d5bcaa8a54983672417bde9db26f36f0fe6bca2ef067219c705f9ec3ff578aea253f42ac8c3c6da0a33c08d0233b576e7914de6d04058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def S31_dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aa00aa0000000000ff00ff0000000000eeee000000000000ffff000000000000ee00ee0000000000e0e0e0e00000000088888888
  | 0, 1 => 0xaaaaaaaa00000000fafaf0f000000000faf0faf000000000aaaaa0a000000000cc88cc8800000000aaa0aaa000000000ffaaf0a000000000f0f0f0f0
  | 0, 2 => 0xff00f00000000000cccccc0000000000aaaaa8a000000000ffccf0c000000000cc00cc0000000000aaa8aaa800000000ffccffcc00000000eeaacc00
  | 0, 3 => 0xffff550000000000ffffcc0000000000ffaaffaa00000000ffff555500000000ccccccc000000000ccccc0c000000000aaaaa8a800000000ccccc8c8
  | 0, 4 => 0xfe00fe0000000000f0a0f0a000000000fcfcfcfc00000000aaaa000000000000ffaa000000000000fffff0f000000000eeeeeeee00000000fffff5f5
  | 0, 5 => 0xffff880000000000f8f0f8f000000000eecceecc00000000cccccc8800000000ffff111100000000f1f1f1f100000000ff11ff1100000000eeeee0e0
  | 0, 6 => 0xfff0fff000000000ffffaaaa00000000ffff050500000000ff05ff0500000000fafa000000000000fa00fa0000000000c8c8c8c800000000eeaaeeaa
  | 0, 7 => 0xaaaa880000000000fffffcf000000000ffff003300000000ffcc000000000000aa88aa8800000000ffffccc000000000fffcfffc00000000a8a8a8a8
  | 0, 8 => 0x5555555500000000fffffcfc00000000aaaaaaa000000000fffffafa00000000ff00ff3300000000ffffff0000000000ffffcccc00000000ff00cc00
  | 0, 9 => 0xfefefefe00000000ffeeffee00000000f5f5f5f5000000004444444400000000ff55ff55000000000000ffff000000000f0f0f0f0000000033333333
  | 0, 10 => 0x505050500000000fafafafa00000000ffffaa00000000008800880000000000f8f8f8f80000000055ff55ff00000000ffffeeee0000000000550055
  | 0, 11 => 0x3300330000000000ccffccff00000000f3f3f3f30000000000aa00aa00000000aaffaaff0000000000ff00ff000000000000555500000000cccc8888
  | 0, 12 => 0xaaaa888800000000fcf0fcf00000000033ff33ff00000000ffffffcc000000000033003300000000000f000f00000000fc00fc0000000000ffff00ff
  | 0, 13 => 0xaaaa0000000000000f0f00000000fffffff00000000000003333
  | _, _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa3438c42e20b0f40a2039540a100804222080f40a20d194062099242e20d8f40a20c0c406080804282098f40a3838a4062058a412203864
  | 4, 0, 0 => 0xa100871ea0ce881619608510687a834e2038f56a144071ea882880f15418510b07a85101c7bf506216931ea702880e3d4288163d22c60a20d0f57c144071ea0da080e3d41a9101c7a8510852005
  | 4, 0, 1 => 0x70c4071ea1440748e142b310c47aaf0a2038f544144181ea8a0080e3d41854c2c7aab0a2038f57a144071eae82880e3d4188601c32c2802038f506155071ea1440718015005101c7a830a20c0f5
  | 4, 0, 2 => 0x6e147071ea202020e3d4a05101c7a834a2010f5441441b1ea0c4131eed4288501c7ab60a2038c506744070ca0c2880e654f85101c7a9d462038653c144161ea0c288363d4f11104c7a8510c47a45
  | 4, 0, 3 => 0xa208071ea88888263d5108041c7a830a84080506157071ea782880e3d51051a1c7a83222098f522f04131ea0c4020e3d41b9104c7a83642188f5062058f0ca0c2880e49511d101c32833a2038a5
  | 4, 0, 4 => 0x888263d22c40a2038c5
  | 5, 0, 0 => 0x6dc407263da1220a2038f6072c2880e3d8185a62038f6d2882880e3d9105101c78660674288163d8185101ec0f6000c2880f1d68830a2038f60a2038f491d81859e2038f606144071e2980050e3d249500884071f6962220a2038f6
  | 5, 0, 1 => 0x6144071f65a083802038f607599080e3d8003802038f506dce880e3d8003103e45a500144071e314005103e44a506144071fa18185cc2038f60a2038f48198185101c78060614407b63d80080e3d25a500702880e3d40030a3e4495
  | 5, 0, 2 => 0x6144071f21aa830a2038f606442880e3d8185101c7df60014407491d48bc0a2038f606e42880e3d81880e4c786606166880e3d80030a2188f58c0c2880e3d8185101c7dc606144071f8d80220a203c7506144300e3d8185101c7e76
  | 5, 0, 3 => 0x1438f93294185c22038f606742880e3d9105101c7c8644442880e3d8185101c98f606144071f8980051c2038f50a210840e3db0030a2038f606144071f4180030a223c8585042880e3d819d101c786606742880e198185101c7cc6
  | 5, 0, 4 => 0x6159080e3d8185100838f60644407263d82880e4c7a4644742880e3d818510b438f60614407343d8185101c7ea6000c2881f215105101c98f6061445e0e3d8f030a2038f6000ce880e194185101c7d460a2038f49218885101c7a46
  | 5, 0, 5 => 0xc4020e3d4185101c78c6380c2880e3d82d6662038f606144071f5d8e05101c7c764414407343d8005101e3ca544144071fa98185ba2038f63a144071e9180030a1e3c9506150810e3d8185101cb0f606144071f9591360a2038f6
  | 5, 0, 6 => 0x144071fad4185101c7bb6c80c2880e3d9105101c7c763c14407263d9b85101c7a4644144071e31a2030a2038f600702880f1d4005101c7ea506144071f49801e0a2038f506144071f1d81ce0a2038f60b584071e918003222098f5
  | 6, 0, 0 => 0xc2871f2541b70a2038f60616b080e3d80030a207c8500144071e915b030a2038f606742880e3d80220a2038f50614407263d8185101c7c86820c2880e3d81910a2038f6000c2880e3d4185101c7806000c2880f1d51030a2038f6
  | 6, 0, 1 => 0x144071f294185101c7c76
  | 7, 0, 0 => 0x30a2038f5
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def S31_wireAt (i : Nat) : Nat := sprW (fld (S31_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S31_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireAt (fld ids 7 0) :: S31_stateWires n (ids >>> 7)
def S31_S (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWires (packed &&& 15) (packed >>> 4)

def S31_wireSAt (i : Nat) : Nat := if i < 108 then S31_wireAt i else 0
def S31_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S31_wireSAt i; (w, projBit S31_r1sG w, projBit S31_r2sG w)
theorem S31_wireDAt_eq (i : Nat) :
    S31_wireDAt i = (let w := if i < 108 then S31_wireAt i else 0; (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl
def S31_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S31_wireDAt (fld ids 7 0) :: S31_stateWiresD n (ids >>> 7)
def S31_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireSAt (fld ids 7 0) :: S31_stateWiresS n (ids >>> 7)
def S31_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWiresD (packed &&& 15) (packed >>> 4)
def S31_SS (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S31_stateWiresD_eq (n ids : Nat) :
    S31_stateWiresD n ids = (S31_stateWiresS n ids).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S31_stateWiresD, S31_stateWiresS, S31_wireSAt, S31_wireDAt_eq, ih]
theorem S31_SD_eq (s j : Nat) :
    S31_SD s j = (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) :=
  S31_stateWiresD_eq _ _

def S31_htAt (s i : Nat) : Nat := fld (S31_HT s (i / 64)) 32 (i % 64)
def S31_idxH (s h : Nat) : Nat := bsr (S31_htAt s) h 8 0 (S31_NN s)
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 51
  | 5 => 75
  | 6 => 7
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | 2, 0 => 0x1ac78ac0
  | 3, 0 => 0xcf2f7e13c538e09190f4c7b7797c4bf77351092751a9568a4c8e2d0a3ef1af65356d5f052ee0f6d0112eaa53
  | 4, 0 => 0xfc8a108ee44287ecc640d33dc538e091bd7fabcfb7c2b786b625eb8eaf664f3baee3ca75abc6506ba77fcb109442bd899185cfda8b8311df889cef6b844e01b379d621c574b5d4b472d6345c6f36f0fe6daa3beb6afb89af6a11d46468c9c2e866916edf637ef8025f9ec3ff5b3f2d405432d557537b7501527452c1515e2097506e7f2e4c067c4248b261293b576e79362a5f562feb7fd12bc397a42856b88328003603243386d5226161931e52783b1d09f6e11b1f0c2e1a28bff415d6ddb414c22f710af1ee9b03c6e2dc
  | 5, 0 => 0xd4683e24cec1e1d5c7228b2abe8f3ee3bcaa8a54bc7dc7c7b942854cb8b5244fb0b497b9ae223ad8a37fac28a2db35a49fa9b1759bc5e5059836724196ac91618d9cd6c77f3856a27e7bab967b86ccb67a2ae7426f36f0fe6ccdcd166bca2ef06b6a5fa767cd6ed1631ce8a56199633c5f9ec3ff57be753e55d9e04753e31fd350ae33c7506e7f2e3fcfbbf33eeadb903c6da0a33b576e793940efa237397a4e362a5f5630378ef42f9f757d2f3d66202ece6e812d1da0a42c66de412c4a524727ff3301214b93ca1ff92f211d26e0d21aa424051720d1bf14f99a1c137fdc2e112d08c5106102220f0fbf240bf0396e0af1ee9b058847cc05616d1d023c9c4d
  | 5, 1 => 0xff779225fe6d716efd811e5cfaedbf6dfae0e8cef309375be7f4c43be0f1dfdadbed0874db303c9fd975ad84
  | 6, 0 => 0xdb303c9fa2db35a47f3856a22c66de4114f99a1c0bf0396e058847cc
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | 2, 0 => 0xc4100
  | 3, 0 => 0x3004020100000000c410000000200c0201000003008020100000000c4100000002004020100000000c410000000000c410000000000c4100000003008020100000000c4100
  | 4, 0 => 0xc410000000000c410000000000000010000000000000000000004010100000000c0101000000000000000000000000000000000040101000000000000000000000c410000000000c4100000000000000100000000c01010000000000001000000000000000000000000000000000040101000000000000000000000801010000000000000000000004010100000000c41000000000000001000000000000100000000c410000000000c0101000000000000100000000c4100000000000000000000000c4100
  | 4, 1 => 0x10000000000000000000000000100000000c41000000000000000000000000000100000000c010100000000c0101000000008010100000000c0101000000000000000000000401010000000000001000000000000000000000c410000000000c01010000000000000000000000000100000000c4100
  | 5, 0 => 0x100000000c010100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000c41000000000000000000000000000000000000c0101000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000c010100000000000010000000000000000000000000100000000000000000000040101
  | 5, 1 => 0x1000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001
  | 5, 2 => 0x10000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000000
  | 6, 0 => 0x1000000000000000000000000000000000000000000000000000000000000000010000000000001
  | _, _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) 32 (i % 64)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) h 8 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def S31_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S31_cidxH s h
  decide (i < S31_CN s) && (S31_chAt s i == h) && S31_checkCutByIdx s ws (fld (S31_CV s (i / 32)) 52 (i % 32))

def S31_cutHit (s : Nat) (ws : List Nat) : Bool := S31_cutHitH s (hk 0 ws) ws

theorem S31_cutHitH_sound {u ys} (h : S31_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 S31_goalM u ys := by
  unfold S31_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S31_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

def S31_symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem S31_symsG_ok : S31_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms S31_goalM == S31_goalM)) = true := by decide +kernel
def S31_ori (zs : List Nat) : List Nat := pickMin 0 zs S31_symsG zs (hk 0 zs)
theorem S31_ori_ok {u ys} (h : RunD dom_31 S31_goalM u ys) : RunD dom_31 S31_goalM u (S31_ori ys) :=
  pickMin_runD 0 ys h S31_symsG ys (hk 0 ys) S31_symsG_ok h

def S31_Z (s : Nat) := bar dom_31 S31_goalM S31_pairsG S31_r1sG S31_r2sG S31_mpG S31_SD S31_SS S31_NN S31_htAt S31_idxH S31_ori 0 S31_pool6G S31_cutHitH s
private theorem S31_z0 : ∀ i, 0 ≤ i → i < 0 → S31_Z 0 i = true := by omega
private theorem S31_z1 : ∀ i, 0 ≤ i → i < 0 → S31_Z 1 i = true := by omega
private theorem S31_z2 : ∀ i, 0 ≤ i → i < 0 → S31_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 14 → S31_Z 3 i = true := span_ok (by decide +kernel : span (S31_Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_64 : ∀ i, 64 ≤ i → i < 66 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 2 64 = true)
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 66 → S31_Z 4 i = true := (range_split S31_z4_0 S31_z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_64 : ∀ i, 64 ≤ i → i < 112 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 48 64 = true)
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 112 → S31_Z 5 i = true := (range_split S31_z5_0 S31_z5_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6 : ∀ i, 0 ≤ i → i < 18 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z7 : ∀ i, 0 ≤ i → i < 1 → S31_Z 7 i = true := span_ok (by decide +kernel : span (S31_Z 7) 1 0 = true)
theorem S31_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S31_NN s, S31_Z s i = true := by
  interval_cases s
  · exact fun i hi => S31_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z7 i (Nat.zero_le i) hi
def S31_RootG (s : Nat) : Bool :=
  scr dom_31 S31_goalM s S31_pool6G S31_xsM || S31_cutHit s (S31_ori S31_xsM) || found S31_SS S31_NN S31_idx s (S31_ori S31_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S31_rootChecked : span S31_RootG 4 4 = true := by decide +kernel

theorem S31_proper_failG : ∀ zs ∈ S31_xsM.sublists, zs ≠ S31_xsM → unorientedCov S31_pairsG zs = false := by decide +kernel

theorem S31_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 S31_goalM s S31_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S31_rootChecked s hmin (by omega)
  unfold S31_RootG at hr
  rw [scr_no S31_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S31_cutHit_sound hcut (S31_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S31_SD_eq (by decide +kernel) S31_ori_ok S31_cutHitH_sound S31_checked s hs _ hf.1 (Run.perm hf.2 (S31_ori_ok h))

theorem S31_noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S31_xsM ∧ ws.Perm zs := by
    refine ⟨S31_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S31_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S31_xsM
  · subst heq; exact S31_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S31_pairsG (by decide +kernel) hrun'
    have hbad := S31_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S31_noCircuit

def S59_pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 41), (10, 11), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 106), (67, 75), (67, 99), (73, 75), (73, 105), (74, 75), (74, 106), (97, 99), (97, 105), (98, 99), (98, 106), (104, 105), (104, 106)]
def S59_r1sG : List Nat := [3, 3, 9, 9, 10, 33, 33, 34, 40, 42, 42, 67, 67, 73, 73, 74, 74, 97, 97, 98, 98, 104, 104]
def S59_r2sG : List Nat := [11, 35, 11, 41, 11, 35, 41, 35, 41, 43, 106, 75, 99, 75, 105, 75, 106, 99, 105, 99, 106, 105, 106]
def S59_mpG : Nat := 0x7fffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 2 => 8
  | 3 => 59
  | 4 => 124
  | 5 => 103
  | 6 => 14
  | 7 => 1
  | _ => 0
def S59_HT : Nat → Nat → Nat
  | 2, 0 => 0xe7d26ec26cf6350f18061f9c0a238fbe07a65bcc06003646023c1b6501a15aa9
  | 3, 0 => 0xb33b4ed18ff5be0c848f9b007c82bfe37345e836668ecdc16308d32d5f9c315c572331e754b16a3850410d494fb61626447ca57442ee6cbb42b3a571407808c23dbf762a381ca60e37d3ab6d3665ca873540fc31337e6db4319402b82ddb54382cf3d2272b90f5e52b68b969264c03d6258d46692578a53421ebdb09216830761d4725921ceeb9f01c48fe461c1a389c1b0b88e318f0ee6218dfdd6116306e4b15ccb09d1456248a0fd47c520d134a9e0c4291740c38e4bc0a4e26d109c612b90996bd8a08e9f20406e9defc06211d490596ca1704291a4103eaa52502d3183e027e509702222e6a00f3c16a
  | 4, 0 => 0x27bb51a12703046c26b5531a2593f77024f57fc423d8ef192367470b22e03709227b04842200fd29208ab78820452c5d1f28014d1e4f28491dc236431d4e714f1d4725921d04ff701cc56b571c54cb991c48fe461b9ee8741b0b88e31a2eac1219eb04cf19864a60186f0da41854e81e181f06ef181bcc6517f30f6317e0a6c914cffba8143379e31335f29512a2fcd2115d2abd10fb3c7b0fd47c520f7840ce0f1b495d0ee098c10e65a1df0e245fd30dff3e0f0a30c6cb0a08e93709634f8c086e8d5407cfd5bb0751ceef073e18f30558f6ea04e7a42f043b1823040dc5a7033d0c7d0264b559023a253b02279c5401e643cb01399e3600eeeaa900068cbc
  | 4, 1 => 0xe44b3b06c85808a4bfeb178fa434ca20a3197984a2e63d819fcdc4019d47af5b9cebdf3d97f4c8178be907dc84a474a879a2253178c7aa4178388730780941d877ab75a7778306ab742aaf2f73d08d7c6fb89beb6e38107f6d3f20d36b1f96ff6213aa3d618a9be5618394aa5e66f4355b9530ef5b788e8b57bb0ff05680ec38560aa07b4d27d1804a74171d48fd65f448ca3ad743cb0eb042eab9533fa46a593db8970d3ca72a5e3c75431e3b7d47b83af7d6ef39b37a64380f35df35f09c4e3566a49230f86d392f6e0fc32edfdd5b2eab9aa22d1ab5e02c561b792c0ea8782bb0e9e429ae2b9d29959b6228e3f06e
  | 5, 0 => 0x3ca72a5e3c5ca0aa3c11286e3afeed403a1a8031398eb0de392544e33881c80d380f35df36f38f5436456420332c9b7d32c820542fae2b5d2ecf3edc2d5b16072bc0e0932b75d5aa29959b6227bb51a1267d21e2260829e925ae2105252b3a1c2473e47024457d4222c4204e22807674227b048421fd734d21cb30a21faba6ce1f60d5da1df11b701d5e91e31cbfbe221c67edb81ab6fc0619864a6019610b4018c34ef11879ab05184d277f177f01cc15f0fda214701e3f1259e79f11b3afd70f75eda70eb444990e65a1df0dff2c740b0c86d60aca4b9c0968758107b027d406e627c706768870064b035604f3b96c00a6ede5005dca95003355e3000a06f1
  | 5, 1 => 0xe8f0966fdac6d604d7ae5c84b26915a4af509c24a37e55d69b06e1ba909a8ce68a9ac9a18a4234e1860d192a7fa02a1f7ac56a9e77f7868f77ab75a7773d3a93726f5960717669b470e59b896eb661d96eb548156d3f20d36b475839690743aa62d3702761442df66017c0d05803b5ba5697b68b560aa07b53099770505e5fc450415b3849f4900d4779b678429d7f57427b8ab340feaae13e986075
  | 6, 0 => 0xe7f7a6c3e43a3b2cdac6d604d9cde658d7ae5c847ab32558717669b46eb661d9429d7f573645642032c820542d955f7e260829e921cb30a2
  | 7, 0 => 0xd9cde658
  | _, _ => 0
def S59_dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000a0a08080a0a08080f000a000a000a000c0c0808080808080a0a00000a0a00000f000f000a000a000e0e00000e0e00000808080808080808
  | 0, 1 => 0xc0c0c000c0c08000f0000000a0000000c0c0c000c0c0c000f0000000f0000000c0c0c00080808000a0a0a0a0a0a0a0a0f000f000f000f000c0c000008080000
  | 0, 2 => 0xf0f00000f0f00000c0c0c0c080808080f0f0f0f000000000f0a00000f0a00000c0c0c0c0c0c0c0c0a000a000a000a000c0c0c0c080808000a0a0a000a0a0a00
  | 0, 3 => 0xf0a0f0a000000000f000a000f000a000f000a00000000000f0f0000000000000e000e000e000e000f0f0f0f0a0a00000c0c08080c0c08080f000c000f000c00
  | 0, 4 => 0xf0a00000a0a00000e000e000a000a000c0808080c0808080f080f08080808080e000c000e000c000f000f00000000000e0e0e0e0e0e0e0e0f0f0f0f0a0a0a0a
  | 0, 5 => 0xc000c000c000c000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0c00000a0800000f0c00000f0c00000a080a080a080a080c0c0c0c08080c0c0f0a0f0a0a0a0a0a
  | 0, 6 => 0xa0a0a0a080808080f0f00000f0f05050f000c000e000c000f0f0f000f0a0f000f0f00000f0a00000f0f00000a0a00000c0c0c0c0c080c080f0c0f0c0a080a08
  | 0, 7 => 0xc0c0c0c000c0c0c0f0f0f00000000000c0c0c00000000000f000000000000000f0c0f0c000000000c0c0000000000000f000f000a0008000f0f0f0f0a0a0a00
  | 0, 8 => 0xd0d0d0d0d0d0d0d0c0c0c0c000000000f0f0f0f00000f0f0f0f0f0f0a000a000f0a0f0a0f0a0f0a0e0e00000a0a00000a0a08000a0a08000a080a000a080a00
  | 0, 9 => 0xc080c080c080c080f0a0000000000000f000e000f000e000f0f0f0f000500050f000f050f000f050f0f0a0a0f0f0a0a0f0f0f0f080808080505050505050505
  | 0, 10 => 0xf0f00000f0f0f0f0a000a000a000e0a0e0a0e0a0e0a0f0f0000080800000f0f0f0f0a0000000f080f000f080f000e0e0c0c0e0e0c0c0e0e0e0e00000000
  | 0, 11 => 0xf000f050f050f00000f0f05050f0f0f000f000e000e000f0f0f0f0f0f0a0a0f0f0c0c0a0a08080f0c0f0c0f0c0f0c000f000f000f000f0f0f0f0f0a0f0a0f
  | 0, 12 => 0xf0f0000030300000f0f0f0f000c000c0f0f0f0f000a000a0f0f0f0f0f0f00000f000f000f050f0500000000050505050c000c00080008000f0c0f0c0e0c0e0c
  | 0, 13 => 0xc0c0c0f0c0c0c0f0a0b0a0b0a0b0a0b0f0f0c0c000000000f0c0000000000000a0a0a080a0a0a080f0f0f0f0a0a08080f0f0f0f0a080a080f0f000f000f000f
  | 0, 14 => 0xf0f0a0a0a0a0a0a0c080c08080808080f0c0c0c0f0c0c0c0f0c0f000f0c0f000f0f0f0f03030f0f0c0c0c0c0c0c0c000a0a0a0a0a0a0a000f0f0f0f00030003
  | 0, 15 => 0xf0f0e0e0f0f0e0e00000505000005050f0f0f0f0505050504040404040404040f0f05050f0f0505000000000f0f0f0f05050505000000000303030303030303
  | 1, 0 => 0xc0c0f0f0c0c0f0f02020202020202020b0b0b0b0b0b0b0b0f0f0f0f030303030f0f0f0f0c0c0c0c0f0f0f0f0f0a0f0a0a0000000a0000000707070707070707
  | 1, 1 => 0xf0f0f0f0c000c000c0000000c000000000f0f0f000f0f0f0f0f0f0f0f0c0f0c00000303000003030f0f0f0c0f0f0f0c0f0f0f0f000f000f0303000003030000
  | 1, 2 => 0xc0c0c0c0000000000000f0f0f000f000f000000
  | _, _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x9080630e0d0a302010030c0b0a3020706305040330c111030e0f0a3
  | 3, 0, 0 => 0x1c09010041c09134143609160a41f14131241709290a43205130a42e0e130a42c09130a42b02130a4001726003171c1b0040201130a41523070a417260a004173913064320913374
  | 3, 0, 1 => 0x28271312417093f0a4151723004220c0d0a417302f0a41514131243209310a41702160a4380c131041509070643302130a4173b2f2a41702130641e1d130342d02070a41518070a4
  | 3, 0, 2 => 0xc0d3d0a4200c0d0a43e0c0d0a41422131240922070640905130340c3c0d0a43235130a4201e130342218070a41702210041402130a41a09190341702132a4172413124340e130a4
  | 3, 0, 3 => 0x9073a06415172f4043202160a41517251244226130a41c0c131042009070641518070641709110a4170904034151e19034
  | 4, 0, 0 => 0x154a0919035701709130a5173202130a5151752130a5581709130a50009160a5741709464f0a51517090100515170913415170922131053209130a595170916070a5095001130a5491709160a5177509460a5171c18130a5
  | 4, 0, 1 => 0x175a3b2f0a5771705130a5152e0c0d0a51702130a125151723130a520171e130a5001518070a4170947460a55c1702130a5001709760a415171b130a5641709160a51517092f2a5324309130a5681709130a52d1c09070a5
  | 4, 0, 2 => 0x151413124531709130a5171e13460a520175d130a5001702160a41514094f0a5001509070641514130a12517280913125152b09130a549170921005170905130a5151709136b53209132f0a51509070a06515174b130a5
  | 4, 0, 3 => 0x152d09070a54a3209130a5201702160a5176002130a520170913105661709130a53e1709131052d1702130a5441709130a5171c09132a5643209130a5150951070a515170955005171c43131256a1709130a5171c09190a5
  | 4, 0, 4 => 0x152b132f0a515170919035170913160a5731709130a50009130a5e4170916610a52b6c09130a51517742f0a5151709136e51c091303125153309130a515170913715175409130a517431f1312515170913065175a02130a5
  | 4, 0, 5 => 0x15172f120053209130a0051517090d105151709720a5451709130a52d0922070a5651709130a51702130a59515172b2f0a5172218130a5151709510051702130a625201763130a515174313125561709130a5170913080a5
  | 4, 0, 6 => 0x172802130a5153609130a51517096f0a56d1718130a5201709160a5152d09070655b1709130a5144e09130a5202d09070a500170916484001709160a41709160a485174322131251702130a5f5202b09130a5691709132a5
  | 4, 0, 7 => 0x150c072f0a55c3209130a52d09073a0a5151709250a520170913375001728131241728130a12515174d130a54c1709130a5153209160a5176709130a520174313125
  | 5, 0, 0 => 0x15090a78575001709130a9250015171b130a58f151709130a615170955130a6001722130a595170913460a006171c09130a126170913073a0a615170913190a6151709130a806151709131200615170990130a6152d1709070a6001709221348515170987130a6
  | 5, 0, 1 => 0x151709130d0a6171c5a09130a617092150130a6201709130a036151709130a91615173209130a600152b09130a52017090c130a6158a1709130a645151709130a6151709130a8d6008417090a7852e170922130a6171c0921130a6151709138e0a61517092113006
  | 5, 0, 2 => 0x171c09130a576170913460a486001517091306500152d09070a5151709130a066151709130a126151709130a86617090c13460a68c151709130a6171c09130a78600201709134855c151709130a600441709130a57d151709130a600201709130a5201709130a486
  | 5, 0, 3 => 0x15174313125151709072f0a683201709130a6151743094f0a620151709160a6151743130a126001713460a595202e1709130a600170913160a52e3e1709130a6152d1709130a682201709130a615170921130a600151709160a515170951130a6002017130a595
  | 5, 0, 4 => 0x1a151709130a64a171c09130a615170913850a6891709130a596151709130a376151709130a7e600451709130a5151709130a626171c0913070a6157f1709130a6151709130a8b61517132f0a126151709130a78620170913160a6157b1709130a6001709460a005
  | 5, 0, 5 => 0x1709130a625201709130a78600771709130a5152d1709130660009130a577a520170921130a615177509130a600201709160a5151709130a8860015091348575001509130a575151709130a81615170913070a6441709130a12600001709160a4152e17090d0a6
  | 5, 0, 6 => 0x170913487a50015170913485151709130a48600170913487951709130a48796151709130a7c6201709130a626
  | 6, 0, 0 => 0x1709130a7a520151709130a6001517091348500151709130a5151709130a48664151709130a6001509130a57515170913070a6151709130a786152d1709130a615170921130a600170913460a5151709130a12600201709130a5
  | 7, 0, 0 => 0x151709130a5
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 52
  | 7 => 44
  | _ => 0
def S59_wireAt (i : Nat) : Nat := sprW (fld (S59_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S59_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireAt (fld ids 8 0) :: S59_stateWires n (ids >>> 8)
def S59_S (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWires (packed &&& 15) (packed >>> 4)

def S59_wireSAt (i : Nat) : Nat := if i < 147 then S59_wireAt i else 0
def S59_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S59_wireSAt i; (w, projBit S59_r1sG w, projBit S59_r2sG w)
theorem S59_wireDAt_eq (i : Nat) :
    S59_wireDAt i = (let w := if i < 147 then S59_wireAt i else 0; (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl
def S59_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S59_wireDAt (fld ids 8 0) :: S59_stateWiresD n (ids >>> 8)
def S59_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireSAt (fld ids 8 0) :: S59_stateWiresS n (ids >>> 8)
def S59_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWiresD (packed &&& 15) (packed >>> 4)
def S59_SS (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S59_stateWiresD_eq (n ids : Nat) :
    S59_stateWiresD n ids = (S59_stateWiresS n ids).map (fun w => (w, projBit S59_r1sG w, projBit S59_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S59_stateWiresD, S59_stateWiresS, S59_wireSAt, S59_wireDAt_eq, ih]
theorem S59_SD_eq (s j : Nat) :
    S59_SD s j = (S59_SS s j).map (fun w => (w, projBit S59_r1sG w, projBit S59_r2sG w)) :=
  S59_stateWiresD_eq _ _

def S59_htAt (s i : Nat) : Nat := fld (S59_HT s (i / 64)) 32 (i % 64)
def S59_idxH (s h : Nat) : Nat := bsr (S59_htAt s) h 8 0 (S59_NN s)
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 33
  | 5 => 35
  | 6 => 3
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | 2, 0 => 0x596ca17
  | 3, 0 => 0xa2e63d819ad8cb616d3f20d3100b3b8b0ee098c1
  | 4, 0 => 0xd9cde658cd6c70fec0df3d89b17025f89c0a63da8eff8ea48e67d61b8b2ccdb88a4234e181ba4bf5720cc8a15e55138753c3cb6245455c843e9860753dd7ebc83cfe837b2fae2b5d2f79b5272d955f7e2d04a1542832276c23bc80fd221b4e4321cb30a2203cf7e91ec6084019e9a64e1739a0b0156b313c11562948013216b8010f2917
  | 5, 0 => 0xf263fb97e7f7a6c3e71e3e76e43a3b2ce405c4f6d9cde658b35a6f35b17025f8aa66b14da98d49009c087aac8b2ccdb87de4eecd7ab32558776eb15373df3082710777e852d5fb234d9bd8424cb7543447db574a36c4b9c12e593d562d955f7e208e3611203cf7e91e2257821d71ad9819805e031614b4bb156b313c0f265ebe09a6bb0b04732ef701076aff
  | 6, 0 => 0xaa66b14d9c087aac7de4eecd
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | 2, 0 => 0x10080200
  | 3, 0 => 0x801000000030040200000000004010000000200c02000000000040100
  | 4, 0 => 0x801000000000000000000000000000000000000000000000000000000000000000000000000000c0100000000008010000000000c010000000000000000000000040100000000004010000000000401000000000040100000000004010000000000000000000000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000004010000000000000000000000000000
  | 5, 0 => 0x40100
  | _, _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) 32 (i % 64)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) h 7 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def S59_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S59_cidxH s h
  decide (i < S59_CN s) && (S59_chAt s i == h) && S59_checkCutByIdx s ws (fld (S59_CV s (i / 32)) 52 (i % 32))

def S59_cutHit (s : Nat) (ws : List Nat) : Bool := S59_cutHitH s (hk 0 ws) ws

theorem S59_cutHitH_sound {u ys} (h : S59_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 S59_goalM u ys := by
  unfold S59_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S59_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem S59_cutHit_sound {u ys} (h : S59_cutHit u ys = true) : ¬ RunD dom_59 S59_goalM u ys := S59_cutHitH_sound h

def S59_symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem S59_symsG_ok : S59_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms S59_goalM == S59_goalM)) = true := by decide +kernel
def S59_ori (zs : List Nat) : List Nat := pickMin 0 zs S59_symsG zs (hk 0 zs)
theorem S59_ori_ok {u ys} (h : RunD dom_59 S59_goalM u ys) : RunD dom_59 S59_goalM u (S59_ori ys) :=
  pickMin_runD 0 ys h S59_symsG ys (hk 0 ys) S59_symsG_ok h

def S59_Z (s : Nat) := bar dom_59 S59_goalM S59_pairsG S59_r1sG S59_r2sG S59_mpG S59_SD S59_SS S59_NN S59_htAt S59_idxH S59_ori 0 S59_pool6G S59_cutHitH s
private theorem S59_z0 : ∀ i, 0 ≤ i → i < 0 → S59_Z 0 i = true := by omega
private theorem S59_z1 : ∀ i, 0 ≤ i → i < 0 → S59_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 8 → S59_Z 2 i = true := span_ok (by decide +kernel : span (S59_Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 59 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 59 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_64 : ∀ i, 64 ≤ i → i < 124 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 60 64 = true)
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 124 → S59_Z 4 i = true := (range_split S59_z4_0 S59_z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_64 : ∀ i, 64 ≤ i → i < 103 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 39 64 = true)
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 103 → S59_Z 5 i = true := (range_split S59_z5_0 S59_z5_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6 : ∀ i, 0 ≤ i → i < 14 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z7 : ∀ i, 0 ≤ i → i < 1 → S59_Z 7 i = true := span_ok (by decide +kernel : span (S59_Z 7) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z7 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 4 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S59_xsM ∧ ws.Perm zs := by
    refine ⟨S59_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S59_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S59_xsM
  · subst heq; exact S59_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S59_pairsG (by decide +kernel) hrun'
    have hbad := S59_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S59_noCircuit

def S55_pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 35), (4, 5), (6, 7), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 102), (65, 69), (67, 71), (67, 99), (68, 69), (70, 71), (70, 102), (97, 99), (97, 101), (98, 99), (98, 102), (100, 101), (100, 102)]
def S55_r1sG : List Nat := [1, 3, 3, 4, 6, 33, 33, 34, 36, 38, 38, 65, 67, 67, 68, 70, 70, 97, 97, 98, 98, 100, 100]
def S55_r2sG : List Nat := [5, 7, 35, 5, 7, 35, 37, 35, 37, 39, 102, 69, 71, 99, 69, 71, 102, 99, 101, 99, 102, 101, 102]
def S55_mpG : Nat := 0x7fffff
def S55_pool6G : List Nat := []
def S55_xsM : List Nat := roots_55.map (· &&& dom_55)
def S55_goalM : Nat := goal_55 &&& dom_55
def S55_NN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 6
  | 5 => 1
  | _ => 0
def S55_HT : Nat → Nat → Nat
  | 2, 0 => 0xed18764a35a0b206
  | 3, 0 => 0xc3e8bcf2bbd734e8aec3d48995f5f2a745b94b331535d7500695dac8
  | 4, 0 => 0xbe1353adbbdb29eeaec3d4896cc6394f64b4b14557a150e6
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def S55_dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00ff00ff00aa00aa00ff00ff0000000000f000f000a000a000cc000000cc000000f000f000f000f000cc00000088000000aa00aa00aa00aa
  | 0, 1 => 0xff00000000000000f000f00000000000cc00000000000000ff000000ff000000ff000000aa0000
  | _, _ => 0
def S55_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x43032103
  | 3, 0, 0 => 0xc23042b304523049470423a046230482704
  | 4, 0, 0 => 0x6927055273050523049c270592b705592705
  | 5, 0, 0 => 0x592705
  | _, _, _ => 0
def S55_stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def S55_wireAt (i : Nat) : Nat := sprW (fld (S55_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S55_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireAt (fld ids 4 0) :: S55_stateWires n (ids >>> 4)
def S55_S (s j : Nat) : List Nat :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWires (packed &&& 15) (packed >>> 4)

def S55_wireSAt (i : Nat) : Nat := if i < 13 then S55_wireAt i else 0
def S55_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S55_wireSAt i; (w, projBit S55_r1sG w, projBit S55_r2sG w)
theorem S55_wireDAt_eq (i : Nat) :
    S55_wireDAt i = (let w := if i < 13 then S55_wireAt i else 0; (w, projBit S55_r1sG w, projBit S55_r2sG w)) := rfl
def S55_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S55_wireDAt (fld ids 4 0) :: S55_stateWiresD n (ids >>> 4)
def S55_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireSAt (fld ids 4 0) :: S55_stateWiresS n (ids >>> 4)
def S55_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWiresD (packed &&& 15) (packed >>> 4)
def S55_SS (s j : Nat) : List Nat :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S55_stateWiresD_eq (n ids : Nat) :
    S55_stateWiresD n ids = (S55_stateWiresS n ids).map (fun w => (w, projBit S55_r1sG w, projBit S55_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S55_stateWiresD, S55_stateWiresS, S55_wireSAt, S55_wireDAt_eq, ih]
theorem S55_SD_eq (s j : Nat) :
    S55_SD s j = (S55_SS s j).map (fun w => (w, projBit S55_r1sG w, projBit S55_r2sG w)) :=
  S55_stateWiresD_eq _ _

def S55_htAt (s i : Nat) : Nat := fld (S55_HT s (i / 64)) 32 (i % 64)
def S55_idxH (s h : Nat) : Nat := bsr (S55_htAt s) h 4 0 (S55_NN s)
def S55_idx (s : Nat) (zs : List Nat) : Nat := S55_idxH s (hk 0 zs)
def S55_CN : Nat → Nat
  | _ => 0
def S55_CH : Nat → Nat → Nat
  | _, _ => 0
def S55_CV : Nat → Nat → Nat
  | _, _ => 0
def S55_chAt (s i : Nat) : Nat := fld (S55_CH s (i / 64)) 32 (i % 64)
def S55_cidxH (s h : Nat) : Nat := bsr (S55_chAt s) h 1 0 (S55_CN s)
def S55_cidx (s : Nat) (zs : List Nat) : Nat := S55_cidxH s (hk 0 zs)
def S55_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S55_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S55_cidxH s h
  decide (i < S55_CN s) && (S55_chAt s i == h) && S55_checkCutByIdx s ws (fld (S55_CV s (i / 32)) 52 (i % 32))

def S55_cutHit (s : Nat) (ws : List Nat) : Bool := S55_cutHitH s (hk 0 ws) ws

theorem S55_cutHitH_sound {u ys} (h : S55_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 S55_goalM u ys := by
  unfold S55_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S55_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S55_cutHit_sound {u ys} (h : S55_cutHit u ys = true) : ¬ RunD dom_55 S55_goalM u ys := S55_cutHitH_sound h

def S55_symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem S55_symsG_ok : S55_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms S55_goalM == S55_goalM)) = true := by decide +kernel
def S55_ori (zs : List Nat) : List Nat := pickMin 0 zs S55_symsG zs (hk 0 zs)
theorem S55_ori_ok {u ys} (h : RunD dom_55 S55_goalM u ys) : RunD dom_55 S55_goalM u (S55_ori ys) :=
  pickMin_runD 0 ys h S55_symsG ys (hk 0 ys) S55_symsG_ok h

def S55_Z (s : Nat) := bar dom_55 S55_goalM S55_pairsG S55_r1sG S55_r2sG S55_mpG S55_SD S55_SS S55_NN S55_htAt S55_idxH S55_ori 0 S55_pool6G S55_cutHitH s
private theorem S55_z0 : ∀ i, 0 ≤ i → i < 0 → S55_Z 0 i = true := by omega
private theorem S55_z1 : ∀ i, 0 ≤ i → i < 0 → S55_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z2 : ∀ i, 0 ≤ i → i < 2 → S55_Z 2 i = true := span_ok (by decide +kernel : span (S55_Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z3 : ∀ i, 0 ≤ i → i < 7 → S55_Z 3 i = true := span_ok (by decide +kernel : span (S55_Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4 : ∀ i, 0 ≤ i → i < 6 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5 : ∀ i, 0 ≤ i → i < 1 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 1 0 = true)
theorem S55_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S55_NN s, S55_Z s i = true := by
  interval_cases s
  · exact fun i hi => S55_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z5 i (Nat.zero_le i) hi
def S55_RootG (s : Nat) : Bool :=
  scr dom_55 S55_goalM s S55_pool6G S55_xsM || S55_cutHit s (S55_ori S55_xsM) || found S55_SS S55_NN S55_idx s (S55_ori S55_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S55_rootChecked : span S55_RootG 2 4 = true := by decide +kernel

theorem S55_proper_failG : ∀ zs ∈ S55_xsM.sublists, zs ≠ S55_xsM → unorientedCov S55_pairsG zs = false := by decide +kernel

theorem S55_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 S55_goalM s S55_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S55_rootChecked s hmin (by omega)
  unfold S55_RootG at hr
  rw [scr_no S55_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S55_cutHit_sound hcut (S55_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S55_SD_eq (by decide +kernel) S55_ori_ok S55_cutHitH_sound S55_checked s hs _ hf.1 (Run.perm hf.2 (S55_ori_ok h))

theorem S55_noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S55_xsM ∧ ws.Perm zs := by
    refine ⟨S55_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S55_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S55_xsM
  · subst heq; exact S55_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S55_pairsG (by decide +kernel) hrun'
    have hbad := S55_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S55_noCircuit

def S62_pairsG : List (Nat × Nat) := [(6, 14), (10, 14), (12, 14), (38, 46), (38, 102), (42, 46), (42, 106), (44, 46), (70, 78), (70, 102), (74, 78), (74, 106), (76, 78), (98, 102), (98, 106), (100, 102), (104, 106), (108, 110)]
def S62_r1sG : List Nat := [6, 10, 12, 38, 38, 42, 42, 44, 70, 70, 74, 74, 76, 98, 98, 100, 104, 108]
def S62_r2sG : List Nat := [14, 14, 14, 46, 102, 46, 106, 46, 78, 102, 78, 106, 78, 102, 106, 102, 106, 110]
def S62_mpG : Nat := 0x3ffff
def S62_pool6G : List Nat := []
def S62_xsM : List Nat := roots_62.map (· &&& dom_62)
def S62_goalM : Nat := goal_62 &&& dom_62
def S62_NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def S62_HT : Nat → Nat → Nat
  | 2, 0 => 0xc4ef884758b43241
  | 3, 0 => 0xf07b2ff2c954922b27383c6d1486367e1350f260
  | 4, 0 => 0xf4e039d6c954922b3edc9a0b25e570c2180302dc
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def S62_dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000555500005500550055005500444444444444444450505050505050504444000000000000555500000000000044004400440044004040404040404040
  | 0, 1 => 0x444400004444000044444444000000005555555500000000
  | _, _ => 0
def S62_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x21034313
  | 3, 0, 0 => 0x8710426454769046453424514
  | 4, 0, 0 => 0x8764550264548745158645a5726455
  | 5, 0, 0 => 0x876455
  | _, _, _ => 0
def S62_stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def S62_wireAt (i : Nat) : Nat := sprW (fld (S62_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S62_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S62_wireAt (fld ids 4 0) :: S62_stateWires n (ids >>> 4)
def S62_S (s j : Nat) : List Nat :=
  let packed := fld (S62_stateB s (j / 256) (j / 16 % 16)) (S62_stateW s) (j % 16)
  S62_stateWires (packed &&& 15) (packed >>> 4)

def S62_wireSAt (i : Nat) : Nat := if i < 11 then S62_wireAt i else 0
def S62_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S62_wireSAt i; (w, projBit S62_r1sG w, projBit S62_r2sG w)
theorem S62_wireDAt_eq (i : Nat) :
    S62_wireDAt i = (let w := if i < 11 then S62_wireAt i else 0; (w, projBit S62_r1sG w, projBit S62_r2sG w)) := rfl
def S62_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S62_wireDAt (fld ids 4 0) :: S62_stateWiresD n (ids >>> 4)
def S62_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S62_wireSAt (fld ids 4 0) :: S62_stateWiresS n (ids >>> 4)
def S62_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S62_stateB s (j / 256) (j / 16 % 16)) (S62_stateW s) (j % 16)
  S62_stateWiresD (packed &&& 15) (packed >>> 4)
def S62_SS (s j : Nat) : List Nat :=
  let packed := fld (S62_stateB s (j / 256) (j / 16 % 16)) (S62_stateW s) (j % 16)
  S62_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S62_stateWiresD_eq (n ids : Nat) :
    S62_stateWiresD n ids = (S62_stateWiresS n ids).map (fun w => (w, projBit S62_r1sG w, projBit S62_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S62_stateWiresD, S62_stateWiresS, S62_wireSAt, S62_wireDAt_eq, ih]
theorem S62_SD_eq (s j : Nat) :
    S62_SD s j = (S62_SS s j).map (fun w => (w, projBit S62_r1sG w, projBit S62_r2sG w)) :=
  S62_stateWiresD_eq _ _

def S62_htAt (s i : Nat) : Nat := fld (S62_HT s (i / 64)) 32 (i % 64)
def S62_idxH (s h : Nat) : Nat := bsr (S62_htAt s) h 4 0 (S62_NN s)
def S62_idx (s : Nat) (zs : List Nat) : Nat := S62_idxH s (hk 0 zs)
def S62_CN : Nat → Nat
  | _ => 0
def S62_CH : Nat → Nat → Nat
  | _, _ => 0
def S62_CV : Nat → Nat → Nat
  | _, _ => 0
def S62_chAt (s i : Nat) : Nat := fld (S62_CH s (i / 64)) 32 (i % 64)
def S62_cidxH (s h : Nat) : Nat := bsr (S62_chAt s) h 1 0 (S62_CN s)
def S62_cidx (s : Nat) (zs : List Nat) : Nat := S62_cidxH s (hk 0 zs)
def S62_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S62_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S62_cidxH s h
  decide (i < S62_CN s) && (S62_chAt s i == h) && S62_checkCutByIdx s ws (fld (S62_CV s (i / 32)) 52 (i % 32))

def S62_cutHit (s : Nat) (ws : List Nat) : Bool := S62_cutHitH s (hk 0 ws) ws

theorem S62_cutHitH_sound {u ys} (h : S62_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 S62_goalM u ys := by
  unfold S62_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S62_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S62_cutHit_sound {u ys} (h : S62_cutHit u ys = true) : ¬ RunD dom_62 S62_goalM u ys := S62_cutHitH_sound h

def S62_symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem S62_symsG_ok : S62_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms S62_goalM == S62_goalM)) = true := by decide +kernel
def S62_ori (zs : List Nat) : List Nat := pickMin 0 zs S62_symsG zs (hk 0 zs)
theorem S62_ori_ok {u ys} (h : RunD dom_62 S62_goalM u ys) : RunD dom_62 S62_goalM u (S62_ori ys) :=
  pickMin_runD 0 ys h S62_symsG ys (hk 0 ys) S62_symsG_ok h

def S62_Z (s : Nat) := bar dom_62 S62_goalM S62_pairsG S62_r1sG S62_r2sG S62_mpG S62_SD S62_SS S62_NN S62_htAt S62_idxH S62_ori 0 S62_pool6G S62_cutHitH s
private theorem S62_z0 : ∀ i, 0 ≤ i → i < 0 → S62_Z 0 i = true := by omega
private theorem S62_z1 : ∀ i, 0 ≤ i → i < 0 → S62_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S62_z2 : ∀ i, 0 ≤ i → i < 2 → S62_Z 2 i = true := span_ok (by decide +kernel : span (S62_Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S62_z3 : ∀ i, 0 ≤ i → i < 5 → S62_Z 3 i = true := span_ok (by decide +kernel : span (S62_Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S62_z4 : ∀ i, 0 ≤ i → i < 5 → S62_Z 4 i = true := span_ok (by decide +kernel : span (S62_Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S62_z5 : ∀ i, 0 ≤ i → i < 1 → S62_Z 5 i = true := span_ok (by decide +kernel : span (S62_Z 5) 1 0 = true)
theorem S62_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S62_NN s, S62_Z s i = true := by
  interval_cases s
  · exact fun i hi => S62_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S62_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S62_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S62_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S62_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S62_z5 i (Nat.zero_le i) hi
def S62_RootG (s : Nat) : Bool :=
  scr dom_62 S62_goalM s S62_pool6G S62_xsM || S62_cutHit s (S62_ori S62_xsM) || found S62_SS S62_NN S62_idx s (S62_ori S62_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S62_rootChecked : span S62_RootG 2 4 = true := by decide +kernel

theorem S62_proper_failG : ∀ zs ∈ S62_xsM.sublists, zs ≠ S62_xsM → unorientedCov S62_pairsG zs = false := by decide +kernel

theorem S62_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 S62_goalM s S62_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S62_rootChecked s hmin (by omega)
  unfold S62_RootG at hr
  rw [scr_no S62_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S62_cutHit_sound hcut (S62_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S62_SD_eq (by decide +kernel) S62_ori_ok S62_cutHitH_sound S62_checked s hs _ hf.1 (Run.perm hf.2 (S62_ori_ok h))

theorem S62_noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S62_xsM ∧ ws.Perm zs := by
    refine ⟨S62_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S62_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S62_xsM
  · subst heq; exact S62_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S62_pairsG (by decide +kernel) hrun'
    have hbad := S62_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S62_noCircuit

def S63_pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (3, 35), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (38, 102), (40, 41), (42, 43), (42, 46), (42, 106), (44, 45), (44, 46), (65, 69), (67, 71), (67, 75), (67, 99), (68, 69), (70, 71), (70, 78), (70, 102), (73, 75), (73, 77), (73, 105), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 33, 33, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 65, 67, 67, 67, 68, 70, 70, 70, 73, 73, 73, 74, 74, 74, 76, 76, 97, 97, 97, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def S63_r2sG : List Nat := [5, 7, 11, 35, 5, 7, 14, 11, 13, 41, 11, 14, 13, 14, 35, 37, 41, 35, 37, 39, 46, 102, 41, 43, 46, 106, 45, 46, 69, 71, 75, 99, 69, 71, 78, 102, 75, 77, 105, 75, 78, 106, 77, 78, 99, 101, 105, 99, 102, 106, 101, 102, 105, 106, 109, 110]
def S63_mpG : Nat := 0xffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 3 => 1
  | 4 => 85
  | 5 => 475
  | 6 => 711
  | 7 => 264
  | 8 => 21
  | 9 => 1
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | 3, 0 => 0xfdda5756
  | 4, 0 => 0xb6a306a7b404c2a8b3562bf8af8ddc37aec7e13cacbc4937a91cf69da90b6fd39f2ac4d89a7ca53599ee270f98b0caad97e97d3c96b342019685637c91232add8feaccf98f372914897549df8726dd1b8099483a7e072cbd7c766e127a41c14c795437eb7654ed0d75bec2996d25f9a3691a01ce68cbb2dc65775f15617228b15fcd7afd5f9c7b635e1275e2572ef4105381f9fe537e00085131b3324e48e3b14d16f32549bb9be248314bf541be15ff416be8a23bce2db536a06c7c30a13a8e2e21dd8e2bd3dba327c933f4224f171f1af05bd51a8c5c94155a6b7414e1d7b313443aa7126ad1570c0074ed0be7ffaf0b670ea30a20922602c84f510185f2be
  | 4, 1 => 0xfea69360fb26ba76f9b23e3ff5b2eab2f54f0a87f1f1cc00f0e6f300eed36b31e6752f4ae45d9df7e2c0af4ed9c4976dd61637aed10f5f37cf29253dcdcb5d20cbea7d17c432c09ac2368e1dbedb9b7cb8ad8c95
  | 5, 0 => 0x1fc024ef1f4aaff61edcf4c91e58a8391e5451f31db7120b1d9ff9821d17c0c51cb9cbb71bcb1e021b46082a1af7c40b1adef3661a1d4def1a0eea281781244e174d4be61726c5e416f1901b16d6b9a81653348315bd446b149b65451444501213d7ed591393df56138cf5a81337cd5d128de00c11f7d8fa11bd450b108d0276104e4d82104783fa0f017a210e60c38f0de55e250d884a2b0d7012650be01cd60bad11c20a177f5c09e7d1c0098b84e1096d2e8d0959d23a0926e1ae08852fd8074bcd3c070979d80674c181066ac053059936810579a2240533bd6f03eabbab02fbcd3c028d6164024c657a01fde1fe01c7666901b2423100c500830097311f
  | 5, 1 => 0x4503c28044d90d2e44d4f61744d29d5a44c6660244b63eb8448ff63a444b309d42e8cd734238149d414620f04065ab8b405d002b3fc15f143f7bf3423e02d6243c3047173b9e94533addf6a63ac22f153a603ecd39b2daf23974b47739262b6637df31b63795341f37673acd36957e2e3683531c361fc3fb35d094dc35ca51a535a258dd356ace7833c99916334817d232d5e7a6324e67223237234c31f99e8231a27eb730975005303811e22ef195652eb6dd772e3b7b2a2db0f0472cbcc8ba2c8d6dbb2b52e75929ada5502885acf1286602e72845e4b22764f215270ba70026c9690a255fee1a24e9f5d021fa52ea21af3d18207a05c51ff7bdb51fe220da
  | 5, 2 => 0x6c0d02f26b21f8f66a377e3f6948b7aa688b70456889d1ca681abdce66af628766aeb04165c3e53465a0a12a64ffd374644fb3c0642d2d17634b59cc6335de5062f50ced629f63ec62187a3260aa857f603e19895f9d310c5f9a7e395f84516b5e4378345dbe4f005da74a6e5d4e27675c6eb0e95b716fbb5af5d6ca5a66ccea5a225c685a12dd675a02762f59842fc758f353c9575f101d54c1651e5449e686542e7709535bf5a2534bfb48514316e35109b6875102b72750b9187c50a4dee24fbc021b4fa15a984f81740d4efba25a4e6d929d4e5bea084db3d8914cbdaaea4cbc43a34c9a37334b4d5e564a3c454449f6504949b697794933087f47201a5e
  | 5, 3 => 0x8798c0e08754feee8733e823869d900785ab6a22853c170b849e7e3c843617e384171af38416d1f783999af4836a84ce82e37921823bb1a6819b6d16816584448142b19580fadc9980a15270804194d38018b69f7f171e977eb09d8c7e5289a17e445a647dbdfa357d91ac417d4f0b937bc8eff37bc407fe7bc0200b7b0f9e817a90a9817a76c6fc79ca883e7976ab1c784f03477849d7eb7814922377c8ab2177651b7b77484419769bf597769b2633768a71fa765910f773ec1de373a2b945739aa5d5738fd4cd733ca1a27319e6f073078f1c729cba97714fd772703010b16f75a0ae6ed1f85e6ed02e1c6d84da1c6d72e9b66cfe0ae66ca7a7376c129c17
  | 5, 4 => 0xaf13e960aef5b488aeec07f3aec7c4b5ae464d1eaca107bcac4697bfaba71141aba17cabab00ec2eaa58eb72aa2e793da8633dd9a741b9bda6f49fcfa4e56b96a45f4a55a452df1ba3a45152a32157f6a300be3ba2fe5e3ea2f4628aa281cc4da20e4defa1477151a0aafccfa03017dd9fe0aa8c9ee727489e84ba609e7a520e9b2e92119b0eb13699799b02994f4c7898b5b94698648e0398572472984edc8a98318c2f97e77fcd97e5ca69972dfe149648a49f943e95e391f21a6191d6053791530b6a910acc8390b03ae29003651e8f167baa8e94a2798e8ce82d8e2849a88c8a352c8c1540cd8bf868a28a48625489ca4b6b89c651b98857548e87e20805
  | 5, 5 => 0xd1ffe72fd18d4c76d17f986cd17ecd7ed0e8d64ccff9b349cff56147cf45015dcdb928a2cd236adbccb33c4ecc53bd18cc228a80cb91146fc9c4e514c962f3c5c954723ac92091d8c8c26348c8adfbeec6fc37fcc6394431c4fd18a5c4b67279c49ed50ec498daa2c3aedf24c21392b8c20e1e1fc1ace11ac19ee2aac0916f20c04afb6bc0257ed0c005436ebf4f6ef5bf1b6198be643a09bd827d93bd5b1c3cbd3a8845bc6bcc23bc52c681bc3502ffbc2bf6fabbd8c01abb844540bad719b1b94e34d7b8a1ef7eb898e51ab87ed582b7f88f73b7e2fd1eb71c6bebb58ae165b56a0dbcb5514059b27e24f2b1893394b17deb4eaf98fca2af6a43e6af2af5df
  | 5, 6 => 0xf28ca627f2074b06f1bf2d7af18e3b41f18bf2e8f12019a2efc112b6eebbf269ed8a629eed7c2a62ecedac3cecd07021ec92440eebb04fdaeb370463eb067981eaa29994ea84b230ea16e2a1e9b6079de9670d0be8dc8487e89979e3e7e60003e7e2c9e7e7d851dfe6869cbee66ace66e6656e05e5c2b9b9e5b2b66be54468fce5431f04e422b00ae38235f5e25a9791e257bedee1bd2187e1950f83e10c1b00df68ac30debd914adea697ffddb0a983dd87b61bdd247f7cdc836606dbe962ebdb92ff3cdb50b8d1da0886aad9d5a7a8d9b82010d8869e79d7ecd484d6eb1f3dd691218ad66e486bd508bd62d47d24afd3a0f8c7d3844563d2f611e6d23b5fe0
  | 5, 7 => 0xff7afcc8ff34afe9fdb96a52fd5fd28bfcb99b8afc8f75a6fc2755adfba704bcfb6db2b1fb68da6bfb4c263afb45c621fae73aedf9b3447bf8698f8df77fa1b0f7529311f74f47caf6fefd77f6c461cff691f41bf5ca5391f5837b38f495782ff44bd043f2fdf762f29fd37c
  | 6, 0 => 0x18d3c1ac1848860617e549591770d6bb172a1add16d3ecc21635b26b160963b91541b7d414cc7a6f1470774f145931b2142e9b791390f44d130b0c8812e6ecfd126de687121a474a120542581138db071138232f111e650210cba1720f385cf70f2f1daa0f0925dc0e479ca90e478ae10e3c153a0ce9b35b0cb6939a0c49f28b0b51241e0b3bd1a50ac70dc60a83b9aa09f6aa850905ef2008cd06b008b232870884cdea07f7346b07ee0d9a07d61da005bf33ef050dd50304f8a35304b9507004b53d6304b4229403b2f4780392b016035754150345b5b403044e6502ea126b023da293023173c001d5601901c3e7630154694500fb34bf0064027b0058fce4
  | 6, 1 => 0x2ff771612f6821fb2ee8829b2ee415c22eada81f2e2d15842e2ad5792dd21f1b2d95e5a22d4995a72d32b10b2c43b2282c38e14a2be14c5f2bda7d172b45c4c02a059b002a04c0ae29e0d59d29c62ce129129b382901ac6b289c54ea28611bee2831ca5c27e3ef3a2767f71d274135b5273bdbe0270a0b8626ed651f264cd4a225e34c67253ae50d2509050a24e190be248ba0ae2429e54923837bbb232401ca22dca7b12226aaec21ef1a9a21a5235b216078e5211fffd620f858ec20db370220995ce020844baa204f89f51fd3fb1c1f96d7331f3dd89f1e7f87521e38ede51d99f5d41d4f03f01c50a4ef1bf11aa21b799d071b2b0ccc1a5c94bf194883e8
  | 6, 2 => 0x45f7fa27459cbce7456e4fb64558a7f6454b0904448b781544449713442bc8d2439f98b84338912a43255532431e91e642e9017342a611a04288154a4286955a4270fcc141f344f940f5e2aa4051c98b3ff1a4723faff6a53f0dc93a3ef0f41a3eee512e3ed86af73e6a57443e0c49483ded753d3bc2935a3bbe2e163ba7bce73b5a69003b06b5aa3ac4737639cc545639759772396c68843933236d392b5da338c0732c3802e94637a975a13703a3e736e66f3035f52bdc3528c421351a4f833518873934325d9c34172a9f33cadad333b17e5c33314c9032c4c8e43279c80532699abc322b6911322020cb30cc83a230b1201530ad7c69303b321f3008b278
  | 6, 3 => 0x5d4003d45d2943e05d16e6175cb0c6de5c3355645c2ed8435b5560865b1694bf5a9d47cf5a9ac16f5a037c6b59fcb75259bb779e59b6a13d59a2cb235907608657bb5b1c5691bf00567d437a56542adb55e549e2551f5a2c54ebbc3a542f12b1540f8eb2539faf6153953ab9530aa44152a6af50522102fb5137684a50e423c050d257de50114aa64ec7dece4e685f984e53e1a64e454b4e4de213514d10c3ab4c98a9544c1796fa4bfa874b4b7665af4b6914ba4b1f52a94b0b0cc14b05cad44a9248104a671a914a343ca04a30f1594a05294249e0a70649b4d15948abfd2047b943f54758cf9846faa63546c3c47846908de2466775e746034f4c45fd7c8f
  | 6, 4 => 0x7436a1ab73c79a5373af640273a09568739f7a99728202ba72669c45726162f771be9e5871384a7a7125092f7088dd5b707403fe70264fab6f9b05916f277c5a6e45affe6d72a59e6d1b19c46c45e9bc6bb21ebd6b59a89b6b0f231d6a6ec8da6a086f7369dbbcd1698741f7697e62106960f9796900c6e7689eedfa682519b867e65a23670917dc6681d239663e8e696637528a65fefa4f65816d1e65335723652e036a64d98289646fef75646232de644cf68164023ae56335de5063016bd562dec5b262d54659627c3da8624e19ee61df57dd6122c1166117505d60c27dab606f97925fafbb6f5f31420c5f0a95635ec843545e6fbc775e1db7055df52628
  | 6, 5 => 0x8dc1b4428db7f2db8d9182028c673a638c3b176c8c3a5bf58bf7d9798bb7660e8b8065c68b7fb3808b2895688adced6f8ad6431c8aa3e24389d05f9d8979d4778933fcef89087a4a88cd82bd88b6ce06884fc62a8719a0fa867a214e8536333585143a4a851149d984fe66ec84a203e4848cf128846b817882f9ad2582d99783828f523f8201743d819887068186ebc08173e748811d24b980f09a5d80929c358078249e8009bd077faaa0b87f9e72497f41cb2a7e5533067e3490e87e0d343d7df760df7dc457087d32f4ae7c30135c7c0fe82e7be319937b85321e7a83946678a5002077e6534b76eb655276c2fa9276b8efb875b6438a74f797e174cef8bd
  | 6, 6 => 0xa786d596a7627b51a70cb4e5a6b3a6eca69c22f9a60074c1a5e1226aa5a40a08a57255afa514c1eca42bbaffa4141c26a3fb94f8a3eb6016a3e821d6a34a0cc1a3238ce0a29dabaaa29874e6a21f5f4fa1c1cd41a099f3329fece5739fbc531f9f9f54799eba17989ea1d1e79de2e61c9cdcf9ee9c6d537f9b6cf8d69b6c29729ac90f019ab11fa598813bbe97e56c0f97d8925b97b8b62497b87a1096ff8292969ca2c1964b4f97962c8dba962733e595fd68ef950113f094e6858f93f51eb893e5683d93461bbb929984d5925f4a0491e3f37c91c7ffb69178aa76903d90e69014478f900b57db8fbdd4138fb8708e8f5b9df68eb515258ddd7bd38dd703fc
  | 6, 7 => 0xbbf54489bb954c90bb8956f7bb1a42fbbaee5f60badd2ce8badad4dcbac8effbba9e7108ba03c5cab9e450afb9739b56b93813d6b90f9922b8a75507b889a423b831e879b737b3abb64adef9b5813e21b53e8d44b5119d0eb4d5029cb495df6db3fdcd0eb3e5fe9eb39c3338b30f5ce7b305be6fb302ff0cb29cb639b245d698b22dd31ab14b286fb142fd61b0e8a317b0c96be1b097e424b05afbefaf9355e2af92fc43af165fc6af092fddaedcdd92aeae9dcfae9b4eaaae9754f8ad840291ad50b481ac795bbcac5963f5ab713cbaab32c10caad5e1f2aa9db5ecaa9a4f71aa5112cea9e19d0aa9697a7ca8c8d34ea86a9e33a83a13eca8140ccaa7abcb31
  | 6, 8 => 0xd0570a11d028ba63d0088838cfed12f2cfebdc4acf4b4bcdceb6fecbcea7de16cea5b18dce9416aace4c1e4fce4862ffce1b9111cdc321a6cdad83c2cd902eaecd58708bcc574eaacc43ab09cb3b73b2cad46e79ca8a3f6dca6a8519ca58ccf6c9c52cc2c989f727c979c267c923e25ac8bbc428c7f2b88bc7be1892c77537efc7226e26c69e361dc5c954afc5689b7fc550489dc52bd29ac4c62657c4b1adcbc490e66fc472e068c38b02f0c34b554dc2a234c8c2937068c20f6345c1d17d8bc1b4be1bc1920755c1400afac0eb56bcc00f89d5bfdfb475bf6748bebf03ced3bea50ba1be204fb7bd7dca39bd6f862dbd0e3928bcb8830cbc773dd3bc13014e
  | 6, 9 => 0xe51bfeaae4f9e7e5e4864fd3e47fe2fee473c298e4477ce8e3df5281e3b06d11e34cb48fe30cb738e1b55d34e1b1d38ce16d5abfe151f44ae14b1489e123c9c0e10ce622e0581ab4df8acd8bdf6889a1df439f92df14c5fadf00d57cdee3700aded24992dcb9da2edbee5ae6dbda3787daf96c55daae5727da8845a5da5be4a4da3b10fbd89a0fdbd86d7793d832a119d7ec1eecd7e4acf4d7d86c73d7b5536bd79fb587d7309303d70f8e45d6e6c1b6d6e15541d6357959d4e5a825d4b440b3d47e2bc5d44236c2d43b4725d35d68a5d2ecf287d24b59ffd1db7486d1bb412cd1af7b48d1720afbd1667186d143df91d1210d7cd0dc4314d0c83886d0bd7f62
  | 6, 10 => 0xfc625588fb8b58e6fb30e4bffa8fd52bfa1af8caf9dd717ef913ef97f8fb021ef8b81791f89f147af852f06ef84d9ce5f83d389ef7c71525f7b68ec9f735ff7cf6cbe7d5f685fae1f54ad241f444eec2f3e35404f350597ff30a2a58f2e2bc1ef1e5052af1d8ca68f1843f8df14bea61f0e69adef037922af026324af0144d69efdceb4fef882e73ef3af109ee82e96dee788198ee54abcfee4fc033ee45e9afee441d87ee270f99edbab513ed49dcb4ecd2ade3ecb4d194ecb18568ec76d8a7ec0f3292eb4e61b7eab7731eea7c8531ea2c9680e9ea1a12e96fd84de969dde1e8634ff0e7ac8de4e77219c9e748ba26e6b2fa6ae6661ab1e64ea496e642d6a7
  | 6, 11 => 0xff67e417ff461cecfeb24bb7fe52e649fe3d0589fdac6838fc7009dd
  | 7, 0 => 0x480f588746abf796459a9f6644fa0ee9442f8a7143e6200b41954ff93c7116693bc878be3bb1aca63aab64563a53c35839a9fcf5382f707437a735ab37556c273736f9a636b1472f354e703034b158b934a0028b33579fe12f9b83bd2d88960c2be890ab28b0c57927c16f892697e8a6268357e725a06037242388ec230e08c8230afcd321442fbb2141b643213d0eb41dd84e381d8849071d1c82df1b2b0ccc1b083b931a3d29ae194ff85a186eeb7117674d07175489f71700baa214918c82135336fc1320c3721228ea0f121adff31138db071111076c0ff9b4950fbfbb940e76f61f0cadaf8f0ab9dad90a31d4fa052ed88e051e66cb03b2d4cc01be8721
  | 7, 1 => 0x88b153de8734e8a1869d0c928652a50c859380ea851ba7b77eb4b23c7ea564857e8bc68e7ac02b0d798664307870b2a077adac2f77716025776d4a3d7401a9657398e20d72be1e777168f84470da77fc706a5a186e93cc4d6d5a08c66d06cb8a6cca85bd6c9127b16c29d2d76b59a89b69af616d68a20ad96851781f678cc64066d0083c6627fbfa652e3e1f6522187b6452a28e62be787c62b949e85d9938845c9b51aa5c8c93235b2ea9d559b6febb583052a457b4c2905795cc23574581d05656d94255e5f7f4535882115193f546508f486f508e11c750766a3a506d2f9c4ee7ca0c4eb81e434bfa874b4be972db4bd8c5124b9e99a74a18f75c492308e0
  | 7, 2 => 0xb6e3e474b6b4f6bbb66c4cb1b5d0eae6b5c5e686b5765e35b48ed752b485f76bb41fa4ceb3e566eeb2c1bb80b2565e3eb20c13e1b1b0cb74b0f874f0b0ab9c44b0aae7f5afc3644faf6e9e0eaeecf633ad8f0ce5abe90a15aaa9c567aa9d04abaa90b5b4a9e53d89a9a3e1e8a8738c00a8097be5a7de80e0a78f9a9ca6403555a5fabf58a5a6347da2d6cd4aa225af67a205f57ca16c85f3a0d4638f9fa26a329f5539789d91cd3d9d8bd2d19c1bd2849bce82d49a9053da9a709986992861a49772425595a596cd94f752ea94c77cc793699379906b3c488fc2821f8fb859eb8f52f4678e7dd9948e5d05eb8e3c128f8d693f878c7d52408c73a10c8a8fd384
  | 7, 3 => 0xf636c076f625d425f5debaa7f4d8d728f2e06376f1da7ff7f132a566f12851e9efc9b1d7ef9ceba0ed8e5d74ed55185deb267b0cea20978de871bc35e76d6174e51224f2e4e1993be34af87be2bf6959e25db32ae24737a8e1b985dae196beb4e009c8a8dffc7207de4db116dcfe1ad6dc4560cbdb3f7d4cd89ab972d5bb6041d544326cd51a4ddcd4bb51d0d3e6491ed37445c4d2e6fa5ed2df8146d1d99dc7d19eea05d003c44bce3a7dbbcd85be64ccdd20b9cb77eb28cad115b0c838a6dec732c35fc6a01a95c663182bc5052eddc406b2bec206d7acc127598dbfe2ffbcbf5887a1be5ac03cbcfd38a6bae5df50ba4cef42b9f0f164b8d61784b7b2a251
  | 7, 4 => 0xfeb0f725fe52e649fd99d49efd3e7ad2fbe09184f84dbdc2f7474a22f73ca3f5
  | 8, 0 => 0xcd448f3fc742b862c63cd4e3b1606fc2b0028674ad042f43a54a46d99ce3352696692c988d034d138425b93b825c72ab7ef30aa06bd4974164cd913439b575da36d61ca92c92a79027bad6fd204bc7c70bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee0000ee00ee00ee00ee00e0e0e0e0e0e0e0e08888888888888888fffff0f0fafaf0f0fff0fff0fff0fff0cccccc00cc88cc00aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0000aaaa0000f0f0f0f0f0f0f0f0cccccccc88888888ff00ff00ff00ff00eeee000000000000ffff0000ffff0000eeeeeeee00000000ffffffff00000000
  | 0, 2 => 0xcccc0000cccc0000ffffffff88888888ffcc0000ffcc0000cc00cc00cc00cc00ffff1111bbbb1111ff11ff11ff11ff11f1f1f1f1f1f1f1f1cccccccccccccccc
  | 0, 3 => 0xffccffccaa88aa88ffccffccffccffccffcc0000aa880000cccccc88cccccc88ff888888ff888888ff000000ff000000cccccc00cccccc00ff00cc00ff00cc00
  | 0, 4 => 0xf0f0f0f0e0e0e0e0ff00ff33ff00ff33ffffccccaaaa8888ffccffccff88ff88ffcc0000ff880000ffccff00aa88aa00ffff0033aabb0033ffff0033aaaa0022
  | 0, 5 => 0xffffff00aaaaaa00cccccc0088888800ff00cc00ee00cc00ffff0000bbbb1111ff00ff00ff11ff11f0f0f0f0f1f1f1f1ffff0000eeee0000ff00ff00ee00ee00
  | 0, 6 => 0xccccccccc8c8c8c8ffff0000ffaa0000f0f0f0f0f0a0f0a0ff00ff00aa00aa00ffff0000fafa0000cccccccccc88cc88cccccccccccccc88ccccccffccccccff
  | 0, 7 => 0xccccccc0ccc8ccc0ffffff00ffaaff00ff00ff33ff11ff33ffff0000aaaa5555ccccccccccccc8c8f0f0f0f0f0f5f0f5ccccccccccddccddccccccccccc8ccc8
  | 0, 8 => 0xcc33cc33cc33cc33ffff0000aa880000ffffffffaa88aa88ffffffff33333333ff00ff00ff05ff05cccccccccdcdcdcdff00ff00fa00fa00ccccccffccddccff
  | 0, 9 => 0x8888880088888800ffffffffaaaaaa00ffffffff00003333cccc3333cccc3333aaaaa8a8aaaaa8a8ffffffffaaaa8888aaa8aaa8aaa8aaa8ffffffff00330033
  | 0, 10 => 0xffffffff000000ffff0000ffff0000ffaaaaaaa0aaaaaaa0ffffffff333333ffff888800ff888800ffffffff88888800f8f8f8f0f8f8f8f0eeeeeeaaeeeeeeaa
  | 0, 11 => 0xffffffff11111111ffff1111ffff1111eeeeeeeeeeeeeeee99999999999999990000ffff5555ffff00ff00ff00ff00ff33333333333333335555555555555555
  | 0, 12 => 0xcccccccc00000000ffffffff0000ffffffffff00ffffff00ff00ee00ff00ee00ffffeeeeffffeeeeffff000000000000ffee0000ffee0000ffeeffeeffeeffee
  | 0, 13 => 0xffffffff00110011ffff0011ffff0011f0f1f0f1f0f1f0f1ffffccccffffcccc1111111111111111ffffffffaaaaaaaacccc8888cccc8888cc88cc88cc88cc88
  | 0, 14 => 0xffffffff0000eeeeeeeeee00eeeeee00fe00fe00fe00fe00ffffffff00001111ff00ff11ff00ff11f0f0f1f1f0f0f1f1fefe0000fefe0000fcfcfcfcfcfcfcfc
  | 0, 15 => 0xffff0000ff880000ffffffffff88ff88ff00ff0088008800ffffff0088888800ffffffff00007777ffff8888ffff8888ff88ff88ff88ff88eeeeeeee0000eeee
  | 1, 0 => 0x55005500550055ffffffaaffffffaaffaa0000ffaa0000aa55aa55aa55aa55ffaaffaaffaaffaaaa00aa00aa00aa00ffffffffffff8888ffff000088880000
  | 1, 1 => 0xffffffff0000ffaaffffffff00000055f0f0f0f5f0f0f0f5ccccccddccccccddffaacc88ffaacc88ffccff00ffccff00ffffcc88ffffcc88ffffffff33223322
  | 1, 2 => 0xcccccccc88008800ffffccccaa008800ffffffffaa00aa00ffffffffbb33bb33ffffffff000055ffcccc8800cccc8800ffffffff11331133ffff1133ffff1133
  | 1, 3 => 0xff00aa00ff00aa00ffffaaaaffffaaaaaaaa0000aaaa0000eeccaa00eeccaa00ffffffffffffaa00ffff0000aa000000ffff0000eecc0000ffffffffeecceecc
  | 1, 4 => 0xffccff88ffccff88ffffcc00ffffcc00ffccaa88ffccaa88ffffaaaa33332222ffffffff333322220000555500005555ffffffff00005555aaaa5555aaaa5555
  | 1, 5 => 0xffffffffaaaa0000ffffffffbbbb3333cc88cc00cc88cc00ffffffff11113333ff11ff33ff11ff33cccccccc00004444ffffffff00004444ffffffff33337777
  | 1, 6 => 0x3333333322222222ffffffffbbbbbbbbffff3333aaaa2222ffff3333ffff3333ff33ff33ff33ff33bbbbbbbbbbbbbbbbffff0000bbbb0000eeaacc00eeaacc00
  | 1, 7 => 0xffffffccffeeffccffffffffffeeffeeffffffccaaaaaa88ffffffccffffffcc0033003300330033ffffffffaabbaabbffff0033ffff0033ffff3333bbbb3333
  | 1, 8 => 0xffffffffeeeeeeeeffffffffaaaabbbbffffffffffffeeee0000333300003333ffffcc00eeaacc00ffffffffeeaaeeaaffffcc00aaaa8800eeaaeeaaeeaaeeaa
  | 1, 9 => 0x3333333377777777ffffccccffff8888cccc000088880000cc00cc00880088000000000044444444ffff0000ffff11110000000011111111fffffffffefefefe
  | 1, 10 => 0xffffffffffffffaa000000ff000000ff00ff00ff00aa00aa00cc00cc00cc00ccffff0000ffff5555ffffcccceeeeccccffccffcceecceeccfcfcfcfcf8f8f8f8
  | 1, 11 => 0xfff0fff0faf0faf0ffff0000ffff00550000000000550055fffffffffffafffaffffffffffaaffaafffffffffafafafaffccccccaa888888ffffffffaaaaaaff
  | 1, 12 => 0xfffffff0fffafff00000333311113333fffffcfcfefefcfc0000000000005555fffffffffffffafacccccccccccc8888ffffffffaaaaeeeeffffff00ffffaa00
  | 1, 13 => 0xffff0000ffff4444ff00ff00ff55ff55f0f0f0f0f5f5f5f5ccccccccdddddddd0000000005050505fff0fff0aaa0aaa0fcfcfcfca8a8a8a8000000ff005500ff
  | 1, 14 => 0xffffffff33333300ffffffffffff3333ffffffffff33ff33ff00ff0033003300ffffff0033333300aaaaaaaa22222222ffff000033330000ffffff33ffffff33
  | 1, 15 => 0xffccffcc0000ffccffffffff0000ffccffffffff00000033ffccffcc00000000ffffffffffccffccffcc000000000000fffcfffcfffcfffcaa88aa88aa88aa88
  | 2, 0 => 0xfffffff0fffffff0333333ff333333ffaaaaaa00aaaaaa00ffffffff003300ffffffffff11115555fffffcfcfffffcfcaaaa8888aaaa8888ffffffff000033ff
  | 2, 1 => 0x5544554455445544ffff4444ffff4444ff44ff44ff44ff440000ffff0000ffffeeeeeeeeaaaaeeeeffffffff00333333cccccccc000000ccffffffff000000cc
  | 2, 2 => 0xffccccccffcccccc00ee00ee00ee00ee0000111100001111fefefefefefefefeffffffeeffffffee001100110011001155555500555555005555444455554444
  | 2, 3 => 0xffbbffbbffbbffbbeeeeaaaaeeeeaaaa00000000777777770000777700007777ffffff88ffffff8800770077007700770000eeee0000eeeeffeeeeeeffeeeeee
  | 2, 4 => 0xffaa0000ffaa0000005500000055ffff0055ffff00550044004400440044ccddccddccddccddffeeffaaffeeffaa33773377337733773322332233223322
  | 2, 5 => 0xbb33bb33bb33bb330000000055ff55ff000055ff000055ffffffaa00ffffaa00eecc0000eecc0000ffffeeccffffeecc1133113311331133eecceecceecceecc
  | 2, 6 => 0xff00ff55ff00ff550000444400004444ccccddddccccdddd00ff00aa00ff00aa3333777733337777ffffeeaaffffeeaa3333222233332222ffffbbbbffffbbbb
  | 2, 7 => 0x55555555bbbb3333bbbb3333005500ff005500ffffaaff00ffaaff00ee00cc00ee00cc00ffeeffccffeeffcc1111333311113333eeeecccceeeecccc
  | 2, 8 => 0xf0f0f0f0f0f0f0ffafafafafafafafa0000cccc0000cccc0000ffff0000aaaaffffffffffaaaaaaffaaaaaaffaaaaaaffffffffffffaaaaffffffffeeeeaaaa
  | 2, 9 => 0x3333330033333300ffffffff333300003333000033330000ffffffff330033003300330033003300ffffffff222222222222222222222222fffff0f0fffff0f0
  | 2, 10 => 0xff00cc00ff00cc000033ff000033ff11551155115511550000ffcc0000ffcc0000003300000033aabbaabbaabbaabbff333333ff333333f3f3f3f3f3f3f3f3
  | 2, 11 => 0xffff00ccffff00ccaaeeaaeeaaeeaaeeffffffff00aa00aa003300ff003300ff1111555511115555aaaabbbbaaaabbbbffffcccc00000000ffffffffffffcccc
  | 2, 12 => 0x333333003333330055555500555555cc888888cc888888000000cc000000ccaaaaaaffaaaaaaffffffff0000000000ffffffffffffff00cccccc0000000000
  | 2, 13 => 0x55005500550055004444444444444444ff00ffccff00ffccaaaaeeeeaaaaeeeecccccccc0000ccccffffffff0000ff00ffffffff0000ccccffffffff0000aaaa
  | 2, 14 => 0xff000000ff000000aaaa0000aaaa00ff000000ff000000aa00aa00aa00aa5555000055550000
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x180802004
  | 4, 0, 0 => 0x198301c3200283c182a0800141e280703400a0f1583820005078981c100028783a0e0a001452280703400a0f060d464005100301c1000283c820e1b80141e0c0710000a440a83828005078301c3100283c50270800142a0e0685000a36060386e005
  | 4, 0, 1 => 0x78301c30002858300e0b80141e0c070ec00a520d038320051b0d06a1000283c180e1c00141c070303400a0f0603838005240541c140028f0180e080014580c0704000a08038180a045050881c14002820300e2600141e0c1d04000a130603820005
  | 4, 0, 2 => 0x230781c1400283c040e0080141e240705000a440c0382e005078d01c010028601c0d0b80141e0c070e400a250c0382e005178681c1900295c340e0c80141e2d0703400a080d038a04f5148304e0d0028202a0e2380141e120704000a0f1e83820005
  | 4, 0, 3 => 0x108301c1000283c860e08001410560706400a1a07034320052a0681c1900283c680e19001414090301408a1f0e83828005060240e05022820340e0c9554340e0c8b800a080d14432005018301c0100283c1c060680149a180705c00a160d03832005
  | 4, 0, 4 => 0x78301c3f00283c180e2100143e150705000a4e0d038320050b0541c14002928300e0b8014460e0685000a0f0604420005050a04e0d002828680e0080148a150705000a361a03864005040541c1424a820360e0c801410180705c96a440d03832005
  | 4, 0, 5 => 0x3e01808200050787c1c140028300e0b02811410530706400a0a1a0d464005
  | 5, 0, 0 => 0x50301c0d340018000f06038b05956283c180e080018140c073001a0062f8281c06080018106c06039240066383c500e080018100a3003828f8604178240e080018140c0703432006242e4180e080018100a09038ba0462a028180e0c8019b00a060382000604028186d080018880a4183820826
  | 5, 0, 1 => 0x350d8180e1900197c0f060382000654828180e0800181441070401a00622278180e082759b60a060386e006350681c100c8019b80f060382000622028180e0c80181e2406038200060b1fc180e080018105e06038ba046050240c05080019ae0f060382000605038ba06068018100a0f0388e006
  | 5, 0, 2 => 0x503c1c0608001810180705c00c466d83c680e0800181e0c0704000bb6040301c07340018d80c070342e006078301c1059001810150705000bb60503c180e190018140c070415400635028180e0080182c650d038200064aa64180e080018d825060382e00604028300e0812d88c1e0603820006
  | 5, 0, 3 => 0x701c0c1033801810b90f03828006221b0180e0b8018cc0a41838208260003c1c060800141e0c6803820006078301c1071001810750701c2000600020140e082114d40a45038280067e828180e080018100c0881c200060003c180e190015840f0603820006040294e0e0a0019b4360603820006
  | 5, 0, 4 => 0x4a028180e080018106c130382e0060f874180e08001810bc0d038320066d03c820e080018140c0742c20006588301c1059001810640701c2000604038ba07030118d80f0c03820006040282206080018100a45038d0006078301c10003ad99c0f0603820006350283e0e0a00198e0a0609c1a006
  | 5, 0, 5 => 0x25028300e08001810652b038200060418c180e34a758106107018200064c028180e4b80182c0a06038640066d03c180e1b80191c0a0603820006328681c10068018100a4f8383800635028180e188018d40a1409c20006041b01c060b80189a6c060382e00604240180e08001810180705c00046
  | 5, 0, 6 => 0x47828180e0800181e0c0704032006043c0340e08001888650d03820006078301c10001ad8d40a060d46400627028180e0c8018100a0c038d20063a028180e080018100a0c038ba0460003820002d16d4d41e0a83828006070240e06080019b6361a038200061f03c180e008019fc0a0603820006
  | 5, 0, 7 => 0x40601c5d0b8018d4650d0383200604054180e081259480a0603820006040541c140016581e0c071741a00607bb8180e08001810650d838200063503c3c0e0a00181e0e2e81820006050901c10660018100a4183838826078301c10340018d40a1303820006078301cc00800183c157d03828006
  | 5, 0, 8 => 0x20300e0b9615260a060382000604054180e340018100a558382000622854180e08001a080a060382000604278180e0e275810180705c005862f828240e080018d40a140381a0065f83c180e080018180e038401a0063d828180e080018000a0f8382800500020180e260014d40a1583820006
  | 5, 0, 9 => 0x588301c100016598c0a06038200060601c16050800185e0f06038200066383c18270800181e0c76838200060418c180e038118be5e0603820006050380c10068018880c0701c200062f828180e2e81181e0c070406e0060422c180e0b8019500a0603820006050301c32068018d40a060a820006
  | 5, 0, 10 => 0x7ba8180e080018100a0f03960006078301c10003998d415070402800605344180e06801810860d03832006078301cec080019b60a1a0d420006040681c190001181e0c0704000a26078301c10008018880a07018200062b828180e180018d40a060e8200063120d0a0e082098460c070401a006
  | 5, 0, 11 => 0x40282411080019a40f1683820006050d01c101900189a0a1303820006670301c106680189c650d0382000600020340e004195c00f0603820006078301c0d0a0018100a52838280060503c3c0e0a00182c1506038200066183c180e0800198e29060381a0060441c340e0c8018100e0381820006
  | 5, 0, 12 => 0x41781811080018140c0703400cb6350a4500e080018d40a06038380063283c180e0c8018100a06044ba0463503c300e080018c60f06038200060f854180e080018101a0706400d66050301c780800188a0a0f0382800606038ba07338118006a0c0382e0050003c3c0e0a0014109e0f038289d6
  | 5, 0, 13 => 0x4194340e0e0018946c060382e0065d028180e08001a060a060382000635028180e1c0018100a300380c04604298180e348018ee0a060382000605038ba06338119e60a06038200066383c180e0680181e0c0704000d56040681c5d0c8018000a140381a005310380e060800195e0a0f03828006
  | 5, 0, 14 => 0x20340e0c9614106106038ba0466983c180e080018100a32038d20060520c1c67342099b60f060d42000604028c80e2e8119780f0603820006040681c19001618101a07064004f64da68180e080018520c070401a0060787c180e0800181063060382f016042f02a0e0a0018cc0a0701820006
  | 5, 0, 15 => 0x7b828180e08001810f90a83828006041802a0e0a0018100a3c838320063503c500e080018100a061c82000635028180e180018180e2e8240e0460b0283c0e0a0018d4ef06038200060003c1c002c96942a0c070401a00635028180e1d8018000f07040b05a5041843c0e0a00187c0f1a03820006
  | 5, 1, 0 => 0x7831d20e0800181c070581820006078301c100039187c0f010382000600020ac0e080015a40f060381a006050783e0e0a0018140e2e8240c04622054180e08001810650d038600061283c180e080018d40a0903820006078301c101900181e60060382000650a78180e082758107a0603832006
  | 5, 1, 1 => 0xf074180e080018000f0c0382000556028180e0800181ed106038200061f00c180e080018d4de06038200066d8cc180e08001810650d038ba0467d8202a0e0a00181eb30603820006350d8183508001810b40c03820006040a41c060800181edf060382000604028e60e080018d45e0603820006
  | 5, 1, 2 => 0x48828180e0800196c0f0603820006040601c170040597a0a0603820006198301c10068019700f06038200063503c180e0c8018141e07034280060401c0c05080018d40a060387200604028180e2801192c0a06038200067183c180e08001810864283820826001a8340e0c80141e0c0704000c46
  | 5, 1, 3 => 0x350380e06080019ecf106038200061b0301c10068018d40f208382000635028480e0a00181e0c0704000cb604218340e08415888b10603820006220283c0e0a0018880a06038ba046040481c07080018a40a06038320060503c500e0800183c150719c28006352e4180e080018d4a6060382e006
  | 5, 1, 4 => 0x6d028180e190018141f07040280063503c180e1b801810700701c0c0065a3c4180e080018106e06038200065b2c4180e0800181e0c0704000d464303c180e08001a000a06038200060b028300e080018101e0701c28006040541c140001183cfc0a838280060003c500e080014f80a0603820006
  | 5, 1, 5 => 0x78301c10003258100a06038a04f6040601c1700165814240703428006050301c1084801810155983820006698301c10068018be0a0604420006042193e0e082758100a07018d2006078301c10003758000c07000b25b585028180e080018105e0701820006350281c06068018000c07040b05b5
  | 5, 1, 6 => 0x2b828180e0c8018106c060393800633028180e2e8118140c070405c006350a41827080018100a06039180063503c180e00801810150705000f86078301c10003599680f060382000600020140e238016100a060382000605088180e080019ea0a7a03820006310301c5d038118101a0706401056
  | 5, 1, 7 => 0x41b1060e0ba098d40a1a038640060503c820e08001810150705000586050601c100680195c0a06038200061f028680e0800181089060382e00624054180e0800184a0a0c038200060003c180e0c80145e0a060383200663828500e0680181462071740c046040541c5d0a0018cc0a0f03828006
  | 5, 1, 8 => 0x78781c100a0018140f060386e00622028300e0800180008050301c5c5078301c10003a18000f20838200056d828680e1900181085060383800604185060e082099460a060382000604029060e08211800080a838285853503c5a0e080018106c06038980065303c180e080018101a0714032006
  | 5, 1, 9 => 0x281c060680142c0a06038320067283c180e08001814ff06038200060003c180e1b8014fc0a3e8382000604278c80e082759840a060381a00644028180e080018180e2e81c1604604278180e08281800080603820a052a028180e080019a40a060381a006078301c10348018d418070402e006
  | 5, 1, 10 => 0x5364180e08001814241a0382000604054180e2e8119c20a060382000626828300e08001810630c0382e00640a00180e0800194c62060383200604408300e0b8018100a062342000637828180e0800181e0c0704000b7604184180e340019820a06038200066403c180e0800181428070401a006
  | 5, 1, 11 => 0x41b0c80e0b8018100a0f0395a006001a82a0e0a0015700a0603820006040681c19001658d40f060386400604030ba07028118000f0603802005041c41c06080018100a0603832556050301c19170018900a0f0382800604028c00e342098100a0614432006002c4180e001654d4ca0603820006
  | 5, 1, 12 => 0x40681c19004198d40a060442000604028ba06028118ae650d038200066d83c180e1900182c6c060382e006351b0300e0b801810bc0c0382e0065a828180e0800184a0c070402e0064a9b0180e0b8019ce0f06038200063503c1c0608001810280701c20006040681c760800181e831a03820006
  | 5, 1, 13 => 0x1809038142000606038ba07068018100a06038ba5c60003c5a0e0800156c0a0603820f26078301c100033d81e0c07040008762f8301c07080018c41e0a83828006328bc340e080018000a1a03864005
  | 6, 0, 0 => 0x20ca1a07000b2c00351b0180e0b80181130050301c10003911680a060382000700020ca1a07040b0c080503a713b08001c106c060601c17003910140c07040009d7041843c0c0704000e0a06038ba1006801c00440603800598630201518060382000735028180e081a400e08050301c5008001cd40a0f0382014003820ca1a0704000587
  | 6, 0, 1 => 0x22028180e2e84000e6a050301c10002ddc100a8f8301c10003b20d40a060382000704194f40c0704000e6a3603c180e08001c109e0627c1c104eb820ca0a3c8382000732828180e3386400e087c854180e08001ccc0a0603820002d3820c01506038200070b028180e0805000e08050301c1000471c100a06038200090b858141e0603820007
  | 6, 0, 2 => 0x4028180e2e81808e08050301c100049dc014e050301c002cb020180e2e81c200070402a1a0c0704000e00a5028180e001658cc0a060382000023822be0a0603820007050783e0c0704000e6c05188300e08001c000a060381a002cb020c60a06038d200704028180e08002aae00050301c100696181063050301c5d023820140e030402e007
  | 6, 0, 3 => 0x7d8202a0c0704000f6104028180e0c801c006a078302000a3b1a814831a0382000750828180e0800144e08052cc340e08001c00d2078301c10003000880a060382058604028180e0858c00e00040541c100a0018100a06038ba105939a87c0a06038200073503c180e080027ee08050301c1900415c880a0603820002c382014180704000597
  | 6, 0, 4 => 0x1a8ca1a0704000c0836028180e94001c0008060382000aa3020180e2e81c2004700198180e0016618c0a418301c6734001c140c070401acc003800cc0c07040b10c63503c180e08000b2e00040301c07001659b66a050301c32003800100c0701c20586042f0141e0705000e0805038ba0608001c106c0c0382017003820140c0704001547
  | 6, 0, 5 => 0x20140e03040b0c08050301c500c801cd465078301c10003820d80a418382082700020180e0b80188c0a06038200d0a001db6da050301c100038283c0c070401a007002d8140c07000b2c0844828180e08001cc40c071740e1000397c140c07040006b735028180e080019ee0000020300e0b8014d40a06038200043b9a8060a0603820007
  | 6, 0, 6 => 0x4028180e080020cec735028500e08001c006a0783820002d3020140e2e8182004733028180e2e84000e08050781c1400431c0048050301c10003020140c07174090c704278140c0707000e1e0a8301c1033801c100a0603820009cb800100a070180059600020140c0707000c08050301cc008011c100a300781c14003820146006038ba047
  | 6, 0, 7 => 0x41b0140c0706400e00040301c5d024318d40a120301c10003820d8b4060382000704028180e08002cceda050301c1006801dae6a050301c10003820140c07042ca0074a828180e0825c00e44050301c100a001c1132050301c10003910141e060382000704028180e080025ae0a31038ba0608001c006a050301c582cb314d40a0603820007
  | 6, 0, 8 => 0x5f1a8140c0704000e0843028180e0e001d8e0a06038200d003800cc0a0603820586053c4180e08000b2e08060380e100a001c006c078301c10003020148307040d0827050301c10068019ee080f0301c0708001c1015060382000023998140c07040005876e1a8140c0704000e08364b0180e08001c3cfc0a8301c10003800101e07050010c6
  | 6, 0, 9 => 0x41b0180e0b80202e6a69028180e08001c1102050601c10003820140c070427c00704029060e08208b2e6a050301c1059001c006a060380e100030224a0a060382000700020140c070c000c0887028180e08001c000a07040005a9fb1a81e8306038200070503c180e080027ee00040281c104121d80066050301c002cb254149a0603820007
  | 6, 0, 10 => 0x35028180e0838800e6a698301c10004fdc100a06044200035b8281e0c070400059705090180e0803400e0035028180e190018180e2e81c1610003820bc0a0603820007611a8140c0704000e08052281c100a001c0008050481c100030210c8506038200070003c180e080027ecdb35028680e08001c1063050601c100039a8140c0704000bb7
  | 6, 0, 11 => 0x20bc0c0704000c000403820582d4318106c051901c100038202a0c0704000f8735338140c0704000e08050301c1900165c100a060382000abb9a815420603820007042d0180e080029ae080520d0a0e08209c006a050380c1000331c100c0701c200073503c18700704000e08328681c1000415cd40a063401c10003820140c0d038ba047
  | 6, 0, 12 => 0x20340e08001acc080a8301c5d08001c2c6c050301c100039a8d80a0c03820007330283c0c0704000e085e028300e08001dea44050301c10003a54d80a060382000704028180e2e810b4e00078301c10001658000807000b25a8630213c0c070413a59704278141e0705000f413503c180e08001c0044050301c582cb020140c071d820007
  | 6, 0, 13 => 0x20140e0c800b4c08061740e0508001c0065078301c100031945e0a060382000757828180e08000b2e08050301c1900419c100a060382000883b1c100a0701820007000281e0e08000b4c6a078328c0e08001c1065050301c19003820142606038200072b994140c0704000e00050301c100033d8cc0a060382014003820cb480603832007
  | 6, 0, 14 => 0x41b0180e0b800b2e08050301c100056dc00080a8301c002cb338140c070401a007040283d3c0704000e0004054180e081618100a0603860006b3822360a0603820007042e4140c0704000e000003c1c10001694880a0603820b2003800109e070413a5a600000101a0706400a080a8301c1000161c100a0f0382800023820140c0704001317
  | 6, 0, 15 => 0x4a828180e08000b2e084f0301c104ea89cd40c071740e100039941462060383200700020180e0827544c08050380e0608001db66a078301c1000380010b90603820006040283c0e0b85000e00578281c10001698100a2e8180a10003820140c071742e0470503d060c0704000e95050301c10004b9c101e0a838201400380010a6060382e006
  | 6, 1, 0 => 0x1a81c100016a18ca14f028180e08001c006a0603820002db0201412071742000700284140c0704000c08050301c10004d9c100a0f03828004eb8001e83060382000635028180e0806400e4405032a00e08001cd40a06038200035bad8140c07041640070b028180e08000b2e00040601c10004318100a0f2cc1c1000382014830603832007
  | 6, 1, 1 => 0x4194340e0806400e6a05038ba0608001c100c38038ba07003800140c070412e0060b194140c0704000e6a078301c1006801c00db050d01c10003020153a060382000735028180e081a000e6c12828180e08001c100a0f03828007c3800100a070400116635028180e6004000e00041b01c1700169800080701c0c10003020140c074d420007
  | 6, 1, 2 => 0x41b0180e0b80104e4805078180e08001cd40a8b8301c10003800d42906038200060034c180e080027ec080f054180e08001c00160503820002d3020140c07174d200704028300e0800188e082f0301c5d08001cd40a06038ba0d003820141e071742800735029dc0c0704000e0004028180e0053d8d80a06038200d0039a81e0c1a03820007
  | 6, 1, 3 => 0x20141e07050b0c0a06038200d004fdc100a0603820ad003820ca1a0704000597351b0180e0805c00e0004029660e0052d80008050301cb2a4b000d4150603820006221b0140c0704000e08050781c1400161c106c418301c17003d60100a0c0382000704028e00e2e81800e00a083c180e08001810634f0301c104eb800100a0705000bb6
  | 6, 1, 4 => 0x4029060e0820a18ec735028182708001c140c070401a002cb9a8140c7683820007310782a0c0704000e0805181060e08209c10bc050301c19003b6cd4360603820007041e8180e0805c00f4335028180e08001c000c07040010c9fb1a81e020603820007355201e0c0704000e0830a0c180e08001c109e050601c10003820148a0603832007
  | 6, 1, 5 => 0x35028180e0800144e6a050301c1000511c106c050380c10003858140c07040011d73503c180e08000b4e4d36028180e08001e9c0a0603820002cb820c66c060382e00700574140e08000b4d4a050301c1000165cd49e078301c1000382014180704000047040301c0708000d6e6a17828180e08001c106c050981c10003b6c140f0603820007
  | 6, 1, 6 => 0x40281c0608000d6e00350301c1000511800660604001478630281e0c070401a00704028180e0856800e08071740e0608001c880a060382000a6b91014f106038200070036c1e0c0704000c00b40301c100043180008418382082863194140c070401a00704028c00c07041f0e6a050301cec08001c014c050301c002cb020c60a3203820007
  | 6, 1, 7 => 0x22194140c0704000e08050301c1000491c1113050301c10003820140c071a42800700000180e08000b6a08060380e1000165c100a06038212f003820146006038d000735380140c0704000e6a050301c0d0a001c000805038b0592d30281e0c1a0382000704028180e2e85008e08050301c10004a5c100a0f0301c5d023800140e08034005a6
  | 6, 1, 8 => 0x4028180e0800268e00050301c5d06801800440503820002d3000140c07040012e60003c18340704000cb6050301c1000165c006a050781c14003020180e944ac2000700020180e0c80218c00040601c100b8018000f06038200d003000be0a060382000640858140c0704000e085e1b0180e0b801c10f0050301c10003820140c0704001647
  | 6, 1, 9 => 0x1981c100016a18c080529c180e08001c00080701c20002d30201418071742000735194140c0706400e08050301c10004cdc10860527c1c10003920140c0704000bb70520c180e0803400e08050301c10af001c100a0701820002cb820140c070403800704028240c0704000e6a31828180e08001c10150603820005db820140c0704001567
  | 6, 1, 10 => 0x352f0140c0704000e0004028300e081618d40f06038ba10003821680c0d038200074a828180e0800218e6a0507c180e08001c10b90f0301c100039101483060382000704028300e08000b0e0830184180e08001c112a050301c10003800d436060382000622028180e0800104e6a05228180e08001d8e6a050301c0d0039a8140c0704000d57
  | 6, 1, 11 => 0x421814830704104e4405031e80e08001c006a0503820582d3020140c072702000704278140c0706400f41050301c1006801c0000040541c14002821060c0701c200073534c140c0704000e002b828180e080018140f0603820002d3998140c070400059700020141807000b2c080522c180e08001db66a050306a10003858140c07040010c7
  | 6, 1, 12 => 0x1a81e0c07040b0c003534c180e080018100a910301c10003800106c0c0382e0060003c180e08000b4c08050301c1000469c109e06038209d2d382178650d0382000700058180e0800218c08050301c5d03811c009e078301c100030012a0c07040010c6001a8140e00164b4c08051e41c100a001c002f050301c10003020140c070c020007
  | 6, 1, 13 => 0x57828180e08000b4e0805229060e08001c100a060383200023800100c071740e04635094140c0704000e002202818002cd1d800660503820002d3110140c07040014b704029060e0805d04f4035028180e08001c0008050302210003020d80c0705c00c47001a81e0c07000b2c6a050301c1019001cd40a300301c10003802d40c07040010c6
  | 6, 1, 14 => 0x402ada0c0704000e6a0f054180e08001c1107050301c190039a8140c0704000e4700028180e0685000c08318301c0708001c10864f0301c104eb820140c0747820047040283c0e0a00176e0853278180e08001cbe0a06038ba10003996c40a060383200704028180e080024ce0004028180e021ad81086050301c19003820140c07042d8007
  | 6, 1, 15 => 0x4028180e080022ce08360301c1700169c9c65050301c10003800100a06038010666d828180e0803400e6c050601c1033801c000805038ba06023020180e038182000733028180e0800104e08050301c10a9001c100a0603820008cb9b2b20a0c0382000735028180e0b85000e6a0537c180e08001c000a0603820008eb002d20c07040010c6
  | 6, 2, 0 => 0x50301c100680218e00040681c100c8018ae0a0603820006b3800100c0704001196042d0180e080013ae0035028300e080018100a060382e68003820c60a07018200070f055f40c0704000e6a05344180e08001ccc0a418301c10003858140c0d0382000704028180e08002b8e6a052cc180e08001c000a0603800599fb0213c0a3203820007
  | 6, 2, 1 => 0x4da54140c0704000e6a050301c1000515cd43e078301c100038202a0c07040005970503c180e2e84000e0063828180e068018000a788301c002cb38cd40a06038200073503c180e0805000e08360301c1700011cd40f0f0301c100039a8140c0704000c470b028180e08000b4e00220281c002c96998e6a148301c10003820140c0706400d67
  | 6, 2, 2 => 0x251b0140c0704000e00078301c5d080018100a06038200087b820140c070400112722028180e0800218e0004029060e411658000806038b059863000141f06038200063f058140c0704000e08050301c5d0c801c10b90603820005dbad8d40a0603820007000301c100680218c08530301c100b801c140c1a038200d003da4140c0704001457
  | 6, 2, 3 => 0x4028240e08000d6e0853028180e0c801c000a078301c102c3000100a4503828006041b0141e0705000e0836028180e2e811c100a598382000413820c00c0701c200070418c140c0704202eda3503c180e08001c100a9b8301c10003820140c07174d0007005a4140c0704000c0c071740e1033801c100c8a0380e10003820ca0a0603838007
  | 6, 2, 4 => 0x639a81e0c0704000e0004028180e0c9618006a050a01c10003254140c070402e0070402818112e84000e6a0183c180e08001c0044060382000863020140c0704001157000202a0e08000b4c6a050301c100032dc000a078301c002cb020140c0706400587000301c10b580218c0836028180e34801c140c070401acd003820140c07064004f7
  | 6, 2, 5 => 0x35218140c0704000e08051801c0608001c0000078301c002ca910140c070400149704028180e080029ee082f0301c10001adc00084f0301c9d2cb0281c5d03040ce0070402a280e0304000e08050301c10004f5c0000078301c102c2820140c07174086b722029660c0704000e080545c180e2e801c2c0a06038201700380010b406038014d6
  | 6, 2, 6 => 0x50301c1006800b4e08328681c1000011c100a418301c1c0038015e0a06038005964f028180e0803400e0832828180e18001c100a32038ba10003820140c070400167704055060c0704000e08360301c5d0b801c109e0603820694eb828181a070401a0070b029000c0704000e08050380c1000431c0025050301c100031a8140c0704000d47
  | 6, 2, 7 => 0x35028180e0800192e4405030340e08001c180e2e8240e10003820141e0705000597041b0180e0b800b0e08050301cb008001c100a06038ba042cb820141e0a838280075b110140c0704000e08050301c1049001c00080701820008630210c650d0382000704029660e0800296e08050301c1059525c106106038ba100039a8140c0704000dd7
  | 6, 2, 8 => 0x4028180e0800240e0832828180e2e811c00080f0541c14003020141e060383200722028180e08000b4e08050981c1000311cd40a0603820006b39a9680a060382000722278140c0704000e00350301c002cc3180008360301c172c30281e0c070402800700028180e085ac00c0805294180e08001c006a0603820588630281e1e0603820007
  | 6, 2, 9 => 0x58140c07000b2c001f03c180e080018100a0f0301c68003820141b060382000705038ba090304000e004a828180e001658000f060382014003110140c0704000f2704029060e082090ee4505078180e08001c109e0603820144eb8001e1e060382000626828180e0800188e084f078180e08275c0008050382000abb1a9a40f0603820007
  | 6, 2, 10 => 0x134140c0704000c08050601c1000405d5e0a060382014003abc141e06038200070002014260704000c0a06038200d0b801c880a0603820000238016c0a0603820006a6028180e08000b2e6a050301d1e08001c006a050301c19003368140f060382000704194340e08001ace08050301d2308001c000805038ba042d3020180e03840005a7
  | 6, 2, 11 => 0x42f02a0c0704000e0805078180e9c001c000a06038200065b3d8880a06038200073120d0a0c0704000e984a828180e08001c100a060382000a9b80010650d038320060402aa20c0704000e08328681c5d08001c00da078301c10003058140c3e8382000704278140e0304000e6a53028180e08001cca0a060383360003b1c140f0603820007
  | 6, 2, 12 => 0x8050301c1000445c1086050301c1082b820d80c0705c28007041b014180704000e006383c180e080018106c0f0301c17003910140c070402e007
  | 7, 0, 0 => 0x20140c07040006b7001a8140c070402800700020ca0c07040010c7001a8141e060382000700020180e2e81c2000704028180e08000b349800020140e08000b50c704029660c0704000598041b0140c07040005a8041b13c0a060382000800020180e08000b30c704028180e2e81c2000800000cc0a060382000600020140c074a02000704028180e08000b30c8041b0140c0704000c48
  | 7, 0, 1 => 0x4028180e08000b25a800020180e08001050c704278140c0704000598000201517060382000704028181a070400059800020140c072c80059704029060c07040010c800020140e2e8182000704028c083060382000804028180e08001050c800020140c07040d000700020140c073002000700000880a0603800596041b0140c070400004800000100e08000b50c600020140c0704032007
  | 7, 0, 2 => 0x4028180e2e840006b800020140c0704000a2704028180e0805c0059804218ca0a0603820008040283c0c0704000bb804194140c0704000048041b0140c0717420008000213c0a07040005a704028180e0800008598041953c0a060382000800020d80c070402e00700020180e0800219737000001015060382000600020140c074e02000700021060c07040010c70031cd40a0603820007
  | 7, 0, 3 => 0x20140e080013a5a7042181483060382000800000100a0f0382800600000100a06038ba04604028180e2e8400059804194140c0704000d6800020140e0805c005a7042d0140c070400059804028180e080013a59800020d80a0603800597042781483060382000800020d80a060382058700020140e08000b4d4700020140e08000085a704278140c0704000a28041b0140c0704000588
  | 7, 0, 4 => 0x20ca0a0603820587041b0140c0c0382000804194140c0704000588041b0140c070402800800020148a0603820007041b0141e060382000800020140e2e840005a700020140c07000b34d700020140c07040b059704029060c070402e00800020ca0a060383200704028180e08000b059804028180e0805c0082804194140c07174200080418d3c0a060382000800020c60a0603820007
  | 7, 0, 5 => 0x20140c070010459704028180e080500059800020180e0800219457040283c0c0704000598040283c150603820008001a8140c07040013f7000201460060382000704029060c071742000800020f40a060382000700000100a07000b25a600000100a07040b05a600020140e08000b572700020140e08000b05a700020ca0a0603800597001a8d80a060382000700021780a0603820007
  | 7, 0, 6 => 0x1a8ca0a060382000704028180e2e8182000800020141e07040005a70002014b3060382000704028180e08000090c800020180e08000b50c700020140c0705c280070418c140c0717420008000213c0c07040010c704194141e0603820008001a8140c0704000597000203c150603820007000201483060380059700020153c0603820007000201483060382058704028180e08000b50c8
  | 7, 0, 7 => 0x4028180e2e840010c800020140c07040016e704028c00c071742000800110140c0704000597001a81483060382000704278140c07040005a800000d40f060382000600020140c07040b16f7040283c83060382000800020140c070400145700020140c07000b34b700000d40a07040005a6001a8140f060382000700020180e08000090c700020140c0704000c4700000100a0c03820006
  | 7, 0, 8 => 0x20180e08000b10c704194140c070400105800504d40a060382000700020140c07000b30c700020140c07040b10c704028180e08000b10c804028180e08000085a800020180e2e840010c7042193c0a060382000800020140c0704000d47000210c0a0603820007041b0140c070400101804029060c070400087800000140c07040013f604028180e082c80059804028181a0704000048
  | 7, 0, 9 => 0x20140c074782000700000100a060383200604028181a071742000800020140c07000b349704028180e0805c0004800000140f06038200060002014b3060380059704028180e080013a5a800022580a060382000700020140c0704000d6700021680a0603820007042f0141e060382000800000100c07000b30c600000100a418382082600000100c07040b10c604028180e0805c005a8
  | 7, 0, 10 => 0x203c0c07040010c704028180e08000b05a8000015e0a060382000600020140c0d0380059700020140c0d03820587000214c0a060382000704028180e08050010c8041b0140c070400059804028181a07040005880036cd40a0603820007040283c0c07040010c800000000f060382000504028180e2e840005a800000109e06038209d604028c01e060382000804278140c0717420008
  | 7, 0, 11 => 0x20d80a07040005a7001a8140c1a0382000704278140c07040d200800020140c07040b16e700020180e080021974700020140c07040d2007001a8140c070401a00700020141e070402800700020140c07000b25a700020140c071742004700020140c07040b05a7000213c0a060380059704194d80a060382000800020180e08050010c7000213c0a0603820587001a8140c07040010c7
  | 7, 0, 12 => 0x4278141e060382000804194140c070400059800020140c0705c0059700020140c070402e587041b01483060382000804028180e0805c00588041b0140c0704000828000002c0a060382000604028180e08000b34d8000012a0a060382000600020140c070000859704194140c070403200804028180e2e8402e008000201479060382000700000106c060382e00600000d40c07040010c6
  | 7, 0, 13 => 0x20140c071740059700020140c07040008770000010650d0382000600020140c07174205870418cd80a060382000800020ca0a07040005a704028180e0805000048040283c0c070400004804029060c07040d0008001a8140c07040005a7001a93c0a060382000700021680a060380059700020140c070013a59700020140e08000b25a7001a8140c0d0382000704278140c0704028008
  | 7, 0, 14 => 0x40283c0c0704000f8800020148307040005a704278140c4f8382000804028180e08050009d80402906850603820008001a8140c070402e007040283c0c07040009d8042f0d80a0603820008041941483060382000800000100a06038b059600000140c070401a00600020140c07000b059704028180e0805c28008040283c0c070402e00804029060c070400059804028180e0800104598
  | 7, 0, 15 => 0x20141e060380059700020d80c07040010c700020140c070402858700020141e060382058704028180e0805000588040283c0c070400058800020140e08000b5717001a8140c071742000700020140c0704000bb700000cc0c07040010c600020140c070416400700000100c0701c2000604028180e2e84028008040283c0c071742000804028180e08000b34b800000880a0603820006
  | 7, 1, 0 => 0x20140c07040b170700020d80a0c03820007042f0ca0a060382000800000d40a060380059600000d40a0603820586000201542060382000700000100a070182000600020140c0705000597
  | 8, 0, 0 => 0x4028180e08000b0e08050301c5d08001c100a0603820004eb820140c070402e00704028180e0800008e08050301c1000169c109e050301c10003820140c0d0382000700020180e0800218c08050301c1000431c100a418301c10003820140c070400082700020140e08000b4c0832828180e08001c100a0603820002cb820d80a0603820007
  | 8, 0, 1 => 0xd40a060382000604028180e0805000e0805078180e08001c0008050301c002cb000100a0603820586
  | 9, 0, 0 => 0x100a0603820006
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def S63_wireAt (i : Nat) : Nat := sprW (fld (S63_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S63_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireAt (fld ids 9 0) :: S63_stateWires n (ids >>> 9)
def S63_S (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWires (packed &&& 15) (packed >>> 4)

def S63_wireSAt (i : Nat) : Nat := if i < 373 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 373 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S63_wireDAt (fld ids 9 0) :: S63_stateWiresD n (ids >>> 9)
def S63_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireSAt (fld ids 9 0) :: S63_stateWiresS n (ids >>> 9)
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWiresD (packed &&& 15) (packed >>> 4)
def S63_SS (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S63_stateWiresD_eq (n ids : Nat) :
    S63_stateWiresD n ids = (S63_stateWiresS n ids).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S63_stateWiresD, S63_stateWiresS, S63_wireSAt, S63_wireDAt_eq, ih]
theorem S63_SD_eq (s j : Nat) :
    S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) :=
  S63_stateWiresD_eq _ _

def S63_htAt (s i : Nat) : Nat := fld (S63_HT s (i / 64)) 32 (i % 64)
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 11 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 159
  | 5 => 836
  | 6 => 1565
  | 7 => 841
  | 8 => 25
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 2, 0 => 0x3770e36c
  | 3, 0 => 0xe75b1400dcea8e2ed685e506d5b60be0817a5440383d1f762ed5f5d820bcd7d4
  | 4, 0 => 0x6c0716ba6a00641767459e53631b2d4c5ff86f755faaebad5f67172c5f62ba645e143be35d2cc192582b7aeb57bb7a7c5658415d56132a5d54b177b652a6af50524dce0a4bff238e4b53f74f49dd6a9249b69779462f27a645713d0b44a163e544480b713d75c63b3d0debfd36d893653453c61e316a7a2a2fa231e22be371302b3101112b1094b82aea802e2ac75a312abcc05629a976c925f4241c257288f3241b8ea3211fffd620f639cc1f28c9091ee025d51e5451f31da20e6a1ca9abf81c184d871adef3661a295cde19b0014318ad16fb147e986d11e931bd0c2a301d0c28474a0bbc00df095fa57f071f27f60551345b03ba1d760329da4000383cb6
  | 4, 1 => 0xd8869e79d685e506d5b60be0d4978861d3e93c49ceaf05d3cccb464eccb33c4eca81b51cc8bb7596c88ef6b3c7d531bac5e7242ec44e9f9cc2e5e6f0c19d5babc08d707bc012f11fbb3d18d0bacbfdbab5b95a75b4406d07affe9f53af6a43e6acfdc99cacc70b42abf7321ca8a914fda8738c00a5e1226aa2854206a276704da056d1429ff2d8709b0eb1369ab33cd899ad98139981e2e297d53cdf9259c870917f1eef9108c83890b0a0228f731ded8be378cd89376c1a886796ab827c44f1825936b18246904a817a544080ef01f6801f28d07f406b727b88ca4e7b771a227a5ca98c792e973678b7e5be765910f773cbd98b6dc38a766cfe0ae66ca7a737
  | 4, 2 => 0xfdf32d1dfd5fd28bfb4c263af92c8570f7b4d259f70e1597f6fa1ac3f58433d5f46d74a2f1bf2d7af065ac45f04981e5ef7f33edef5bc4e6eebbf269ecd88fe0ecbec2c9eaabe078e685c164e5431f04e4b99209e3201bb6e2c2516ee257bedee22a1aa3e1e7dcade1ba47ecddb6ca38dc938f9fdaa197d0d90d65eb
  | 5, 0 => 0x1591a725158eef3214cc7a6f14b123551450372c13e834121393c16f132d31d0131b141312ce68f8129276961255a86511b7cc1011aee9eb1194c8ab1187c06d1059de620fbed6440f9b5b690f30f5ef0e52bd6d0d5b1a210cbb0a190c85ae4a0bc64da20b2fbe490af5a0fb0a79089009db986d09b141b10994b940098560ea096211d0095fa57f09455cef093baa9408b5341807424b360728c21d06fd559106fb1de206b8dfec068b4b2b067ee8080667ac9d0533a68a052ed88e04c5adc704af317004a303e20499939703c8aee803b729c603575d400329da40028240c602589f72024c05e001a2ad11013db4560133b4e700c15e4d00bb5473001ac3f6
  | 5, 1 => 0x28e7d58c28a6dcf128327ca227eb932927970d8e273bdbe026c0a6a926b19254268357e72661a2fe26471f692645d1132611716f256bae89251c3855251a480c23ef7ff723df34e2229b0c4b2230d5ca2215ee5221d6583021cf739021a045dc211fffd6211ef8e220ed83c820b5e5fb20950ded203e2a062009940e1ff81e431fddb6201f8120f71f6fe39c1f5ac5931e93bde91e404add1dbf46d31da733cc1d635eab1d5e2d081d2620b51d1e00001d0d034a1cb412af1b86fa701b2a06901ad4b6e71a3970351a031de919456ef319306d5618e81432187890d2183977661831e3f417eda29f17a0db5e175ad89d16dafe8716ad621a165e4bd01635b26b
  | 5, 2 => 0x3fad27923fac556c3fa06c583f11b9873f0bc4ef3e8104823e6a57443e0099863df0cace3ded753d3dd680c43dc0645f3db436d13d7e1a3a3d2e1c723ce989ac3ce3c78f3cd630af3c87393c3b3446fa3ac8a8113a4e652d39926380398accdd3933236d3903ff5638c0732c3890a6e637f21b7336a4345c36550f8736218542361fb9c134f6d25b3436dd48342fc84d33d3c68e33402e2d32e910a732c4c8e432577262320d1a9c31d24fdb30cd9354305c336830325f4e3019b0242f8b548d2f2340ff2f225e722f126c1c2ded47ce2d90ba552d83415f2d62937c2d4368292cafad3a2c9967992c2d87fc2b773efa2b3e0e392af7dd7c2991b50a298ee106
  | 5, 3 => 0x511bc95050e8a343500204504fc02ee64f513b504f2096d74ec7dece4e6ad23c4d38ba514d3131f04ce4d8414c959e7a4c72a08c4c2c47024ba285bc4b806db94b7665d04b37796e4b2c0ce84ac308354ac25bcd4a23df9a49e9d43a4976b2bf496dce52495dab1349523f25484a1685480b669d47f726bf47b4b70147804bda4758cf98474f1e31471be31546d5f95446a33fe0468959ab467bb89c46480db345f7fa2745b7acef45b43aff459a9f66451d242344fa0ee944bad9d64479cf16441ea0184407482d43f9cc4843b1291443ab51fe43255532430c42d6427311a942483cf64227939f41aa6bee40e5b1be40c28bc1406de070403da2e93faff6a5
  | 5, 4 => 0x650010ad647ec818640a556664084a7d63bba5e163295b67626b69096237ccca61deef3c61ddf122610f397c60c6e98a6096f1d1605e5ce9600fd7ba5ffa3af65fb237995f73f7485f2efd1f5f27cc775f0bd9ac5e471ceb5e3014155de3247a5dd3886a5d98fa6d5d3070fe5bd1dbea5b38020a5b1694bf5b00833a5ac4462e5a96a8485a0fdda5597124e25924c95d590760865887b6865831dc985728c0f556debb4c56ae39ba5658415d55e2f6f455b9c3ef55b108e7555577da554982e654f2e43654b3f8fb548b71c6545e6cca539faf61539c9dcc5372db7e5315500c52ffc19252df37e552cf8fbe5242aeb05218fbaa51fd986251623bfb51403626
  | 5, 5 => 0x74a8fa20742dc6387401a96573659f4973440728733504d172cefd1c726162f77257af7e724ab077720adcd071deef9e719e0eb0711d6cbc7099806e7040256270264fab6f4629d96f3656116f17d2b46eae6dd16e9c89fe6e75b0a96e4733a06dfc872b6de236296d9959d26d7ac55d6d4e0ed36d2249156d1389d66cc00a646c45e9bc6c0716ba6bccd4526b93767c6b898ef56b72f7926b2617106ac2abee6ab70ff86a9f666d6a87be016a622a756a1756606a1571a169f4078f6908bf896817dd75680d61a167fb8359677e1d9a670ae70566fc340966e5b83466a3d00f6691f1c766388ea9661f931865f704d965f6508a65816d1e655bc7866545da64
  | 5, 6 => 0x89d95c4489cca6c089482f6f88f6393b88ce33fc88cbf76588c5d1fa88a1ebe487a97612856375cf85143a4a84d069c684c43e56847c314e847beeec8474da8684730f058469c44b83d44a09838fa09c82e3a32182c6ba4b8266743d8256a4a98248db638246904a81fdc4d181ea01e781767f2e8166842f80da72338077594e802d16047fcf0ee97f36ee827eb7e16a7eb4b23c7e1c4df47e17983c7df950067db7a1087db215217d9e69e57d8a2c2c7d42c6e37d2935367cdf1a387c2248a67ad6336479cebaed799c161878f3a94978d495fd78b7968978b311817898d6dc780b930c779c504077147ada7697d19e763dc7df75e7639e753201787509e6aa
  | 5, 7 => 0x9c641dda9c5dd64e9c1052869b6f6a409b5e1e0c9aee13709aa336c79a9053da9a79a61699d24d3399c4e1d69994111b99839b149938cba59937a11298f764bb98e6026c984159b397e19ba697de81e7977db453977d000496b6cda39640f48195d753ae94f6952494cc3ac494a209e094671097944934f99407ab2993fdd43d9364a09c9309ac1992337a2592293be0921cc3c291f79c64917e3f0c9165d35990eb4fa590d819f990b4c6ab90233169900b57db8ff0d70f8ecaf6de8e92c6038e6a879e8e50b17c8e3ce9ca8e231de08dd154028cca4ace8c7759918c3b176c8c238c508bfa606c8b95c9d48b68b0f38b43095f8b4034e28a455c8789e76884
  | 5, 8 => 0xb2da1904b2c4dc6db2ae6a62b2a3d7e4b267ff2fb247d635b236a1e1b184e9f0b112275cb0f5e572b0e8a317b0d5e93ab0986522b06d9aa3b0640c25af6e9e0eaf040911af01a8a2aea72d8dae3ac8b0ad253738ad1e7f56acf17ee1aca79948ac795bbcac0ee485ab713cbaab32c10caa4bac46a8ab7a21a8738c00a8140ccaa808c69ca7de80e0a7795215a71f5053a6d710e6a65f2406a64449f6a5e1226aa5a6347da54c846ba4c78ff8a4b7099ca476565ba372188da276704da1e13bd0a1cd32dea1915197a16c85f3a149a924a0a8ff68a09ad937a059cd8d9ff1b9b29fd548c89eda1c5d9e2364759de2e61c9d8720509d4be1759c6a5e4a9c64b6c9
  | 5, 9 => 0xc4d649ffc4911c91c45ae5b4c43ab8e2c35d9f23c315ef7fc19d5babc15dd361c159ac85c14e529cc0f68a5bc0a28d29c06ecca1c040bf4fc03ef3cebfe2ffbcbfdfb475bfbf6f70bf58037cbed00428be9f047abe7e9b52be5ac03cbe460c11be24e336be0cefadbd8d21dbbd6dffb2bd6751dfbd51c97abd404339bc4b8447bc277c4dbbaf4bf2bb3d18d0bb1d12d2bae3cad3badad4dcba96559eba5096f3b9ea8917b9bb84ecb9b74bafb9477228b918367cb8d61784b7b21682b77907e5b74ff1c8b7170696b69f8b83b68695f4b64aedd0b62bcce6b62769a8b58548bdb581a361b53e8d44b52afff3b4d213acb4b68a61b43612c3b41054e4b3c8c26f
  | 5, 10 => 0xd96b007cd96a8efad8cdb068d86d7793d8509563d82b8384d7eb45f7d75cc277d7440d3fd6b55fdad6917d1cd68f9850d64e1266d5cf81d1d597e32bd54c013dd4ec416dd4bb51d0d484be1ad43d90a3d43b4725d4113714d379fd02d3216448d2beb6a8d21e8b5ad1f25484d156c10ed133c320d0c279edd0502ac6cfed12f2cf2a8c0acef8567bcee592fbce90e02dce5b6525ce58c3b1ce1b9111ce0e6d2acdec22a2cde485c8cd07c729cc1e312ecbdd500ccafa6ddaca94beeeca58ccf6ca44e54cca18a751c98de8e3c97311b7c8e05a4cc86c7492c820ef8ac7e482a4c7564545c748dc0fc5ac3641c59ceb22c5517822c54900d9c52bd29ac527d481
  | 5, 11 => 0xecd0467eecce8435ec78e447ec561835ec420479ebd7466deb64e16beb23536ceab8276deab7731eeab6e66eea5d5622ea4b77daea4016ebe97df073e93edb75e93d0ff4e8c52541e8b7ce9be8a5623ce87b59cbe8250c1be7ef7d40e76d6174e766ce63e74bfb9fe6ffab83e6b2fa6ae69f13b6e66e5eeae60e4974e56e46a5e5544f0de4aaef7de47ea41ce47b2845e4042f0fe3fa196ce3c6227fe3628374e339fd4de272a31ae20b56c5e124796fe0a35285e05e7b1fe044f592e004efe1dff03d93dfe2e86ddfa0cbbbdef5b9ebde4db116ddaa4675dd170b4ddd00ccdedcf7ec34dc40b4e3daf26ebfda8845a5d9d9a1f5d9b786ced9ae03f3d96ef181
  | 5, 12 => 0xff1c3760fef9ab8efe8d0f93fe62b6cefe3d0589fded03c8fd6c18a3fd57a1b8fd34466dfcc6ae27fc3fc17efc22d433fc0a33c3fc04c288fc028164faf49de3fad9af0dfa8a80c3fa7680a3f9f58271f9d0ccb3f9575069f92c8570f8fb021ef888deb0f852f06ef7ae8723f77780c1f7612612f7474a22f617cc0bf5d90286f5cca759f54ab9cbf52c16dcf525c71af5022a3bf4daf384f46e0f08f3e4aafcf3e35404f3bc8bf0f2e2bc1ef2aa0060f2a1c2e1f27d39d5f267cdfff2104f9ff1ca4b42f1843f8df1590028f0f142a8f08f8316ef882e73ef651ea4ef5bc4e6ee82e494ee5bc42fee4fc033ee48dc46ee117cf1edb2c205ed55185ded49dcb4
  | 5, 13 => 0xfffd4ec9fff07abeffe74f2fff951ca4
  | 6, 0 => 0xbb78a0e0b82bf600a93c0110a7c28ea0a70ee890a59b8b30a59a0c009eb5c2a09ea64ec09ceee9d098c0125094a72fd092e5e20091d41840903fd5508d1c95407fd89b507df1b580741a80607140c6006eb58630624c70a061cf382061b28010603e21e05cefc7405ad4f7f057ea83d052ed88e051e66cb051710030515448204f449bc04d4252204d253f304caeeac04c5bf6d04a6a2d90443bded0436f46f0431d61903ead5ab0391081a038b8855033110f002e4130602bb5eff0287c42f0257c0c60224e60501d1d01d01aeaa200184558801401e410133b4e7011a2bcc00cc83ea00bc658000a0f108007ff16a005e672d005da8e100506ecd000df286
  | 6, 1 => 0x169eae2015d4a65e15ce2a521598caa11584d1dc1579431c14a8224414918c82148fd50c148cdd51141904df13d833ea13cfc86f139cd00b136f42ae13537d8c135336fc12fd842412eb51db12c4b46212c3fb1912b0247d126636dd125788a91219d59c11e9538611a149bd118a31101155fdd11155aea710e9a09310c719ca0fea05c50fe06a850fdd035d0f86313c0f61f9b00f2eac5e0f1b04240eb7f1320e9b7f9f0dd9a5a20dd53f710dcd6a4e0dccff2b0dc574620dbe1ff80d76657b0d442ab70d3240820d198f0e0d02eaa60ce55a980cc8317c0cbb0a190c9c95e90c98f53e0c85ae4a0c7364380c6ba2320c5f1c750c1cfede0bba5cae0bb7c113
  | 6, 2 => 0x213d0eb420f016b920e40af520d77b7120b1424820ab89852093ef2f207e6fe020734409204bc7c7202edc641ff484211f7c51da1f4390871f0ba2621e91a03d1e7bcbf31e4836761caa5c6b1c7a56041c707dac1c270b541bff83e21bdbc5a21ba8b39b1b42de9d1b3c50ad1b2a06901a5a83991a55fc331a3180f71a2d5a501a1b8bba1a18f9c919d29c4a19b26f5619ac16e7199256d31991a284198837e919559314194ff85a19259849192519001916d9c218f2c37118b5029718a7b9131888412d1886b2931875455e186eeb71184783b517cd783317b8f0741772c62017674d071735de84172b971c17175c10170061ed16c8c5ea16b35c8e16a9bacc
  | 6, 3 => 0x2c134e752c08483b2bce58d02bbe27f12bbdc2d72b6d83e42b2b08b12accef862ac839752aac74862a1794b92a0ec17f2a0637ed29e44f6529af1ab8297141df29428cf329252b042899b227282b52c027fadd7f27d9491727bad6fd27b6fa3527a3c007279ad36c2780249d277946632751d376270e7bea26f879f426f54c4e268357e7260eb79525d9cfb225ade95d25a276cd25a0603725876bb025527a4e2547cc15252c5178252681ef251df6692517779124ff646024667dd7240fde582409768f23e6598023b162782331d455231c5758230e08c822e4f53622c154612299ead8223d1be22227d09921ee02e521c2f60b2199d2ae21655ee921502b5f
  | 6, 4 => 0x36569fca36442d0336271665361fb9c13607daa33606beb435a9ae993580dfe634ff19f134957a7934427a283435acf8342fc84d34244ab63413edfc33f790dc33c72be033c0eaf733b73e5d33a130a3338a95b03384bfce336f35d33303945332a61dc9328dff4a322fbdc4322c1d60320bb60831f34e4731b0ffbd31988c22311f632a31164b2230d5288630b620c5308bf0043000c1882ffbfe6e2f9d2e4f2f77dd182f6b2cd02f2431212f225e722ee98e202ed715732e6923412e5ac33f2e445a682e33150f2e2134a22e1309a92de32fda2dd3c6d32d7c69c62d64be9b2d51aa7f2d28c2402d228bad2c9453e82c92a7902c55a43a2c509b102c2d87fc
  | 6, 5 => 0x410f17fd40e4a6a840d80b8240bf8f3c3ff13b0f3fa897c93f6cf9733f63061f3f466e483f220c0d3ed6cb9a3e4d5e2c3e358d0d3e34abed3e0ff8913e0170953dfe16893df3fef73df0cace3d9edce23d9906ac3d7d27b83d46bd2a3d2e1c723d237e553d21c07a3d08573f3cfe4c653c7cf27f3c66abc43c29d5943c1d9ad63c0299c73bd0276c3bb8587f3b8600503b2f4f0f3b256c7d3b20d6343ae81c293a9d1d103a538c5339bfdaf239b575da399896b4398c0cca398bca2f38eb39b2385f9050384ff0343835f89c381b060038053b6e37eb092b37d59b25379f6c37374a71ac3703047b36e6b62c36d61ca936c99f2536b1472f36a4345c366df95b
  | 6, 6 => 0x4fc8e0bb4fa5337e4f9a8bf84f7cbdd24f38ca094eda5bcd4eabfc1f4e7278374e32d3ae4e096ae14df42af64cea38b74ca9892c4c185ce84bfb7f024ba28b634b9fa9434b0820334b05a8554ae74c8a4aa443e64a9030b24a42cfa1498c789d492308e0490eaa0f489f352b48960df848240220480b2c6447c0d8c147bc9d13477ec12e476786c247658fff47621b9f475da359473dfc2f472f8b60471d7a2046a75b6f4671491b463c20aa46186ff54606820545effd6545ecc9da45d4feaa4586e93a4560416b44f66f7544f4a1ad43bf2f40438081a643188d4a4310e9ff430cabb2424a84c9421af288420008de41aa0ead41a4231d416ca5fc41648e23
  | 6, 7 => 0x591396d95900cb8c58e984e8587eac3d5862b4e65858c97358516f4858332bb7578b575957732e07577209205768b66a575cf008574581d0571a9a7956fae02556dc1e6d56af0442568cf8af5666199b5650def955c2f0dc55b04e7c55a9e777559066bd557c4ecc5522d4ed550f835154f7da1a54ccee34548456a053d1ada4539137215385be5e532339a852e554525294a1d1527fa130527e5969527b24c3526fa5ea52588beb52407f6c523dbcba522ba69b5206aea152005a7951e4d69751e27edb51e1ed2e51d5f89d51623bfb5123833b50fc71db50f956dd50ebf25550e3396e50df226950c99b40508f486f508e13c95015effc500962404ff92848
  | 6, 8 => 0x6432fcb6640a6fb763f89e4e636dc863633854b662be787c62b949e862ab37ec6291679e62853a10628505f762456f9d62307b1c621bbf4161ff1fb161e7ab1361c4beaa618b1b6a6147a8fa6145880260dec10b60b92f1b60b8431960875dc8606afbe66049b5eb602d728b5fcc9e275f97ef685f8271a55f2a6a525f2602e75f2437665f0c8eb45f0bd9ac5f0485095eccf95e5ec4a3115de3247a5d4c48435d0b46765ccaffee5c9b51aa5c770b2b5bdf80175bcc294e5ba695335b891d1a5b75379b5b4ab61c5b15ccf75b13b6d15aeb88a25a6c280f5a675dfd5a1c13dc5a1619705a066c8959d9487359d7bafe59cb16d2598b878e597897e15958afbf
  | 6, 9 => 0x6d70b9b26d5c179d6d51913d6d42d2b66cdd29916cc829fe6cc06e656ca7db376c8124cf6c654c4f6c62e9936c5f8c1a6c514f196c29d2d76c12d0176c05e6e16be4e9686bd497416b6ce2b06b6b172f6b5a5cea6b233b816a2bd05d6a041fc069f87e5769da83b469b6a1646986e39d691f499e68a20ad96892eed5687350b46825f18e6824e45067fbc16367bd8fb967856111674149336720e9ad6712053966eee6f466e6250d66b7e48d669baaa96693469c667fe5846672e6056623a8de660edb5f65c8ca4265c484d865a0d52a656eb5c26542081b653ee3af651dbf37651d5dc2650ea62864de368864cd913464bfc9d464af130a6487459a6468c77f
  | 6, 10 => 0x76c0de7176a9b1e77681e477767b3803766edcd6764b72407641f94675fcd9ef75eccc8f75d670be75c7fc9775b057c975605e237557aef875529836752779a174e40ff874ac76f07491dc5574631daa7401a96573f6cc9173dcf90273ca58b673a2ed45736f897b73434b31733379fe730a037c7309193b72cc96af72a425967285209a722bc3d47200a4d471ed954471e5b8c771e15b4671abd1807195c627718e2fd6717e6b47712f39ac71103e0a70fd4a4170ed401c70da77fc70b8314370aa1652706fad8d704caf9f7047690f703bbd11701d254c6fa7bd856f91448b6ecf6ab16eca4bdd6e7d1bf46e78d0fe6e4b47886debe8ed6deab6616dc2f84a
  | 6, 11 => 0x815d89f081574182812f030180c6e3e980a8edac809df891807263e4806caf068045d6997fd186797fc15de27fbe6cdd7f98e1957f95496d7f1f82377f1f08ae7f17e54b7f033e347ef30aa07e4228217e1048597e0fced57db9fbfd7d847c1e7d45d74a7d0a66bb7cd182cc7c4138ad7c2e7fae7bee9d4e7be75ab97be490d87ba6621e7b99748e7b783a357b5e2fb87aff2cbe7af014fb7ae957697ac02b0d7aa2e2137a49aa5579cebaed796780ef7961282b79584a6c7949c971793b9796792d092478dc4e6f78b31181788fb0fa788de5797831f167782c6e8b77d277d377a65541777e4833776d4a3d7741719277310224772c7f297716ccbb7713b1ef
  | 6, 12 => 0x898b5d51895769958945db9e89116b98890d4182890451ce88a5e235882389d08807e0a487fedbc487fb787f87fa5ea687a2a0a987609d638748490a8734e8a1873425338732dbba86f816ad86e9c1dc86b5701d8685af7a865890b28652a50c8638fc42860d3ced85c938d985afc44a85677cb88534115f852f602884f85e9c84d392f884b7e8f884ade48e8489b7ae847c314e8471a54e8425b93b84174ef383d27e8883b593cc83768a768369e3ff834ffb40833f317f832991bc82bfa55082ba377282b427b982a48ba9828f0f73826cfe1c82636d6f825c72ab8246457a82136dd08211f14981c9533981a9bf24819d91ca8190b78f8166842f8163c7d9
  | 6, 13 => 0x93b75aa593afb9e793a96b2b93a77d2c939df36a9354264e9343274b9334ac1392d5ab13929491569260a4e1921cc3c29215b3ea91e48d1591a4947b918ef4659145986f91001eb390d819f99077e13f906e96b0906267d4905a923490402c4f8fddbfca8fbd75ce8f8813378f8015728f7e5a5c8f661f508f5e8cb68f1a078a8f173dc08ef4f2ea8e84f6c68e817ea38e7dd9948e5d05eb8e4fb1648e2058cd8dd9c2c88db2cb6c8d6849748d45e47a8d0a437b8d034d138ccb17448c910b328c8801318bff64a98be770b48bda99058bd291668bbda4fa8b766aa08b7250758b48b1358b3f80d68b130d708a517b208a4a51e68a46378c8a2e32198a279667
  | 6, 14 => 0x9db47cd39db26a3f9daa71f99d9b9cf09d91cd3d9d8bd2d19d7b0b559d79f5369d14d6219ce959679ce335269cc612219cb29c229c97165a9c86b8a69b8642569aee13709ac388729ab866dd9a9f3d559a932c099a902d2e9a7fed9a9a4e19e69a4385b19a3163339a05c27599dcb120998a49af99840957997ace499970c36f9958c4bf98efa107987efe9e984a2aac9830857a981ca95097eb283497aca8c1972b4ca8971e254596dbe00f968cfb8d966f11ef96692c98962425f895edec6595e8064a95e70256956a83ad951128a194f752ea94df441694d37f4c94cc3ac4949be6789488f7e6946acadf9407595093eddade93e70d6393be510993bd4990
  | 6, 15 => 0xa8795cbaa876457ea8738c00a8656989a7cb27b8a77ce664a772db8aa74f395aa72d47cfa6df9ceea6994ffea6001271a5fabf58a5eb7caba5a6347da5950bc7a58d21bca54a46d9a50602e1a4fe1943a4b17806a490757ca46a36ada435b776a3e8c5f6a3e13f3ca3a600d3a352c72fa332baeea3121464a2c4b0d7a2aa9ee1a282004da262746fa21e368ea1cfd7aaa1c12e5fa191b987a1915197a16c85f3a0ca4b76a09ad937a081d456a07e83bfa077c97ca048334da03bd43e9fecc9369f5bfcdf9f5539789f544a1b9f3e141a9f3419279f22cfeb9f13457e9ef90c649ee394b99eda1c5d9e842f4b9e607d019e5f6fab9de8b91e9de53cec9de50c50
  | 6, 16 => 0xb1896794b1606fc2b0e45fdab0e30d23b0d494cbb0bbad6db0ab9c44b07c9693b0648c8ab03151bfb0113821b00b790bb0028674afde70aeafbcc122af963bcdaf811195af3de031af173acbaf005676aee3f844aeb86bc3ae8adb5aae480cd0ae421264adea4be6adc73c7aad9cfaa4ad77b649ad094ed7ad042f43acfb247facf1fc10acbfc222acb6e29cac84c267ac7dcf14ac6445a6ac53f876ac3443e6abe90a15abb095d4aba1b0abab832b5cab46936dab26d919aafc780caaf44d9eaaf181acaad1704eaaad06e0aa9e8cdbaa525d50aa3d42c0aa39c0fbaa24213baa22445eaa18a413a9fd964ca9e53d89a9df5efca9650199a93edde6a89e4d69
  | 6, 17 => 0xbaa856edba935449ba8b0148ba7b1bb0ba6777ddba02d495b9f0f164b9dddd98b9cc0600b9cb2f05b99b871cb98b2c35b985799eb91a3838b8ea221cb8d7fa19b87f0923b7f14812b7e73d38b7dc7dabb785a6d9b75fafd2b725fb4ab7047d64b6bcbeccb6b0feebb69eeb57b66f2e5cb6690892b6604bd2b65efdb8b65c7410b60296c6b5906f5cb585c421b5765e35b55d4b7ab52b54a1b51f832db5197659b512d062b4fd1be8b4d80461b4d04632b4c8f1dcb4bf9ab1b4ab3b5bb48c5e83b481a1beb48015e9b4165300b41054e4b3d190c1b39bfa1db35cf31eb3297ff3b2ff7016b2f4211fb2e6b4f0b293e128b24bf392b20f2561b208a4c4b1ab6315
  | 6, 18 => 0xc122e574c119f548c1100c0bc0e155c5c0d8ee38c0d875dec0cf5452c0a28d29c04e8ae9c04d9400c037e561bfd845e9bfbf16afbfb3ef04bf72a388bf6f6b3abf50aeb8bf28e148bf24ab80bf14b4d2bf0b8ab8beedcdcebe741684be67aa02be5cdb19be5a576cbe59d4fcbe549e53be32f2ccbe2f229ebe09cee4be093306bdcb7a3fbd763469bd6751dfbd1ba602bd16db8dbd147ec9bcfbebaebce936eabce93571bccaacf2bcc384adbc9f49a8bc9b6b51bc963c53bc2872acbc13f06abbfba74ebbed3c1ebbe746adbbc43027bba597a5bb7b9959bb4f43d3bb308cffbb285522bb1d12d2bb195485bb0b66f2baef0b30bad89715bab7fd1bbaa8dce6
  | 6, 19 => 0xccd7aab5cc38821acc371954cc013380cbdd8833cbd9aeebcbc2438acbb7b09bcb94bb10cb947305cb7fc8a0cb7ccd8dcb57d374cb368f95cb297488cb023dd0caeb4f05cab722accaa730f7ca94beeeca69d308c9f78920c9f34011c9c95981c96327c5c908514fc89d70d9c87e765cc83186a5c7545f18c747738cc742b862c71dee19c67e91a8c659e26cc63cd4e3c6334298c62c9dc8c62bb18dc5e2f490c54b3755c53c36fec539590dc4c1bf89c4aa2ee0c49ba681c475c780c4714677c3f03cf7c3a64fb5c3963e99c336dbccc30861c5c2fff45bc2fe28dac2f467b4c2e1e265c251d116c1d8f07cc1c8dca8c1a8ad6ac13f803bc135ba08c134e24a
  | 6, 20 => 0xdbf2f061dbc55727db6c7cd4db6169acdb5fb0b3db5e9dc7db5d2df7db0c4922d9d77133d95cbb9bd94a24ecd8e9cc3cd8e15823d7fa1539d7a5e7e5d7848fe7d774db23d76a1a5ad7432986d6b8a2ebd6836c8ed65bf96cd651ee92d5e69abfd5da3ef9d5b1404cd5696861d5419c37d51a4ddcd4f93210d4113714d38b0141d3898764d381aef9d376de7bd376d747d371c53bd35260b8d3312196d31f350cd312f3b1d2e96cddd2d621bdd2beb6a8d291bd4cd233082fd1aef84dd11e6a38d11bd321d0f8d533d0dcdb1cd0bc2562d09e2c87d0994a97d046be94d014f4e0d003c44bcfdd7d9bce5b6525ce0468d0cd88705ecd45c144cd448f3fcd0a3107
  | 6, 21 => 0xe6a0abc8e66e5eeae66425c9e64e1250e6239bc0e5d08d6fe5726a47e56360b3e55ffc4ce52d514be4efbb5be4eed1ffe4e7499ee4cd1a05e49a6659e45ddb5ee44bb628e428b83ae42481f9e3c6c266e3adf414e37007b9e3644066e30d9e86e2fceb98e2e22496e2db8c0ae25509ffe24cca69e23e82e6e22aa6d6e22a773fe1d7f82fe17db5a5e15acc7be1527b31e13c6ef7e139274ee0c35728e0b3fa25e0b2fd91e08cc857e01369a8df7ba9cadf719ef0df67b9b0df66a48edf48954cdf0535dfded58f39decb3683de7cd387de4db116de457aadde2aa606de0aa053dde939bbddc75553ddb8fba9dd6a52addcd60e66dca306a8dc7ddfd3dc0f42f9
  | 6, 22 => 0xef5143ffef4b879eef3f7fddef17e626ef15e88beedcc194eedaf613eecbe2abee7f0201ee4b06d9ee037f38edb15d8bed8e5d74ed55185decf6c281ecdff646ecb585e3ec9e553dec9c6081ec973bd4ec939648ec90cb0bec427309ec2bf8e0ec19df4eebeef234ebde6a63eb86191aeb8268b0eb80aad0eb64e16beb419beaeb334488eae55e30eae19eceeab7a71eeaa02f89ea8d3fdcea616370e9f86b50e9ea79fae9e77dcde9938c6ee97df073e9714847e94c5742e93a7c29e9317d4ce91f8985e90bbc21e8d02760e8c14036e895e593e8812866e87dfcfae7c4a316e7b35c9de79e6986e76d6174e7206c06e6e9c5fee6dac426e6da2657e6cc292a
  | 6, 23 => 0xfa3e4b95fa067f2ef9f288b4f9ca620df99408d0f976cb7af95d49baf955c159f911afb4f8f1e141f8e23a53f883d0cff84dbdc2f82deae2f81bc138f7eb5994f7b052a4f78af515f7474a22f746a3f8f73a769ef6983848f6950699f688bd35f5bd2a40f5ac1c27f57a41c9f571db87f5032db6f4de69f5f4d62ae7f4d3d093f4c7b3d2f4a63c97f45f40f2f41822aff3e63ca5f3bc8bf0f3993c93f3687bfbf3678953f34589acf33b8dcef310461ef2bdd68df2890cbaf284be26f261e27bf1f6d1b6f1f3fc11f1e87c3df18e8484f1743114f1520220f1494039f0c046e4f0be34bff0b2b19af03aaae2f038df61f02c8f5aefc9b1d7ef9ceba0ef80da63
  | 6, 24 => 0xffe01c5cffc8a5efffc3794fffc371feff5e7c32ff18b188fe96ff5efe8098dcfe5c74e2fe59e7bdfe449d07fe34925afe261acafde99111fdad1c87fd91cda9fd8fc342fd743415fd490094fd3d20e4fd33160afcc47e23fc5b7a13fc0a33c3fb62805bfb084bc9fab96cf3fa7caef9fa68e66a
  | 7, 0 => 0x1748008b1723c42e16b35c8e1656242415c45c67158179931504ae4213a6c4f41380803912b531b611fb9b0511bbfe8811a7031010ebeb2610b5c03810a86dc3102f2ef80ff69c160fe34c8d0f8e18210e554d310e301a2d0e02808b0d82831b0d7069880d2a36ae0d1742e50c7364380c1909160b21e4020a9110570a59a0c009e0560f099489520944478408ee855908826cc10841238b083ef5090800a9ae075b498f0727066e07185a9806fac62f06edf2000603e21e05b0f1af05a5078405841590050de74505052e5e0439016703ead5ab03c6096903bbfe8f0390688f031a80c402fad6d102d3cdcc02c5ae53029a6db600acfde0008773a6004d9b3e
  | 7, 1 => 0x2901e06b285edde0284205bb281ca7d227befb442751d3762734720a26c61a862633e43025475d6e251f3f3124f8a51324dfa21324a0efe62496e50c23e869782328682322dcf4b621e00d6a2157d7d320ea1eee20ba697c20881d5120734409204bc7c7201dbfaa1fc91f531fc29eaf1fbf14791f90e2991f7c51da1f3f13fa1ec995251ebcbb301ead13091e11c3ee1da2b6a41d75cd6a1d5650581d23f3ad1cb3daa01c6e00a61c3b45051ba4410a1b92c58e1b8d09c81b8015711b42de9d1a9c2cfa1a4657bc1a2689941a221b5f1a0c655f19f66f3e19b5836f1972919a1932c7c519309b1818c30495185a101d185005431823a1bd18210b9e17d5617b
  | 7, 2 => 0x3cbd7f663c87393c3c74aae63c351b353c29d5943c1c53963b93a7be3b7d513f3b0eb77039f1ba6739d1b93a399551b53951551839377bff388884e238711690385f817937fc8fe537cc0b2537c428eb37bc6ed7378b2a383741fc4b370a61c93613cc4334b780b23462a31a33f40c8e33f37b6933d9bf5433b73e5d3352127232ee9c5a32ee290f32641d11323075f231c3be3031b9b356318689aa318287573114268f3102075a30bd22de3080a62b3008e6782f99c3b52f654e4f2f4adfff2ee464ff2eda5a252e43133b2c9e463a2c4e637b2be177f42b72ada12b5e82b92b405cec2ae6f6e22ac747722a7a0c092a1f2e012a0ec17f29e1136329a2c9bd
  | 7, 3 => 0x4f1df9b84f1d4a8a4eda5bcd4e4c04554e46c3b94c79ca814c75b25f4c55ef5e4b9e687d4b1be1334ae29c4a4aa3da7b4a9106df4a6bb56d4a4629254a461ae84a0f365649d1a27a49c3c060498d93b2498c789d49331d91491947da48c5b71148bddb68488265b7485a087248294e40481d8a0247d1e419478c5c3c46f94c454690c1e246693d334658a1fa46480db34634c6604606820545523ebe4485d2b644034ea043aa0827438081a6435799ec433787f4432759d742d719ef42808eda4272e58d4215bd7d41fbb7b8417aab5b411d112e40afffda4063a1983fefe83d3f8f8aef3f2b7e0d3f0395f23ee6b94a3e91feef3e7addf63e4839753d48e723
  | 7, 4 => 0x61d48d7861beef9461562fa26117845d6109b91360be40c160734f7f5fa682e45f6d6c005efd329d5e4edd165e4b1fa45e2738125e0732795cf0f3c85cdbd98a5cd1ceb05c40c8025c1b83955bd407ba5b2644555b2595195ab9df535a9d7bcf5a66df775a6631d159fa84fe59f29c9759de1cab596d7bc559616ed158f2debd589d98e758832a0f57e5484657e0ace957950ca256fc2dcd5617665955e2e3cc55d230dd554e6a31553430dc553226d154cc4d5e54c4d1f254b3f8fb541f3e4853d1ada4530d77b352f3733752d7169e52adfe4e52a522de5252cda05238b42d51889df9513b914c51379c4a51261cea503e872350154ae5500962404fbf5769
  | 7, 5 => 0x743125b673ca58b673b6edf47380095b732b423773245b6272f900bf72de74f772ad2b9772769343726edbc3722f3ea5722bc3d471d07ca0718980e97139d88371387e7a70b83143709e28d47065f8156f5bff936f4e5e9b6eca4bdd6ea838c86e78d0fe6e6cd5596deab6616d970b306d5098dc6d3c2d286cfc900a6caa52d46c8ccd136a4619e46a242046698e75e2697e961069611db268d2c6d06878c84968381a8e67bdef0d673929926675265c6620b9a765c37fb06591f0d865721eee655320ee654071576508169064cd91346437a76063e2df9763d8d4bd63cc11566344734f62da60b36273c7bd625c1321625a17a56258be426228bd5f61e9316a
  | 7, 6 => 0x841ebbd083f0064783ccff0183bd7a228345557f83453e5182c71b8282b427b98269648f81b23fac8167b6348166842f80f477dc80f2a44a80d73faa80bf22f180a8edac80a2d7a5804a422b803abd4a7fe8f91c7fb667f57f91aa0d7f1a86fd7ec354807dedb8257dc37e747d656b327d50016c7cb250dc7c8ad6d47c3e38447c3401917c29f6b77bf2181e7bac6d5d7ba70d547b8b6d157b0cd27d7a7367267a6abb017a6714017a60b0277a0006cc79d0399d7993729079053a8778f3c0ed78e3b47978cbae147897bba57869153f7840514477940df577165ca4770152f676f7481c76703aea75fb925b7594bef97583d0c77557aef87535c84f7436d5ab
  | 7, 7 => 0x9791fca9975f1b14972737f796d678d89663b1b095cabbe49574702194f17d7c94e772a294dbf8ce94bcbbec94b9105e94a59d20946c2b2994483efc93f5b309939fb9a1935742559353cc439333c0a293324a0c9312b23e92355c27922c668d920b2eab91fea84591be64bb9178de76913d0ea09036e610902031ea8fa94a338f91f3ba8f5602f68ecfac998e7774ee8e6d6a148e5fe9698e4a3e328df93b8f8cfd1bf38c4a925d8b7707998b5f157d8b1e5e678aecba908a8f990f8a71241a898b5d5187a195fe8758e35c8751483886f816ad86f5978b8643acb0861f095385a2b23e851b637085128ddd8511956985078a8f8472b202843604508425b93b
  | 7, 8 => 0xabbaf2ffab043cbaaa45ab56a96eb818a964ad3ea87ffe0aa810cecaa806c3f0a7d07e08a7b0b167a71f6c2ba6d11bd2a6b10b63a666ca06a58b8280a5127799a5086cbfa4e85830a4e7c4d3a4e029afa473f423a3f94722a38770d5a2f8ad75a2257428a1ca6833a17e5cc8a119edf1a0ff82eda0d77ad3a03bd43e9fb1fa999f82cae19f69f52c9e0c0bde9dd923a29db98ca69d83de9e9d59b45a9d588f2f9d4e84559d2db1119d08d79e9c7dfb1f9bfabf169b96604b9b899e3f9b0db4ad9afdac109afcb9169aa773fd9a7a5b299a6fbb979a5d28869a47398e9a3ac6af9a0a806d99f7c89199cd19bb9943fbbc9938acb9993420e998a5e6a0988e21c2
  | 7, 9 => 0xc1bbcd4ec0eb6e1ac0c6f7d0c0b8c607c040bf4fc03ef3cebfb0fbecbf6e874ebf5100b8bf46f5debe4b1d39be41125fbe35c87fbdba6ed6bda2251fbd4d7781bcbaede9bb9f4f58bb652286bb33e32bbb22200bbafd67c1ba8dff45b97c5ee4b8f47ec0b8ece39cb8a62e67b8a0f827b88d3ea8b855edc9b64a4f78b600866cb54c3dccb4f34c52b4c8f1dcb4bb0b98b4a07ac6b453dc36b4465a4db2d293b5b2c1f90cb213f321b1e5dd8fb1cf1177b1bcb467b14a1066b0e70fbdafccb39daf8e9f3baf7859f1af44eff1aeff5ec7aedb4042aebee079ae8adb5aadfa1dbfadd9d3a8adaf1361ad9974b9ad7f3eaaad77b649ad042f43ac92888dac4698c0
  | 7, 10 => 0xd2e60cf7d28dd89cd27a8b24d1ef7768d1b86869d17ee560d0e7f1edd0c279edd0ab28dfd09ce78fd014f4e0d006b3c6cfec104acf8f816bcf78d5c1cf11627ccdc13e5fcdb44bc3cd799622cd3a351bccf9cc15ccf92b43cb94bb10cb7fc8a0cb7f376bcb57d374cb49e30bcb131b06caeb4f05ca01ed6ec9d29163c949d476c8fc09efc8d116d2c89fd233c880e03ac871cfb4c844ee55c84207b2c835d5dcc7d59901c7ac024fc7732d84c6ea5468c6d87620c6729015c5f22536c5e06c6bc5c33eadc58dba48c5659524c552d795c548ccbbc4e3aa87c4cf3ed3c474d653c4547d8ec3c95b54c31a63f7c2d431bcc281e713c27a5eb2c216af55c1df7fef
  | 7, 11 => 0xe936dbe8e91cee2fe91c1b9be8c8270be8c14036e895e593e87b59cbe7c9f7bbe733d936e7126db9e6a3e32ee64e1250e6083825e600b12be5833360e48016fee4451d9ce422b678e3d096f1e3c489fde364f421e30b8310e2974920e28b1831e25509ffe202400ae1f8e74fe0669cf0e0354365e00b67acdf72b4c1df171427deb35f72ddad7bf3dda12672dd568e63dd2a6f77dcd60e66dcb31078dca59f88dbbd9e7bdb55272adadc58f8da47ce37da30ac85d98114e4d91aa5d1d8e15823d885eb6dd856cff9d7f8f7f5d7a752bdd772f0edd72ffdb8d7271de4d6f31476d65f10d2d6186889d54367b8d4ced099d4a94451d4267265d3f0aeded3ebc1ea
  | 7, 12 => 0xfbc83a74fbb29ff4fb75caabfb13c062fb0a6be0fac9505ffa933e0bfa640fbcfa30e118fa0d6b18f9f58c4ef9c1467df9b4a13ff9a8de2af8e23a53f882393af84dd18df803cf42f7471e5bf6efe83ff6e1774af68cee03f63fbc79f5da4433f5631b73f51dbbbbf4db92faf408d5b8f406bb75f3f1910ef3b7d1eff3aa68a7f3606348f35d09aff353ea7cf2955918f2236585f21e610ef1c53e48f1a046c3f18f7599f0d70d67f0c6f6c7f0c077c0f0a78b93efda713def5143ffef250e54ef1ece18ef0dc6d7eee912e5eed62b88ee698a83edc2208fedaeac85eca043f3ec3b5971ec3a6e4eec37a8a4ebef2634ebdb50a7eba45ecceb86191ae9ce0a8a
  | 7, 13 => 0xffe6ebf3ff638fb3fea9eba2fe2d73e2fdfe2851fdfbfd39fde9c511fdca2d26fd9a4923
  | 8, 0 => 0xfca45aa7ee17d85bebaa5577e50ac2afd9e66a7cc853e5fac224757bacb924e5a3f1d65798d72b3f921cc3c28166842f7974cc85796ac1ab6f70099957a7aa6b552177dd4ec968ed4d5615d9459ad3663df0cace2e54f1831c7fdeee1a971b4c0ff5fcaa
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 2, 0 => 0x19431101302
  | 3, 0 => 0x5310120100000000c4104001943110130231194315004000019431101302000005310120200194311013023259532100400
  | 4, 0 => 0x5310120200000000c410200000511012017310151101401000c4500c530100000000c41040010c5110d30000188304c030172041511014010018c415043007310152101401000005310120100000531012010010053041300000005310120100084500853010010c5110d30000100510c1300730415110140100000531012020000053101202000c8500c930100000000c41024118c515004000010c5110d30000000000c410400000001001000018c2048030100184204803010018c10440301001881050030000190314c4300
  | 4, 1 => 0x1001044030000000511012020000051101202731015110140100188314c43017310151101401731015210140100190314c430000000000c4102731015204140100190314c430000000000c4104001943150030000190314c430000000531012010010c5110d30000000000c4104000005310120100000000000040000053101201000c4500c530073101500c540100000000c410400000000c410400000000c410400000000c4104000005310120200190504c8300731015210140100000000c4102000005310120200000000c4104
  | 4, 2 => 0x531012020018c214843010010053105300000c8510c93010000053101201000005110120200188314c43017204141040401000c8510c9301001881044030173101521014010010c5110d30031190514c040000000000c4104730414104040100000100412000000030080203000005310120200000000c410400000000c410400000000c41040018c1050030073101511014010018c41504300315953110040000190314c43000000053101201000405304130000000000c410400000000c41020010453105300000c531100300
  | 4, 3 => 0x1005308130000000000c410400000000c41040010c5110d30000000000c410400000000c410400184504c8300001005110d3000018c4150430000000000c410400000000c4104000c8510c930100000000c4104000005110120200000000c410400100304c030000000000c410400000000c410400190504063000019532100300000005310120100000000c41047110d5310540000100530413000010c5110d30000000000c410400000000c41040000051101201000000010010000190314c430000000531012010018830500300
  | 4, 4 => 0x1001000000053101202000c0510c130000190314c43000000053101202000005310120200000000c410400000531012020018c41504300000c4540c530000000000c410473101500c94017310151101401000000000000400000000c410400000000c41040018c415043000000000100100431881044040100040530413000018c2148430100000000c410400184304c0301001005108130000000531012020000043080203000005310120100000000000044318c104404010018c415043000019431101302
  | 5, 0 => 0x5310120200000001001000000000000004000000000000400000000c410400000531012010000051081200000005310120200000001011020000000080103000000010110100000000c01030018c10440301000c8510c930100000000121000000000100103000005110120200000511012010018d0590530000000000000040000000101102000000000000000000531012010019105841300000000010010000000544c420000188314c43010018c404813010000000000000000000000000400000314c42000000010440200
  | 5, 1 => 0x191311043000000054041200000c4540c530000101531013010010151101301000000000000400000324c820100000415042000000051101202000005310120200190314c430000000000c41020018d0584130000000000c410400000000c4104000004350c2000018810440301000002048020100000000c41020010c5110d30000084530853010000000000004000005110d20000190514c0300001095110d3000018c4044130100000000c41020018c54441300000001044020000000000c4104000000000000000190314c4300
  | 5, 2 => 0x8553041300000005304120000188314c4301000000000000400000304c02010000000000004000000008010300000000c4104000005310520000000000401000000051101201000000000000000000304c020100000510c920100000000c4102000005404120000000510c9201000000000000400184544c13000019105841300000005310120200000314c42000000000000004001844350c3000000051101201000000590120000191058c530000000000c0103000c8510c93010000000000004000000010c1030000000000004
  | 5, 3 => 0x10c5110d3000010c5110d30000000000000020000000000004000005110d20000184544c1300000000000000000000000c410400000540c5200000c8510c93010018453481301000005440620100000000c41020001a53101301000005304120000000000000040018c4150430000000000c41020000000000000000000010110200000000c4104000005310120100000000c41020018c4044130100104531053000018c2148430100000000000040018c404063010000053085201000005040e200000c8510c930100191058c5300
  | 5, 4 => 0x520412010000000000002000005310120100000001001000018c4150430000000405002000018d5404030000000415002000000050406200000005110d2000018853441301000000590420000000000c010300000000c4104000005310120200000314c420100000000801030000053105200000004350c20000000000c410200000000c410200000531052000018810440301000001050020000000000000040000000000004000005304120100000531012020000052101201000000010c10300185540c03000000000100100
  | 5, 5 => 0xc4102000002148420100000531052000018c21484301000001044020100000001011020018d05841300000c8510c93010000000000000000000090020000185058c1300000005310120200000531012010000000101102000005310120200000000c41020010c530413010000051101202000000000000000000000c41020018c1044030100000000801030000000000000000000000000400000540412000000051101201001850590d3000018c4150430000184544c1300000000000000400000000000040000053041200
  | 5, 6 => 0x1900200000005310520000000511012020010c520413010000053041200000000000000400000000801030000000000000001910584130000000000c410200000000c410400000314c4200000c8510c93010000010041200001881044030100000531012010010c5110d300000005440e201000000010110100000001011010018c41504300000005304120000000000c41020000000101101000000010c10300000000000040000000000004000000010110100101531013010000000000004000005310120100000510c1200
  | 5, 7 => 0x400191058c13000000000101102001915100230000000000000040018d058413000000043500200001910584130000188314c430100000000c410200000000c41020018c415043000018c41504300000005310120200000000c41020000053006200000005310120200000000c41040018c4150430000000000c410200000304c020000184324c830100000324c8201001850590d3000000000000004000000000000400000404c4202000000000000400000530412010018c404c1301001055110d3000000000000004
  | 5, 8 => 0x510c120000000000000040018c4048430100101521013010019131104300000000000000400000000c410200000000c41040018c21484301001910584130000000000000040000000000000001844048430100000304c020000000000c410400101531013010000053101202000000000000000000000000040000000000000000000390020000000000c4104000000000000000000000000040000053006200000005110120200190314c4300000005310120200000000000040000052041201000005110d2000000040500200
  | 5, 9 => 0x10c1030018c54441300000005304120100184544c130000190314c4300000005310120100190314c43000000041504200000000010110200188314c43010018c51500300000005110d2000018c214843010018c4048130100000000c41040018c41504300001045310530000000000c41020000000000000000005110d2000018c51500300000000000000400000000c410200000400c02000000053101201000000010010000000000000040000000000004000005110120200191058c530000000531012010000053101202
  | 5, 10 => 0x54041200000000010c10300191058c5300001890584130000000531012010000000100100000000000000000190314c43000018c4040a30100000000c4104000005110d20000000504122000010c5110d3000018c2148430100000504c8200000000010c103000c4540c53000018c4150430000000000c410400000500c9201001844350c30000000000c410200000000000000018c4150430000000000c410400000404c4202000005310120100000000c410400000000c410200000300c1200000005308520100191058c5300
  | 5, 11 => 0x181310403000000000000000000005310520000000000c41020018c214843010010153101301000001044020000000540c5200000004150420000000400c1200000000000000400000000c41040018c40406301000000000000400000531012020018c40402301000004010120000000510c12000018c404c5301000005110d2000000000101101000000000000000000000c41040000000000004000005204120100000540c1200001905344130000000000000040010c5110d3000000054041200000000010c1030000040500200
  | 5, 12 => 0x531012020000000000001000000000000000000000c410200000001001000010c5110d30000000000000000010c5110d300000004150420000000510c120000000500c520100000000c4104001890584130100000000c4102000000000000400190314c4300000000000000400000540c52000018c21484301000005110d200000c53110030000101531013010010453105300000000000000400101530413010000000000004000005304120000184544c13000018c5444130000000531012020010c5110d30000000000c4102
  | 5, 13 => 0x400000000c4104000005310120100000000000020018c404413010010c5110d3000000000000000000000000000000000510c120100000400c12000018d058413010018c41504300000c4514c0300001015110130100000314c4200000002148420100000000000000000010440200000c4540c53000000052101201000005010920000000000c4102001890584130000190534413000000000000004001015204130100000000000030000053041201000000000000000000540c5200000004350c200
  | 5, 14 => 0xc8510c930100000531012010000000100100000005000620000000000000000000054081200000000000000400000000c410400191530403000000010440200001905344130000000000c4104001045310530000000000c01030018c4048430100000000000000018c5444130000184544c1300000004350c20000000531012010018c4150430000000000000040018d410c430000000059002000000041504200000c4540c5300000000000000000000520412010000000000000000005310120200000000000040018c40485301
  | 5, 15 => 0xc410200188314c430173101511014010000053101201001850590d3000000000000004000005001220000000304c020000000000c410400000000c410200000000000040010c5110d3000000053101201000000010c1030000054402200000000000000200000314c420000000000c41020019131104300000000010c10300000000c410400000000c410200000540412000000000000000000005310120200000314c42000000054006200000002048020100000000c4104000005310120200000000c41040000000000002
  | 5, 16 => 0x4350c20000000405002000000053041200001943250130100000000c410400000531012020000053081201000c4540c5300000005110d20000190514c0300000000010110200000000c4104000005108120100000000000040000053101201000001044020000000000000040000050412200000000010010000000511012020000053041200000c45150c300001015110130100000314c4200001850590d300000c4540c5300000005310120100000540c12000000054041200000005008520100184534813010000053101202
  | 5, 17 => 0x520c520100190314c430000000000c4102000000010010000000530412000000040041200000005404120000000500c92000000053101202000000000000200000000c0103000000000000400000531012020018d0590530000000000c410400000001001000018d0590530000000000c410200000000c4102000005110120100000000000020000000000000000000000000000000531012020000054402200000001044020000000000c41040000003900200000000000000400000000000040000000100100000005010d200
  | 5, 18 => 0xc4104000001044020100000000000040018c5444130000000000c41020000000080103000000010c10300188314c430100000510c92010010c5110d300000c4520c530100101531013010018c404c9301000004150420000000000c41020018c5244130100000000000040000000006100000000000000300000058412000010c5110d3000000000000004000845308530100000000c41040010152101301000003104020000000000c410200000000c41020000051101201000000000000400000400402000000000100100
  | 5, 19 => 0x18c1044030100000404c42020000051101201000005310120200000531052000000053012200000000010c10300000000c41040000000000004001845350030000000000c4102000005404120000000000c4104000000000000000000520412000000000040100000005310520000189058413000010c5110d30000000000c4102000000010c103000000010110100000000c010000000531012010000000000000000000000000000101531013010000052101201001905344130000190314c430000000510c12010000000000002
  | 5, 20 => 0x1015310130100189310843010018c415043000019105841301001045150c300000005310520000000510122000018c415043000000051101202000c8510c9301000000000000400000000c41040018c1044030100000000c4104000005304120000000500c52000000000100100000005110120100000000c41020000000000001731015210140100190314c4300000005110d20000000405002000000000101101000000010c10300000000c41040000000000004000000000000200000000c410400000100412000000000101102
  | 5, 21 => 0x1015310130100000304c020000000540c5200000000190020000000511012010010c5110d30000000000c010300000304c020000000000c410200000540c5200000005310120100000000c410200184324c830100188104403010000000000004000005000e2000000000000001000004350c200000005310120200000000000010000053041200000004000220000190314c430000000000000040010451500300001844044130100000000c410200190314c430000190314c4300000000000000000104531053000018d410c4300
  | 5, 22 => 0x188314c4301000004050020000000510c9201000c4500c53000000000000000000000000000000184544c130000000000c410200000000c4104000005110d200000005400620000000500062000018d410c43000000000041100000005310120100000540c520000000000c41040000050085200000000010010000000000c410400000000401000018c415043000000000100100000005310120100000000c41040018c41504300000000010c1030000050105200000005310120200000000c410200190314c430000000000c4102
  | 5, 23 => 0x18c4040a30100190314c4300000000010110200000000000030000000000004000c8510c930100000540c5200000000000000000000000c410400000000c410200000520c52010018c4150430000000000c4104000c4520c5301000005404020000000510c1200000005108120100000511012010018c1050430100000531012020000000000000000000000000400000000c4104000000000610000000530412010000053101201000005310120100000510122000018c2148430100000304c0200000005310120100104544c4300
  | 5, 24 => 0x314c4200001850590d300000001044020000190314c4300000005110d20000188314c4301000000000000400000000000040018d05905300000004050020000000504062000018810504301000005310120200000000c4102000c453504300000005304120100000544c4200000005110d2000000052041201000005400620000101510c9301000000000000400000000c0103000000000000400188314c4301000001044020000000311002000000000040100000000000000400000510c920100000540412000000031500200
  | 5, 25 => 0x314c4200000000000000100000531012020010c5110d300000004004120000000000000000000053101201000005308120000000000c410200000000c01030018c5244130100000531012010000053101201001953110030000000520412010018d058413000018c2148430100000001011020000000000000001885344130100000540c52000000000080103000c4540c530000000000c41020000000040100000004008120000000314c420100000001001030018c41504300000005304120000000404c42020018d100c4300
  | 5, 26 => 0x5110d20000000520c120100000300802030010c5110d300
  | 6, 0 => 0x5150c20000000304c0200000005110120000000000c01030000054041200000000590d2000000054441200000000000000200000540c52000000050105200000000000000000000534812010000000000002000000008010300000000000040000000806200000000000000400000314c420000000001011010018c40501301000001044020000000534852010000000000000000000000000400000000000020000000006100000005444020100000058c5200000004050020000000300c12000000021085201000004350c200
  | 6, 1 => 0x61000000040500200000000000000200000310c520000000001001000000000000003000000000210000000001001030000000000004000002148420100000000c4104000005110d200000001044020100000524c0201000005050c20000000000c01030000053041200000000000000300000304c02000000000000003000005110d200000000000000400000000c41000000000084101000000590c200000000000000300000544412000000000000004000000001210000000514c020000000000c51000000000085101
  | 6, 2 => 0x5110d20000000540412000000000000003000000000000200000000000020000000000004000005310520000000530412000000000000004000001044020000000310842010000000000000000000000000000000000c410400000001011000000000101102001015310130100000520c5201000005350420000000000c110000000000000040000000000000000005110d20000000540c520000000520c52010000000000004000005141220000000511012010000000041100000000010110100000000000000000000105100
  | 6, 3 => 0xc410000000514c0200000002048020100000000c5100000000000000300000324c82010000000000004000005110d200000004050020000000540c52000000000002100000000000000200000544c520000000510c9201000000000000400000000c410200000058412000000021484201000005344120000000000000040000000080103000000000000200000544c5200000005110d20000000000000040000000000004000004040a201000002148420100000415042000000052406201000001044020100000544c5200
  | 6, 4 => 0x584120000000000c41040000053041200000000010010000000058852010000000000004000000000000200000000c5100000002148420100000510c1200000005444020000000000c4102000000180e20000000000c01030000010440201000005404120000000510812010000000000000000000000610000000504c420000000100412000000000000003000000080e20000000001011020000000006100000000010110200000510c1201000000000210000000000000020000000000004000005140e2000000054480201
  | 6, 5 => 0x5150c200000005310520000000510c9201000000000000400000000c0100000000000000400000000c5100000003104020000000540062000000000006100000000000000300000000c010300000540c520000000534412000000051101201000005308520100000304c0201000000000000200000531012010000041504200000005444120000000544c5200000000004110100000314c4200000004350c20000000534122000000000000002000005404120000000000c4102000000000000200000000000040000000000000
  | 6, 6 => 0x540c52000000040481201000000000000100000059012010000051081201000005150020000000415042000000010041201000005110d20000000535002000000053041201000000000000000000000411000000000000002000005310120100000000c4102000000584120000000000000030000053101201000005310520000000304c02010000000041100000000008010300000000000040000053041200000000010110100000530412000000054480201000000000000000000000c410000000535042000000000100100
  | 6, 7 => 0x101101000005050c2000000000101102000000010110000000000000040000053101201000005110d2000000000000003000000000000000000544c0201000000000000200000540c120000000510c120000000410c42000000000012100000000000000200000000c410200000504c42000000000000004000005440620100000001011010000000000004000000010d10000000038122000000051500200000005344120000000000c410200000000000040000005840200000002108520100000000000030000000012100
  | 6, 8 => 0x10000000000002000005240620100000000121000000053105200000004044120100000531012010000000000004000000590d20000000058c1200000005440e2010000053105200000004040e2010000000000003000000010110100000000061000000000000000000000010110200000000000010000053041201000000000000100000000000010000000002100000005340620000000000c5100000000010010000000000000000000000040100000000000e100000000000000400000000000020000053041201
  | 6, 9 => 0x515002000000000000002000000000000400000520412010000000000000000005344120000000304c02000000000000004000000180e2010000000000001000005404120000000510c92010000000100100000000010c10300000314c420100000059052000000000081101000002048020100000058c4200000000080e201000000000000000000000000010000054041200000001044020000000000000010000005905200000000000000400000000000040000000000004000005150c20000000531012000000000000000
  | 6, 10 => 0x504c4201000004310d20000000524412010000000000004000000000000300000000000040000054440201000000000000000000531012010000001802200000000000000400000000c11000000054480201000000381220000000000000020000000000003000004350c20000000544c420000000520c52010000000012100000005204120100000310c52000000000000002000000010110200000510122000000053101201000000000000200000000c010000000530852010000005901200000000000000400000304c0201
  | 6, 11 => 0x304c020100000000000020000051101200000005110d20000000520c520100000300c120100000534842010000000000002000000000e100000000001210000000510c92010000040500200000000000000200000530412000000000000004000000010110200000544c020100000540c52000000000000000000002148420100000514c8201000000010110000000000000040000000000004000000000000200000520c5201000001044020100000104402010000000000004000005100e20000000500122000000000000002
  | 6, 12 => 0x304c0200000000590120000000314c420100000300c1201000004310d2000000000101100000000000000100000000000000000000101101000004044120100000544062010000000000004000005000e2000000000000003000005440e20100000540412000000040406201000000000000100000000000000000000000001000005100220000000540402000000000000004000000000000200000544c020000000000c41020000054440200000000000000400000000000040000053101201000004350c20000000520c5201
  | 6, 13 => 0x3000005440620100000524c42010000000002100000005100e201000005304120000000000411000000054440201000000000000400000544c420000000520412010000054480201000000000000400000000000030000000000004000000000000200000000c4104000005100e200000005404120000000544c1200001015310130100000000c510100000531052000000053006200000005444120000000540c520000000544c0201000000000000000000000401000000000000004000000000000400000520c5201
  | 6, 14 => 0x51101201000004000620000000000000040000000000003000005110d200000000000000100000314c4200000002008120100101531013010000000000004000000010c1000000051500200000000584120100000314c420100000000c410400000000401000000000000002000000010110200000540c5200000005110d20000000210852010000000000003000005404120000000404c8201000004040e20100000544402000000000000003000005350420000000000c41020000000000002000005300220000000324c8201
  | 6, 15 => 0x5444020100000000000000000000000002000005101220000000324c82010000001812200000000000000400000510c92010000054480201000000000e10000000304c020000000000c4104000000000000200000544c520000000304c02000000000812200000000010c10300000514802010000000000003000005010d20000000314c42000000000000004000001044020000000001011000000000000002000000004110000000000c410200000000000030000053041200000004050020000000520c52010000005900200
  | 6, 16 => 0x610100000000000040000000000002000000000000400000000000030000020480201000000010c103000000000000200000314c420000000524412010000054440200000000000000000000544c02000000000000002000005344020100000000000030000000000004000000010410000000000c41020000000105100000005304120000000524402010000051480201000000590d200000005440620000000540412000000054441200000000010010000000058c9201000005110120100000000061000000000000002
  | 6, 17 => 0x310c520100000000000010000053041200000005210120100000505042000000000002100000005344120000000544062010000000101102000000010110100000505042000000051002200000005110d2000000000000004000000010110200000304c020000000001001000000053041200000005110120100000535042000000000100100000000000000200000000000020010153101301000000004110000000405002000000000000003000004000e2000000000000004000002048020100000000000040000000006100
  | 6, 18 => 0x314c4200000000000210000000544c52000000000000003000001044020000000530852010000000000004000000000000200000510c120000000000000000000053041201000004150420000000000c91010000020480201000000000000100000000000020000000105100000000000000000000415042000000053101201000000000000200000511012000000000000004000000000000000000500c520000000001011010000000000003000000001210000000000000010000000000002000000010d1000000040500200
  | 6, 19 => 0x540c520000000531012010000054440200000000180e200000005110120100000404c12010000000000001000005310120100000000061000000031084201000000000000000000000c41020000000000004000000000610000000304c020100000520c5201000000080e2000000000012100000000000e100000000000a1010000000000004000000000210000000000411000000000000004000000000000300000510c92010000000104100000000000000200000000000040000053500200000005304120100000544c4200
  | 6, 20 => 0x520412010000050006200000005110120000000000c410200000000021000000000000004000000000000200000510c920100000000000020000000000003000000000000400000314c4200000000010110200000314c420000000534062000000050412200000005204120100000104402000000010440200000000010110200000304c02010000000000002000000000610000000401012000000053101201000005040e200000000000000100000058c0200000002048020100000324c820100000000061000000000000004
  | 6, 21 => 0x2000000000000200000000c1100000005344020000000000c51000000000000002000000000610000000544062010000000000004000005310120100000540c520000000000c0100000004150420000000530402000000000000003000005310120100000000021000000000000004000000000000200000531012010000053105200000004110520000000510c920100000000c010000000544c02010000053441200000005440620100000314c4200000005350420000000510c9201000000010510000000404c9201
  | 6, 22 => 0x5110d20000000304c0201000000000000100000544c02010000000000002000000000000400000514c020100000510122000000000006100000000000000300000540c520000000310c520000000510c92010000053500200000000000000200000000021000000000806201000005150c20000000000c410200000000c11000000000081101000000000000300000001011020000000000004000000000000400000511012010000005905200000000000000200000300c12000000000080103000000010d1000000000101102
  | 6, 23 => 0xc5100000000000000000000059052000000000000003000005440220000000544062010000000000002000005440e20100000000000040000000101101000000000000000000000c510000000310c5201000000010110200000000000040000000000003000000180e20000000540c5200000000010c100000004048420100000410c42000000000000004000000080e2000000000000003000005040620000000314c420100000544c020100000000000040000053101201000000000e100000005110d2000000053041201
  | 6, 24 => 0x400000531052000000000006100000000000000000000000000020000000000003000000000e100000005444020100000100412010000000101100000000000000300000000000000000000002100000005310120100000544c02010000000000000000000000000400000000c01000000000101101000005448020100000000c510100000000c4100000000010110000000000000010000041504200000000010d1000000010440200000004350c2000000040101200000005340620000000000000000000000000003
  | 6, 25 => 0x5440e200000000000000400000000c410200000000c110000000000c410400000000c41040000000000003000000590520000000000000030000000000004000005344120100000001011010000000000002000000000610000000320c92010000051002200000000001210000000100412000000005904200000000000e100000005310520000000530412010000021484201000000000610000000314c42010000005901200000000000000100000001001000000000000003000000000000400000404812010000000000004
  | 6, 26 => 0x41504200000005308520100000000801030000000000002000005100e20000000544c120000000000000020000053500200000000000000300000520412010000053481201000005444020100000000000020000000040100000005344020100000314c420100000314c42000000000000004000001044020000000000000040000054440201000005448020100000510122000000053105200000005344020000000000000030000000002100000000010c1030000054480201000005310120100000544c020000000540c5200
  | 6, 27 => 0x4000005110d2000000000000004000000000e10000000544402010000000000004000000000000400000540c520000000000000040000020480201000005304120000000000000000000054480201000000000000300000058c12000000000000004000004350c20000000510c920100000000000030000052041201000000000000200000000000030000000101101000002008120100000000c41040000000000001000004040a201000000000000400000000c410400000544c020100000000000030000000000003
  | 6, 28 => 0x310c520100000324c820100000544412000000000000000000000000000000000510c9201000005100220000000530412000000000000000000005110d2000000000000004000005310520000000404062010000000104100000000004010000000000000020000040500200000005204120100000001011020000040402201000000010110000000310c52000000051002200000000000000400000000c01000000054406200000005304120100000404c520100000504062010000000000004000005440e2010000000100103
  | 6, 29 => 0x510c9201000000000000200000510c92010000000000002000000590d200000005440620000000534412010000010440200000005444020100000000c91010000000100100000000000000000000000c010300000534062010000000806200000000000000300000000000040000010041200000000010110200000524c4201000002148420100000000c410000000504c8201000004350c200000005404120000000001001000000000000002000000000000400000000c5100000000000000400000531012010000053101201
  | 6, 30 => 0x51101201000000000000400000324c82010000000000003000005308520100000524412010000000000004000000010010000000000c11000000000000002000005310120100000000000030000053101201000000001210000000500c520000000304c0201000000004110100000544c020000000531052000000053041201000005100e200000000000000200000544c1200000000000000400000000c410200000000c410400000000000020000053480201000005440e201000000000000400000514c02000000000000004
  | 6, 31 => 0x300000324c8201000000010010000000000c410200000000c010000000544c020100000544c02010000000012100000000004010000000415042000000000000004000000000000400000505042000000050504200000005110d20000000000c41020000054041200000000004110000000504c4201000000010110200000510c9201000000000000000000000c4104000005304120000000000000020000000000000000000000e101000000000000200000000c4102000000008010300000000c01030000010041200
  | 6, 32 => 0x1000000000000200000000000020000001812200000000000000300000000c010000000058c5200000003110420000000544c420000000511012010000054406201000000000000400000304c02000000000812200000004350c200000005348420100000000121000000000006100000000000e1010000000000003000000010c103000005110120100000000c4102000000000000400000544c42000000050406200000000000000100000000c11000000054041200000000000000400000314c42000000010440200
  | 6, 33 => 0x53041201000000000610000000314c4201000000000000400000000000040000000000002000000001210000000000000020000000000003000000280e201000000010110200000544c0200000000000210000000314c420000000000000040000000000002000000000000000000104402000000000101101000000000000200000000811010000040485201000005400e200000000590d200000005440620000000000c01030000000101101000004044120100000540c4200000000010c10300000000021000000000000004
  | 6, 34 => 0x1000005348020100000038022000000051101200000004110520000000000000000000000000001000000010510000000530852010000000000000000005050c2000000054406201000005340220000000520c520100000058c520000000058c120100000510c120100000000000030000000000002000000010c103000005304120000000404842010000054406201000000000000100000058c520000000001011010000000000000000005310520000000314c4200000000000000200000511012010000010440200
  | 6, 35 => 0x101102000000000000000000000c4104000000000000300000000000000000000000000000005344020000000000000020000000000004000005108120100000540412000000000000001000005310520000000001011020000050484201000000000000200000000000020000054440201000005444020100000000801030000000000000000004000e20000000314c420100000000000000000000000003000005050420000000000000020000000000004000005448020100000000000040000054480201000005110d200
  | 6, 36 => 0xc81010000000000004000000000000400000304c0200000005110d20000000001011020000000812200000000010010000000514c020000000000c4102000005100220100000544c4200000000000000100000000000040000000000004000000000000200000000000000000000040100000000000000200000544c52000000041504200000005204120100000000000020000000012100000005440620100000000000020000000002100000000000000300000531052000000000000004000005304120100000000c4104
  | 6, 37 => 0xc410400000000000020000053041201001015110130100000000000030000021484201000005100a20100000540412000000000085101000005110d20000000104402010000053441201000000000000400000530852010010153101301000000000610000000000000030000000101100000000001210000000544c02010000050105200000000000000300000000000030000000000004000001004120100000544c520000000018122000000000101101000000000000000000000c410200000000000030000000000003
  | 6, 38 => 0x30000000000003000000000000400000000c5100000004310d2000000051101200000000001210000000304c0200000000000000000000314c4200000000010510000000001011010000052041201000001044020000000000000040000000000004000000010010000000544c42000000054041200000005204120100000058c5201000000000e100000000000a101000000010110100000524402010000000000003000000000000300000510c120100000514c02000000053406201000000010110200000000c1101
  | 6, 39 => 0x400000324c8201000005440e201000000000000200000000401000000000000004000000000000300000000000040000053105200000000010110100000000401000000000000004000005301220000000000c410200000544c1200000005204120100000001001000000000000004000005344020000000530412000000040500200000000000000300000000000030000043505200000005440e20100000524c0201000000000000300000000c0103000005110d2000000000000004000000010110100000000c4100
  | 6, 40 => 0x10440201000000000e100000000010d100000001044020100000540c52000000000000003000004050020000000000411000000000000003000000001210000000000000040000000000004000005440e20100000000000020000000000002000005440e201000005110d200000005110d200000000000000200000000000040000000000002000000010510000000415042000000054002200000000000e100000000584120000000000000040000005881201000005304120000000404c12010000000000000000000010c103
  | 6, 41 => 0xc4102000005110d20000000000061000000041504200000000000000300000540412000000000000001000000000000300000000000030000000000003000000010c100000005440e201000000004010000000000c0103000005310520000000000000020000000000000000000000000400000510c12000000054406200000000000000000000511012010000051101201000000000000300000510c12000000000000004000000010110200000000c410100000058c120000000504c4200000000010c1030000003812200
  | 6, 42 => 0x5304120000000304c0200000000000000300000404c4201000000010d1000000053085201000000000000000000314c420000000531052000000000000004000001044020000000544062010000054406201000005444120000000000000020000000000003000000010510000000000000020000021484201000000000e100000000004010000000531052000000010440201000000000000300000404c9201000005150c20000000544c120000000000000040000000006100000000000000200000510022010000000000002
  | 6, 43 => 0x5841200000000000000300000510c92010000054041200000002048020100000058c12000000000000002000005304120100000320c9201000000000610000000000c410400000314c420100000000000040000000000004000004000620000000540c520000000415042000000041504200000000004110000000000000030000053406200000000000000300000000c410400000540c520000000534812010000041105200000000010d100000005310120000000544c1200000000000000300000515002000000053101201
  | 6, 44 => 0x30000000000003000000000000400000530852010000051101201000000000610000000000061000000000000003000000004010000000000c1100000000584120100000000000040000000101100000000000000100000534412000000053101201000004350c2000000000101102000005048420100000001001000000000012100000000000000400000000401000000000000002000000000e10000000000c4102000000000610000000544402010000000000004000000000000400000000000000000000000002
  | 6, 45 => 0x5010d200000005204120100000520c5201000000000000400000000000000000000002100000000000210100000405002000000000000003000000000000400000001011020010152101301000005040620000000540412000000000000003000000000000100000000000030000000000002000000010d1000000050484201000005110d20000000000000000000005901200000004350c200000000000000300000000000020000000002100000005140220000000000c4102000000000000300000540c52000000000000004
  | 6, 46 => 0x48022000000000041100000000080a2010000000040100000005308520100000000000030000000006100000000000000200000000000020000000000003000000590120000000504c4200000001004120100000314c42000000054441200000000000000300000000c010000000000c410400000104402000000000000000000000000e10000000510c120000000000000000000000104100000000000000300000008062000000000006100000000000610100000544c020100000058c520000000000121000000000000000
  | 6, 47 => 0x5308520100000000000020010153101301000000010010300000314c4201000003150020000000404c4201000000010110200000000c110100000000c010300000000021000000000000001000005050c200000000000000200000000000010000000000002000004150420000000000c11010000053041200000004350c2000000040101200000002148420100000000000010000000000004000000180a2010000000000004000000000000200000544c12000000053101201000000000000400000000c11000000000000002
  | 6, 48 => 0xe1000000010440201000004150420000000000000030000000002100000005448020100000000c1100000000000000400000000000030000041105200000005040620000000304c0200000005110d200000000000000200000000000040000000000003000000000000400000000c41020000000000003000005440e201000005440e20100000540c520000000514c020100000531012010000000101101000000010d100000000000000300000311002000000000000004
  | 7, 0 => 0x6100000000010010000000000000040000000041100000000000210000000000401010000000105100000000008410100000000021000000000100100000000008110100000000851010000000012100000000000000200000000000040000000081101000000000210000000000c8101000000000e1010000000080101000000000000300000000c510100000000c5101000000000000200000001041000000000041100000000000e100000000008010100000000c810100000001041000000000100100000000000a101
  | 7, 1 => 0x21000000000000003000000000000200000000c1100000000010d10000000000c51000000000006100000000000210000000000c0101000000000a1010000000041100000000001210000000000c410100000000c110100000000061000000000002100000000000610100000000c110000000000401010000000041100000000000610000000000c4100000000010110100000000c8101000000008110100000000c510000000000c010000000000000040000000000002000000000000400000000801010000000002100
  | 7, 2 => 0x200000000c510000000000411010000000006100000000000a1010000000101100000000000a10100000001011010000000002100000000010510000000000841010000000006100000000004010100000000c110100000000401010000000000004000000000e100000000000210000000000c11010000000000003000000010c100000000000000200000000021000000000000002000000010d100000000000000100000000121000000000006101000000000610100000000c810100000000c01010000000000000
  | 7, 3 => 0xe10100000000121000000000002101000000004010000000000c11000000000000003000000000000400000000c910100000000401010000000000002000000000000200000000c410100000000c0100000000000a101000000000a10100000000000020000000105100000000000e10000000000c1101000000001210000000000c11010000000000004000000004110100000000000040000000006100000000000e10000000000c910100000000c410000000000c910100000000000040000000000004000000000e100
  | 7, 4 => 0x300000000c51000000000084101000000000e1010000000081101000000008110100000000c41000000000104100000000000e1000000000006100000000000e10100000000c5100000000000e10100000000c41010000000081101000000010110000000000801010000000080101000000010510000000000061010000000000002000000010c10000000000c01010000000002101000000000210100000000c4100000000000000200000000000020000000000002000000000000400000000c51000000000006101
  | 7, 5 => 0x4000000000000000000000000020000000000001000000000000300000000000010000000002101000000010c10000000000121000000000040100000000010010000000000000020000000081101000000000e101000000000e101000000010d10000000000c910100000001001000000000000003000000000e101000000000610000000000061000000000000002000000010510000000000c01010000000000002000000000000200000000c41000000000000001000000004110100000000000020000000100100
  | 7, 6 => 0xc1101000000000a10100000000000010000000000000000000000210100000000000030000000000003000000010c100000000000e100000000000a10100000000000030000000104100000000000000400000000c81010000000006100000000008410100000000000030000000012100000000000000300000000851010000000000003000000000e10000000000411000000000006101000000000e101000000010d10000000001001000000000101100000000000210100000000411010000000000000000000000e100
  | 7, 7 => 0xe1000000000000003000000000000200000000c110100000000c0100000000000610000000000c510100000000c81010000000006100000000000210000000000c81010000000000000000000000610100000000c1100000000010d10000000000401000000000101100000000010010000000000000010000000040100000000000000200000000021010000000101100000000000000200000000c01000000000101101000000000a10100000000c51010000000002100000000004010100000000c01000000000000000
  | 7, 8 => 0x1011000000000000004000000000e100000000000a1010000000000002000000000210100000000c1101000000004010000000000841010000000100100000000010c100000000000000300000000851010000000000002000000000000000000000000040000000000003000000010d1000000000104100000000001210000000000c8101000000010510000000000000030000000041100000000000a1010000000105100000000004010100000000c11000000000101101000000000a101000000000000200000000c1101
  | 7, 9 => 0x41100000000004110100000000c510000000000c010100000000061010000000040101000000008410100000001041000000000085101000000000000300000000061000000000000002000000000000400000000c11000000000002100000000000e101000000000e10100000000c11000000000101100000000010110100000000000040000000000000000000000000300000000c4101000000000e1000000000040101000000000210100000000021000000000012100000000010010000000000c01000000000040101
  | 7, 10 => 0x210000000000c010100000000c410100000000021000000000041101000000000000400000000c010100000000c910100000000000030000000084101000000000610000000001011010000000000000000000000000400000000000040000000000003000000000000300000000c010100000000c110000000000121000000000105100000000000e101000000000e10100000000c410100000000401000000000085101000000000000300000000c4100000000000000400000000c410100000000c01000000000000001
  | 7, 11 => 0xc4100000000000000200000000c5100000000000e10000000000c5100000000010010000000000121000000000000000000000004110100000000000010000000000002000000000e10000000000000030000000006100000000000000200000000411010000000002101000000000000400000000c01010000000101100000000010510000000000000030000000000002000000010d1000000000000002000000000000100000000061000000000000002000000000a1010000000000002000000010c1000000000104100
  | 7, 12 => 0xa101000000000a10100000000021010000000000002000000000000300000000411000000000040100000000008110100000000c1101000000000210100000000c110100000000121000000000000004000000000000200000000411010000000002101000000000000100000000061000000000041100000000010510000000000841010000000080101000000000000100000000c810100000000c810100000000c81010000000105100000000000610100000000121000000000000002000000000a1010000000002101
  | 7, 13 => 0x3000000000610000000000c410000000000021010000000002100000000001210000000000c510000000000000030000000080101000000000000200000000c110100000000000000000000000003000000008510100000000000040000000002101000000000000300000000c11000000000000004000000010d10000000000000040000000000001000000000000200000000061010000000006101000000010510000000000c010000000000021010000000006101000000000000200000000121000000000012100
  | 7, 14 => 0x1210000000000c0100000000010d10000000000c410100000000c4101000000001210000000000000000000000000003000000000610000000000000020000000084101000000010d10000000000c51000000000100100000000000610000000000851010000000000002000000000610000000000121000000000000004000000000000400000000c51010000000002100000000000210000000000411010000000006101000000000e1000000000040101000000004010100000001041000000000104100000000000e100
  | 7, 15 => 0x300000000000040000000012100000000000e100000000010c100000000010c10000000000c410100000000c010100000000c0101000000000e100000000000210000000000c41010000000084101000000010d100000000000e10000000000000040000000085101000000010c100000000004110000000000121000000000084101000000010110000000000c1100000000008510100000000c9101000000010d100000000000210000000001011010000000000002000000000e1000000000012100000000010c100
  | 7, 16 => 0xc1100000000000610000000000021000000000000003000000004010000000000c410000000000c1100000000004110100000000411010000000000002000000000210100000000c51000000000000004000000000e1000000000006101000000000210000000000841010000000000004000000010110100000000c01000000000000004000000010d10000000000c51010000000012100000000000210100000000851010000000101100000000000e1000000000104100000000010110100000000000000000000006101
  | 7, 17 => 0x121000000000000002000000010c10000000000061010000000006101000000000000300000000021010000000002101000000000a101000000008510100000001041000000000105100000000000e10000000000c1100000000000e1010000000002101000000000210100000000c510100000001011000000000000003000000004010000000000c110000000000c010000000000c910100000000000020000000006100000000010c10000000000c01000000000101101000000000000400000000000030000000000002
  | 7, 18 => 0xc41000000000081101000000000000300000000021000000000100100000000010010000000000c51000000000000003000000001210000000000801010000000000004000000000000400000000021000000000000002000000000000300000000000000000000040100000000000e100000000000000300000000c4100000000000610100000000000040000000000004000000000000300000001041000000000101100000000010010000000000c410100000000000020000000002100000000000e1010000000000003
  | 7, 19 => 0x10410000000000c9101000000000000300000000021000000000000000000000000000100000000c81010000000100100000000008410100000000841010000000085101000000008510100000000000000000000002100000000000000300000000121000000000041100000000000000300000000061000000000000002000000000a101000000000000400000000000020000000006101000000010410000000000000040000000105100000000000000300000000c5100000000004010000000000c91010000000041100
  | 7, 20 => 0x200000000061000000000006100000000000000300000000121000000000081101000000010510000000001001000000000041100000000000e100000000000210000000000000000000000105100000000000e101000000000e101000000010c100000000000a1010000000000003000000008010100000001011010000000101101000000000a101000000000000200000000021000000000012100000000000000200000000c1101000000010d10000000000c4101000000000000400000000061000000000000002
  | 7, 21 => 0x81101000000000210000000000c510100000000c01000000000101100000000001210000000000000030000000000000000000000000000000000411000000000000004000000008010100000000c510100000000021000000000012100000000001210000000000401010000000000004000000000e10100000000061000000000080101000000000e1010000000000002000000000000300000000000030000000000002000000000e100000000000e1000000000000003000000000000200000000401000000000101100
  | 7, 22 => 0xc410000000000c510000000000c01010000000104100000000000000200000000061000000000006100000000000e10000000000000000000000002100000000010110000000000c91010000000081101000000000e10000000000c510100000000000030000000012100000000000210000000000c410000000000c5101000000010c100000000004110000000000c410100000000c510000000000000010000000012100000000010410000000000c1100000000010d10000000000c410000000000401000000000006100
  | 7, 23 => 0x10c100000000000e100000000000000000000000c5100000000000000300000000000040000000000000000000000e1000000000000000000000000e10100000000c110000000000000040000000041101000000010110000000000401000000000006101000000010d1000000000041101000000010010000000000c01000000000000003000000000e101000000010c100000000000000100000000000020000000000002000000010510000000000000030000000000001000000000e10100000000c51010000000000000
  | 7, 24 => 0xc0100000000000e101000000000000200000000c4100000000000000200000000061010000000000002000000008110100000000c5100000000000e100000000000a10100000000021010000000040100000000000000400000000000030000000000002000000000000400000001011000000000104100000000000a101000000000e100000000000210100000000061010000000101100000000000610100000000c5101000000004110000000000c9101000000000e100000000010c100000000000000300000000c4100
  | 7, 25 => 0x80101000000000000300000000c91010000000041100000000008010100000000000010000000041101000000000e10100000000c81010000000104100000000000a1010000000105100000000004010000000000061010000000000003000000000a101000000000610000000000c0101000000004010000000000021000000000000004000000000610000000000c11000000000000002000000010010000000000c910100000000c4100000000010d1000000000006101000000000210000000000c010000000000c9101
  | 7, 26 => 0x12100000000000a101000000000000400000000c0100000000000e101000000010d1000000000081101000000004110000000000c1101
  | 8, 0 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 12 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  decide (i < S63_CN s) && (S63_chAt s i == h) && S63_checkCutByIdx s ws (fld (S63_CV s (i / 32)) 52 (i % 32))

def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws

theorem S63_cutHitH_sound {u ys} (h : S63_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h

def S63_symsG : List (List (Nat × Nat)) := []
theorem S63_symsG_ok : S63_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms S63_goalM == S63_goalM)) = true := by decide +kernel
def S63_ori (zs : List Nat) : List Nat := pickMin 0 zs S63_symsG zs (hk 0 zs)
theorem S63_ori_ok {u ys} (h : RunD dom_63 S63_goalM u ys) : RunD dom_63 S63_goalM u (S63_ori ys) :=
  pickMin_runD 0 ys h S63_symsG ys (hk 0 ys) S63_symsG_ok h

def S63_Z (s : Nat) := bar dom_63 S63_goalM S63_pairsG S63_r1sG S63_r2sG S63_mpG S63_SD S63_SS S63_NN S63_htAt S63_idxH S63_ori 0 S63_pool6G S63_cutHitH s
private theorem S63_z0 : ∀ i, 0 ≤ i → i < 0 → S63_Z 0 i = true := by omega
private theorem S63_z1 : ∀ i, 0 ≤ i → i < 0 → S63_Z 1 i = true := by omega
private theorem S63_z2 : ∀ i, 0 ≤ i → i < 0 → S63_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 1 → S63_Z 3 i = true := span_ok (by decide +kernel : span (S63_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4_0 : ∀ i, 0 ≤ i → i < 64 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4_64 : ∀ i, 64 ≤ i → i < 85 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 21 64 = true)
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 85 → S63_Z 4 i = true := (range_split S63_z4_0 S63_z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_0 : ∀ i, 0 ≤ i → i < 64 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_64 : ∀ i, 64 ≤ i → i < 128 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_128 : ∀ i, 128 ≤ i → i < 192 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_192 : ∀ i, 192 ≤ i → i < 256 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_256 : ∀ i, 256 ≤ i → i < 320 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_320 : ∀ i, 320 ≤ i → i < 384 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_384 : ∀ i, 384 ≤ i → i < 448 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_448 : ∀ i, 448 ≤ i → i < 475 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 27 448 = true)
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 475 → S63_Z 5 i = true := (range_split (range_split (range_split S63_z5_0 S63_z5_64) (range_split S63_z5_128 S63_z5_192)) (range_split (range_split S63_z5_256 S63_z5_320) (range_split S63_z5_384 S63_z5_448)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_0 : ∀ i, 0 ≤ i → i < 64 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_64 : ∀ i, 64 ≤ i → i < 128 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_128 : ∀ i, 128 ≤ i → i < 192 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_192 : ∀ i, 192 ≤ i → i < 256 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_256 : ∀ i, 256 ≤ i → i < 320 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_320 : ∀ i, 320 ≤ i → i < 384 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_384 : ∀ i, 384 ≤ i → i < 448 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_448 : ∀ i, 448 ≤ i → i < 512 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_512 : ∀ i, 512 ≤ i → i < 576 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_576 : ∀ i, 576 ≤ i → i < 640 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_640 : ∀ i, 640 ≤ i → i < 704 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_704 : ∀ i, 704 ≤ i → i < 711 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 7 704 = true)
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 711 → S63_Z 6 i = true := (range_split (range_split (range_split S63_z6_0 (range_split S63_z6_64 S63_z6_128)) (range_split S63_z6_192 (range_split S63_z6_256 S63_z6_320))) (range_split (range_split S63_z6_384 (range_split S63_z6_448 S63_z6_512)) (range_split S63_z6_576 (range_split S63_z6_640 S63_z6_704))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_0 : ∀ i, 0 ≤ i → i < 64 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_64 : ∀ i, 64 ≤ i → i < 128 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_128 : ∀ i, 128 ≤ i → i < 192 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_192 : ∀ i, 192 ≤ i → i < 256 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_256 : ∀ i, 256 ≤ i → i < 264 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 8 256 = true)
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 264 → S63_Z 7 i = true := (range_split (range_split S63_z7_0 S63_z7_64) (range_split S63_z7_128 (range_split S63_z7_192 S63_z7_256)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 21 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z9 : ∀ i, 0 ≤ i → i < 1 → S63_Z 9 i = true := span_ok (by decide +kernel : span (S63_Z 9) 1 0 = true)
theorem S63_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S63_NN s, S63_Z s i = true := by
  interval_cases s
  · exact fun i hi => S63_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z9 i (Nat.zero_le i) hi
def S63_RootG (s : Nat) : Bool :=
  scr dom_63 S63_goalM s S63_pool6G S63_xsM || S63_cutHit s (S63_ori S63_xsM) || found S63_SS S63_NN S63_idx s (S63_ori S63_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_rootChecked : span S63_RootG 5 5 = true := by decide +kernel

theorem S63_proper_failG : ∀ zs ∈ S63_xsM.sublists, zs ≠ S63_xsM → unorientedCov S63_pairsG zs = false := by decide +kernel

theorem S63_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 S63_goalM s S63_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok S63_rootChecked s hmin (by omega)
  unfold S63_RootG at hr
  rw [scr_no S63_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S63_cutHit_sound hcut (S63_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S63_SD_eq (by decide +kernel) S63_ori_ok S63_cutHitH_sound S63_checked s hs _ hf.1 (Run.perm hf.2 (S63_ori_ok h))

theorem S63_noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S63_xsM ∧ ws.Perm zs := by
    refine ⟨S63_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S63_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S63_xsM
  · subst heq; exact S63_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S63_pairsG (by decide +kernel) hrun'
    have hbad := S63_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S63_noCircuit

def domR : Nat := 0xffffffffffffffff
def goalR : Nat := 0xeee8e8a0eaa8e8a0eee8e8a0eaa8e8a0eee8e8a0eaa8e8a0eee8e8a0eaa8e8a0
def rootsR : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def isoMvR : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem lowR : Lower domR rootsR goalR 10 :=
  lower_iso isoMvR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem rootsR_bits : ∀ r : Fin 64, rootsR.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem domR_lt : ∀ r : Fin 64, domR.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst domR T)
    (hlow : Lower domR rootsR T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ rootsR, Avail mask256 rootsR v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates rootsR hfan 0 rootsR rootsR rfl hsup0
  set out := (execN C.gates rootsR).getD C.output 0
  have hout : out &&& domR = T &&& domR := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [domR_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates rootsR r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rootsR_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates rootsR).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates rootsR)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domR.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domR < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates rootsR).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : domR &&& mask256 = domR := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& domR = T &&& domR := by
    rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63, hout]
  have hnc_m : ¬ IsConst domR (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail domR rootsR w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach domR rootsR 0 rootsR from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_78321__k10_aux

theorem PEqualNP.Outside.V_meta_78321__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265353453070496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78321__k10_aux.upper, PEqualNP.Outside.V_meta_78321__k10_aux.lower⟩

