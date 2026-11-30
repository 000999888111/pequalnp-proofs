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

namespace PEqualNP.Outside.V_meta_78586__k10_aux

def fromLimbs (words : List Nat) : Nat :=
  words.foldr (fun low high => low + (high <<< 64)) 0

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
  [(fromLimbs [12297829382473034410, 12297829382473034410, 12297829382473034410, 12297829382473034410]),
   (fromLimbs [14757395258967641292, 14757395258967641292, 14757395258967641292, 14757395258967641292]),
   (fromLimbs [17361641481138401520, 17361641481138401520, 17361641481138401520, 17361641481138401520]),
   (fromLimbs [18374966859414961920, 18374966859414961920, 18374966859414961920, 18374966859414961920]),
   (fromLimbs [18446462603027742720, 18446462603027742720, 18446462603027742720, 18446462603027742720]),
   (fromLimbs [18446744069414584320, 18446744069414584320, 18446744069414584320, 18446744069414584320]),
   (fromLimbs [0, 18446744073709551615, 0, 18446744073709551615]),
   (fromLimbs [0, 0, 18446744073709551615, 18446744073709551615])]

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

theorem closeRootSimple {dm T L : Nat} {ws : List Nat}
    {S : Nat → Nat → List Nat} {N : Nat → Nat} {idx : Nat → List Nat → Nat}
    {cutHit : Nat → List Nat → Bool}
    (hbar : ∀ s < L, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i))
    (hroot : ∀ s < L, ws.length ≤ s + 1 →
      (cutHit s ws || found S N idx s ws) = true)
    (hcutsound : ∀ {s ys}, cutHit s ys = true → ¬ RunD dm (T &&& dm) s ys) :
    ∀ s < L, ¬ RunD dm (T &&& dm) s ws := by
  intro s hs hrun
  have hr := hroot s hs (run_len hrun)
  rw [Bool.or_eq_true] at hr
  rcases hr with hc | hf
  · exact hcutsound hc hrun
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact hbar s hs _ hf.1 (Run.perm hf.2 hrun)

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
def dm : Nat := 0xf000f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(5, 7), (6, 22), (20, 21), (5, 21), (6, 7), (20, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x59fadb52
  | 3, 0 => 0x59fadb52
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa000a0, 0x9, 0x1d)
  | 1 => (0xc000c0, 0x12, 0x33)
  | 2 => (0xf00000, 0x24, 0x2e)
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
def dm : Nat := 0xf000f00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(9, 11), (10, 26), (24, 25), (9, 25), (10, 11), (24, 26)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd96d8bcf
  | 3, 0 => 0xd96d8bcf
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa000a00, 0x9, 0x1d)
  | 1 => (0xc000c00, 0x12, 0x33)
  | 2 => (0xf000000, 0x24, 0x2e)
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
def dm : Nat := 0xf000f000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(13, 15), (14, 30), (28, 29), (13, 29), (14, 15), (28, 30)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x63325e5a
  | 3, 0 => 0x63325e5a
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa000a000, 0x9, 0x1d)
  | 1 => (0xc000c000, 0x12, 0x33)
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
def dm : Nat := 0xf0000000f000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(13, 15), (14, 46), (44, 45), (13, 45), (14, 15), (44, 46)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x63d5f245
  | 3, 0 => 0x63d5f245
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xa0000000a000, 0x9, 0x1d)
  | 1 => (0xc0000000c000, 0x12, 0x33)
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
end Dom3

namespace Dom4
def dm : Nat := 0xff00ff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (5, 7), (5, 21), (6, 7)]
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
  | 3, 0 => 0xb98739f5
  | 4, 0 => 0xb98739f5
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
end Dom4

namespace Dom5
def dm : Nat := 0xf0f0f0f
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (10, 11)]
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
  | 3, 0 => 0x9d277db1
  | 4, 0 => 0x9d277db1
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
end Dom5

namespace Dom6
def dm : Nat := 0xaaaa0000aaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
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
end Dom6

namespace Dom7
def dm : Nat := 0xcccc0000cccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (6, 38), (42, 43), (35, 43), (6, 7), (42, 46)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ea02f56
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x888800008888, 0x9, 0x1d)
  | 1 => (0xc0c00000c0c0, 0x12, 0x33)
  | 2 => (0xcc000000cc00, 0x24, 0x2c)
  | 3 => (0xcccc00000000, 0x2c, 0x2e)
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
end Dom7

namespace Dom8
def dm : Nat := 0xf0f00000f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(5, 7), (6, 7), (6, 38), (37, 45)]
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
end Dom8

namespace Dom9
def dm : Nat := 0xff000000ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(9, 11), (9, 41), (10, 11), (42, 46)]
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
  | 3, 0 => 0xf4c5f8c2
  | 4, 0 => 0xf4c5f8c2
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
end Dom9

namespace Dom10
def dm : Nat := 0xf000f000f000f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(5, 7), (5, 21), (6, 7), (6, 38)]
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
end Dom10

namespace Dom11
def dm : Nat := 0xf000f000f000f00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(9, 11), (9, 25), (9, 41), (10, 11)]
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
  | 3, 0 => 0x65ab6c1c
  | 4, 0 => 0x65ab6c1c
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
end Dom11

namespace Dom12
def dm : Nat := 0x2222222222222222
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(5, 21), (17, 25), (9, 41), (49, 53), (9, 25), (37, 45), (37, 53)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1565e45e
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x2020202020202020, 0x61, 0x69)
  | 1 => (0x2200220022002200, 0x14, 0x36)
  | 2 => (0x2222000022220000, 0xa, 0x5b)
  | 3 => (0x2222222200000000, 0x68, 0x6c)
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
def dm : Nat := 0x4444444444444444
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(6, 22), (18, 26), (42, 46), (14, 46), (18, 22), (42, 58)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd82e20d3
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x4040404040404040, 0x9, 0x1d)
  | 1 => (0x4400440044004400, 0x2c, 0x2e)
  | 2 => (0x4444000044440000, 0x12, 0x33)
  | 3 => (0x4444444400000000, 0x24, 0x2c)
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
end Dom13

namespace Dom14
def dm : Nat := 0xf000f000f000f000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(13, 15), (13, 29), (13, 45), (14, 15)]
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
  | 3, 0 => 0x1df57720
  | 4, 0 => 0x1df57720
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
end Dom14

namespace Dom15
def dm : Nat := 0xffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 21), (6, 7)]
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
  | 4, 0 => 0x1f16380d
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom4.dm Dom4.roots 5 s ws hint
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
end Dom15

namespace Dom16
def dm : Nat := 0xffff0000ffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (6, 38)]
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
  | 4, 0 => 0x3b576e79
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom8.dm Dom8.roots 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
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
end Dom16

namespace Dom17
def dm : Nat := 0xff00ff00ff00ff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (5, 7), (5, 21), (6, 7), (6, 38)]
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
  | 0 => checkCutEntry Dom4.dm Dom4.roots 5 s ws hint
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
end Dom17

namespace Dom18
def dm : Nat := 0xf0f0f0f0f0f0f0f
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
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
  | 0 => checkCutEntry Dom5.dm Dom5.roots 5 s ws hint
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
end Dom18

namespace Dom19
def dm : Nat := 0x3333333333333333
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(5, 21), (9, 41), (17, 21), (17, 25), (20, 21)]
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
  | 4, 0 => 0x653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom12.dm Dom12.roots 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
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
def dm : Nat := 0x5555555555555555
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(6, 22), (6, 38), (18, 22), (18, 26), (20, 22)]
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
  | 4, 0 => 0xc99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom13.dm Dom13.roots 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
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
def dm : Nat := 0xaaaaaaaaaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 21), (9, 41)]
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
  | 4, 0 => 0x5e605c4a
  | _, _ => 0
def CV : Nat → Nat → Nat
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
end Dom21

namespace Dom22
def dm : Nat := 0xcccccccccccccccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (6, 22), (6, 38)]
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
  | 4, 0 => 0xd4898dc3
  | _, _ => 0
def CV : Nat → Nat → Nat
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
end Dom22

namespace Dom23
def dm : Nat := 0xf0f0f0f0f0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(37, 39), (20, 21), (6, 22), (28, 30), (44, 45), (6, 38), (13, 29), (13, 45), (6, 7), (37, 45), (37, 53), (13, 15), (37, 38)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 6
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x1e70901d
  | 5, 0 => (fromLimbs [692237909445853364, 11617283931085932423, 17538588833170650571])
  | 4, 0 => 0x97f0784024a1c2c
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x3030303030303030, 0x1edb, 0x6d2)
  | 1 => (0x5050505050505050, 0x13e, 0x102c)
  | 2 => (0x8080808080808080, 0x0, 0x901)
  | 3 => (0xa0a0a0a0a0a0a0a0, 0x1ec1, 0xfd3)
  | 4 => (0xc0c0c0c0c0c0c0c0, 0x124, 0x192d)
  | 5 => (0xe0e0e0e0e0e0e0e0, 0x1fe5, 0x1fff)
  | 6 => (0xf000f000f000f000, 0x8d8, 0xad8)
  | 7 => (0xf0f00000f0f00000, 0xa, 0x44e)
  | 8 => (0xf0f08080f0f08080, 0xa, 0xd4f)
  | 9 => (0xf0f0f0f000000000, 0x1611, 0x16b1)
  | 10 => (0xf0f0f0f080808080, 0x1611, 0x1fb1)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,6,7,9]
  | 5, 0 => [1,4,6,7,9]
  | 5, 1 => [3,4,5,6,7,9]
  | 5, 2 => [1,3,4,6,7,9]
  | 5, 3 => [2,3,4,6,7,9]
  | 5, 4 => [0,3,4,6,7,9]
  | 5, 5 => [0,3,6,7,9]
  | 4, 0 => [3,4,6,8,9]
  | 4, 1 => [3,4,6,7,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 11 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 11)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 11 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [2193411473197247529, 9405120193846402698, 17717443400412250723, 4259591302])
  | 5, 0 => (fromLimbs [784834724250573328, 1426636643906219269, 2193411473213045185, 3777062608156930178, 4325272818061527945, 6601968873999334900, 7260855911585110807, 8839028454929729706, 10134192842895683032, 10465059849174430882, 10618522041468670837, 11042301430954071948, 12718418719322786303, 14745499526333853041, 17842442355290233133])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1bb4
  | 5, 0 => 0x5a51684b2619496
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom8.dm Dom8.roots 5 s ws hint
  | 2 => checkCutEntry Dom10.dm Dom10.roots 5 s ws hint
  | 3 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 2 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5x0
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
end Dom23

namespace Dom24
def dm : Nat := 0xff00ff00ff00ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(42, 43), (24, 26), (9, 25), (28, 29), (44, 46), (9, 41), (14, 30), (14, 46), (9, 11), (42, 46), (42, 58), (14, 15), (42, 41)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 6
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd9129671
  | 5, 0 => (fromLimbs [2323804274796882592, 5403942064840059441, 10425301911635225478])
  | 4, 0 => 0xad3dea22a4ead0aa
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x3300330033003300, 0x13e, 0x102c)
  | 1 => (0x5500550055005500, 0x1edb, 0x6d2)
  | 2 => (0x8800880088008800, 0x0, 0x901)
  | 3 => (0xaa00aa00aa00aa00, 0x124, 0x192d)
  | 4 => (0xcc00cc00cc00cc00, 0x1ec1, 0xfd3)
  | 5 => (0xee00ee00ee00ee00, 0x1fe5, 0x1fff)
  | 6 => (0xf000f000f000f000, 0x8d8, 0xad8)
  | 7 => (0xff000000ff000000, 0xa, 0x44e)
  | 8 => (0xff008800ff008800, 0xa, 0xd4f)
  | 9 => (0xff00ff0000000000, 0x1611, 0x16b1)
  | 10 => (0xff00ff0088008800, 0x1611, 0x1fb1)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,6,7,9]
  | 5, 0 => [1,4,6,7,9]
  | 5, 1 => [1,3,4,6,7,9]
  | 5, 2 => [0,3,6,7,9]
  | 5, 3 => [3,4,5,6,7,9]
  | 5, 4 => [2,3,4,6,7,9]
  | 5, 5 => [0,3,4,6,7,9]
  | 4, 0 => [3,4,6,8,9]
  | 4, 1 => [3,4,6,7,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 11 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 11)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 11 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [9038905305962616334, 10832785499910578405, 12719017721194462674, 3641874033])
  | 5, 0 => (fromLimbs [1127218994603284903, 1624065458659295468, 2201253022618968427, 5152146355830343242, 5442785976950271351, 5620096361721324240, 6794929746057889939, 7806721180898493624, 7977591202267101485, 8271158221363999685, 11732864427039676405, 13650845420554703562, 14874955042021042927, 16899081169475376753, 17635897343639478729])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1b6c
  | 5, 0 => 0x69b152588609a55
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | 1 => checkCutEntry Dom9.dm Dom9.roots 5 s ws hint
  | 2 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 3 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | _ => false
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 2 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5x0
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
end Dom24

namespace Dom25
def dm : Nat := 0xffffffff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(51, 38), (44, 45), (51, 41), (44, 46), (37, 53), (52, 54), (42, 46), (50, 58), (42, 43), (49, 53), (52, 53), (37, 45), (56, 58), (37, 39), (56, 41), (42, 58), (37, 38), (37, 41), (51, 53), (51, 58), (52, 38)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 4 => 25
  | 5 => 31
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [1188408745012413929, 2798579039779117093, 3850852336696747608, 5114867023444135503, 6591963919641552312, 7939057344048084539, 10161479135288008532, 10571224633250305881, 13400344399452115120, 16366494534147242543, 17036489186502188441, 17293554558555781540, 4253351167])
  | 5, 0 => (fromLimbs [72046555982347270, 830870039191824397, 1530119208073072088, 3296231634625145352, 4028707529487163060, 4972641375999279786, 7204250106515583570, 8766897730509970459, 10393396717809779544, 12040075368051574767, 12566988518985780284, 12939924244543126323, 13706699073719101957, 14262502992095160800, 16836580238366777114, 3963341365])
  | 6, 0 => 0xbe37fa2f
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffff00000000, 0x3a95a, 0x13694f)
  | 1 => (0xff00ff00000000, 0x1f2eb5, 0x152631)
  | 2 => (0xf0f0f0f00000000, 0xcd3c5, 0xad184)
  | 3 => (0x3333333300000000, 0x137e3a, 0x64e16)
  | 4 => (0x5555555500000000, 0x10d5ea, 0x1990e9)
  | 5 => (0x8888888800000000, 0xc0005, 0x2100)
  | 6 => (0xa0a0a0a000000000, 0x32810, 0x42e12)
  | 7 => (0xaa00aa0000000000, 0x0, 0x24906)
  | 8 => (0xaaa0aaa000000000, 0x32810, 0x66f16)
  | 9 => (0xaaaa000000000000, 0xc0205, 0x40610)
  | 10 => (0xaaaaaa0000000000, 0xc0205, 0x64f16)
  | 11 => (0xaaaaaaaa00000000, 0xf2a15, 0x66f16)
  | 12 => (0xc0c0c0c000000000, 0x0, 0x112069)
  | 13 => (0xcc00cc0000000000, 0x8140, 0x891c8)
  | 14 => (0xccc0ccc000000000, 0x8140, 0x19b1e9)
  | 15 => (0xcccc000000000000, 0xc0085, 0x890a0)
  | 16 => (0xccccc0c000000000, 0xc0085, 0x19b0e9)
  | 17 => (0xcccccccc00000000, 0xc81c5, 0x19b1e9)
  | 18 => (0xe0e0e0e000000000, 0x32810, 0x152e7b)
  | 19 => (0xeaeaeaea00000000, 0xf2a15, 0x176f7f)
  | 20 => (0xee00ee0000000000, 0x8140, 0xad9ce)
  | 21 => (0xeecceecc00000000, 0xc81c5, 0x1bf9ef)
  | 22 => (0xeeee000000000000, 0xc0285, 0xc96b0)
  | 23 => (0xeeeeaaaa00000000, 0xf2a95, 0xeffb6)
  | 24 => (0xeeeecccc00000000, 0xc83c5, 0x1db7f9)
  | 25 => (0xeeeeeeee00000000, 0xfabd5, 0x1fffff)
  | 26 => (0xf000f00000000000, 0xa, 0x84a)
  | 27 => (0xf0f0000000000000, 0x100420, 0x40630)
  | 28 => (0xf0f0c0c000000000, 0x100420, 0x152679)
  | 29 => (0xf0f0f0f000000000, 0x132c3a, 0x152e7b)
  | 30 => (0xfaf0faf000000000, 0x132c3a, 0x176f7f)
  | 31 => (0xfafafafa00000000, 0x1f2e3f, 0x176f7f)
  | 32 => (0xfcfc000000000000, 0x1c04a5, 0xc96b0)
  | 33 => (0xfcfcfcfc00000000, 0x1fadff, 0x1dbffb)
  | 34 => (0xff00000000000000, 0x5000, 0x89080)
  | 35 => (0xff00aa0000000000, 0x5000, 0xad986)
  | 36 => (0xff00ff0000000000, 0xd14a, 0xad9ce)
  | 37 => (0xffaa000000000000, 0xc5205, 0xc9690)
  | 38 => (0xffaaffaa00000000, 0xffb5f, 0xeffde)
  | 39 => (0xffc0ffc000000000, 0xd14a, 0x1bf9ef)
  | 40 => (0xffccffcc00000000, 0xcd1cf, 0x1bf9ef)
  | 41 => (0xfff0000000000000, 0x105420, 0xc96b0)
  | 42 => (0xfff0f0f000000000, 0x137c3a, 0x1dbefb)
  | 43 => (0xfff0ff0000000000, 0x10d56a, 0xedffe)
  | 44 => (0xfff0fff000000000, 0x13fd7a, 0x1fffff)
  | 45 => (0xffff000000000000, 0x1c56a5, 0xc96b0)
  | 46 => (0xffff888800000000, 0x1c56a5, 0xcb7b0)
  | 47 => (0xffffaa0000000000, 0x1c56a5, 0xedfb6)
  | 48 => (0xffffaaaa00000000, 0x1f7eb5, 0xeffb6)
  | 49 => (0xffffc0c000000000, 0x1c56a5, 0x1db6f9)
  | 50 => (0xffffcccc00000000, 0x1cd7e5, 0x1db7f9)
  | 51 => (0xfffff00000000000, 0x1c56af, 0xc9efa)
  | 52 => (0xfffff0f000000000, 0x1f7ebf, 0x1dbefb)
  | 53 => (0xffffff0000000000, 0x1cd7ef, 0xedffe)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 4, 0 => [8,17,29,36,45]
  | 4, 1 => [11,17,29,36,41]
  | 4, 2 => [11,17,36,42,45]
  | 4, 3 => [10,17,29,36,45]
  | 4, 4 => [11,17,29,36,51]
  | 4, 5 => [11,17,20,29,45]
  | 4, 6 => [11,17,29,36,47]
  | 4, 7 => [11,17,29,39,45]
  | 4, 8 => [11,17,29,36,37]
  | 4, 9 => [11,16,29,36,45]
  | 4, 10 => [11,17,29,36,49]
  | 4, 11 => [11,17,29,35,45]
  | 4, 12 => [11,24,29,36,45]
  | 4, 13 => [17,23,29,36,45]
  | 4, 14 => [11,17,28,36,45]
  | 4, 15 => [11,14,29,36,45]
  | 4, 16 => [17,19,29,36,45]
  | 4, 17 => [11,17,18,36,45]
  | 4, 18 => [11,17,29,36,45]
  | 4, 19 => [11,17,22,29,36]
  | 4, 20 => [11,17,30,36,45]
  | 4, 21 => [11,17,29,32,36]
  | 4, 22 => [11,17,29,43,45]
  | 4, 23 => [11,21,29,36,45]
  | 4, 24 => [11,17,29,36,46]
  | 5, 0 => [2,11,17,36,45]
  | 5, 1 => [11,17,29,36,40,45]
  | 5, 2 => [6,11,17,29,36,45]
  | 5, 3 => [3,11,17,29,36,45]
  | 5, 4 => [9,11,17,29,36,45]
  | 5, 5 => [11,15,17,29,36,45]
  | 5, 6 => [11,17,29,34,36,45]
  | 5, 7 => [7,11,17,29,36,45]
  | 5, 8 => [11,12,17,29,36,45]
  | 5, 9 => [11,17,29,36,45,48]
  | 5, 10 => [11,17,29,31,36,45]
  | 5, 11 => [11,17,29,36,44,45]
  | 5, 12 => [11,13,17,29,36,45]
  | 5, 13 => [0,11,17,29,36,45]
  | 5, 14 => [5,11,17,29,36,45]
  | 5, 15 => [11,17,29,36,45,52]
  | 5, 16 => [1,11,17,29,45]
  | 5, 17 => [11,17,27,29,36,45]
  | 5, 18 => [2,11,17,29,36,45]
  | 5, 19 => [11,17,29,36,38,45]
  | 5, 20 => [4,11,17,29,36,45]
  | 5, 21 => [11,17,29,36,45,50]
  | 5, 22 => [11,17,29,36,45,53]
  | 5, 23 => [11,17,26,29,36,45]
  | 5, 24 => [0,11,17,29,36]
  | 5, 25 => [11,17,29,36,45]
  | 5, 26 => [11,17,25,29,36,45]
  | 5, 27 => [4,17,29,36,45]
  | 5, 28 => [3,11,29,36,45]
  | 5, 29 => [11,17,29,33,36,45]
  | 5, 30 => [1,11,17,29,36,45]
  | 6, 0 => [11,17,29,36,45]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 54 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 54)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 54 0 = true := by decide +kernel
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
private theorem z4x24 : ∀ i, 24 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := (range_split (range_split z4x0 z4x6) (range_split z4x12 (range_split z4x18 z4x24)))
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
private theorem z5x18 : ∀ i, 18 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x24 : ∀ i, 24 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x30 : ∀ i, 30 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 30 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split (range_split z5x0 (range_split z5x6 z5x12)) (range_split z5x18 (range_split z5x24 z5x30)))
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
end Dom25

namespace Dom26
def dm : Nat := 0xffffffffffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213015890172348544
def pairs : List (Nat × Nat) := [(20, 22), (24, 25), (51, 55), (51, 59), (6, 22), (9, 11), (9, 41), (6, 7), (34, 38), (17, 25), (6, 38), (37, 53), (17, 21), (52, 53), (37, 45), (60, 38), (42, 43), (9, 25), (37, 39), (18, 26), (60, 41), (56, 58), (51, 7), (35, 11), (42, 58), (35, 38), (60, 21), (60, 26), (13, 21), (18, 22), (44, 45), (13, 7), (44, 46), (14, 7), (14, 26), (19, 21), (3, 11), (13, 45), (42, 46), (51, 41), (3, 7), (19, 26), (42, 11), (14, 46), (13, 41), (37, 7), (37, 21), (37, 38), (52, 38), (56, 41), (13, 29), (49, 53), (50, 58), (1, 7), (1, 11), (2, 7), (2, 11), (4, 7), (4, 21), (4, 22), (4, 38), (5, 53), (6, 39), (13, 11), (13, 25), (14, 11), (14, 22), (14, 38), (19, 11), (37, 41), (42, 26), (42, 41), (52, 21), (56, 26)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 8 => 29
  | 7 => 241
  | 6 => 147
  | 9 => 1
  | 5 => 7
  | 4 => 2
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 8, 0 => (fromLimbs [1703633481671556125, 1831037325708560401, 4490649833428382944, 4939138457889065264, 5634289136869289718, 7158051647458418679, 9440305502397419209, 10680028803506989814, 12698774771347851157, 13422874479366362378, 14140106998316351858, 14341947925633617872, 17154990868671399583, 17966344843249994209, 4271315634])
  | 7, 0 => (fromLimbs [331492589602762446, 576785628047609608, 786746839503940149, 987312221608308009, 1192537604581672883, 1382422575563753126, 1460386810519910562, 1526785729328471015, 1610296721258796710, 1711411929450422847, 1823121894242666174, 1851364723021915839, 1938047801704458589, 2322166183248308259, 2473082907371244768, 2606023840395080592, 2950501439001188622, 3185086672994390088, 3239316987398524928, 3396198428894404945, 3500036753747610780, 3800355165086979397, 3857714629443699226, 4042035083730374505, 4087294233634494056, 4369790751195548558, 4414433324186015607, 4490523707845695981, 4518766536622734907, 4535908983764555708, 4874247570877449387, 4939138457970659362])
  | 7, 1 => (fromLimbs [5101905821453903944, 5170294448299363762, 5499072111777298153, 5559840130943153961, 5657236189503026409, 5700560581196594099, 5714624967008782352, 6196325804394116838, 6394263899197432648, 6660493146508561077, 6923145699672382135, 7109107896633295287, 7258424260098015838, 7415784749376867297, 7426592270101528261, 7466469795905580288, 7526678374058566134, 7698132214394438926, 7832979357000037487, 7990893665154993372, 8206679067046531142, 8468142184852302649, 8521938578708838151, 8551156665710520262, 8727993603305090460, 8898144951911104613, 9067925236791961369, 9341305368420899325, 9582758207862038165, 9628017357775386487, 10031246831931066815, 10091305060506696844])
  | 7, 2 => (fromLimbs [10231414053430644593, 10306857915685055670, 10568036513395039875, 10615852109440569225, 10766682723723235764, 10811941873631803419, 10969068287182168008, 11057045564091625431, 11110849388221210315, 11190459098153956001, 11234944363669390616, 11287918133826506765, 11379361797218456280, 11638947722221909082, 11864581862083256095, 11956812745769378769, 12096238074405435591, 12176666941975227236, 12221926091875642765, 12280096325785178018, 12535256256982840312, 12625155566083240616, 12731799260475628639, 12974259729240950861, 13154000502885083320, 13209146353982756106, 13367061499645870281, 13422874479414706733, 13808917160869721269, 13844389424707064041, 14084233455266460863, 14487462929448574693])
  | 7, 3 => (fromLimbs [14532413876834430174, 14661684403824490835, 14844068755571660749, 15040960729426884323, 15153140507834667866, 15274403549356280356, 15677633023557122298, 15772137177584975924, 15993967582729400631, 16275757848704826113, 16445006231974747101, 16657432368126841010, 16762963674604000555, 16887660881782235076, 17000326747381590927, 17156664557702624530, 17234883316723420630, 17400155887382592804, 17605153181818392345, 17936751354671229920, 18095306566424915783, 18135426401431255345, 18299429998239888217, 18377562832125228142, 4289984115])
  | 6, 0 => (fromLimbs [354711015357017092, 722678498828698197, 820992619527474359, 1261789549924580096, 1434547960821376810, 1597826468392879878, 1758231007169213215, 1770336402576808570, 1873551433144944830, 2007967017448652835, 2210320587692187460, 2820647251773681125, 3005660029004596853, 3051422003624230550, 3278247335447247565, 3454274779139015486, 3645691043388623401, 3771382831838279175, 3873095117795635497, 4299768185640898907, 4437738216177205658, 4737529149672691401, 5217874611342466542, 5318217747690632528, 5580687446899734938, 5633690195240009570, 5966969048865075159, 6333133835805550582, 6603110437831163900, 6740391688717711852, 6823860289320607062, 7119639504309302968])
  | 6, 1 => (fromLimbs [7384647619438604951, 7421985114514836333, 7581393740562881142, 7922821409857957637, 8279378853152224352, 8546383153128042628, 8751380447570731957, 9401010391695425300, 9642690310374738897, 9978461340312771565, 10038621299431839029, 10164486699033003132, 10474902797506367177, 10491625789601574716, 10768004439731087552, 11415967111916464008, 11486372273207516240, 11715826533082423883, 11994919125798512980, 12319703401804150994, 12572370074403665542, 12807750439926901043, 13102303179819953969, 13740769408677062902, 13820101977344832905, 13926130585168706188, 14083495051586285116, 14191012917869948054, 14434677437790524977, 14685088217471675614, 14928004446737911777, 15130092313177779261])
  | 6, 2 => (fromLimbs [15183413434518592298, 15682931750410851610, 16267372646635394824, 16941024235457052253, 17268775315959903169, 17489582591162288395, 17674127393104309577, 17850815248109780050, 18299429998149107799, 4290576046])
  | 9, 0 => 0x69904ec9
  | 5, 0 => (fromLimbs [5995574775645766616, 8918027411686405290, 13456996448164502595, 3342649740])
  | 4, 0 => 0xe6b72303bd10dfc2
  | 3, 0 => 0x50937347
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffffffff, 0x1fffe41b3eb00a16f3, 0x3578fe4671ebcca12b3)
  | 1 => (0xff0000ffff, 0x2fffe4f93692864df0, 0x1ad3e1a51282c485a0)
  | 2 => (0xf0f0000ffff, 0xcfffe41d76938305f0, 0xb283e2359280d100e0)
  | 3 => (0x333300003333, 0x21be64f021d0064860, 0xa0000210a040104040)
  | 4 => (0x33330000ffff, 0x2fffe4f937d0064cf0, 0xb283e235b2c0d040e0)
  | 5 => (0x33ff000033ff, 0x21ffe4f131d2864df0, 0xa852a3b1a2c254c5c0)
  | 6 => (0x3f3f00003f3f, 0xe1bfe4f571d3874960, 0xb2814214b040914060)
  | 7 => (0x555500005555, 0xce5f800c4741010590, 0x81001884102008500)
  | 8 => (0x55550000ffff, 0xcfffe41d77d10305f0, 0x1a93e1ad5382c085a0)
  | 9 => (0x55ff000055ff, 0xee7fe0ed5743854d90, 0x852a1a94382448580)
  | 10 => (0x5f5f00005f5f, 0xce5fe00d57438305f0, 0xba91439cd102918560)
  | 11 => (0x777700000000, 0xe00000e44141054900, 0xa8100398e14210c540)
  | 12 => (0x777700007777, 0xefffe4fc67d1074df0, 0xa8100398e14210c540)
  | 13 => (0xaaaa0000aaaa, 0x21a064f13092864860, 0xb2c3e235b2c0d540e0)
  | 14 => (0xcccc0000cccc, 0xce41800d5603810590, 0x1ad3e1ad5382c585a0)
  | 15 => (0xeeee0000eeee, 0xefe1e4fd7693874df0, 0xbad3e3bdf3c2d5c5e0)
  | 16 => (0xffff00000000, 0xe00000e44143854900, 0xa8500398e14215c540)
  | 17 => (0xffff0000ffff, 0xefffe4fd77d3874df0, 0xbad3e3bdf3c2d5c5e0)
  | 18 => (0xff00ff00ff00ff, 0x1307ff9e39822cc7f9d, 0x10c7ea9e10ab644bd95)
  | 19 => (0xf0f0f0f0f0f0f0f, 0x2d001fa07d823eb136e, 0x2f38152169409bb026a)
  | 20 => (0x1111111111111111, 0x3001e0300014c30a003, 0x0)
  | 21 => (0x1111333311113333, 0x321be67f021dc36e863, 0xa0000210a040104040)
  | 22 => (0x1111555511115555, 0x3ce5f830c474d31a593, 0x81001884102008500)
  | 23 => (0x2222222222222222, 0x21a06cf02090065a60, 0x1a1240e50a854127a42)
  | 24 => (0x3030303030303030, 0x121be05f021dc14e801, 0x100240c402854007800)
  | 25 => (0x3300330033003300, 0x20180061021dc328062, 0xa1000610a040124242)
  | 26 => (0x3333000033330000, 0x300000b00000c30b203, 0x101240c400814023a02)
  | 27 => (0x3333333300000000, 0x320000be0014c34e800, 0xa0200a10a040106840)
  | 28 => (0x3333333333333333, 0x321be6ff021dc36fa63, 0x1a1240e50a854127a42)
  | 29 => (0x4444444444444444, 0xce41900c4621090590, 0x24c18118a452b288511)
  | 30 => (0x5050505050505050, 0x10e5e0108074c10a491, 0xc1801884122008511)
  | 31 => (0x5500550055005500, 0x2ce00020c474d318002, 0x24000100a4509280000)
  | 32 => (0x5555000055550000, 0x300001300002c38a003, 0x2440810020429280011)
  | 33 => (0x5555555500000000, 0x3c0001304414d31a100, 0x81011884103208500)
  | 34 => (0x5555555555555555, 0x3ce5f930c476d39a593, 0x24c18118a452b288511)
  | 35 => (0x7777777777770000, 0x3e0001be4416d3dfb03, 0x3ed3c1fdaed7f3aff53)
  | 36 => (0x7777777777777777, 0x3effffffc67fd3ffff3, 0x3ed3c1fdaed7f3aff53)
  | 37 => (0x8888888888888888, 0x100000039802c0000c, 0x12c3e0251280c500ac)
  | 38 => (0x8888ffff88888888, 0xf00000e7d943c5490c, 0xbad3e3bdf3c2d5c5ec)
  | 39 => (0xa0a0a0a0a0a0a0a0, 0x21a004f02090044800, 0x10066ac612ad4447884)
  | 40 => (0xaa00aa00aa00aa00, 0x18004102090020060, 0xb3814614b04093426a)
  | 41 => (0xaaaa0000aaaa0000, 0x10000802880040120c, 0x101240c400814023a0e)
  | 42 => (0xaaaa8888aaaa8888, 0x100008039802c0120c, 0x113e7ec651a94c73aae)
  | 43 => (0xaaaaaaaa00000000, 0x200008e08002c4480c, 0xa0600a10a04015684c)
  | 44 => (0xaaaaaaaaaaaaaaaa, 0x31a06cf3b892c65a6c, 0x1b3e7ee75bad4d77aee)
  | 45 => (0xbbbb3333bbbb3333, 0x331be6ff2a9dc76fa6f, 0x1a1240e50a854127a4e)
  | 46 => (0xbbbbbbbbbbbbbbbb, 0x331be6ff3b9def6fa6f, 0x1b3e7ee75bad4d77aee)
  | 47 => (0xc0c0c0c0c0c0c0c0, 0xe4000080600000490, 0xc5aa1a943a2448595)
  | 48 => (0xcc00cc00cc00cc00, 0xce00000c4601010000, 0x25281500e5509a90028)
  | 49 => (0xcccc0000cccc0000, 0x10001002882048000c, 0x244081002042928001d)
  | 50 => (0xcccc8888cccc8888, 0x100010039822c8000c, 0x256cbf02716a9ed00bd)
  | 51 => (0xcccccccc00000000, 0xc0001004c003c1010c, 0x8501188410325850c)
  | 52 => (0xcccccccccccccccc, 0xde41900fde23c9059c, 0x25edbf1af57abed85bd)
  | 53 => (0xdddd5555dddd5555, 0x3de5f930ecf6d79a59f, 0x24c18118a452b28851d)
  | 54 => (0xdddddddddddddddd, 0x3de5f930fdf6ff9a59f, 0x25edbf1af57abed85bd)
  | 55 => (0xe0e0c0c0e0e0c0c0, 0xe4000080600000490, 0x10c7eade94bb644bd95)
  | 56 => (0xe0e0e0e0e0e0e0e0, 0x2fe004f82690044c90, 0x10c7eade96bf644fd95)
  | 57 => (0xeaeaeaeaeaeaeaea, 0x3fe06cfbbe92c65efc, 0x1bfffeffdfbf6d7ffff)
  | 58 => (0xecececececececec, 0xffe194fffeb3cd4d9c, 0x35efffdef7fffedfdbd)
  | 59 => (0xee00aa00ee00aa00, 0x18004102090020060, 0x2f3815616b449bb426a)
  | 60 => (0xee00ee00ee00ee00, 0xcf80041c6691030060, 0x2f381561ef549bb426a)
  | 61 => (0xeeaaeeaaeeaaeeaa, 0xffa06cfffe93c75a6c, 0x3f3e7fe7fffddff7aee)
  | 62 => (0xeecceecceecceecc, 0xdfc1941ffeb3cb05fc, 0x2ffdbf7bff7ebffc7ff)
  | 63 => (0xeeee0000eeee0000, 0x10001802882048120c, 0x3452c1c420c3d2a3a1f)
  | 64 => (0xeeeeaaaa00000000, 0x200018e08002c4480c, 0xa0601a10a04135684c)
  | 65 => (0xeeeeaaaacccc0000, 0x300018e28822cc480c, 0x2e4681a12a4693d685d)
  | 66 => (0xeeeeaaaaeeeeaaaa, 0x31a07cf3b8b2ce5a6c, 0x3f7effe77befdff7aff)
  | 67 => (0xeeeecccc00000000, 0xc0001804c003c1010c, 0x8701988410325ad0c)
  | 68 => (0xeeeeccccaaaa0000, 0xd0001806c803c1130c, 0x109741dc8491727bf0e)
  | 69 => (0xeeeecccceeeecccc, 0xde41980fde23c9179c, 0x35ffffdef5fbfefbfbf)
  | 70 => (0xeeeeeeee00000000, 0xe00018e4c003c5490c, 0xa8701b98e14335ed4c)
  | 71 => (0xeeeeeeeeaaaaaaaa, 0xf1a07cf7f893c75b6c, 0x1bbf7fffdfbd7f7ffee)
  | 72 => (0xeeeeeeeecccccccc, 0xfe4198efde23cd4d9c, 0x2fefbfbbff7ebfdedfd)
  | 73 => (0xeeeeeeeeeeee0000, 0xf00018e6c823cd5b0c, 0x3ed7c1fdaed7f3fff5f)
  | 74 => (0xeeeeeeeeeeeeeeee, 0xffe1fcfffeb3cf5ffc, 0x3ffffffffffffffffff)
  | 75 => (0xf000f000f000f000, 0xf80041827dc108000, 0x4086140004000)
  | 76 => (0xf0f00000f0f00000, 0x100000100000c10a001, 0x1042c0c400834003815)
  | 77 => (0xf0f08080f0f08080, 0x100000100000c10a001, 0x1046eac610ab4443895)
  | 78 => (0xf0f0a0a0f0f0a0a0, 0x121a005f0209c14e801, 0x1046eac612af4447895)
  | 79 => (0xf0f0c0c0f0f0c0c0, 0x10e400108060c10a491, 0x10c7eade94bb644bd95)
  | 80 => (0xf0f0f0f000000000, 0x1200001e0014c14e800, 0x8700988614204ed04)
  | 81 => (0xf0f0f0f0f0f0f0f0, 0x12ffe05f827dc14ec91, 0x10c7eade96bf644fd95)
  | 82 => (0xf8f88888f8f88888, 0x110000103980ed0a00d, 0x116efec651ab4c538bd)
  | 83 => (0xf8f8f8f888888888, 0x1300001e3994ed4e80c, 0x1af3e9ad73c2c5edac)
  | 84 => (0xfafaaaaafafaaaaa, 0x131a06df3b89ed6fa6d, 0x1b7efee75baf4d77aff)
  | 85 => (0xfafafafaaaaaaaaa, 0x131a06df3b9ded6fa6c, 0x1bbf7effdfbd6d7ffee)
  | 86 => (0xfcfcccccfcfccccc, 0x1de41910fde2fd9a59d, 0x35efffdef5fbfedbdbd)
  | 87 => (0xfcfcfcfccccccccc, 0x1fe4191efdf6fdded9c, 0x25efbf9af77ebededbd)
  | 88 => (0xff000000ff000000, 0x200000200000c308002, 0x24100140204092a020a)
  | 89 => (0xff008800ff008800, 0x200000200000c308002, 0x2538154061409ab022a)
  | 90 => (0xff00aa00ff00aa00, 0x201800610209c328062, 0x2f3815616b449bb426a)
  | 91 => (0xff00cc00ff00cc00, 0x2ce00020c460d318002, 0x25381540e5509ab022a)
  | 92 => (0xff00ff0000000000, 0x2c0000204414d318000, 0xa0001218e141314048)
  | 93 => (0xff00ff00ff00ff00, 0x2cf80061c67dd338062, 0x2f381561ef549bb426a)
  | 94 => (0xff888888ff888888, 0x210000203980ef0800e, 0x253c3f4271689ef02ae)
  | 95 => (0xff88ff8888888888, 0x2d0000207d94ff1800c, 0xb2c3f23df3c1f540ec)
  | 96 => (0xffaaaaaaffaaaaaa, 0x231a06ef3b89ef6da6e, 0x3f3e7fe77beddff7aee)
  | 97 => (0xffaaffaaaaaaaaaa, 0x2f1a06ef7f9dff7da6c, 0x1b3e7fe7dfbd5f77aee)
  | 98 => (0xffccccccffcccccc, 0x2de41920fde2ff9859e, 0x25fdbf5af57abef87bf)
  | 99 => (0xffccffcccccccccc, 0x2de41920fdf6ff9859c, 0x2fedbf3bff7ebfdc5fd)
  | 100 => (0xfff0eac0fff0eac0, 0x30fc00718269c32a4f3, 0x3ffffffffffffffffff)
  | 101 => (0xfff0faf0fff0faf0, 0x32ffe07f827dc36ecf3, 0x3ffffffffffffffffff)
  | 102 => (0xfff0ffc0fff0ffc0, 0x3cfc0071c67dd33a4f3, 0x3ffffffffffffffffff)
  | 103 => (0xffff000000000000, 0x300001b00800c70a00c, 0x201800000120280c)
  | 104 => (0xffff0000ffff0000, 0x310001b02882c78b20f, 0x3452c1c420c3d2a3a1f)
  | 105 => (0xffff0000ffffffff, 0x31fffff1bbebc7ab6ff, 0x357affc671ebdea3abf)
  | 106 => (0xffff1111ffff1111, 0x3101e1b02896c78b20f, 0x3452c1c420c3d2a3a1f)
  | 107 => (0xffff3333ffff3333, 0x331be7ff2a9fc7efa6f, 0x3e52c1e52ac7d3a7a5f)
  | 108 => (0xffff5555ffff5555, 0x3de5f9b0ecf6d79b79f, 0x34d3c1dca4d3f2abf1f)
  | 109 => (0xffff888800000000, 0x300001b00800ef0a00c, 0x601800000125280c)
  | 110 => (0xffff888888888888, 0x310001b03980ef0a00c, 0x12e3f8251281e528ac)
  | 111 => (0xffff8888ffff8888, 0x310001b03982ef8b20f, 0x357effc671ebdef3abf)
  | 112 => (0xffffa0a0ffffa0a0, 0x331a01ff2a8bc7cfa0f, 0x3456ebc632efd6e7a9f)
  | 113 => (0xffffaa00ffffaa00, 0x311801f12a8bc7ab26f, 0x3f7ad5e56bc7dbb7a7f)
  | 114 => (0xffffaaaa00000000, 0x320001be0800ef4e80c, 0xa0601a10a04135684c)
  | 115 => (0xffffaaaaaaaaaaaa, 0x331a07ff3b89ef6fa6c, 0x1b3e7fe75bad5f77aee)
  | 116 => (0xffffaaaaffff0000, 0x330001be2882efcfa0f, 0x3e56c1e52ac7d3f7a5f)
  | 117 => (0xffffaaaaffffaaaa, 0x331a07ff3b8befefa6f, 0x3f7effe77befdff7aff)
  | 118 => (0xffffc0c0ffffc0c0, 0x31e401b0a8e2c78b69f, 0x34d7ebdeb4fbf6ebf9f)
  | 119 => (0xffffcc00ffffcc00, 0x3de001b0ece2d79b20f, 0x357ad5c4e5d3dab3a3f)
  | 120 => (0xffffcccc00000000, 0x3c0001b04c00ff1a10c, 0x8701988410325ad0c)
  | 121 => (0xffffcccccccccccc, 0x3de419b0fde2ff9a59c, 0x25efbf9af57abedadbd)
  | 122 => (0xffffccccffff0000, 0x3d0001b06c82ff9b30f, 0x34d7c1dca4d3f2fbf1f)
  | 123 => (0xffffccccffffcccc, 0x3de419b0fde2ff9b79f, 0x35ffffdef5fbfefbfbf)
  | 124 => (0xffffeeeeffff0000, 0x3f0001be6c82ffdfb0f, 0x3ed7c1fdaed7f3fff5f)
  | 125 => (0xffffeeeeffffeeee, 0x3ffe1fffffebfffffff, 0x3ffffffffffffffffff)
  | 126 => (0xfffff0f0ffff0000, 0x330001be2896c7cfa0f, 0x34d7c1dca6d7f2eff1f)
  | 127 => (0xffffff00ffff0000, 0x3d0001b06c96d79b20f, 0x3e52c1e5aed7d3b7a5f)
  | 128 => (0xffffffff00000000, 0x3e0001be4c14ff5e90c, 0xa8701b98e14335ed4c)
  | 129 => (0xffffffff88888888, 0x3f0001be7d94ff5e90c, 0xbaf3fbbdf3c3f5edec)
  | 130 => (0xffffffffffff0000, 0x3f0001be6c96ffdfb0f, 0x3ed7c1fdaed7f3fff5f)
  | 131 => (0xffffffffffff8888, 0x3f0001be7d96ffdfb0f, 0x3ffffffffffffffffff)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 8, 0 => [17,44,52,81,93,104,128]
  | 8, 1 => [44,52,81,88,93,104,128]
  | 8, 2 => [44,52,81,93,103,104,128]
  | 8, 3 => [34,44,52,81,93,104,128]
  | 8, 4 => [44,52,81,93,104,117,128]
  | 8, 5 => [34,52,81,93,104,128]
  | 8, 6 => [44,52,81,93,104,123,128]
  | 8, 7 => [37,44,52,81,93,104,128]
  | 8, 8 => [44,47,52,81,93,104,128]
  | 8, 9 => [43,44,52,81,93,104,128]
  | 8, 10 => [28,44,52,81,93,104,128]
  | 8, 11 => [44,52,81,93,104,130]
  | 8, 12 => [44,52,81,93,104,128]
  | 8, 13 => [40,44,52,81,93,104,128]
  | 8, 14 => [44,52,76,81,93,104,128]
  | 8, 15 => [39,44,52,81,93,104,128]
  | 8, 16 => [44,51,52,81,93,104,128]
  | 8, 17 => [17,44,52,81,93,128]
  | 8, 18 => [28,44,81,93,104,128]
  | 8, 19 => [44,52,74,81,93,104,128]
  | 8, 20 => [44,48,52,81,93,104,128]
  | 8, 21 => [41,44,52,81,93,104,128]
  | 8, 22 => [44,52,75,81,93,104,128]
  | 8, 23 => [44,52,81,92,93,104,128]
  | 8, 24 => [19,44,52,93,104,128]
  | 8, 25 => [0,44,52,81,93,104]
  | 8, 26 => [18,44,52,81,104,128]
  | 8, 27 => [44,49,52,81,93,104,128]
  | 8, 28 => [44,52,80,81,93,104,128]
  | 7, 0 => [17,44,52,74,81,93,128]
  | 7, 1 => [27,28,44,81,93,104,128]
  | 7, 2 => [17,44,48,52,81,93,128]
  | 7, 3 => [28,44,74,81,93,104,128]
  | 7, 4 => [43,44,52,81,93,104,117,128]
  | 7, 5 => [37,44,52,81,93,104,111,128]
  | 7, 6 => [44,52,81,85,93,104,128]
  | 7, 7 => [17,44,52,81,92,93,128]
  | 7, 8 => [28,44,48,81,93,104,128]
  | 7, 9 => [44,52,81,87,93,104,128]
  | 7, 10 => [28,41,44,81,93,104,128]
  | 7, 11 => [34,44,52,81,93,104,130]
  | 7, 12 => [34,52,81,93,104,123,128]
  | 7, 13 => [28,44,75,81,93,104,128]
  | 7, 14 => [28,44,81,92,93,104,128]
  | 7, 15 => [44,52,81,93,104,116,128]
  | 7, 16 => [29,44,52,81,93,104,128]
  | 7, 17 => [44,52,70,81,93,104]
  | 7, 18 => [44,52,74,75,81,93,104,128]
  | 7, 19 => [44,52,74,81,92,93,104,128]
  | 7, 20 => [41,44,52,81,93,117,128]
  | 7, 21 => [34,37,52,81,93,104,128]
  | 7, 22 => [34,44,52,81,93,104,128]
  | 7, 23 => [34,47,52,81,93,104,128]
  | 7, 24 => [44,47,52,81,93,104,123,128]
  | 7, 25 => [17,19,44,52,93,128]
  | 7, 26 => [44,52,81,93,104,117,130]
  | 7, 27 => [44,52,60,81,104,128]
  | 7, 28 => [19,28,44,93,104,128]
  | 7, 29 => [44,52,81,93,104,118,128]
  | 7, 30 => [34,43,52,81,93,104,128]
  | 7, 31 => [44,52,81,93,104,117,128]
  | 7, 32 => [19,44,52,74,93,104,128]
  | 7, 33 => [23,44,52,81,93,104,128]
  | 7, 34 => [33,34,52,81,93,104,128]
  | 7, 35 => [44,52,60,74,81,93,104,128]
  | 7, 36 => [44,52,81,93,99,104,128]
  | 7, 37 => [14,44,52,81,93,104,128]
  | 7, 38 => [44,52,61,81,93,104,128]
  | 7, 39 => [44,52,81,93,104,120,123,128]
  | 7, 40 => [44,52,81,93,104,111,128]
  | 7, 41 => [36,44,52,81,93,104,128]
  | 7, 42 => [44,52,78,81,93,104,117,128]
  | 7, 43 => [0,17,44,52,81,93]
  | 7, 44 => [13,44,52,81,93,104,128]
  | 7, 45 => [44,52,81,93,97,104,128]
  | 7, 46 => [28,34,52,81,93,104,128]
  | 7, 47 => [34,52,81,93,104,130]
  | 7, 48 => [44,52,81,93,104,113,128]
  | 7, 49 => [44,52,81,93,104,123,130]
  | 7, 50 => [0,28,44,81,93,104]
  | 7, 51 => [44,52,56,74,93,104,128]
  | 7, 52 => [17,18,44,52,81,128]
  | 7, 53 => [44,69,81,93,104,128]
  | 7, 54 => [40,44,52,81,93,104,117,128]
  | 7, 55 => [37,44,52,81,93,104,130]
  | 7, 56 => [34,52,81,93,104,128]
  | 7, 57 => [44,47,52,81,93,104,130]
  | 7, 58 => [0,44,52,74,81,93,104]
  | 7, 59 => [44,52,81,93,104,123,128]
  | 7, 60 => [34,52,81,93,104,108,128]
  | 7, 61 => [44,52,81,90,104,128]
  | 7, 62 => [18,28,44,81,104,128]
  | 7, 63 => [37,44,52,81,93,104,128]
  | 7, 64 => [17,44,52,80,81,93,128]
  | 7, 65 => [18,44,52,74,81,104,128]
  | 7, 66 => [28,44,49,81,93,104,128]
  | 7, 67 => [44,52,81,93,104,112,128]
  | 7, 68 => [0,41,44,52,81,93,104]
  | 7, 69 => [28,44,80,81,93,104,128]
  | 7, 70 => [44,52,81,84,93,104,128]
  | 7, 71 => [44,52,81,86,93,104,128]
  | 7, 72 => [17,44,51,52,81,93,104,128]
  | 7, 73 => [44,52,79,93,104,123,128]
  | 7, 74 => [39,44,52,81,93,104,117,128]
  | 7, 75 => [30,34,52,81,93,104,128]
  | 7, 76 => [44,52,71,81,93,104,128]
  | 7, 77 => [44,52,74,80,81,93,104,128]
  | 7, 78 => [44,52,81,93,96,104,128]
  | 7, 79 => [16,17,44,52,81,93,128]
  | 7, 80 => [34,40,52,81,93,104,128]
  | 7, 81 => [0,19,44,52,93,104]
  | 7, 82 => [32,34,52,81,93,104,128]
  | 7, 83 => [28,44,52,81,93,104,130]
  | 7, 84 => [44,52,63,81,93,128]
  | 7, 85 => [17,34,44,52,81,93,128]
  | 7, 86 => [18,19,44,52,104,128]
  | 7, 87 => [28,44,52,81,93,104,128]
  | 7, 88 => [17,28,44,81,93,104,128]
  | 7, 89 => [34,52,76,81,93,104,128]
  | 7, 90 => [28,44,81,88,93,104,128]
  | 7, 91 => [44,52,81,93,104,105]
  | 7, 92 => [44,52,70,74,81,93,104]
  | 7, 93 => [28,44,81,93,103,104,128]
  | 7, 94 => [28,34,44,81,93,104,128]
  | 7, 95 => [24,28,44,81,93,104,128]
  | 7, 96 => [44,52,62,81,93,104,128]
  | 7, 97 => [44,49,52,81,93,123,128]
  | 7, 98 => [34,39,52,81,93,104,128]
  | 7, 99 => [17,44,52,81,93,117,128]
  | 7, 100 => [37,44,52,76,81,93,104,128]
  | 7, 101 => [44,52,81,93,104,108,128]
  | 7, 102 => [3,44,52,81,93,104,128]
  | 7, 103 => [25,28,44,81,93,104,128]
  | 7, 104 => [44,52,60,74,81,104,128]
  | 7, 105 => [28,44,81,93,104,117,128]
  | 7, 106 => [14,17,44,52,81,93,128]
  | 7, 107 => [44,52,81,91,93,104,123,128]
  | 7, 108 => [34,51,52,81,93,104,128]
  | 7, 109 => [44,51,52,81,93,104,123,128]
  | 7, 110 => [34,44,52,75,81,93,104,128]
  | 7, 111 => [23,28,44,81,93,104,128]
  | 7, 112 => [34,44,52,81,92,93,104,128]
  | 7, 113 => [44,52,79,93,104,128]
  | 7, 114 => [0,18,44,52,81,104]
  | 7, 115 => [13,17,44,52,81,93,128]
  | 7, 116 => [40,44,52,81,93,104,130]
  | 7, 117 => [0,44,49,52,81,93,104]
  | 7, 118 => [34,52,54,81,93,104,128]
  | 7, 119 => [44,52,81,92,93,104,117,128]
  | 7, 120 => [19,34,44,52,93,104,128]
  | 7, 121 => [17,34,52,81,93,128]
  | 7, 122 => [31,34,52,81,93,104,128]
  | 7, 123 => [17,44,52,81,93,123,128]
  | 7, 124 => [44,52,81,93,104,119,128]
  | 7, 125 => [17,37,44,52,81,93,128]
  | 7, 126 => [17,44,47,52,81,93,128]
  | 7, 127 => [28,34,81,93,104,128]
  | 7, 128 => [28,44,81,93,104,123,128]
  | 7, 129 => [39,44,52,81,93,104,130]
  | 7, 130 => [19,44,52,93,104,117,128]
  | 7, 131 => [34,52,74,81,93,104,128]
  | 7, 132 => [28,37,44,81,93,104,128]
  | 7, 133 => [28,44,47,81,93,104,128]
  | 7, 134 => [44,52,81,93,117,123,128]
  | 7, 135 => [44,52,58,81,93,104,128]
  | 7, 136 => [17,43,44,52,81,93,128]
  | 7, 137 => [34,48,52,81,93,104,128]
  | 7, 138 => [44,52,81,93,104,115,128]
  | 7, 139 => [44,48,52,81,93,104,123,128]
  | 7, 140 => [44,46,52,81,93,104,128]
  | 7, 141 => [44,50,52,81,93,104,128]
  | 7, 142 => [34,41,52,81,93,104,128]
  | 7, 143 => [44,52,81,93,104,122,128]
  | 7, 144 => [52,74,81,93,104,117,128]
  | 7, 145 => [44,52,57,81,93,104,128]
  | 7, 146 => [0,17,44,52,81,93,104]
  | 7, 147 => [34,52,75,81,93,104,128]
  | 7, 148 => [34,52,81,92,93,104,128]
  | 7, 149 => [28,43,44,81,93,104,128]
  | 7, 150 => [44,52,81,92,93,104,123,128]
  | 7, 151 => [44,52,72,81,93,104,128]
  | 7, 152 => [44,52,81,93,104,114,117,128]
  | 7, 153 => [0,34,44,52,81,93,104]
  | 7, 154 => [44,52,81,93,104,127,128]
  | 7, 155 => [37,44,52,75,81,93,104,128]
  | 7, 156 => [37,44,52,81,92,93,104,128]
  | 7, 157 => [37,44,52,81,93,111,128]
  | 7, 158 => [44,52,56,74,81,93,104,128]
  | 7, 159 => [18,34,44,52,81,104,128]
  | 7, 160 => [20,44,52,81,93,104,128]
  | 7, 161 => [26,28,44,81,93,104,128]
  | 7, 162 => [0,44,52,81,93,104,117]
  | 7, 163 => [19,34,52,93,104,128]
  | 7, 164 => [17,28,44,52,81,93,128]
  | 7, 165 => [19,44,52,93,104,123,128]
  | 7, 166 => [17,44,52,81,93,130]
  | 7, 167 => [44,52,54,81,93,104,128]
  | 7, 168 => [44,52,81,93,104,107,128]
  | 7, 169 => [44,52,63,74,81,93,128]
  | 7, 170 => [34,44,52,80,81,93,104,128]
  | 7, 171 => [19,37,44,52,93,104,128]
  | 7, 172 => [17,44,52,81,93,128]
  | 7, 173 => [18,44,52,81,104,117,128]
  | 7, 174 => [28,44,81,93,104,130]
  | 7, 175 => [44,52,74,81,93,104,130]
  | 7, 176 => [44,52,66,81,93,104,128]
  | 7, 177 => [16,44,52,81,93,104]
  | 7, 178 => [28,44,81,93,104,128]
  | 7, 179 => [44,52,79,81,93,104,123,128]
  | 7, 180 => [44,52,80,81,93,104,117,128]
  | 7, 181 => [44,52,81,90,93,104,117,128]
  | 7, 182 => [37,52,74,81,93,104,128]
  | 7, 183 => [44,52,74,81,93,104,128]
  | 7, 184 => [44,48,52,81,93,104,130]
  | 7, 185 => [28,44,52,75,81,93,104,128]
  | 7, 186 => [44,52,70,74,81,93,104,128]
  | 7, 187 => [28,44,52,81,92,93,104,128]
  | 7, 188 => [0,34,52,81,93,104]
  | 7, 189 => [0,44,52,81,93,104,123]
  | 7, 190 => [44,52,81,93,104,125,128]
  | 7, 191 => [0,37,44,52,81,93,104]
  | 7, 192 => [44,52,81,93,111,128]
  | 7, 193 => [17,40,44,52,81,93,128]
  | 7, 194 => [18,34,52,81,104,128]
  | 7, 195 => [18,44,52,81,104,123,128]
  | 7, 196 => [19,28,44,52,93,104,128]
  | 7, 197 => [19,44,52,93,104,130]
  | 7, 198 => [34,49,52,81,93,104,128]
  | 7, 199 => [28,40,44,81,93,104,128]
  | 7, 200 => [18,37,44,52,81,104,128]
  | 7, 201 => [44,52,81,93,98,104,128]
  | 7, 202 => [34,52,80,81,93,104,128]
  | 7, 203 => [44,52,80,81,93,104,123,128]
  | 7, 204 => [42,44,52,81,93,104,128]
  | 7, 205 => [37,44,52,80,81,93,104,128]
  | 7, 206 => [52,66,81,93,104,128]
  | 7, 207 => [17,39,44,52,81,93,128]
  | 7, 208 => [28,44,76,81,93,104,128]
  | 7, 209 => [43,44,49,52,81,93,104,128]
  | 7, 210 => [44,52,81,93,104,126,128]
  | 7, 211 => [37,44,52,81,93,104,129]
  | 7, 212 => [28,39,44,81,93,104,128]
  | 7, 213 => [28,44,46,81,93,104,128]
  | 7, 214 => [44,74,81,93,104,123,128]
  | 7, 215 => [0,28,44,52,81,93,104]
  | 7, 216 => [17,44,51,52,81,93,128]
  | 7, 217 => [44,52,69,81,93,104,128]
  | 7, 218 => [37,44,74,81,93,104,128]
  | 7, 219 => [29,34,52,81,93,104,128]
  | 7, 220 => [17,34,52,81,93,104,128]
  | 7, 221 => [44,52,56,93,104,128]
  | 7, 222 => [34,52,81,88,93,104,128]
  | 7, 223 => [34,52,81,93,103,104,128]
  | 7, 224 => [28,44,51,81,93,104,128]
  | 7, 225 => [18,28,44,52,81,104,128]
  | 7, 226 => [18,44,52,81,104,130]
  | 7, 227 => [17,37,44,52,81,93,104,128]
  | 7, 228 => [37,44,52,81,88,93,104,128]
  | 7, 229 => [37,44,52,81,93,103,104,128]
  | 7, 230 => [28,44,52,80,81,93,104,128]
  | 7, 231 => [34,52,81,93,104,117,128]
  | 7, 232 => [44,52,81,93,104,117,123,128]
  | 7, 233 => [17,43,44,52,81,93,104,128]
  | 7, 234 => [41,44,51,52,81,93,104,128]
  | 7, 235 => [28,44,81,93,104,107,128]
  | 7, 236 => [16,17,44,52,81,93]
  | 7, 237 => [17,28,44,81,93,128]
  | 7, 238 => [44,52,81,90,104,117,128]
  | 7, 239 => [7,44,52,81,93,104,128]
  | 7, 240 => [44,52,81,93,104,121,128]
  | 6, 0 => [16,28,44,81,93,104]
  | 6, 1 => [9,44,52,81,93,104,128]
  | 6, 2 => [0,17,34,52,81,93]
  | 6, 3 => [44,52,63,70,81,93]
  | 6, 4 => [37,44,52,81,93,111,131]
  | 6, 5 => [44,52,56,60,81,104,128]
  | 6, 6 => [0,28,34,81,93,104]
  | 6, 7 => [17,18,34,52,81,128]
  | 6, 8 => [34,69,81,93,104,128]
  | 6, 9 => [44,52,60,63,81,128]
  | 6, 10 => [44,52,81,93,104,124]
  | 6, 11 => [44,45,81,93,104,128]
  | 6, 12 => [28,44,81,93,111,128]
  | 6, 13 => [34,52,81,90,104,128]
  | 6, 14 => [1,44,52,81,93,104,128]
  | 6, 15 => [18,28,34,81,104,128]
  | 6, 16 => [44,52,81,90,104,123,128]
  | 6, 17 => [44,52,60,81,104,130]
  | 6, 18 => [19,28,44,93,104,130]
  | 6, 19 => [44,52,79,102,104,123,128]
  | 6, 20 => [44,52,68,81,93,104,128]
  | 6, 21 => [44,52,81,83,93,104,128]
  | 6, 22 => [44,52,75,81,93,111,128]
  | 6, 23 => [44,52,81,92,93,111,128]
  | 6, 24 => [28,66,81,93,104,128]
  | 6, 25 => [44,52,81,93,104,111,130]
  | 6, 26 => [21,44,81,93,104,128]
  | 6, 27 => [36,44,52,81,93,104,130]
  | 6, 28 => [12,44,52,81,93,104,128]
  | 6, 29 => [0,19,34,52,93,104]
  | 6, 30 => [44,52,81,93,111,131]
  | 6, 31 => [44,52,81,93,104,111,128]
  | 6, 32 => [34,52,63,81,93,128]
  | 6, 33 => [17,44,52,56,93,128]
  | 6, 34 => [44,52,79,93,104,117,128]
  | 6, 35 => [19,44,52,93,111,128]
  | 6, 36 => [18,19,34,52,104,128]
  | 6, 37 => [44,52,81,93,95,104,128]
  | 6, 38 => [28,44,56,93,104,128]
  | 6, 39 => [34,52,81,93,104,105]
  | 6, 40 => [44,52,81,90,104,130]
  | 6, 41 => [18,28,44,81,104,130]
  | 6, 42 => [52,74,81,93,111,128]
  | 6, 43 => [44,67,69,81,93,104,128]
  | 6, 44 => [44,52,81,89,93,111,128]
  | 6, 45 => [44,52,56,63,81,93,128]
  | 6, 46 => [15,44,52,81,93,128]
  | 6, 47 => [52,66,81,93,123,128]
  | 6, 48 => [16,17,28,44,81,93]
  | 6, 49 => [44,52,81,93,123,126,128]
  | 6, 50 => [34,52,79,93,104,128]
  | 6, 51 => [0,44,52,81,93,111]
  | 6, 52 => [0,18,34,52,81,104]
  | 6, 53 => [44,52,78,81,90,104,128]
  | 6, 54 => [18,44,52,81,111,128]
  | 6, 55 => [44,55,69,93,104,128]
  | 6, 56 => [44,52,81,93,94,104,128]
  | 6, 57 => [44,52,90,101,104,117,128]
  | 6, 58 => [17,44,52,70,81,93]
  | 6, 59 => [74,81,93,117,123,128]
  | 6, 60 => [44,52,56,60,93,104,128]
  | 6, 61 => [44,52,80,81,93,111,128]
  | 6, 62 => [0,52,66,81,93,104]
  | 6, 63 => [44,52,63,70,81,93,128]
  | 6, 64 => [28,44,70,81,93,104]
  | 6, 65 => [44,52,81,93,106,128]
  | 6, 66 => [17,44,52,60,81,128]
  | 6, 67 => [44,52,81,93,111,129]
  | 6, 68 => [17,19,28,44,93,128]
  | 6, 69 => [10,44,52,81,93,104,128]
  | 6, 70 => [6,44,52,81,93,104,128]
  | 6, 71 => [28,44,60,81,104,128]
  | 6, 72 => [44,74,81,93,111,128]
  | 6, 73 => [44,52,79,93,104,130]
  | 6, 74 => [44,51,69,81,93,104,128]
  | 6, 75 => [17,44,52,81,93,111,128]
  | 6, 76 => [44,52,81,88,93,111,128]
  | 6, 77 => [44,52,81,93,103,111,128]
  | 6, 78 => [17,34,52,81,93,130]
  | 6, 79 => [0,17,28,44,81,93]
  | 6, 80 => [17,34,52,81,93,128]
  | 6, 81 => [28,34,81,93,104,130]
  | 6, 82 => [17,44,52,81,90,128]
  | 6, 83 => [17,18,28,44,81,128]
  | 6, 84 => [16,34,52,81,93,104]
  | 6, 85 => [12,44,52,81,93,111,128]
  | 6, 86 => [28,34,81,93,104,128]
  | 6, 87 => [44,52,81,93,117,123,130]
  | 6, 88 => [52,64,66,81,93,104,128]
  | 6, 89 => [28,44,81,90,104,128]
  | 6, 90 => [16,37,44,52,81,93,104]
  | 6, 91 => [44,69,81,93,117,128]
  | 6, 92 => [44,50,52,81,93,104,130]
  | 6, 93 => [44,52,81,93,104,111,131]
  | 6, 94 => [44,52,73,81,93,104]
  | 6, 95 => [37,44,52,81,93,111,130]
  | 6, 96 => [34,52,81,93,111,128]
  | 6, 97 => [0,17,19,44,52,93]
  | 6, 98 => [22,52,81,93,104,128]
  | 6, 99 => [44,52,56,60,104,128]
  | 6, 100 => [19,34,52,93,104,130]
  | 6, 101 => [0,19,28,44,93,104]
  | 6, 102 => [44,52,65,81,93,104,128]
  | 6, 103 => [28,44,63,81,93,128]
  | 6, 104 => [17,44,52,81,93,105]
  | 6, 105 => [18,19,28,44,104,128]
  | 6, 106 => [44,52,79,91,93,104,128]
  | 6, 107 => [52,59,66,81,104,128]
  | 6, 108 => [28,44,81,93,104,105]
  | 6, 109 => [44,52,81,93,118,130]
  | 6, 110 => [44,52,81,93,109,111,128]
  | 6, 111 => [5,44,52,81,93,104,128]
  | 6, 112 => [43,52,66,81,93,104,128]
  | 6, 113 => [17,44,52,79,93,128]
  | 6, 114 => [34,52,56,93,104,128]
  | 6, 115 => [0,17,18,44,52,81]
  | 6, 116 => [0,44,69,81,93,104]
  | 6, 117 => [44,52,81,93,111,130]
  | 6, 118 => [18,34,52,81,104,130]
  | 6, 119 => [12,44,52,81,93,128]
  | 6, 120 => [28,44,79,93,104,128]
  | 6, 121 => [0,18,28,44,81,104]
  | 6, 122 => [44,52,81,93,111,128]
  | 6, 123 => [44,52,81,93,113,130]
  | 6, 124 => [44,52,81,93,104,111,129]
  | 6, 125 => [44,52,60,63,81,93,128]
  | 6, 126 => [42,44,52,81,93,104,130]
  | 6, 127 => [16,17,34,52,81,93]
  | 6, 128 => [4,44,52,81,93,104,128]
  | 6, 129 => [17,28,34,81,93,128]
  | 6, 130 => [44,52,77,81,93,111,128]
  | 6, 131 => [2,44,52,81,93,104,128]
  | 6, 132 => [44,52,56,63,93,128]
  | 6, 133 => [0,44,52,63,81,93]
  | 6, 134 => [44,52,56,93,104,130]
  | 6, 135 => [34,52,70,81,93,104]
  | 6, 136 => [52,53,81,93,104,128]
  | 6, 137 => [17,19,34,52,93,128]
  | 6, 138 => [44,52,76,81,93,111,128]
  | 6, 139 => [44,52,81,93,117,127,128]
  | 6, 140 => [34,52,60,81,104,128]
  | 6, 141 => [8,44,52,81,93,104,128]
  | 6, 142 => [19,28,34,93,104,128]
  | 6, 143 => [17,28,44,81,93,130]
  | 6, 144 => [44,52,81,93,104,110,128]
  | 6, 145 => [17,28,44,81,93,128]
  | 6, 146 => [44,52,81,82,93,104,128]
  | 9, 0 => [44,52,81,93,104,128]
  | 5, 0 => [16,44,52,81,93,111]
  | 5, 1 => [44,52,79,90,104,128]
  | 5, 2 => [38,44,52,81,93,104]
  | 5, 3 => [11,44,52,81,93,111]
  | 5, 4 => [44,52,81,90,123,130]
  | 5, 5 => [35,44,52,81,93,104]
  | 5, 6 => [44,52,79,93,117,130]
  | 4, 0 => [44,52,100,104,128]
  | 4, 1 => [44,52,79,90,130]
  | 3, 0 => [44,52,100,130]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 132 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 132)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 132 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 5 => 101
  | 6 => 1345
  | 7 => 1075
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => (fromLimbs [79532366147944985, 520702301571387918, 751391583577000980, 1455891474384278570, 1610296721253222150, 1992584007891273481, 2217188803057453481, 2368083970705980887, 2625693579445096538, 3399095384303064523, 3965818573981668216, 4041890025508384277, 4630109681103353784, 4874247570859746387, 5817182266217094041, 5949924441124897518, 6439544953412575690, 6630376603912402883, 7384647619324074679, 7759206962886102729, 8036875537774964654, 8707046991870818340, 8777146364424359920, 8873896318182659074, 9585765780152776635, 9841486015630400618, 10307506210902979446, 11155138244750492196, 11267211782938381026, 11273347294065826845, 11952669390818562328, 12359135689774301990])
  | 5, 1 => (fromLimbs [12920475451439863300, 13454180959830959555, 13671951555797756004, 14075533354694373386, 14191472204473081889, 14532109801667984505, 14743282846816095343, 14920396058193878330, 14984877402978032576, 15309269466756394079, 15675843834632243388, 15977189503390400564, 16134052038494839763, 16296655763746705072, 16689058965437255079, 16841794754211035375, 17232639557043571482, 17889632840415337291, 4254105097])
  | 6, 0 => (fromLimbs [10436804891386888, 47946510935974596, 78914565177189802, 112468924171529967, 122659064796027777, 153413865315345444, 213355674457335067, 235673475585579672, 261391563663533767, 338596452680819781, 370315980172866348, 384502544921316854, 407024945401409575, 408302264385022507, 445858686790195345, 523464506708595214, 529401817965607857, 562417562290803138, 623489970026661632, 642177961149401240, 655602680297841741, 673542028554038622, 687419948358245615, 705044853466598758, 718119678812526118, 815633840374739429, 837355096327458241, 873427517337946959, 886639811701651912, 906112587836464868, 943419103269147150, 960108637519644888])
  | 6, 1 => (fromLimbs [994356105450969196, 1019744090933543712, 1078170979204287862, 1105418543799924711, 1112738220340251113, 1143739749553669117, 1172324998888514018, 1183931447931635743, 1240697025666430422, 1257853551713618782, 1268211741524066906, 1297169733884977239, 1312852403248389007, 1323449118363253249, 1348301564374528543, 1382422575583008060, 1407065689181649807, 1417277493624891322, 1435533595717548652, 1451116767863607261, 1489433051588226402, 1556933367507859355, 1610296721260155280, 1619986244801492355, 1626945075369917469, 1641695805543260589, 1665430765486380136, 1697380550466342713, 1720467687611860384, 1746905384576869960, 1774267156646741694, 1782326688548558821])
  | 6, 2 => (fromLimbs [1825937043454316293, 1833672185066628799, 1864178895389627102, 1879686944265647223, 1901573805555485932, 1912974723231037003, 1938047801713063607, 2024468157232711797, 2033711979140979484, 2058691165343885047, 2089069198449194315, 2094424893822886181, 2122691203174715041, 2142004588783636050, 2166280821981358115, 2206719631300061538, 2234962460070482706, 2239729998326518020, 2270208413405660344, 2303736405593967463, 2325141582010514903, 2330679783426435781, 2372788969948929927, 2389948412272489460, 2393273533006075186, 2421998235630046666, 2442056063622445672, 2457790633364163808, 2483627966914521645, 2501886688939964020, 2577402831174534118, 2606567531735577824])
  | 6, 3 => (fromLimbs [2632579468590833274, 2635853792747355153, 2666865054357734241, 2684017719223138905, 2717101848011777932, 2736883041456172424, 2774290492916923716, 2788127709321839427, 2793309926669848806, 2870612985749194439, 2901870310339331135, 2942586007612375857, 2950501439067572536, 2958161036499806182, 2984853287586369629, 3071440305025365272, 3178386485370327715, 3217348861033234259, 3226464791685048390, 3239316987400894494, 3259486394343073708, 3284239532119895611, 3348890901737177651, 3361380370298172765, 3401330455286653342, 3410033394767072839, 3450566912407982435, 3482172528774325120, 3501763669913673954, 3509734012525766720, 3526815101757085909, 3581818278320235337])
  | 6, 4 => (fromLimbs [3594410113123234525, 3607253194917220832, 3726070497365021885, 3730879185702991785, 3785906452734747327, 3792430971921244372, 3800355165109636475, 3806036577915847586, 3853049719443599824, 3913387524555244655, 3919333713516398822, 3929191363541389516, 3965818574065270826, 3969358881251554280, 3989118947745214822, 4012803124001095995, 4042035083740892997, 4047142938024068881, 4079763064314520624, 4087294233640294155, 4118738028525310019, 4126632036681759514, 4217589574184755940, 4262608261756380658, 4308902017744786272, 4334825993671319447, 4369790751204442939, 4377806113668407173, 4385809742275152003, 4414433324189649150, 4486101188611287820, 4490523707857380153])
  | 6, 5 => (fromLimbs [4491239992438423099, 4535685714179395713, 4562129501411264816, 4584496295235749408, 4664710414437667775, 4699726290670826281, 4735369000203503275, 4746670914590928667, 4766112315986360732, 4829615559242451899, 4834417749303386331, 4844564463513401964, 4874202087204921043, 4886352966302617175, 4921898454954503814, 4939138457982791670, 4967381286751777206, 4978504341520367248, 4987202908721202582, 4997157247050552626, 5048219748171478726, 5058972555284179091, 5078724431276236395, 5087023270169099352, 5089940609525492332, 5113248074196498535, 5208621439375283430, 5227356829767451114, 5253391933678099254, 5288864197426887507, 5314590458833230665, 5390912422836289510])
  | 6, 6 => (fromLimbs [5418978822942934186, 5439990395666552844, 5463852297669896967, 5510268868241964784, 5568043608668081939, 5588650084379264996, 5634289137015727394, 5657236189514646693, 5747774057167707327, 5769635904579813875, 5803999817666678233, 5814159485498789027, 5831004544805380809, 5850150134625766812, 5894834566357611853, 5911695255055915257, 5958883618363229531, 6000131895868266390, 6033617668535335020, 6046968097637989577, 6064835685579954537, 6072636067745950745, 6088708492501966580, 6099263297324685391, 6105492833855775950, 6174211254045335565, 6190093055268009884, 6221489674227602316, 6248072429418649752, 6270433425034675015, 6304429946610758771, 6324213300423505571])
  | 6, 7 => (fromLimbs [6400544081996679905, 6412101796044712072, 6445044169441931182, 6495582847758188051, 6513529772340033779, 6528413577781884154, 6591334487894706867, 6615992449209569229, 6618195982181151135, 6660493146532038007, 6681146596296268041, 6701777707928667723, 6713533600359723876, 6732540922296195767, 6755616342771475039, 6784505529761876636, 6805276365270448874, 6823528876770515327, 6846207837400450316, 6867023233197553513, 6885980471523306748, 6893502715903747629, 6925327023414365882, 7005440962495930411, 7039353324199001447, 7078063623933154617, 7110292577494540279, 7151239696190511949, 7168273854317888012, 7182207750433678419, 7231823238410441493, 7250967586993593396])
  | 6, 8 => (fromLimbs [7266949551146234437, 7330141542414827364, 7349198896437684163, 7378371431010807373, 7397247064955586684, 7415784749400363170, 7436915559004913349, 7453787268583637023, 7465597226059964461, 7485381907015899432, 7523039613333143179, 7558856999185949210, 7588283048501135813, 7606666397594589581, 7642021997146268988, 7659711489979047474, 7664479101248725301, 7676226227647297756, 7695895026088772489, 7744605246629560066, 7773678464382995623, 7823104913678961475, 7841163099384337721, 7854462847872470891, 7859129368496132231, 7864711485952335457, 7880682622491314615, 7886329611136319274, 7893432022461025500, 7907699195151374444, 7947609976892828858, 8007257726790208929])
  | 6, 9 => (fromLimbs [8038806525041698981, 8044654084367235778, 8049634704538547131, 8101907140895774722, 8117500127043050791, 8132876591002334723, 8143737322051031110, 8150257254207412932, 8173302592724962266, 8198160506231343588, 8230435102408227713, 8244934482508805387, 8270512438688916081, 8296661496673111925, 8308354570912054386, 8328335690782960989, 8346004662260953907, 8359967600941145689, 8397546769489131894, 8433715389179275277, 8550275372765896455, 8561942041560432580, 8583359651901214222, 8598199073152025825, 8635141147727187075, 8657915890425389889, 8681849445365794354, 8699387875603634861, 8727993603340523877, 8756480729851586666, 8769819339204146294, 8786909417806366592])
  | 6, 10 => (fromLimbs [8808524497858341251, 8816577144928936067, 8855606784065528072, 8865215115536238371, 8882204013298279524, 8913261115097420621, 8976349735092429456, 8985722560631934666, 9001458715215817751, 9013336674910555651, 9021975447576574125, 9056524422211472079, 9177494894819837108, 9205409914532761222, 9257139247982799603, 9269783279518192524, 9278900915269633314, 9294751320281192195, 9316185122644632620, 9335529264510385716, 9343023183581216621, 9407665606791159870, 9444415859541062614, 9490060688907432348, 9506541698201778034, 9531467244558673596, 9586921152162240049, 9629747203099856634, 9642025672788658805, 9738527742488424326, 9766174863603088597, 9780184368321244552])
  | 6, 11 => (fromLimbs [9792410581143859311, 9819252992874026338, 9844985722500079370, 9920414170086602507, 9927912366957997681, 9945183697474141719, 9977154862797823343, 10008183291393873962, 10034712608606107592, 10052926774639734550, 10080615995007919937, 10086906369756028970, 10133599832573923554, 10162185863590931886, 10167237359314757411, 10195662032707594937, 10230641406010315896, 10252920578204922025, 10264544220000453920, 10328273159491778481, 10352135929082897838, 10362779579600661342, 10373659208505605318, 10378466453731502838, 10395736255239197030, 10453961116834774775, 10462647937307202055, 10514715392045489023, 10553326551055978864, 10556917822321997554, 10562893487631660285, 10608430813972004249])
  | 6, 12 => (fromLimbs [10620285258719383433, 10632254658265615654, 10654209182465577486, 10667812752648035817, 10690455652732966300, 10705077770110380641, 10747156011396620575, 10771490896668616267, 10822593826312135300, 10839303383701368355, 10844351005365931054, 10895724157174666577, 10904545457362931802, 10947873924968144321, 10963775375670009986, 10985606990792357245, 11014600098812651687, 11090284848584761035, 11098829299476693489, 11107547546217974683, 11114242588486201708, 11149714852240024732, 11180147388481601472, 11181623242327344309, 11217126837863150180, 11223095021344654434, 11235036275969237776, 11323292996308070934, 11377379085692071047, 11388837985429176473, 11407688171692259604, 11419219287006825446])
  | 6, 13 => (fromLimbs [11470083068582094661, 11495768029577518913, 11538899598709863298, 11576001763899121267, 11592695992547171377, 11609529098959376350, 11620390993943282613, 11665800094031305624, 11699302720144809020, 11701525077963914453, 11734428654922730348, 11769764003702564718, 11807130786126652201, 11827374221131197768, 11833574186812562894, 11864581862123434976, 11885972276731737179, 11892824690898974973, 11910637281780465141, 11956201455959785551, 11963825113112407846, 11999684190206289150, 12019608324458575322, 12042436612512380294, 12062945553803972722, 12067259242863349581, 12073784444943448263, 12077481621512733143, 12086156424660767964, 12100450432304570473, 12163195716923429926, 12176666941979030130])
  | 6, 14 => (fromLimbs [12210653486349098280, 12262803254148787874, 12281857167894227595, 12330539475439696712, 12356560908479084607, 12411278108936708585, 12420642842753911440, 12447174135642291094, 12468223074581562571, 12535256256982840312, 12556308417144634962, 12560264679027188275, 12577461152556325001, 12656442001966537723, 12681844628993310887, 12698774771602668187, 12714373757820553404, 12739321715314493445, 12758706874116006569, 12865878475817730534, 12895662759758467754, 12957559139796715351, 12975480629579601019, 12999089686853438816, 13008236446777863482, 13032803655420197254, 13060660748881512677, 13090356277326418990, 13098271708785837555, 13154000502889816161, 13177372057067506518, 13180639200038366336])
  | 6, 15 => (fromLimbs [13207321624239912607, 13252488775941798993, 13256425615980789952, 13312696662587922803, 13377287348620084434, 13422874479415614398, 13454329703208179221, 13499893383464120368, 13555012652994584404, 13598672808050711249, 13629695210809040230, 13643000104666836408, 13654098244326048953, 13719980023295856561, 13786886959423976166, 13837101595349140039, 13849222139093742046, 13862850950794203000, 13880041840868834948, 13885044000301859186, 13900410186401690765, 13907157803365592630, 13910171822437279460, 13929569333561039289, 13979799985420217736, 14034551300804583700, 14047814954389894335, 14087957230574328234, 14109300744139508245, 14125630703724159105, 14140106998375412342, 14179557574368371501])
  | 6, 16 => (fromLimbs [14208328731363471793, 14279163170268295218, 14297836889215976524, 14308010910831792080, 14332798807776587062, 14341947925641182844, 14369520005073906503, 14403159516088624190, 14413841116936344205, 14427996903946274011, 14451134416757280148, 14492478948775445537, 14498868146429535055, 14540208744261500154, 14573361850224173663, 14612279648412510193, 14676339858735626579, 14724665666834593860, 14753556674894058236, 14772540584964962952, 14783183612711284832, 14836656144531174724, 14870265994506432700, 14885037194498488028, 14922415762308064553, 14970535416260554749, 14987639608126605751, 14993281189404522271, 15027949486816690841, 15101801857505497709, 15140987060369586140, 15153738796799493025])
  | 6, 17 => (fromLimbs [15184885461549619620, 15222818921951037684, 15245611205296506623, 15261434204123533666, 15270235459698062017, 15292683505706774610, 15309269466817688473, 15367007919077067139, 15374223021754922999, 15419164094961382787, 15429700023406694399, 15463275131386110235, 15537671786099663075, 15557666873213690206, 15567810623897722016, 15571739166060198138, 15588338037840666469, 15612875916155001408, 15629451693894644629, 15677896193401075604, 15717051769569758966, 15757884216943128095, 15779816231220290542, 15815622669203234860, 15827269224647492382, 15841992338180409723, 15875345452183740762, 15890806874892841360, 15921774929132815515, 15966778691691254548, 16003018539117151221, 16020383517100311552])
  | 6, 18 => (fromLimbs [16073276498913709090, 16106502700939508642, 16127571452563763266, 16165666519696313443, 16226645271382581541, 16231847670781783190, 16261716518337234379, 16279903767810218887, 16294342769256333773, 16332340817377637864, 16358674438698785916, 16365748906968089445, 16392187686263270593, 16396929020925024358, 16404168540490950907, 16450330793162809002, 16460457733345108305, 16484960431578840713, 16502768246460225768, 16519655933320515322, 16544846612296562747, 16572565927509965917, 16581924107198732195, 16604846472213662579, 16659122081312310366, 16748026018867837473, 16783441288415543973, 16820165152886951145, 16825328575459350305, 16847304802131301839, 16864285122840554100, 16875450753619598219])
  | 6, 19 => (fromLimbs [16893013154069525810, 16912213096702688011, 16936475590302180223, 16941758717904441215, 16986283385441185423, 17000326747392011503, 17007077581285081323, 17021692882549375896, 17026672446159531949, 17032896704176234715, 17036985981194087620, 17067619526201964343, 17078726620870520068, 17085548330312397056, 17140030097848863412, 17154990869103929925, 17199102094495891573, 17239649794129247367, 17268916173736885901, 17335265000326276062, 17374708326431633358, 17391234789361841615, 17400918076600013731, 17417755688435070845, 17422750963033769262, 17457542740760854476, 17481840715083353254, 17486168401442686540, 17532034614902679109, 17541560169470330783, 17560093455864931917, 17567147205213217328])
  | 6, 20 => (fromLimbs [17576275552612585945, 17605472207719474497, 17615790544530083833, 17660630544274916433, 17698152847459670111, 17732441817659131681, 17786230278682786826, 17811385824841883827, 17860534845017701659, 17894511691350484913, 17928768221665387720, 17935829530154396489, 17955237748633371785, 17961478327528453640, 17976726728446658417, 18038806288837902683, 18101382321675018667, 18112258810961786533, 18115315281489491182, 18129625150449423573, 18137224369233162782, 18149989106528724359, 18153013626794648989, 18181374876401838971, 18235924478644589801, 18259891079068726105, 18276318074850444927, 18326488330876679278, 18364762777321937586, 18377562832136253829, 18378487091920830777, 18411921732990330126])
  | 6, 21 => 0xffe82d41
  | 7, 0 => (fromLimbs [44169851697055783, 81721532465661751, 104565239448774154, 115911671172804029, 148618229386891055, 200376949003715803, 236094747448163819, 256430103339798379, 318898495709160769, 352807314060647261, 405374243438906870, 441909107872528588, 491806551876087681, 535254123216638478, 545157836775434842, 608443037427057047, 665888980946389227, 716051059354016369, 785471294372131809, 798744792026709718, 831969022649056151, 865850748344052315, 921048353785765685, 924476656818756971, 949764079933347655, 958241061186411878, 1000353404510711395, 1059113964494073366, 1067691675617164806, 1119336844884113383, 1172324998880628043, 1191921079239967442])
  | 7, 1 => (fromLimbs [1206074980758555099, 1220163908013114445, 1226894203372554741, 1252163291273059425, 1260954891764545763, 1281833028442631194, 1327092178340268201, 1333478824778619199, 1353239870526469798, 1377322293327103397, 1445053163084580569, 1457421234393288669, 1476021217339344840, 1538831424674796244, 1620939749016798945, 1628848256983439780, 1641709175775911129, 1658366506360072110, 1675731067730096468, 1701135150751152405, 1730321652553909664, 1758564481325694911, 1808077839283096608, 1838576247443490833, 1865814569261570829, 1874048511200055977, 1892679937600534980, 1960847107322798970, 1988031789298660110, 2018427255677191907, 2034450382801952966, 2057350285143008782])
  | 7, 2 => (fromLimbs [2093154738841448629, 2108465339483484901, 2134979705907182548, 2143483045374837369, 2211690471823099983, 2256407137290371921, 2287375191536758214, 2300003271565817967, 2359060145633560757, 2393172184662791474, 2428644448417677884, 2439328256878731498, 2452703991927503104, 2464309904094698139, 2480813101184235422, 2563531723192727275, 2581856076613730081, 2595013111928589892, 2635223257180674535, 2666191311425126102, 2698219767325785625, 2729190553162179865, 2789427091542238737, 2841632135566543878, 2856594397184821962, 2928954614626485631, 2967422287368424855, 2995004026178625925, 3070532447729065513, 3121972317559888337, 3214884718021053638, 3236742459446504134])
  | 7, 3 => (fromLimbs [3361890517903704749, 3380487472917379131, 3462487362212274474, 3505630360249502309, 3537272586914374047, 3557577392706095014, 3585761144204365180, 3631580911891642808, 3664676430937681182, 3707603585393048160, 3740308588831983945, 3800093116265074781, 3859449018852214435, 3880734619077194553, 3900291091238769534, 3938984425849580716, 3949234842046124465, 4034249768315245028, 4062492597087312478, 4119124708713940597, 4163960417792924719, 4222124342399564072, 4246872691289992619, 4284842152114754211, 4293364041542018553, 4349580662322516832, 4383352286537700098, 4397849592170272842, 4440439853679359409, 4441579957052850468, 4471407907929849892, 4562743415449129280])
  | 7, 4 => (fromLimbs [4583208208770022820, 4598811751947969598, 4607649295701155631, 4656216944800699655, 4694302154999834039, 4741501908561310886, 4803099990229208179, 4822585608320714563, 4858057872074699841, 4885351809423993632, 4899299449436535875, 4914326148438027666, 4948022649374175222, 4967381286754338960, 4998909619476346870, 5027549230211490144, 5070904713161076129, 5105207796632032903, 5136730636088203226, 5157349146292819174, 5180654798486028603, 5200750546741835617, 5264167929311858504, 5324701752452724654, 5340344044823026144, 5373798266647710661, 5428261905129883220, 5467947020701092906, 5516206905335226674, 5548081906348616950, 5561730629523885033, 5584885923499698973])
  | 7, 5 => (fromLimbs [5689663076630070302, 5730144955884759420, 5783358273552738950, 5789764977489790018, 5809516677388188186, 5817066920660713693, 5824899205843499901, 5846763140595954564, 5864925011106766276, 5904342374120405877, 5937202077988519175, 5964695529457857812, 5985507003946245012, 5998024346833727919, 6029497149925806270, 6044720760295605045, 6051745149244538744, 6100869851306309901, 6131290722424000866, 6151486126808841671, 6186381834154151259, 6204219207000236246, 6214242483852300960, 6219410029591446511, 6231488697400842180, 6254882293344000118, 6281182053137380237, 6431857485956853309, 6495582847758188051, 6512127637316731521, 6592053435354688433, 6598226149481596722])
  | 7, 6 => (fromLimbs [6633698413235445916, 6701777707923703511, 6772777563207475807, 6795741855700425315, 6826731663945503747, 6876121309662424356, 6912180669681148978, 6918045417464020722, 6935490728516012866, 6956478313842588798, 6971376275497050107, 6998424871431943746, 7018707760001942789, 7065426043439297542, 7069384525818780395, 7165624018410045964, 7191688087577744151, 7205617873411121380, 7260209716659033376, 7272715355763958348, 7352341979266278749, 7437147830823361075, 7467928242253144351, 7519841563500811194, 7569286004424248633, 7603933853496988296, 7609271389749530313, 7642145125272536453, 7651979737096550702, 7675944829979998428, 7708824466790991323, 7764042473321057059])
  | 7, 7 => (fromLimbs [7778511668394577272, 7780122568894573606, 7845478613801949906, 7872982222869290802, 7943409339955916486, 7979666371554406149, 8012500863964642938, 8026891418179385016, 8065712901724730825, 8093421230406846932, 8101969933318693170, 8134664968135121256, 8154380349797041144, 8183608718944902724, 8237074082463457903, 8248551764096670267, 8303814549957872684, 8320749013307131626, 8356221277057425745, 8364477926489618861, 8383879187121576707, 8403442745982197835, 8438915009733576527, 8482454789736696531, 8525746307738142591, 8554370095817942110, 8575560403605491438, 8694539351432614274, 8707651543005556526, 8744571249388484002, 8789909327902523543, 8808524497855418345])
  | 7, 8 => (fromLimbs [8816842913210877491, 8842579851899123932, 8846161519621347317, 8861270909628540040, 8900449837531752329, 8942747001890312462, 8953410881706414597, 9062306517640824861, 9091237391578889170, 9159846281514182268, 9203963584294594141, 9250107591949676109, 9282651353723172633, 9297194332036903067, 9305833104706815966, 9307093776393106419, 9315540873258681854, 9364218787061204739, 9389759991211015542, 9440305502813745705, 9460104245498450230, 9479971303926176638, 9489957966180731174, 9512392100793106407, 9570924868587131898, 9620318731974242948, 9642025672787610801, 9663137661843096201, 9688440014270551774, 9708396811744104367, 9845914268647048740, 9854996960559045338])
  | 7, 9 => (fromLimbs [9868172116338735200, 9894858019463871524, 9901660027895011745, 9961846779009801785, 9998504818814041571, 10024192305254397153, 10111626285947395524, 10128744049920419279, 10139869114733721368, 10197316170639435466, 10246988236224175958, 10302206174037807962, 10333132330876686951, 10343472769593238485, 10352117065587306742, 10392889619631401718, 10438996089269139089, 10484255239169783439, 10520370279136795838, 10559258283141658167, 10583793773454378505, 10594730546900885985, 10673882482036111839, 10687807302883808668, 10705863023278699004, 10730425692139080018, 10775684842038405809, 10783589368575253970, 10793891350147857488, 10820216098062426724, 10839715636138984700, 10887484713387497945])
  | 7, 10 => (fromLimbs [10921415878452737117, 10928764335570464136, 10932397637385830019, 10997460881481050452, 11009180180796669507, 11043311267998390845, 11084578314514217676, 11097658856463521987, 11133131120218667388, 11144081242420221994, 11207157145024035671, 11227079475389025003, 11243414176618334775, 11255028614299057188, 11307982176636799068, 11374261514954053470, 11381240686497593715, 11450497218834132399, 11500821887529175518, 11545466126966351884, 11557425295900861444, 11568877864853596819, 11592695992545036677, 11625724759209901649, 11648922809589352717, 11670202542891610109, 11705585875053721043, 11793886081932638005, 11805017060923063800, 11818807870199970116, 11829408901758142000, 11874064995292667470])
  | 7, 11 => (fromLimbs [11910322026888009671, 11914418081365911115, 11931032170217569358, 11969511100054831913, 11981846929035474117, 12015223798498233142, 12037212673854315944, 12052204832731654709, 12121413081044188744, 12174508394494588346, 12179608676750707387, 12190715771417788601, 12281595724628217859, 12302432934575675843, 12334098401315446866, 12359434314615695520, 12369018040217375508, 12442128047273511675, 12486238890436303388, 12513667908803539809, 12523682170519736768, 12618253064011109370, 12653398394865889211, 12680022940090334375, 12735484879285872419, 12775160133621756570, 12791224904743169295, 12799006702588275116, 12925315978471260646, 12965702286122153904, 12977810597797644526, 13057454152070571500])
  | 7, 12 => (fromLimbs [13069759813195856189, 13105752502433600379, 13177581441006207451, 13235218308714364502, 13310737964221496149, 13331903704809028596, 13376920274952307468, 13397827505742779040, 13416835175572832344, 13437059235977620642, 13453503858305151433, 13503841648120249711, 13555012652998503979, 13575173096347886907, 13642548497445985873, 13670565776008260413, 13689214515420104576, 13724331843073995688, 13796196532972192599, 13841455682872375554, 13846442255871035876, 13873435730192171795, 13876830609785676402, 13893333175513989490, 13914846108358397057, 13935365593794487093, 13946174063680006048, 13985224438915620551, 14115828042161093237, 14164650911111823461, 14228048373630663959, 14244685157088188355])
  | 7, 13 => (fromLimbs [14286954472878088289, 14306475661883577363, 14329502364542828593, 14357321275746604454, 14363010917712176066, 14374748487808663272, 14391253746483705639, 14448431550887721541, 14515705758260125703, 14595148647353960447, 14597572267351439453, 14605364184135127128, 14654046513157313052, 14666058398528261128, 14806056546941617551, 14828306500477715194, 14847951255693656331, 14895587429473864704, 14905490022039424259, 14939835836125201451, 15031858607131330999, 15043075159049838409, 15093156706816418356, 15136344157763261601, 15164106418354564023, 15173280416962921246, 15230983216689281698, 15272038564275816005, 15287709809022029014, 15298816903690749599, 15327059732461334982, 15355551342915900041])
  | 7, 14 => (fromLimbs [15388651758226266207, 15435581143599797089, 15466549197844402201, 15492388532849441813, 15539256259664699619, 15549242930517625148, 15642943036562575227, 15700334416823506667, 15710382239415433951, 15735140930582980223, 15747473241984230683, 15761662718718181174, 15813403816080622509, 15843702362225795333, 15878314773528409058, 15922019398673423081, 15973746103598509039, 16002303792130197230, 16040832762637996085, 16071961921098485697, 16140114767101232125, 16159680851414591412, 16190648905652452019, 16267054007337594110, 16296655763763222072, 16322787079240937923, 16375418931348230151, 16414654595770596166, 16496236885391864695, 16525463742713764083, 16569520422025452645, 16614216682101341439])
  | 7, 15 => (fromLimbs [16628375058982918231, 16758669046602423711, 16786021030457632219, 16827553127996787367, 16841362779299608291, 16876913370370325051, 16907881424611011431, 16916486610637570100, 16919804661853983686, 16956061693440197566, 16959378765406306746, 16968766623318740136, 16996926413192150011, 17026672446154202441, 17043282033882210523, 17063864316035758073, 17074250088125113565, 17079620145867123851, 17109722351880729592, 17130876388667878316, 17201923707620214093, 17213469404357697830, 17272892123735698757, 17325649633710025350, 17379838067860952754, 17415310331623299588, 17428398716181335153, 17457679247702772538, 17476582141808449695, 17499933827460233601, 17511055232962135260, 17517730093177497037])
  | 7, 16 => (fromLimbs [17566225226053602556, 17578386133900502788, 17611724206933028920, 17638496292872546366, 17648918958731597983, 17743753138023057889, 17776322802750591161, 17837907303735077546, 17862860204734051070, 17871262599584840254, 17889279334560369462, 17955237748623101429, 18001152546761426801, 18060457931934861667, 18097112776285755012, 18131673643686312153, 18178000299117607735, 18280541874518116358, 18300303860886669468, 18327977520588774420, 18340815890807040936, 18360814821908617906, 18367704056830446962, 18385239978806489936, 18403159527260410182, 4287223053])
  | 8, 0 => (fromLimbs [4297651617098859631, 5105207796468042983, 8632223468622020433, 11827374220785706414, 12972417441678798095, 13846442255803290672, 16912213096623424264, 4180529561])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => (fromLimbs [4611686055828013590, 2305871743909105797, 3170534139816316177, 216174578014093312, 279927040608567296, 2409425800649506816, 5212250292832457740, 9297399955731551233, 1190598059403968512, 869362575543038288, 235392975647062016, 4666315848515071488, 5769258182451431061, 20284428850447025, 5071102246125712, 590352])
  | 5, 1 => (fromLimbs [4611800958194679812, 6388365154963240069, 6052837901657441569, 1369096082620940288, 162129586618892497, 1247497096790016000, 10133099165253709, 5066549583151104, 914793674899456, 79886530306048, 74410548921415680, 18692136113941, 81137635938009600, 3395910381863040, 240525019224, 98834])
  | 5, 2 => (fromLimbs [4611686059229577232, 6917687499875694725, 6785277641622815777, 1657324663024718344, 4853370223560310850, 1186320305289691972, 602356450170765320, 9297681430709474561, 281474976972804, 264607033909248, 1371438445511067648, 4630288655657739797, 5769257632592857413, 6054000601192743597, 1513500141003210908, 1786807339])
  | 5, 3 => (fromLimbs [13835172992901992725, 11000051173171396613, 3088])
  | 6, 0 => (fromLimbs [4612363914590552085, 17341277777109926979, 576460753511383040, 936748722962825216, 9619688804088545280, 76561193714139444, 21392098241544192, 4690217536932413440, 1190501310970691584, 17592186121552, 96757099313152, 13194139536896, 4947802326528, 1511828488768, 395136991320, 8])
  | 6, 1 => (fromLimbs [13835058087494439190, 6242000364803981315, 2594073388318195712, 1224980894578643460, 9637703823388573696, 58546795187621952, 19140298423140352, 15138005722478804992, 2613706264991343872, 437253784133984257, 13194139570176, 16492674424320, 4947842730752, 206158430560, 1442146200047321232, 41519])
  | 6, 2 => (fromLimbs [4611686059229577217, 8070450539227464773, 6629308034857584673, 300194729847424132, 9637703202732244992, 13510842417758276, 4923560331423776768, 13985084217870385204, 633318697899328, 323978111664128, 57176358434816, 9895604657664, 2473901162880, 618475290976, 395136991320, 16942])
  | 6, 3 => (fromLimbs [4611686020574871561, 13159529393519019075, 6052837902272954368, 1687302315565907968, 9619688804124524626, 58546795187360048, 19140298417897472, 16218869633046413312, 211106232958976, 15064910192181428224, 92426218851313664, 630808512552774356, 4947844828032, 618475291168, 120265934936, 42])
  | 6, 4 => (fromLimbs [4613516200628977683, 8070450544059091013, 6052837902138736641, 936748722795053444, 234187180740706304, 14258605349928960, 4912301323764367360, 5066549581709364, 952864818823168, 158329810903040, 92358976739328, 16492674417664, 824633722240, 4804247338091072, 51539607576, 28])
  | 6, 5 => (fromLimbs [13835058076757000210, 3458764523484217346, 6341068275740311552, 792633534517870592, 205652796769304576, 67553994437820416, 12851128693161984, 6995779071169658880, 633318697664512, 158329674588160, 109304649940502528, 14293651169792, 6333506063104, 137438953632, 919555350597800, 30])
  | 6, 6 => (fromLimbs [13836897035724259345, 16762409094631927941, 6341068278156230656, 216172782417154824, 18014607008333824, 1193453901301415936, 4926137558895689800, 2533387032854547, 2324490726420905984, 316659348987905, 101155069757440, 324550543752044032, 4398046513280, 5766051690899456672, 309237713084, 22])
  | 6, 7 => (fromLimbs [4611686037754740754, 9223372043834097668, 6341075459475767296, 216172782415773696, 5026758809226313728, 58546795178885696, 10133099171020800, 844424932491264, 3766627769597919232, 24876622725120, 307463033595672576, 16492674425856, 5782768981223934208, 5766051525398889157, 1518566656224264267, 42])
  | 6, 8 => (fromLimbs [4611686046344675336, 8070450536542896130, 2389162422771403793, 1657324662973005824, 414331305497462033, 99079191821025280, 23643936844677120, 2533274791575552, 4919408536717000704, 334251535032320, 18863539400704, 941556886841331712, 5772436046976, 1540284891872, 120259084464, 2315371564])
  | 6, 9 => (fromLimbs [18191333982230, 16140901073622663170, 5188146771670335488, 792644676334125892, 414331165810360320, 49539595938824192, 15243640225398784, 10454262110012964864, 1478658422219702272, 369664605351374144, 61572651193424, 2199052758016, 3848290699392, 206158430496, 14711826356895768, 33326])
  | 6, 10 => (fromLimbs [13835058087494426901, 5764607530168751237, 1152921507693874449, 792634230906552320, 36028797077684224, 31526993268834304, 14636698798391296, 4222124652756992, 774056186544128, 17592186142720, 13194139564032, 54349959272600064, 3023656979072, 20285371057971904, 367890960560, 33322])
  | 6, 11 => (fromLimbs [13835058100379353367, 8070450543744533637, 4323455642717147425, 288230376386592768, 9609168818718900224, 41834262482206776, 20266198329982976, 2533274790920192, 633318697926656, 369435907104768, 83562883721216, 19791209306624, 5706190470252160, 206158430272, 14711843536765112, 1786807340])
  | 6, 12 => (fromLimbs [15168801990902808586, 15179409218483519491, 4323455643215200256, 216201516183191552, 54043195603943424, 13510954086039552, 4914553127873019904, 844424932622388, 1055531163222016, 316659348971520, 96757023270912, 12687344152064, 3171836037888, 206158430560, 343597383768, 6])
  | 6, 13 => (fromLimbs [13835058102526803990, 6917529034620403715, 864691130468401153, 1152921504908836864, 9637703202749022208, 40532396685213716, 9537498110870683648, 6473924465786881, 595952895120801792, 70368744267776, 13194156881920, 365379808537880064, 2199023256613, 6074266624897057056, 17186719920, 34])
  | 6, 14 => (fromLimbs [4612319936272924675, 5764607524644847618, 6629298653558473761, 1080863910870914116, 108086391132389376, 81064793298960384, 24769797961547776, 13985365695029444608, 211134292788548, 387028296589312, 57174604670976, 12094797916672, 2473901164928, 1511828759264, 1441512898529591312, 37])
  | 6, 15 => (fromLimbs [9223372043297226775, 1152921506217459716, 5188146773817819137, 216172782214447104, 396316767351209984, 49539595949309952, 25895697864196096, 13985365692848668672, 351843721581888, 437218599761944576, 39583056705536, 941557069402876416, 4580290563409024, 39425669473501472, 309237645496, 18])
  | 6, 16 => (fromLimbs [13835058061724614679, 8070450543522217984, 6341068275874529281, 288230376285929472, 162129586744721408, 81064793340903424, 5629499538407424, 6473924466049024, 1548112372662272, 123145302368256, 39582528219136, 3298534888960, 2473901162752, 5768303325212574368, 51540002890, 176784426])
  | 6, 17 => (fromLimbs [4611686046344675350, 4611686020038000642, 6629298652026241024, 1254816151255384064, 9619688804256317440, 77863712340394040, 5211790668779225088, 3096224744936449, 1357347793076224, 369435907121152, 96757023272960, 20890720928256, 3573455293312, 206158430688, 326417514576, 41518])
  | 6, 18 => (fromLimbs [4611686050639642635, 8070450538153521218, 1152921505546371073, 648518346408460288, 5008002785786986496, 81064793340904260, 25895697859477504, 2533274792886272, 2901936643030843392, 228698418749440, 61572651194368, 941548273318243328, 4617462691461139328, 1236951114481, 17179869256, 10])
  | 6, 19 => (fromLimbs [9223372064772063235, 14987979571163299844, 864806064598602000, 1585267353040453632, 144115188197818450, 14812664716853248, 10133099170496512, 5348024558944256, 1348690078531584, 211106232705024, 4398097412096, 653328709740276224, 6047313954432, 1443109012000, 51539607696, 46])
  | 6, 20 => (fromLimbs [9223372086246899716, 5764612069793988612, 288230376688582657, 216172782851981312, 378302508470108160, 2404922201024233472, 16888498614390789, 6192449489338368, 1337006139473920, 369664605351460864, 79164837222992, 12094627907072, 2473902246784, 1248377979552, 154618822840, 22])
  | 6, 21 => (fromLimbs [4611686042049708053, 2305843018877370371, 5188146771804553216, 1224980894645747712, 198158383763685376, 1247497114542407680, 5211790668776079368, 1230890073158243329, 914793674604557, 281474976825344, 57904850841600, 12094627917312, 3573412791424, 1030794388128, 154618822776, 713131052])
  | 6, 22 => (fromLimbs [13835058070314549265, 8070450533075259525, 2749455340763353361, 576460752806739968, 421828190223204352, 101507034853146624, 20266198327885824, 9373961149396287488, 1577387960206660, 193514046562304, 39582561777664, 23089744194560, 4947802326784, 1059381068480, 309237645352, 2])
  | 6, 23 => (fromLimbs [9223372077656965142, 5764607532697911300, 6052952835329359873, 1513209475447989256, 5026017184254525440, 68301800878374980, 23643898050510848, 925832347254784, 1055531162796032, 158329674555392, 3766192362993260544, 20890720928768, 2328490749725440, 824633721568, 154618822808, 664110])
  | 6, 24 => (fromLimbs [13835129023174279182, 4611686028091078725, 1200778919255474176, 1513209475534684160, 144115188226850816, 94575592204140544, 10133099170496512, 4762275130967982080, 310614334096704, 365161005894000640, 48378511652864, 3298534887936, 4617462302763911040, 1168231104817, 257704888496, 14])
  | 6, 25 => (fromLimbs [9223372045444710402, 13835517794487107588, 4335321643300683776, 1534049773579927552, 270215977703375058, 85568392936816640, 20266198334177280, 2384374527716360192, 140737489076225, 323978111664128, 92416151337875456, 10353027328660, 3023766588160, 206158430560, 257698433096, 1712682])
  | 6, 26 => (fromLimbs [13835058083199451152, 8070609004193120258, 5188189139241028881, 216172782482882560, 198161134707015680, 103582791452590080, 10133099163680768, 1228638273344765952, 1618481116250125, 1301944912792707072, 4398046543872, 3298534892032, 5772436048768, 343615873696, 309244495960, 30])
  | 6, 27 => (fromLimbs [9223372064772063233, 3458764522095907973, 3170534140084748289, 1513209475366912000, 72057905620516946, 2409425800680964096, 602356450172884048, 6473924464809217, 422212465590272, 316659348971520, 3766229377056024576, 23105137346086400, 1099511628469, 1168231104736, 326417514600, 16938])
  | 6, 28 => (fromLimbs [13835058074609516555, 1152921509438689349, 3170534138205700097, 216201516183204932, 306244774854131712, 99079191833608192, 24956749567492096, 13985365693955964928, 1055531163419972, 5485753782044344320, 74766790725716, 12094627910656, 2473901165440, 5766051525398888608, 154618822690, 115242])
  | 6, 29 => (fromLimbs [9989090675527778306, 9223409568963364933, 6629301987470999552, 1585267069572612096, 9619688943846246658, 1256504451240902964, 9007199266275333, 6473924465524736, 1337006139736064, 14992887779795427328, 92358976735232, 3298534891008, 1924145349760, 1580547965024, 427005648568448, 16942])
  | 6, 30 => (fromLimbs [13835111426693267479, 8070450537079773253, 6064703900518188321, 216172782417154824, 129091877981913088, 81064836823252992, 3377699724722176, 5957708119932928, 633346758180864, 297642195685662720, 39582418648148, 20890720928256, 4617462450942970496, 1042202247881, 1513500141003540664, 1241621547])
  | 6, 31 => (fromLimbs [13835058063872098325, 5764607528939814915, 6052837901736083457, 216172782348669444, 9629399867029716992, 1204326019380101428, 16888498611552465, 1228638273344503808, 1266637395689485, 149023407982370816, 17592186075136, 347364310516765184, 824633721381, 893353197984, 17180264616, 2315371562])
  | 6, 32 => (fromLimbs [4611686042049708035, 2305843020487983107, 6052837901601865729, 1369094286821294080, 54043195645886464, 58548032687308800, 4923560292634329088, 1970324838023187, 70368744472576, 228698418700288, 39582418630656, 23089744192512, 235389301169916800, 1305670058240, 301352489136, 1241556010])
  | 6, 33 => (fromLimbs [5945465140567613718, 2306153214300389378, 6052837899722817536, 648518346380477192, 342273571713712128, 2409425800674672640, 9535246311054922832, 6473924465524737, 914793674604544, 376617365053440, 4398046513152, 13194139542528, 4947802325248, 206158430272, 120259084440, 8])
  | 6, 34 => (fromLimbs [9223372051887161347, 10709588787496752261, 4442803852986551312, 1657334567368916992, 9601674405704892449, 103582791474434064, 21392098234728448, 563062194438144, 914793675063296, 369435907088384, 109313447787255808, 9895604651008, 235389221710334208, 1334258975392, 292057776216, 1712682])
  | 6, 35 => (fromLimbs [4611686047502361109, 12682136563023347712, 5188146771133464576, 1513209475098476544, 54043195724857426, 81064793311543296, 19140298417897472, 6473927185137664, 4918845587040468992, 5841555744792625155, 74766790707200, 4630288148881222144, 6322191860917, 274877907232, 360777252936, 16940])
  | 6, 36 => (fromLimbs [13835058096973566486, 6917698501300196485, 2594073387110289681, 792633535188959232, 36029280395722752, 76561193667395584, 314126074015907840, 2533316165763073, 633318698156032, 369699789723557888, 307471829637798480, 76867957409456640, 6832090377094528, 893353198240, 14711826356895832, 38])
  | 6, 37 => (fromLimbs [4611686065672360213, 4082522144456572933, 3170534140218966016, 738210884, 378302577181196288, 1252000696436260864, 4924686641494753489, 2533274792099892, 1125899907530752, 167813134336000, 48559538874368, 941545891725059072, 2313385216768, 5766051525399552736, 377957122084, 18])
  | 6, 38 => (fromLimbs [9224612857201557525, 3458925191231438853, 2594073385768058880, 648518347079548928, 5026017184304857088, 1252000696436260884, 601230550265495569, 2649825777423635, 1172413646744780800, 158329674547200, 3766183566900205568, 14748928453120, 2473901163648, 962072674848, 426988468699160, 148010])
  | 6, 39 => (fromLimbs [4611686057082093579, 6917529037304758274, 6460978885977702401, 1369095944879997188, 261912951345119232, 51414401783169024, 23643898044743680, 13909648924110749696, 3784571799363551232, 334251534904592, 79164837218304, 3298534894080, 13583641527453952, 1236950581280, 56505831592, 30])
  | 6, 40 => (fromLimbs [38654705683, 17293822578229510146, 3170541871428534272, 648518347113103360, 5026017184304857088, 103582877909778480, 5211790668786565120, 6473924467266563, 281474977005568, 15064734267600920576, 17592186089472, 9895604655616, 6047313955456, 21411133525065824, 10669951484967815352, 6])
  | 6, 41 => (fromLimbs [13835058085346934787, 17293822580913864709, 6052837900393906176, 792633534752752004, 9619688804138876928, 13510798905786676, 20266198332604416, 5911013200363520, 633318698352640, 369709273183338496, 79164837204816, 23682479303680, 14713194306669312, 58847374147060288, 360777253048, 16940])
  | 6, 42 => 0xd110d
  | 7, 0 => (fromLimbs [9223372043297251607, 3458764515431153669, 2594082768660987904, 1585267069572612096, 234187354753990753, 90072147751337984, 3377699722100736, 6192449490649088, 1460714391640604672, 387028093050880, 79164837246976, 14293651167744, 6322199235200, 68719477088, 286250982836392, 44])
  | 7, 1 => (fromLimbs [13835058100379320331, 8070490264453519429, 6629298652697330193, 1585295665498428484, 270215977659006976, 94575695837003776, 23643898055753728, 2384374530436890624, 422214890127360, 387028531462144, 96757074143232, 45341660531534848, 824633723648, 343597384384, 145513491988552, 33326])
  | 7, 2 => (fromLimbs [4611686029164806165, 6917687507102471237, 6341110643847856129, 648518346811122436, 54043195712995328, 94575609935560704, 5629665035681792, 9301340605405462528, 1337006139637760, 5481285366789103616, 92359128295424, 63356059015710720, 1099511628032, 618476348096, 395136991304, 42])
  | 7, 3 => (fromLimbs [4611827355063697686, 2306001488138207235, 6629338271086280705, 1585269414658310276, 18014538272079872, 9007199298781184, 25895998651367424, 6473924467097600, 1125899907268608, 404625113128960, 217391040997398528, 8796093026816, 2328490749725440, 2833785063482048, 137441609912, 34])
  | 7, 4 => (fromLimbs [4611686063524544515, 5764607530550427653, 6341147477353189393, 1585267069136404480, 198158729533718528, 94576245590720512, 16888498607357952, 78250120871411712, 774056186347521, 1157794540141207552, 73284649014542336, 360593634422166016, 5222680233088, 20285371057177248, 154618955944, 32])
  | 7, 5 => (fromLimbs [13835058100379320323, 6917529039452241921, 6052837902004518913, 1657324663576986500, 5026017184330022912, 13512002053865540, 9537498110875926528, 77968607240126466, 211106510045197, 299067769012224, 92358976776192, 19791209300992, 6047315036800, 1580547965248, 51540068520, 44])
  | 7, 6 => (fromLimbs [13835111430988234753, 9223372041686614017, 6052842334410768384, 1657324663375664132, 378302368883671040, 9007320096833536, 4925812096877723648, 281481992339476, 774056186511360, 437218599761960960, 3766231946049925120, 941557986365680640, 4947802327936, 1580550333120, 51539806376, 41514])
  | 7, 7 => (fromLimbs [4613524996721999881, 3458773459700559941, 6341107895203004417, 792653334954639748, 414331165810360320, 1256504296042659840, 4924686192541696004, 6473924465786881, 1548112372006912, 1013679352134688768, 39582418618368, 324563737891580416, 6831540694715008, 1030792151520, 395136991304, 1704490])
  | 7, 8 => (fromLimbs [4611686037754749205, 5764607525181718530, 2594076721347038737, 1585268727396433920, 414331165776807105, 31525197437730816, 21392098241019904, 2533274793148416, 1618500452515840, 869581758727897088, 74766790692864, 23089744195072, 824643193472, 68719477408, 154619218096, 6])
  | 7, 9 => (fromLimbs [13836325289677815829, 5764607535382265858, 6052837901333431825, 1585267069606166528, 414331165902635008, 1256504296082505728, 24770107333935118, 1125902627504128, 3766487032109826048, 17592186118144, 101155069798400, 25288935353856, 11335140249733760, 21692608501777120, 154618822832, 18])
  | 7, 10 => (fromLimbs [13835058057429647383, 5764612069794000965, 6052837902272973841, 576460752605417988, 414331165902635008, 36028797048324096, 9536372210958598144, 11607183614620336131, 774056186642432, 387028093050880, 96757023287296, 15393171319296, 5772436048640, 1511828488800, 849183753896008, 6])
  | 7, 11 => (fromLimbs [4611704207614738710, 14987979572237041666, 6052837902138736640, 72058977755594752, 54045981007675392, 94575644299493376, 12384898986803200, 78250043526479872, 4631178161647419393, 437236191947980802, 70369952708608, 3298534886912, 4672924419200, 618475290976, 377957122160, 42])
  | 7, 12 => (fromLimbs [4611686067820101911, 6917529039989129285, 6341068277619359745, 720575940681270148, 54043644537077760, 103582791475658752, 12384898986278912, 9301903555358228480, 3478397393446862848, 316659348987904, 253424236062840832, 9312863923612672, 2473901163904, 755932603072, 395136991408, 42])
  | 7, 13 => (fromLimbs [9225202221203849225, 5764607526792333381, 6052837902272954897, 648528938435346756, 5008002785820540928, 103582791437910048, 23643898044219392, 6192449488158720, 1477746052792320, 369435907006464, 92358976765952, 19791209302016, 2474010250112, 1443109544608, 360777253048, 42])
  | 7, 14 => (fromLimbs [13835173001491906583, 6917529038915373125, 6052837902272954369, 576480552874410884, 5008007598323007488, 13510798928248884, 9536372210965938176, 5910974511316996, 595952922367000576, 52776558157824, 61572651157504, 25288780163584, 9083890190779520, 1511855891104, 223338299464, 82474])
  | 7, 15 => (fromLimbs [13835058074609844502, 10376293545219719168, 2594073386439147520, 1513209475366912000, 36031548121678081, 81064793338806272, 14636698800488448, 3096265582313472, 3478397393446141952, 404620851732480, 92358976778240, 14293651165696, 2328215871815936, 21692677221253792, 377957122112, 46])
  | 7, 16 => (fromLimbs [9223372043297226765, 5764638458610004037, 6629298654307945745, 1008806317235634692, 270215977734504448, 1256504296069922816, 9535246311051231250, 13913589573787189252, 633318698352644, 5193037398587654144, 92360185262080, 25288767443456, 5772444469888, 618475291200, 120259084336, 655916])
  | 7, 17 => (fromLimbs [13835058061724614659, 8070758544753819650, 2594081119259328512, 1657324663610540032, 5026017392644325376, 58547448571757120, 2251830023684096, 3096224744996864, 914793674997760, 725448975913771008, 35184372107264, 22824761885338624, 6047313953152, 2270972557796032, 395137190056, 131628])
  | 7, 18 => (fromLimbs [4612355116350054678, 6917988772214734849, 2594115753875605009, 216172782214447104, 396316975690678272, 40532396648431616, 4924686201265324032, 13913589573785616385, 1125909579628548, 365161006330208256, 30786325620736, 18320062742008320, 234263871597087488, 1030792151712, 360777253016, 131630])
  | 7, 19 => (fromLimbs [4611704209761370135, 10376471812132315205, 6052845632945651712, 1585286319649587588, 54043678888427520, 1247497096829861888, 23644052807745676, 844424933146624, 1477744442179584, 246290673999872, 289457431774799872, 937053287213964288, 18090814568696448, 3396803735060576, 377957122224, 33326])
  | 7, 20 => (fromLimbs [9223416616468119831, 5764607535382280261, 2594150388357663761, 1585267069572612096, 396316767393153281, 40532396694568960, 16888498614173696, 78250043528314880, 596023282521243661, 293103411686203392, 65970697709568, 6597069776384, 274877908224, 1374389535392, 426988468699320, 46])
  | 7, 21 => (fromLimbs [4612355120645869846, 1152921513196781573, 3170534138608353281, 1585268452585635840, 162129586610503680, 103582903679582208, 311874274207465472, 78531521223065620, 1477744710582273, 35184372277248, 35184372131840, 9895642541568, 2473974598528, 1511828488864, 395136991408, 131626])
  | 7, 22 => (fromLimbs [9223372039002259459, 3458933987324474437, 288230376554364928, 648520279781277696, 5008005536755482624, 1256504296063631400, 25895697865244690, 2533349988630528, 1196268651446272, 581333794819317760, 39582435944448, 8796093024256, 3023660157696, 58847374147855072, 426988468699144, 14])
  | 7, 23 => (fromLimbs [13835058100379345175, 6917529028177952773, 4611686019635349009, 1657324663207886848, 414331165894246481, 13511486657789952, 3377699731537920, 2533274792886272, 1460784760384487424, 387028093157376, 92359061190656, 25288767443456, 14712839969180032, 1511828488480, 145513494481080, 49710])
  | 7, 24 => (fromLimbs [4611686037755052310, 5764607534308524035, 2594073385768058881, 936750930878005248, 36028797203513344, 1247498884068933632, 16888498612076550, 13913589686026764288, 70368744865800, 369435907121152, 1388326944131033088, 12094653214208, 2473901165440, 755914244192, 377957122088, 6])
  | 7, 25 => (fromLimbs [4611686046344675351, 5764638458073055234, 864692265279344913, 1585277660961964032, 108086391233052961, 13510954083942400, 24769797952110592, 4689654586979254272, 1477743628419072, 404622697218048, 1388331342311761920, 9895634152960, 2473901163904, 22537170870862112, 426971288830096, 33324])
  | 7, 26 => (fromLimbs [19327648022, 10376293552735911937, 6341112292981080064, 144115188444954624, 162129586711166976, 1256504296044756992, 14636698795769866, 1125902627504128, 2901795903654395904, 1157794544841048064, 101155069761536, 24189255818752, 85644809087257344, 21411133525065792, 257698037936, 44])
  | 7, 27 => (fromLimbs [4612918070598443285, 6917529032472998981, 6052837902004520977, 1513211683147878916, 5008002785661157376, 40532396652626496, 25895697863671808, 2533274793148416, 3478256655958507520, 404620279103488, 70368862189568, 19791209304576, 5772438178432, 1443109011936, 360777252920, 26])
  | 7, 28 => (fromLimbs [4611792170692182293, 8070481467286757445, 6052837900393926673, 648518346777568260, 5008003234636234752, 103582791448396336, 311874274196979712, 5910974512103426, 1548112649453568, 10092953793030283264, 4398046537728, 3298534895104, 3023698955008, 2270903828218592, 188978561112, 42])
  | 7, 29 => (fromLimbs [4611686035607281941, 10376293546293477445, 6341068276814053376, 1513210308724785668, 162129586769887232, 99079235332734976, 25895697859477504, 3659174698418176, 5207779650357133312, 404625113145344, 3748221944948856832, 941557986365680640, 6047313954816, 582122687431392, 377957122216, 42])
  | 7, 30 => (fromLimbs [70967892410645, 6917559963216773122, 6341068278424686609, 1513211408303521792, 4989988387311058944, 94575695834906680, 24769797955256320, 16219151108024434688, 3478256655958441984, 5769498150754664450, 3748217546902345728, 324563737895906304, 6047313953920, 893353198272, 5634292717715624, 1704490])
  | 7, 31 => (fromLimbs [4611686063524552981, 8070450537079914565, 2882303761785552896, 1657324663174332416, 288230376227209216, 13510798896791552, 4925812092442247168, 2814759467089924, 985162419175424, 437236191947931648, 101155069769728, 16492687141376, 2473901163904, 58847305427583392, 120259084376, 18])
  | 7, 32 => (fromLimbs [4611844947249725463, 1152921506217459717, 576460755256213505, 1585267069304176640, 396323916374605905, 103582903681679360, 311874278636650496, 15065948128439828500, 70368744275968, 316659820838912, 101155187763200, 9895604660736, 3023656976768, 3959753688482464, 377957122120, 18])
  | 7, 33 => (fromLimbs [4611686020574871555, 1152921511586187333, 4899916397666107392, 648518347113103360, 378302368774619136, 94575695837003776, 9536372210962792448, 2533274792230913, 985163501305856])
  | 8, 0 => (fromLimbs [4611686065672028183, 8070450544595959813, 6052837902004518913, 1585267069572612096, 414331165902635008, 94575592218820608, 23643898055229440])
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom4.dm Dom4.roots 5 s ws hint
  | 2 => checkCutEntry Dom5.dm Dom5.roots 5 s ws hint
  | 3 => checkCutEntry Dom15.dm Dom15.roots 6 s ws hint
  | 4 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | 5 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | 6 => checkCutEntry Dom3.dm Dom3.roots 4 s ws hint
  | 7 => checkCutEntry Dom8.dm Dom8.roots 5 s ws hint
  | 8 => checkCutEntry Dom9.dm Dom9.roots 5 s ws hint
  | 9 => checkCutEntry Dom16.dm Dom16.roots 6 s ws hint
  | 10 => checkCutEntry Dom10.dm Dom10.roots 5 s ws hint
  | 11 => checkCutEntry Dom17.dm Dom17.roots 6 s ws hint
  | 12 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 13 => checkCutEntry Dom18.dm Dom18.roots 6 s ws hint
  | 14 => checkCutEntry Dom12.dm Dom12.roots 4 s ws hint
  | 15 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | 16 => checkCutEntry Dom13.dm Dom13.roots 4 s ws hint
  | 17 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | 18 => checkCutEntry Dom21.dm Dom21.roots 5 s ws hint
  | 19 => checkCutEntry Dom22.dm Dom22.roots 5 s ws hint
  | 20 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | 21 => checkCutEntry Dom23.dm Dom23.roots 7 s ws hint
  | 22 => checkCutEntry Dom24.dm Dom24.roots 7 s ws hint
  | 23 => checkCutEntry Dom25.dm Dom25.roots 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom15.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom17.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom18.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom21.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom22.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom23.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom24.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom25.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4x0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x36 : ∀ i, 36 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x42 : ∀ i, 42 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x54 : ∀ i, 54 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x60 : ∀ i, 60 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x66 : ∀ i, 66 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x72 : ∀ i, 72 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x78 : ∀ i, 78 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x84 : ∀ i, 84 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x90 : ∀ i, 90 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x96 : ∀ i, 96 ≤ i → i < 102 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x102 : ∀ i, 102 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x108 : ∀ i, 108 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x114 : ∀ i, 114 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x120 : ∀ i, 120 ≤ i → i < 126 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x126 : ∀ i, 126 ≤ i → i < 132 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x132 : ∀ i, 132 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x138 : ∀ i, 138 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x144 : ∀ i, 144 ≤ i → i < 147 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 147 → Z 6 i = true := (range_split (range_split (range_split (range_split z6x0 (range_split z6x6 z6x12)) (range_split z6x18 (range_split z6x24 z6x30))) (range_split (range_split z6x36 (range_split z6x42 z6x48)) (range_split z6x54 (range_split z6x60 z6x66)))) (range_split (range_split (range_split z6x72 (range_split z6x78 z6x84)) (range_split z6x90 (range_split z6x96 z6x102))) (range_split (range_split z6x108 (range_split z6x114 z6x120)) (range_split (range_split z6x126 z6x132) (range_split z6x138 z6x144)))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x60 : ∀ i, 60 ≤ i → i < 66 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x66 : ∀ i, 66 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x72 : ∀ i, 72 ≤ i → i < 78 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x78 : ∀ i, 78 ≤ i → i < 84 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x84 : ∀ i, 84 ≤ i → i < 90 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x90 : ∀ i, 90 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x96 : ∀ i, 96 ≤ i → i < 102 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x102 : ∀ i, 102 ≤ i → i < 108 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x108 : ∀ i, 108 ≤ i → i < 114 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x114 : ∀ i, 114 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x120 : ∀ i, 120 ≤ i → i < 126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x126 : ∀ i, 126 ≤ i → i < 132 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x132 : ∀ i, 132 ≤ i → i < 138 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x138 : ∀ i, 138 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x144 : ∀ i, 144 ≤ i → i < 150 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x150 : ∀ i, 150 ≤ i → i < 156 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x156 : ∀ i, 156 ≤ i → i < 162 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x162 : ∀ i, 162 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 162 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x168 : ∀ i, 168 ≤ i → i < 174 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x174 : ∀ i, 174 ≤ i → i < 180 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 174 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x180 : ∀ i, 180 ≤ i → i < 186 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x186 : ∀ i, 186 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x192 : ∀ i, 192 ≤ i → i < 198 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x198 : ∀ i, 198 ≤ i → i < 204 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 198 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x204 : ∀ i, 204 ≤ i → i < 210 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x210 : ∀ i, 210 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 210 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x216 : ∀ i, 216 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x222 : ∀ i, 222 ≤ i → i < 228 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 222 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x228 : ∀ i, 228 ≤ i → i < 234 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x234 : ∀ i, 234 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 234 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x240 : ∀ i, 240 ≤ i → i < 241 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 241 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7x0 z7x6) (range_split z7x12 (range_split z7x18 z7x24))) (range_split (range_split z7x30 z7x36) (range_split z7x42 (range_split z7x48 z7x54)))) (range_split (range_split (range_split z7x60 z7x66) (range_split z7x72 (range_split z7x78 z7x84))) (range_split (range_split z7x90 z7x96) (range_split z7x102 (range_split z7x108 z7x114))))) (range_split (range_split (range_split (range_split z7x120 z7x126) (range_split z7x132 (range_split z7x138 z7x144))) (range_split (range_split z7x150 z7x156) (range_split z7x162 (range_split z7x168 z7x174)))) (range_split (range_split (range_split z7x180 z7x186) (range_split z7x192 (range_split z7x198 z7x204))) (range_split (range_split z7x210 (range_split z7x216 z7x222)) (range_split z7x228 (range_split z7x234 z7x240))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x0 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x6 : ∀ i, 6 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x12 : ∀ i, 12 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x18 : ∀ i, 18 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x24 : ∀ i, 24 ≤ i → i < 29 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → Z 8 i = true := (range_split (range_split z8x0 z8x6) (range_split z8x12 (range_split z8x18 z8x24)))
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
end Dom26

def dom_63 : Nat := Dom26.dm
def roots_63 : List Nat := Dom26.roots
def goal_63 : Nat := Dom26.tar
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := Dom26.lower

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
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [11, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨circuit, by simp [circuit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem tableBits : ∀ r : Fin 64, goal_63.testBit r.val = (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 tableBits (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78586__k10_aux

theorem PEqualNP.Outside.V_meta_78586__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213015890172348544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78586__k10_aux.upper, PEqualNP.Outside.V_meta_78586__k10_aux.lower⟩
