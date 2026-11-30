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

namespace PEqualNP.Outside.V_meta_78022__k10_aux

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
def dm : Nat := 0xcccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17213013553708058752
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
def dm : Nat := 0xf000f00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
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
def dm : Nat := 0x44444444
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(6, 14), (10, 26), (18, 22), (6, 22), (10, 14), (18, 26)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x38233cb0
  | 3, 0 => 0x38233cb0
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x40404040, 0x9, 0x1d)
  | 1 => (0x44004400, 0x12, 0x33)
  | 2 => (0x44440000, 0x24, 0x2e)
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
def dm : Nat := 0xffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17213013553708058752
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
end Dom3

namespace Dom4
def dm : Nat := 0xf0f0f0f
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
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
end Dom4

namespace Dom5
def dm : Nat := 0x55555555
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (12, 14)]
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
  | 3, 0 => 0xe17a4c91
  | 4, 0 => 0xe17a4c91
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
end Dom5

namespace Dom6
def dm : Nat := 0xaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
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
end Dom6

namespace Dom7
def dm : Nat := 0xcccccccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (6, 22)]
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
  | 3, 0 => 0x23afa88d
  | 4, 0 => 0x23afa88d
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
end Dom7

namespace Dom8
def dm : Nat := 0xf0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(5, 7), (28, 30), (6, 7), (13, 29), (21, 22), (6, 14), (13, 14), (6, 22), (21, 29), (28, 29), (13, 7), (21, 7)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 16
  | 4 => 21
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => (fromLimbs [3881621743789404933, 6967316581648979429, 10029814842347470330, 11688631551742549299, 14137005370548135259, 14712042092183732484, 17206313241009028782, 18226549801934152757])
  | 4, 0 => (fromLimbs [2038715332433271733, 2591082104396453993, 5623512342117573341, 8494853238997551311, 8764397604412345639, 11399662419408031106, 11688631551757469560, 12765374746191688054, 13233461306235011334, 15761602086321393515, 3908642768])
  | 5, 0 => 0xa2365c77
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xf0f0, 0x4ed, 0xc65)
  | 1 => (0xf000f0, 0x9b5, 0xc95)
  | 2 => (0x30303030, 0xf5b, 0x308)
  | 3 => (0x50505050, 0x2a6, 0xf2)
  | 4 => (0x80808080, 0x0, 0xc05)
  | 5 => (0xa000a000, 0x448, 0x308)
  | 6 => (0xa080a080, 0x448, 0xf0d)
  | 7 => (0xa0a00000, 0x910, 0x308)
  | 8 => (0xa0a08080, 0x910, 0xf0d)
  | 9 => (0xa0a0a0a0, 0xd59, 0xf0d)
  | 10 => (0xc000c000, 0x0, 0x62)
  | 11 => (0xc0c00000, 0x0, 0x92)
  | 12 => (0xc0c0c0c0, 0xa4, 0xcf7)
  | 13 => (0xe000e000, 0x448, 0x36a)
  | 14 => (0xe0a0e0a0, 0xd59, 0xf6f)
  | 15 => (0xe0e00000, 0x910, 0x39a)
  | 16 => (0xe0e0a0a0, 0xd59, 0xf9f)
  | 17 => (0xe0e0e0e0, 0xdfd, 0xfff)
  | 18 => (0xf0000000, 0x202, 0x30a)
  | 19 => (0xf000c000, 0x202, 0x36a)
  | 20 => (0xf000f000, 0x64a, 0x36a)
  | 21 => (0xf080f080, 0x64a, 0xf6f)
  | 22 => (0xf0a0f0a0, 0xf5b, 0xf6f)
  | 23 => (0xf0c00000, 0x202, 0x39a)
  | 24 => (0xf0c0f000, 0x64a, 0x3fa)
  | 25 => (0xf0c0f0c0, 0x6ee, 0xfff)
  | 26 => (0xf0f00000, 0xb12, 0x39a)
  | 27 => (0xf0f08080, 0xb12, 0xf9f)
  | 28 => (0xf0f0a0a0, 0xf5b, 0xf9f)
  | 29 => (0xf0f0c000, 0xb12, 0x3fa)
  | 30 => (0xf0f0c0c0, 0xbb6, 0xfff)
  | 31 => (0xf0f0f000, 0xf5a, 0x3fa)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 3, 0 => [12,14,20,26]
  | 3, 1 => [12,16,20,26]
  | 3, 2 => [9,12,21,26]
  | 3, 3 => [9,12,20,27]
  | 3, 4 => [8,12,20,26]
  | 3, 5 => [9,12,15,20]
  | 3, 6 => [9,12,20,29]
  | 3, 7 => [9,12,20,26]
  | 3, 8 => [9,12,13,26]
  | 3, 9 => [7,12,20,28]
  | 3, 10 => [9,12,24,26]
  | 3, 11 => [5,12,22,26]
  | 3, 12 => [6,12,20,26]
  | 3, 13 => [9,12,20,23]
  | 3, 14 => [9,12,18,31]
  | 3, 15 => [9,12,19,26]
  | 4, 0 => [4,9,12,20,26]
  | 4, 1 => [5,9,12,20,26]
  | 4, 2 => [9,12,20,26,31]
  | 4, 3 => [9,12,20,26,30]
  | 4, 4 => [2,9,20,26]
  | 4, 5 => [9,12,20,25,26]
  | 4, 6 => [0,9,12,20,26]
  | 4, 7 => [9,12,18,20,26]
  | 4, 8 => [9,12,20,26,28]
  | 4, 9 => [1,9,12,26]
  | 4, 10 => [9,12,20,22,26]
  | 4, 11 => [0,9,12,20]
  | 4, 12 => [3,12,20,26]
  | 4, 13 => [9,12,20,26]
  | 4, 14 => [3,9,12,20,26]
  | 4, 15 => [1,9,12,20,26]
  | 4, 16 => [7,9,12,20,26]
  | 4, 17 => [9,10,12,20,26]
  | 4, 18 => [9,12,17,20,26]
  | 4, 19 => [2,9,12,20,26]
  | 4, 20 => [9,11,12,20,26]
  | 5, 0 => [9,12,20,26]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x0 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x6 : ∀ i, 6 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3x12 : ∀ i, 12 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := (range_split z3x0 (range_split z3x6 z3x12))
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
private theorem z4x18 : ∀ i, 18 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 18 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split (range_split z4x0 z4x6) (range_split z4x12 z4x18))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5x0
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
end Dom8

namespace Dom9
def dm : Nat := 0xff00ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 14)]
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
  | 3, 0 => 0x8299b27f
  | 4, 0 => 0x8299b27f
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
end Dom9

namespace Dom10
def dm : Nat := 0xffff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(17, 25), (24, 26), (18, 22), (28, 29), (18, 26), (21, 23), (21, 29)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9e6f74a
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xaaaa0000, 0x61, 0x69)
  | 1 => (0xcccc0000, 0x14, 0x36)
  | 2 => (0xf0f00000, 0x68, 0x6c)
  | 3 => (0xff000000, 0xa, 0x5b)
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
end Dom10

namespace Dom11
def dm : Nat := 0xffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(17, 25), (21, 23), (3, 7), (24, 25), (9, 11), (13, 29), (6, 14), (12, 14), (18, 22), (6, 22), (28, 22), (6, 7), (18, 26), (24, 26), (10, 14), (5, 7), (13, 14), (19, 11), (10, 26), (19, 22), (13, 25), (21, 22), (3, 11), (21, 29), (28, 29), (19, 25), (21, 7), (9, 25), (10, 11), (19, 23), (20, 22), (1, 11), (1, 25), (2, 7), (2, 11), (2, 22), (6, 23), (13, 7), (13, 11), (19, 7), (19, 26), (21, 25), (28, 14), (28, 25)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 7 => 27
  | 6 => 165
  | 5 => 116
  | 8 => 1
  | 4 => 10
  | _ => 0
def HT : Nat → Nat → Nat
  | 7, 0 => (fromLimbs [962077115466038205, 2173521041473765227, 2319282709728737293, 2705616701674250763, 6241016635104217999, 7131203952768182706, 10364272063280971705, 11370912612812593227, 12978212645236346864, 13370765659800268975, 14353149183117052614, 15408963659190182678, 16402004456774370378, 3935317490])
  | 6, 0 => (fromLimbs [116300730761658740, 527738020616735226, 1179191530489276815, 1260954685606164740, 1376232475437566783, 1483313161266605373, 1597252201194028907, 2172232328051815337, 2191406037071864079, 2862530011881398167, 3217719422178654981, 3346480304090800324, 3662341686655642306, 3998962291167164209, 4237466549663162687, 4588663963990342180, 4795492838602258310, 4952042601300117650, 5037278224478916493, 5179049064811807069, 5418160863600702878, 5505817967862469358, 5662194733540418534, 5878188428430356752, 6155160578654091446, 6233874190943926626, 6390492990925050585, 6406073998421157780, 6536254659034487405, 6644578256874848364, 6683513840532350765, 6798627012864773680])
  | 6, 1 => (fromLimbs [7202604545793911195, 7316460658525716794, 7458648664756181944, 7595157560274423467, 7980512527348161392, 8037132862185962804, 8687922760966212603, 9043399556157783276, 9429665245277050248, 9586042011007223178, 9705330664650639528, 10028017312893722537, 10421454016897017263, 10571100938207663879, 10626396357221711728, 10742731821396058148, 11348175902186763193, 11419002691797227718, 11514669003820262227, 11624240010480768846, 12145323906955514212, 12242797000123969804, 12424803738343249721, 12617280807963765023, 12978212645312776164, 13079423953468221164, 13178749929820916129, 13374064375108632710, 13394744737130123812, 13617733537907483953, 13939954439863592723, 14205169959008103028])
  | 6, 2 => (fromLimbs [14365249205557043490, 14572078080202273573, 14673548014020918316, 14844657020060682736, 14990418688161213600, 15587884562308680616, 15632241876450669039, 15814386959860484070, 16196054409755194704, 16835541470780498374, 16965682467418680818, 16981303138938139430, 17215366036143051080, 17396331468134077449, 17587737609112166996, 17752637080289182444, 18105553353388691763, 18387467808346732111, 4289594139])
  | 5, 0 => (fromLimbs [383942837661271426, 452742900888414307, 775094163745022663, 1186474940446221927, 1513327672623010510, 1683040565199853526, 1750287473758510612, 1966282281062573813, 2120168627141543164, 2425666957975291711, 2704625294437982857, 2859854608060467090, 3093670020641494279, 3673925015853139764, 3941700872371555570, 4157695679711645203, 4682745218242680742, 4835831738412604555, 5658599884497822608, 5802425583279890891, 6050961644098523158, 6449043496945543257, 6683513840521501588, 6858535046365449776, 7205017668884066694, 8222760326416904927, 8458073351280198944, 8776789761840778663, 8953019743303591521, 9193488996573831719, 9575283633275189718, 9856633776886898277])
  | 5, 1 => (fromLimbs [10136206924926253656, 10844185825120148661, 11003349238677012173, 11191515260670093726, 11505700407733699828, 11847518227599467286, 12242797000043050766, 12611859708822582031, 12682930233510023172, 12879939236657172453, 13118443495109291580, 13691578946395277101, 13776145220444818647, 14052657242251001888, 14456864843685191234, 15023809387358019185, 15682633963216160701, 15702891498618545841, 16131772347109820530, 16166644277596050479, 16521552912987248806, 16929564755952789883, 17230953791009047043, 17466690617339427710, 17561332541040080326, 18363509656020720523])
  | 8, 0 => 0x1f16380d
  | 4, 0 => (fromLimbs [1175600302124316964, 6565394169555108220, 7508599190219299742, 14120868081680080643, 16031305695807013388])
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x3f3f, 0x6f9855c0b4, 0x4490420010)
  | 1 => (0x5555, 0x1e10044ac0, 0x400000140c0)
  | 2 => (0x7777, 0x7f9815caf0, 0x400000140c0)
  | 3 => (0xaaaa, 0x6188518034, 0xe694428814)
  | 4 => (0xf0f0, 0x7000118ae0, 0x4a20401c8c4)
  | 5 => (0xff00, 0x60181540b0, 0x444904340d0)
  | 6 => (0xffff, 0x7f9855caf4, 0x4e69443c8d4)
  | 7 => (0xff00ff, 0x39fe6ea9b47, 0xba64288f06)
  | 8 => (0xff33ff, 0x3ffeefb9bf7, 0xba64288f06)
  | 9 => (0xff55ff, 0x39ff6eedbc7, 0x4ba6429cfc6)
  | 10 => (0xf0f0f0f, 0x18fba4e711d, 0xb459a563019)
  | 11 => (0x11115555, 0xc1e51046ec8, 0x400000140c0)
  | 12 => (0x11ff11ff, 0xf9fe7eabfcf, 0xba64288f06)
  | 13 => (0x15151515, 0xc0e51047588, 0x10000043000)
  | 14 => (0x33333333, 0xe61cdb1a4bb, 0xa010b900029)
  | 15 => (0x333333ff, 0xe7fcdf1aeff, 0xaa30f90882d)
  | 16 => (0x33337777, 0xe7fddb5eefb, 0xe010b9140e9)
  | 17 => (0x33773377, 0xe7fcdb1bffb, 0xa094bb80729)
  | 18 => (0x33ff33ff, 0xfffeffbbfff, 0xabb6fb88f2f)
  | 19 => (0x3f3f3f3f, 0xfeffffff5bf, 0xb459bd63039)
  | 20 => (0x50505050, 0xc1041000ec0, 0x408402947c0)
  | 21 => (0x55005500, 0xc0011046488, 0x500000570c0)
  | 22 => (0x55550000, 0xc0041003508, 0x108402c3700)
  | 23 => (0x55555555, 0xc1e51047fc8, 0x508402d77c0)
  | 24 => (0x88888888, 0x180224a0004, 0xf6b4428816)
  | 25 => (0x88cc88cc, 0x19e224a1b44, 0xfef46a8f16)
  | 26 => (0x88ff88ff, 0x39fe6ea9b47, 0xfef46a8f16)
  | 27 => (0xa0a0a0a0, 0x26004b18022, 0xb225808826)
  | 28 => (0xaa00aa00, 0x6008110030, 0xa459bd20039)
  | 29 => (0xaa88aa88, 0x1e02a5b0034, 0xaf7bfd2883f)
  | 30 => (0xaaaa0000, 0x38026aa0003, 0xa112b90002b)
  | 31 => (0xaaaa8888, 0x38026ea0007, 0xaf7bfd2883f)
  | 32 => (0xaaaaaaaa, 0x3e1aefb8037, 0xaf7bfd2883f)
  | 33 => (0xaaff00ff, 0x39fe6ea9b47, 0xabb6fb88f2f)
  | 34 => (0xaaffaaff, 0x3ffeefb9b77, 0xafffffa8f3f)
  | 35 => (0xc0c0c0c0, 0x1000000a40, 0x4ba6429cfc6)
  | 36 => (0xc888c888, 0x180224a0004, 0x4f6b443c8d6)
  | 37 => (0xcc008800, 0x0, 0x14490463010)
  | 38 => (0xcc00cc00, 0x10044000, 0x544904770d0)
  | 39 => (0xcc88cc88, 0x180324e4004, 0x5f6b447f8d6)
  | 40 => (0xccc0c8c0, 0x1000000a40, 0x5fef46fffd6)
  | 41 => (0xcccc0000, 0x180220a1100, 0x118602c3702)
  | 42 => (0xcccc00cc, 0x19e224a1b44, 0x1ba642cbf06)
  | 43 => (0xcccc8888, 0x180224a1104, 0x1fef46ebf16)
  | 44 => (0xccccc000, 0x180220a1100, 0x518602d77c2)
  | 45 => (0xcccccc00, 0x180320e5100, 0x55cf06f77d2)
  | 46 => (0xcccccccc, 0x19e324e5b44, 0x5fef46fffd6)
  | 47 => (0xccff00ff, 0x39fe6ea9b47, 0x1ba642cbf06)
  | 48 => (0xccffccff, 0x39ff6eedb47, 0x5fef46fffd6)
  | 49 => (0xe000e000, 0x6000110020, 0x400018140e0)
  | 50 => (0xe0e0a0a0, 0x26004b18022, 0xba65a88f26)
  | 51 => (0xe0e0e0e0, 0x27004b18a62, 0x4ba65a9cfe6)
  | 52 => (0xeaeaeaea, 0x3f1aefb8a77, 0xefffffbcfff)
  | 53 => (0xee00aa00, 0x6008110030, 0xb459bd63039)
  | 54 => (0xee00ee00, 0x6018154030, 0xf459bd770f9)
  | 55 => (0xeeaaeeaa, 0x3e1beffc037, 0xff7bfd7f8ff)
  | 56 => (0xeeee0000, 0x38026aa1103, 0xb196bbc372b)
  | 57 => (0xeeeeaaaa, 0x3e1aefb9137, 0xbfffffebf3f)
  | 58 => (0xeeeeeeee, 0x3ffbeffdb77, 0xfffffffffff)
  | 59 => (0xf000c000, 0xc0001000400, 0x400018140e0)
  | 60 => (0xf000f000, 0xc60011104a0, 0x400018140e0)
  | 61 => (0xf0c0f0c0, 0xc7001110ee0, 0x4ba65a9cfe6)
  | 62 => (0xf0f00000, 0xe0045a00402, 0x1861a80722)
  | 63 => (0xf0f08080, 0xe0045a00402, 0xba65a88f26)
  | 64 => (0xf0f0a0a0, 0xe6045b18422, 0xba65a88f26)
  | 65 => (0xf0f0c0c0, 0xe1045a00e42, 0x4ba65a9cfe6)
  | 66 => (0xf0f0f0f0, 0xe7045b18ee2, 0x4ba65a9cfe6)
  | 67 => (0xf333f333, 0xe61cdb1a4bb, 0xe010b9140e9)
  | 68 => (0xf3f3f3f3, 0xe71cdb1aefb, 0xebb6fb9cfef)
  | 69 => (0xf888f888, 0xde0235b04a4, 0x4f6b5c3c8f6)
  | 70 => (0xfaaaf000, 0xfe027bb04a3, 0xe112b9140eb)
  | 71 => (0xfaaafaaa, 0xfe1affb84b7, 0xef7bfd3c8ff)
  | 72 => (0xfafaaaaa, 0xfe1effb8437, 0xafffffa8f3f)
  | 73 => (0xfcccf000, 0xde0231b15a0, 0x51861ad77e2)
  | 74 => (0xff000000, 0xc0001002408, 0xb010b943029)
  | 75 => (0xff008800, 0xc0001002408, 0xb459bd63039)
  | 76 => (0xff00aa00, 0xc6009112438, 0xb459bd63039)
  | 77 => (0xff00cc00, 0xc0011046408, 0xf459bd770f9)
  | 78 => (0xff00ea00, 0xc6009112438, 0xf459bd770f9)
  | 79 => (0xff00ff00, 0xc60191564b8, 0xf459bd770f9)
  | 80 => (0xff33ff33, 0xe61ddb5e4bb, 0xf459bd770f9)
  | 81 => (0xffaaaaaa, 0xfe1affba43f, 0xbf7bfd6b83f)
  | 82 => (0xffaaffaa, 0xfe1bfffe4bf, 0xff7bfd7f8ff)
  | 83 => (0xffc0eac0, 0xc7009112e78, 0xfffffffffff)
  | 84 => (0xffcc0000, 0xd80230a3508, 0xb196bbc372b)
  | 85 => (0xffccffcc, 0xdfe3b5f7ffc, 0xfffffffffff)
  | 86 => (0xfff0faf0, 0xe704db1aefa, 0xfffffffffff)
  | 87 => (0xffff0000, 0xf8067aa350b, 0xb196bbc372b)
  | 88 => (0xffff00ff, 0xf9fe7eabf4f, 0xbbb6fbcbf2f)
  | 89 => (0xffff8888, 0xf8067ea350f, 0xbfffffebf3f)
  | 90 => (0xffffa0a0, 0xfe067bbb52b, 0xbbb6fbcbf2f)
  | 91 => (0xffffaa00, 0xfe06fbb353b, 0xb5dfbfe373b)
  | 92 => (0xffffaaaa, 0xfe1effbb53f, 0xbfffffebf3f)
  | 93 => (0xffffc0c0, 0xf9067aa3f4b, 0xfbb6fbdffef)
  | 94 => (0xffffcc00, 0xf8077ae750b, 0xf5dfbff77fb)
  | 95 => (0xffffcccc, 0xf9e77ee7f4f, 0xfffffffffff)
  | 96 => (0xffffeaea, 0xff1effbbf7f, 0xfffffffffff)
  | 97 => (0xfffff000, 0xfe067bb35ab, 0xf196bbd77eb)
  | 98 => (0xffffff00, 0xfe07fbf75bb, 0xf5dfbff77fb)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 7, 0 => [32,46,66,79,82,87]
  | 7, 1 => [32,46,58,66,79,87]
  | 7, 2 => [23,46,66,79,87]
  | 7, 3 => [32,41,46,66,79,87]
  | 7, 4 => [32,46,66,79,87]
  | 7, 5 => [24,32,46,66,79,87]
  | 7, 6 => [27,32,46,66,79,87]
  | 7, 7 => [32,46,66,79,85,87]
  | 7, 8 => [28,32,46,66,79,87]
  | 7, 9 => [32,46,60,66,79,87]
  | 7, 10 => [10,32,46,79,87]
  | 7, 11 => [6,32,46,66,79,87]
  | 7, 12 => [14,32,46,66,79,87]
  | 7, 13 => [30,32,46,66,79,87]
  | 7, 14 => [14,32,66,79,87]
  | 7, 15 => [32,38,46,66,79,87]
  | 7, 16 => [32,46,66,79,87,98]
  | 7, 17 => [6,32,46,66,79]
  | 7, 18 => [23,32,46,66,79,87]
  | 7, 19 => [32,46,66,79,87,92]
  | 7, 20 => [32,35,46,66,79,87]
  | 7, 21 => [32,35,46,79,87]
  | 7, 22 => [7,32,46,66,79,87]
  | 7, 23 => [32,46,66,74,79,87]
  | 7, 24 => [32,46,62,66,79,87]
  | 7, 25 => [32,46,66,79,87,95]
  | 7, 26 => [7,32,46,66,87]
  | 6, 0 => [7,28,32,46,66,87]
  | 6, 1 => [7,32,46,48,66,87]
  | 6, 2 => [32,46,66,76,79,87]
  | 6, 3 => [1,32,46,66,79,87]
  | 6, 4 => [32,41,46,66,79,82,87]
  | 6, 5 => [10,32,46,74,79,87]
  | 6, 6 => [14,32,38,66,79,87]
  | 6, 7 => [32,46,52,66,79,87]
  | 6, 8 => [6,7,32,46,66,79,87]
  | 6, 9 => [32,39,46,66,79,87]
  | 6, 10 => [23,41,46,66,79,87]
  | 6, 11 => [5,32,46,66,79,87]
  | 6, 12 => [23,46,66,79,87]
  | 6, 13 => [20,23,46,66,79,87]
  | 6, 14 => [32,46,60,66,79,87,95]
  | 6, 15 => [10,32,46,79,87,95]
  | 6, 16 => [3,6,32,46,66,79]
  | 6, 17 => [14,32,66,79,87,98]
  | 6, 18 => [7,10,32,46,87]
  | 6, 19 => [6,14,32,66,79]
  | 6, 20 => [32,46,66,79,87,94]
  | 6, 21 => [28,46,66,79,87,92]
  | 6, 22 => [14,32,66,79,87,92]
  | 6, 23 => [6,7,32,46,66,87]
  | 6, 24 => [7,14,32,46,66,79,87]
  | 6, 25 => [6,32,38,46,66,79]
  | 6, 26 => [32,46,66,79,84]
  | 6, 27 => [14,32,35,66,79,87]
  | 6, 28 => [32,38,46,66,79,87,92]
  | 6, 29 => [14,32,35,79,87]
  | 6, 30 => [32,46,56,66,79]
  | 6, 31 => [7,30,32,46,66,79,87]
  | 6, 32 => [6,32,46,66,79,98]
  | 6, 33 => [7,14,32,66,79,87]
  | 6, 34 => [23,32,46,66,79,87,98]
  | 6, 35 => [46,57,66,79,87]
  | 6, 36 => [32,46,58,60,66,79,87]
  | 6, 37 => [32,35,38,46,79,87]
  | 6, 38 => [32,46,51,79,87]
  | 6, 39 => [10,32,46,58,79,87]
  | 6, 40 => [7,14,32,46,66,87]
  | 6, 41 => [19,32,46,79,87]
  | 6, 42 => [23,46,60,66,79,87]
  | 6, 43 => [6,23,32,46,66,79]
  | 6, 44 => [6,32,46,66,79,82,87]
  | 6, 45 => [6,32,46,66,79,92]
  | 6, 46 => [10,23,46,79,87]
  | 6, 47 => [29,46,66,79,87]
  | 6, 48 => [7,32,34,46,66,87]
  | 6, 49 => [32,46,66,79,87,97]
  | 6, 50 => [32,41,46,60,66,79,87]
  | 6, 51 => [32,46,66,79,87,90]
  | 6, 52 => [24,32,46,60,66,79,87]
  | 6, 53 => [10,32,41,46,79,87]
  | 6, 54 => [6,23,46,66,79,87]
  | 6, 55 => [6,32,35,46,66,79]
  | 6, 56 => [32,35,38,79,87]
  | 6, 57 => [10,24,32,46,79,87]
  | 6, 58 => [7,30,32,46,66,87]
  | 6, 59 => [6,32,35,46,79]
  | 6, 60 => [32,46,55,66,79,87]
  | 6, 61 => [18,32,46,66,79,87]
  | 6, 62 => [7,14,32,66,87]
  | 6, 63 => [32,35,46,66,79,87,92]
  | 6, 64 => [32,35,46,79,87,92]
  | 6, 65 => [6,7,32,46,66,79]
  | 6, 66 => [21,23,46,66,79,87]
  | 6, 67 => [6,27,32,46,66,79,87]
  | 6, 68 => [7,23,32,46,66,79,87]
  | 6, 69 => [31,46,66,79,87]
  | 6, 70 => [7,32,38,46,66,87]
  | 6, 71 => [7,32,46,66,79,87,92]
  | 6, 72 => [23,32,46,66,74,79,87]
  | 6, 73 => [21,32,46,66,79,87]
  | 6, 74 => [10,28,32,46,79,87]
  | 6, 75 => [32,46,66,77,79,87]
  | 6, 76 => [4,6,32,46,66,79]
  | 6, 77 => [6,28,32,46,66,79,87]
  | 6, 78 => [23,32,46,62,66,79,87]
  | 6, 79 => [14,32,66,79,82,87]
  | 6, 80 => [6,7,32,46,66]
  | 6, 81 => [7,23,32,46,66,87]
  | 6, 82 => [14,32,66,79,80,87]
  | 6, 83 => [7,32,46,66,87,92]
  | 6, 84 => [22,23,46,66,79,87]
  | 6, 85 => [32,34,46,66,79,87]
  | 6, 86 => [14,23,66,79,87]
  | 6, 87 => [32,46,66,77,87]
  | 6, 88 => [14,32,68,79,87]
  | 6, 89 => [32,46,64,66,79,87,92]
  | 6, 90 => [7,32,35,46,87]
  | 6, 91 => [14,32,66,79,87]
  | 6, 92 => [32,46,66,79,87,91]
  | 6, 93 => [7,32,46,66,79,87,95]
  | 6, 94 => [23,38,46,66,79,87]
  | 6, 95 => [32,43,46,66,79,87,92]
  | 6, 96 => [6,32,46,60,66,79,87]
  | 6, 97 => [6,10,32,46,79,87]
  | 6, 98 => [32,38,46,66,79,87]
  | 6, 99 => [32,35,46,79,87,93]
  | 6, 100 => [6,32,46,66,79,82]
  | 6, 101 => [32,46,66,76,79,87,92]
  | 6, 102 => [23,46,66,79,87,98]
  | 6, 103 => [7,32,46,66,74,87]
  | 6, 104 => [32,46,65,79,87]
  | 6, 105 => [32,38,46,66,79,87,94]
  | 6, 106 => [5,6,32,46,66,79]
  | 6, 107 => [6,23,46,66,79]
  | 6, 108 => [24,32,46,66,79,87,98]
  | 6, 109 => [32,46,66,71,79,87]
  | 6, 110 => [32,46,66,79,87,89]
  | 6, 111 => [7,32,46,66,87,95]
  | 6, 112 => [23,46,66,79,87,92]
  | 6, 113 => [6,32,46,66,79]
  | 6, 114 => [6,24,32,46,66,79]
  | 6, 115 => [32,46,66,79,81,87]
  | 6, 116 => [6,27,32,46,66,79]
  | 6, 117 => [14,32,46,60,66,79,87]
  | 6, 118 => [32,46,66,79,87,92]
  | 6, 119 => [32,35,46,52,79,87]
  | 6, 120 => [23,35,46,66,79,87]
  | 6, 121 => [10,14,32,46,79,87]
  | 6, 122 => [7,32,46,66,87,88]
  | 6, 123 => [23,35,46,79,87]
  | 6, 124 => [7,32,46,58,66,79,87]
  | 6, 125 => [32,46,66,74,79,92]
  | 6, 126 => [7,23,46,66,79,87]
  | 6, 127 => [32,46,54,66,79,87]
  | 6, 128 => [32,35,46,79,87]
  | 6, 129 => [30,32,46,60,66,79,87]
  | 6, 130 => [6,28,32,46,66,79]
  | 6, 131 => [14,32,60,66,79,87]
  | 6, 132 => [10,30,32,46,79,87]
  | 6, 133 => [23,46,66,74,79,87]
  | 6, 134 => [10,14,32,79,87]
  | 6, 135 => [7,32,41,46,66,79,87]
  | 6, 136 => [32,46,61,79,87]
  | 6, 137 => [7,24,32,46,66,79,87]
  | 6, 138 => [23,46,62,66,79,87]
  | 6, 139 => [10,32,38,46,79,87]
  | 6, 140 => [7,32,46,58,66,87]
  | 6, 141 => [30,46,66,79,92]
  | 6, 142 => [32,38,46,55,66,79,87]
  | 6, 143 => [18,32,38,46,66,79,87]
  | 6, 144 => [7,23,46,66,87]
  | 6, 145 => [32,46,54,66,87]
  | 6, 146 => [32,46,57,66,79,87]
  | 6, 147 => [7,32,41,46,66,87]
  | 6, 148 => [7,32,46,66,87]
  | 6, 149 => [28,32,46,66,74,79,87]
  | 6, 150 => [6,32,46,60,66,79]
  | 6, 151 => [7,24,32,46,66,87]
  | 6, 152 => [6,10,32,46,79]
  | 6, 153 => [23,32,46,60,66,79,87]
  | 6, 154 => [32,46,60,66,79,87,92]
  | 6, 155 => [32,46,66,79,87,88]
  | 6, 156 => [10,23,32,46,79,87]
  | 6, 157 => [10,32,46,79,87,92]
  | 6, 158 => [32,45,46,66,79,87]
  | 6, 159 => [32,46,66,79,87,93]
  | 6, 160 => [32,43,46,66,79,87]
  | 6, 161 => [6,23,32,46,66,79,87]
  | 6, 162 => [32,46,66,72,79,87]
  | 6, 163 => [32,46,66,79,89]
  | 6, 164 => [23,46,66,79,82,87]
  | 5, 0 => [18,32,35,46,79,87]
  | 5, 1 => [32,46,66,76,79,87]
  | 5, 2 => [8,32,46,66,79,87]
  | 5, 3 => [7,14,32,35,87]
  | 5, 4 => [24,32,45,66,79,87]
  | 5, 5 => [7,32,46,56,66]
  | 5, 6 => [7,46,57,66,87]
  | 5, 7 => [30,46,60,66,79,92]
  | 5, 8 => [10,30,46,79,92]
  | 5, 9 => [32,44,46,66,79,87]
  | 5, 10 => [30,32,46,66,79,97]
  | 5, 11 => [7,31,46,66,79,87]
  | 5, 12 => [18,32,35,79,87]
  | 5, 13 => [32,46,54,60,66,87]
  | 5, 14 => [7,10,23,46,87]
  | 5, 15 => [10,32,46,54,87]
  | 5, 16 => [32,33,46,66,79,87]
  | 5, 17 => [32,46,59,66,77,87]
  | 5, 18 => [6,14,23,66,79]
  | 5, 19 => [8,32,46,66,87]
  | 5, 20 => [32,39,41,66,79,87]
  | 5, 21 => [17,32,46,66,79,87]
  | 5, 22 => [1,30,46,66,79]
  | 5, 23 => [6,7,32,35,46]
  | 5, 24 => [28,46,66,79,81,87]
  | 5, 25 => [12,32,46,54,66,87]
  | 5, 26 => [15,32,46,66,79,87]
  | 5, 27 => [7,31,46,66,87]
  | 5, 28 => [28,46,66,74,79,92]
  | 5, 29 => [32,46,60,66,79,89]
  | 5, 30 => [32,46,49,54,66,87]
  | 5, 31 => [10,32,46,79,89]
  | 5, 32 => [7,32,46,66,77,87]
  | 5, 33 => [19,23,46,79,87]
  | 5, 34 => [32,41,46,66,79,88]
  | 5, 35 => [11,46,66,79,87]
  | 5, 36 => [32,36,46,66,79,87]
  | 5, 37 => [9,32,46,66,79,87]
  | 5, 38 => [23,35,38,79,87]
  | 5, 39 => [32,35,43,79,87,92]
  | 5, 40 => [6,23,35,46,79]
  | 5, 41 => [7,14,23,66,87]
  | 5, 42 => [32,46,60,66,76,87]
  | 5, 43 => [32,46,66,73,79,87]
  | 5, 44 => [7,14,32,68,87]
  | 5, 45 => [18,32,46,66,79,87]
  | 5, 46 => [7,14,32,66,87]
  | 5, 47 => [32,46,47,66,79,87]
  | 5, 48 => [6,10,14,32,79]
  | 5, 49 => [32,35,38,79,87,94]
  | 5, 50 => [12,32,46,66,79,87]
  | 5, 51 => [8,32,46,66,77,87]
  | 5, 52 => [13,32,35,46,79,87]
  | 5, 53 => [6,7,23,46,66]
  | 5, 54 => [32,46,56,60,66,79]
  | 5, 55 => [10,32,46,56,79]
  | 5, 56 => [30,46,66,71,79,87]
  | 5, 57 => [46,57,60,66,79,87]
  | 5, 58 => [10,46,57,79,87]
  | 5, 59 => [6,7,32,46,66]
  | 5, 60 => [32,46,63,66,79,89]
  | 5, 61 => [12,32,46,66,87]
  | 5, 62 => [7,23,35,46,87]
  | 5, 63 => [7,30,46,66,79,92]
  | 5, 64 => [32,35,46,79,92,93]
  | 5, 65 => [32,38,43,66,79,87]
  | 5, 66 => [7,32,46,54,66,87]
  | 5, 67 => [32,35,38,55,79,87]
  | 5, 68 => [18,32,35,38,79,87]
  | 5, 69 => [7,10,14,32,87]
  | 5, 70 => [32,46,66,74,79,91]
  | 5, 71 => [32,37,46,66,79,87]
  | 5, 72 => [31,46,60,66,79,87]
  | 5, 73 => [32,38,46,66,76,87]
  | 5, 74 => [10,31,46,79,87]
  | 5, 75 => [7,30,46,66,92]
  | 5, 76 => [32,42,46,66,79,87]
  | 5, 77 => [6,23,46,66,79]
  | 5, 78 => [32,35,46,76,79,87]
  | 5, 79 => [7,32,46,66,79,89]
  | 5, 80 => [1,32,35,46,79,87]
  | 5, 81 => [30,46,64,66,79,92]
  | 5, 82 => [35,46,52,79,87,92]
  | 5, 83 => [32,35,43,66,79,87]
  | 5, 84 => [32,46,53,66,79,87]
  | 5, 85 => [32,35,43,79,87]
  | 5, 86 => [6,7,10,32,46]
  | 5, 87 => [32,35,46,79,87,96]
  | 5, 88 => [14,19,32,79,87]
  | 5, 89 => [30,46,66,76,79,92]
  | 5, 90 => [32,46,60,66,77,87]
  | 5, 91 => [10,14,23,79,87]
  | 5, 92 => [10,32,46,77,87]
  | 5, 93 => [32,46,66,75,79,89]
  | 5, 94 => [7,32,46,66,89]
  | 5, 95 => [32,46,76,79,86,87]
  | 5, 96 => [26,32,46,66,79,87]
  | 5, 97 => [25,32,46,66,79,87]
  | 5, 98 => [46,53,57,66,79,87]
  | 5, 99 => [32,46,66,67,79,87]
  | 5, 100 => [46,50,57,66,79,87]
  | 5, 101 => [2,32,46,66,79]
  | 5, 102 => [6,19,32,46,79]
  | 5, 103 => [7,23,46,66,87]
  | 5, 104 => [6,10,23,46,79]
  | 5, 105 => [24,34,46,66,79,87]
  | 5, 106 => [32,46,66,75,79,87]
  | 5, 107 => [32,46,66,70,79,87]
  | 5, 108 => [6,32,35,38,79]
  | 5, 109 => [7,32,46,56,66,79]
  | 5, 110 => [32,46,66,69,79,87]
  | 5, 111 => [16,32,46,66,79,87]
  | 5, 112 => [6,7,14,32,66]
  | 5, 113 => [32,35,38,79,87,92]
  | 5, 114 => [7,46,57,66,79,87]
  | 5, 115 => [0,32,35,46,79,87]
  | 8, 0 => [32,46,66,79,87]
  | 4, 0 => [35,43,52,79,87]
  | 4, 1 => [32,46,79,83,87]
  | 4, 2 => [32,35,37,79,87]
  | 4, 3 => [32,35,38,76,87]
  | 4, 4 => [33,46,66,79,92]
  | 4, 5 => [46,57,66,79,88]
  | 4, 6 => [32,40,76,79,87]
  | 4, 7 => [32,35,46,78,87]
  | 4, 8 => [34,46,66,79,89]
  | 4, 9 => [32,35,43,79,93]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 99 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 99)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 99 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 79
  | 5 => 866
  | 6 => 682
  | 7 => 5
  | 3 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [611114983700740453, 1077606246771085149, 1376064679652407788, 1674661693886818391, 1912052327421971332, 1974045138098050060, 2202431011933455729, 2682024038252296205, 2771383057745201466, 2965397257528717361, 3308463701666682366, 4219325204771841189, 4653234583922784804, 6414091452191158402, 7006507243839298157, 7458648664677354143, 7606858296708772288, 8642940679358036982, 8783241571540242164, 8996247274886188705, 9399170754155750625, 9765090899704656912, 10029836841473715357, 10819127731761182150, 11155243750710730357, 11825364348200023653, 12397683141538838412, 13000153124981325704, 13382257935715090261, 13687632275203936946, 14218584194121960073, 15033819122189864326])
  | 4, 1 => (fromLimbs [15379919711703735585, 15830446602753990953, 16166300637231943098, 16214378849075720620, 16879906043443122377, 17220778442231839137, 17993236552562872914, 4281165964])
  | 5, 0 => (fromLimbs [19966946479594041, 36236282600277027, 91696529582051925, 125980436016689220, 136597947367264923, 181194435351756801, 242611969483743357, 301472679506152057, 319984555503933712, 401391039229776703, 414401684880717965, 424388355726183301, 443140139993917591, 517026724389388905, 534841887967864559, 579834874445073604, 600368516095215842, 649811990637183493, 654998275321981208, 681915806031976603, 704689509345501245, 712338111666982230, 780693967883985589, 797569564420778358, 847125906404195601, 870661459614553300, 886510017791693328, 907596924237353031, 962077115521891693, 1005266417598362175, 1060554015486063108, 1084236228945138103])
  | 5, 1 => (fromLimbs [1152786462507063942, 1163965489291405680, 1184628448107935929, 1304589002131060546, 1335579153977568669, 1344586683950956101, 1376232475437890944, 1415111752064755523, 1483313161263510316, 1501868124373777422, 1505226874700267371, 1545441568321065336, 1593409313582864749, 1646878138852647550, 1703498473675949184, 1721578052623954338, 1743542545444130037, 1750342762873146062, 1824428509190618483, 1836992031577498670, 1873481871868063811, 1955101325830425094, 2060684287860521149, 2101683319833721632, 2145827259997311132, 2162889782093413089, 2179594365904217567, 2203274272955423794, 2271757500734126093, 2319446386655870806, 2332667846477253032, 2387412878328496121])
  | 5, 2 => (fromLimbs [2425296199284636462, 2488396626151424000, 2511867424140189362, 2561628455682139455, 2615011763849723093, 2640474791011411590, 2672287794163355730, 2711999401093270853, 2762119719532296660, 2844138399305444686, 2862840147219169249, 2954007927662715214, 3014450787691458763, 3077417327547137492, 3143670913247296942, 3173869549875838632, 3217719422218494353, 3351157837014990369, 3364302348219814149, 3371696276154761914, 3448043481678066738, 3451598795482395951, 3496459883509038934, 3530209251200452798, 3583639567791146253, 3674080223169029379, 3707918535344068018, 3768666789010624432, 3796758301795323527, 3824402167309075802, 3865480742072773034, 3870253189478038063])
  | 5, 3 => (fromLimbs [3880202395321737519, 3898093012875983137, 3918128618703894785, 3919889697033405397, 4005404583270200850, 4093244708953764764, 4119167456530323691, 4155000781004122325, 4237466549694974811, 4290448175347460229, 4355343705284577467, 4511720470975571958, 4534859628763605450, 4546426546926714650, 4565532580099111460, 4634943666831369135, 4639061028654792125, 4687043625906732274, 4744485987410492165, 4750197400568194082, 4779948999811389022, 4831888189653390066, 4836279965518987697, 4885524149283793962, 4928221857993891357, 4952042601325625427, 5008265771935479742, 5031285817402575397, 5071022309367087579, 5086383242730094941, 5130243225429270724, 5152643996732578432])
  | 5, 4 => (fromLimbs [5159332901493852326, 5185644914829501534, 5246142381061833188, 5260040929601889309, 5287142263436322571, 5399740384513244258, 5418160863606423683, 5451521566813226756, 5505337906472347856, 5516559242983712403, 5540361432050129584, 5586397794931920217, 5719100490424088794, 5743238198052991248, 5822601149230297869, 5870908411648156377, 5897562695225508902, 5973454282034056324, 6033074329396536831, 6061661429868362861, 6080100811102043746, 6091169349847077354, 6116536620701733207, 6146588416688614621, 6206824727435985937, 6250399966689004432, 6316370917765986713, 6350277919352919356, 6410649066296952895, 6430606374878430148, 6457011442978601980, 6480473719747305991])
  | 5, 5 => (fromLimbs [6508761409454214117, 6514272178913386934, 6568123642816101413, 6631503032109307465, 6653618944004737208, 6724349358799622433, 6745789564969938854, 6852358565570106810, 6880183451085254712, 6896183582947891652, 6929316798924251725, 7037131271310894571, 7127803318075691977, 7151597694597144630, 7215275287764412217, 7307864393158144665, 7387773943346515408, 7392130212719615914, 7455530655937337533, 7532735390327927153, 7542959267936729274, 7545808497702745369, 7584425691131462067, 7622330276467643337, 7690400714940076666, 7796103768526400885, 7816359508626907912, 7871535570500255557, 7905703495641027925, 7924225872825493718, 7975436129413961869, 7985447891458095580])
  | 5, 6 => (fromLimbs [8009335490242719215, 8043014734003937729, 8077176933947570950, 8153860096098569827, 8234421570786854997, 8288029973911652554, 8394942597676247802, 8440277059821058929, 8487483483469654281, 8538285503415791693, 8577541083608102019, 8595170519909900345, 8602062464954601761, 8626034257985211305, 8723659732227958376, 8786196229889355930, 8794941028126998977, 8886316483139615269, 8895262844185764532, 8954926640084782027, 8972438149472693880, 9047763423355522333, 9071596849730417634, 9075761365988281315, 9126291785076889513, 9177426338575166943, 9201736974461697977, 9298607487948551163, 9370223486341080374, 9493891477598687600, 9563888131616222592, 9623915762783311713])
  | 5, 7 => (fromLimbs [9669930315833027853, 9698534626233022617, 9706652638412554961, 9774562247537192300, 9785233183984735653, 9843207060580163497, 9856656119310993066, 9879165570465553089, 9919586435408263545, 9961498860889431642, 9978209633754294662, 10028017312933789807, 10068370068287274303, 10107260529012192992, 10173511945750817570, 10213274018551760872, 10300037000811172365, 10339038971771030235, 10391745732399155847, 10466695003373158730, 10487861233584951119, 10549776004658805918, 10571100938207663879, 10575389506003042160, 10627156867083335782, 10716746891301094311, 10769352887714148800, 10802428606963488874, 10918234497392189742, 10973537406834748891, 11029774012104305528, 11062697079632288765])
  | 5, 8 => (fromLimbs [11075444972070482181, 11077735847497585198, 11217510206620555458, 11321770834133094442, 11331585366985206785, 11370912612990317567, 11403837540233367593, 11437116355602051698, 11460778988297498701, 11497551106722538924, 11525427931268430665, 11529467687318853690, 11584736121061636616, 11593260875235277576, 11640790821586160331, 11707214629725206617, 11725115344753831175, 11784336260808064822, 11823846682883816261, 11832151105232736612, 11889775895472994192, 11911275294880569517, 12020485017478433033, 12073878010802459041, 12160880596400383734, 12197286611819328429, 12247392709621104157, 12293315590876691376, 12307088670537403433, 12334404366190363845, 12350762307492731290, 12414582369012404622])
  | 5, 9 => (fromLimbs [12479947596563639481, 12497221083162426452, 12540459115933483427, 12684050382454919760, 12778934885876302995, 12820296692269796583, 12874177847274317010, 12890879257114836878, 12978212645388224888, 13065030470074907215, 13075186805024559339, 13079423953472602876, 13141101178499552077, 13214388894141535191, 13235617431432133588, 13245747730279227056, 13283104045862874824, 13368339669025452112, 13374064375108632710, 13394614152945673446, 13448598365693223323, 13469841192345021108, 13520350222503626042, 13583246917608779933, 13613381335873761931, 13617733537908268591, 13622738570673681047, 13658072253006986757, 13693675062299663069, 13812990263114599182, 13859327149162499840, 13931607767991029771])
  | 5, 10 => (fromLimbs [13956655179747338932, 14006485003778068995, 14044501623338710217, 14102688693524402491, 14124086641507257030, 14141902969012302846, 14205169959001766387, 14209249873003586070, 14336118070165393140, 14342969878749646425, 14396381958901899554, 14417530536791905083, 14432392399245812923, 14527572031338918505, 14538217082026039173, 14554838944765626091, 14617445978680797267, 14638559213276437200, 14663772973412550512, 14677569430575150428, 14731820266306146504, 14779006778484741027, 14788072887519674505, 14801935332555987570, 14818726391239664326, 14863645259463810202, 14882932596098588108, 14914608314920674070, 14918515871873217961, 14931434854326965446, 14939411836959500300, 14955536535761422699])
  | 5, 11 => (fromLimbs [15009061547787167990, 15031716271923038309, 15127560477189244263, 15188500767442114880, 15235437913827713197, 15328617869289192609, 15401147355680082905, 15460638764486337230, 15496059789287695971, 15564029003971195590, 15617015530181985259, 15690215753035866409, 15692403304447669782, 15759433969982788930, 15772298552394474214, 15782843229684283099, 15802533262441599407, 15812957375706634716, 15830737741452862695, 15909867991297226652, 15927322248768514340, 15945237605335868900, 16005642583743560216, 16049133624454702181, 16097819084517898491, 16129535957718643489, 16157865458927628328, 16205510390149542316, 16261827264057575646, 16283627860938029301, 16360559551376327754, 16402004456789908394])
  | 5, 12 => (fromLimbs [16416887429008758368, 16434423243612182652, 16497744032373633616, 16545596784171493956, 16616361580182491690, 16641401784987876235, 16661631617826570003, 16672927502078484934, 16722704717058505101, 16812331287156399923, 16842976316906292027, 16859766426405495282, 16879906043455017780, 16902059922858546593, 16949389655020761283, 16975537454577775689, 16999945998539248317, 17065152290829047583, 17141574503658237065, 17187297316753832631, 17199492932233695560, 17230996427158793909, 17292766294641951096, 17331529134704847609, 17404955775355072332, 17447434307588379346, 17488983554937402490, 17525697841622335640, 17586619710760032796, 17598953482451283537, 17658758093153546218, 17671435290426717618])
  | 5, 13 => (fromLimbs [17737471928738190254, 17752773217887857766, 17759068287030695924, 17893172649399424996, 17999475770060041808, 18120966766948356403, 18146184018901777838, 18186691672248270615, 18224037224646187271, 18243708389617478938, 18306660708831850244, 18320949356366710981, 18346983880457821267, 18357481021050285334, 18359078757475966110, 18387467808406976725, 18410404041871735475])
  | 6, 0 => (fromLimbs [19966946478744782, 226661470222406229, 248589430088372209, 315030319313914830, 442899084942037823, 508117849818363545, 553534577777697366, 564867226952413935, 585780788520848439, 652856022944018100, 712338111659824315, 731542456637842101, 785196253261862431, 791581327742163451, 798077886686923083, 895558663469504690, 940687272136992187, 963196723303939082, 1005266417604093242, 1048401104879190867, 1142722757130419893, 1177915319728743944, 1269060701921518924, 1341507836643438122, 1427654323585821552, 1521976048850544463, 1585507269544183476, 1657858205569207211, 1705378110288144745, 1751366502688436540, 1822180029388327550, 1853384040554389395])
  | 6, 1 => (fromLimbs [1868808908795430962, 1933728069629584782, 1970201056473049170, 2060684287850226282, 2173521041608848879, 2178524403651551416, 2209018048685677570, 2252764257703049229, 2319282709735493439, 2358777747240602892, 2433783535701090827, 2450143942307060709, 2470027093976973685, 2518795923648276820, 2605634140833239456, 2655701137270765024, 2705616701732317043, 2742709821722455126, 2758996226048682189, 2844138399305420631, 2885890283210311759, 2891877386026906124, 2954726265249495532, 2991217711858306979, 3047238323224174329, 3061342656531370752, 3119041135528431853, 3185559587571620234, 3194536017685061971, 3233115527062137639, 3281855434428704986, 3365623664833172552])
  | 6, 2 => (fromLimbs [3428983550677322639, 3508611724672736412, 3585360316376133374, 3636030639739167211, 3651136795639966671, 3730239849748520951, 3749898237194538341, 3752883810699774426, 3784869248202433738, 3796758301797014848, 3829141453266814298, 3876001517869648388, 3899952875452387688, 3929722565091866881, 3982015007413446599, 4093244708953764764, 4259941370517096242, 4329239581236321168, 4488299455934934954, 4546426546915603767, 4601483333269185234, 4661668409360237111, 4713315253664421638, 4742278395697086949, 4757860098967964960, 4805565060944014207, 4836279965518469804, 4891780641031249492, 4911407413215061970, 4940544806367030626, 5086452151165900905, 5169566520063452358])
  | 6, 3 => (fromLimbs [5293281025812715069, 5389414282396249922, 5483091539246145002, 5535175950525405901, 5595304513426577117, 5708386853410497662, 5734950023568467208, 5743238198057333033, 5853241574766527853, 5973454282020305192, 6033074329395664580, 6079492948667472841, 6133466381054575495, 6189369791357141288, 6198893211330462737, 6224016510865412950, 6286321823317265296, 6298269911246838431, 6317097909709721900, 6343765636534340752, 6374477620530463873, 6419130896571350356, 6457011442975421838, 6531304460140692986, 6564181292330810105, 6616599113333883747, 6642268148599751528, 6654946999432170771, 6706593843736912727, 6796058098430020970, 6880754505636675058, 6922588651043169199])
  | 6, 4 => (fromLimbs [6998704886106415338, 7064685500875733681, 7080905277373712609, 7116654579400769759, 7186536729564094518, 7264664027237754751, 7304455009464004920, 7338900806099976178, 7590032534703831421, 7650071405805776951, 7700392733023227509, 7716844536531637329, 7775225992643362043, 7785846390205321743, 7797735443798716461, 7879701789384433034, 7934880943655994294, 8022309555640806061, 8076724046820198765, 8092945747465473635, 8154485542130052344, 8339036825134366201, 8442357142554394679, 8490468451390092396, 8522365021722712378, 8579161849651104811, 8615117434664168416, 8693433530495049062, 8759913323545463406, 8792365409250345262, 8836825012336971319, 8929609779256644205])
  | 6, 5 => (fromLimbs [8983360685098696949, 8998557932960402717, 9020153208915090939, 9085986544953723875, 9111254335774854788, 9177772787814501297, 9257016003893907932, 9271732516065917027, 9293138560058514127, 9363029493431175825, 9484346879146065261, 9628856418292284858, 9643349995888348631, 9742437197818605235, 9783172359885548908, 9829865809815282108, 9892993831850876022, 10047187259503111519, 10085645745311582523, 10107795325454474435, 10123292881723124035, 10153241473934324435, 10165962582954989938, 10285691517969557209, 10303356958994397273, 10364272063549227179, 10406060940002091953, 10443515279629858635, 10504582486156262709, 10532281602137734804, 10546176628801793875, 10562767928554910853])
  | 6, 6 => (fromLimbs [10612980550140813641, 10689305636577845140, 10719348417433273417, 10756357643820372795, 10795915632656782240, 10834859776178608776, 10928956050019809725, 10980621444288392667, 11036678146275365869, 11036867352471432971, 11086634933836339884, 11124184544422230911, 11222124058078944278, 11304394160940151993, 11313184026278523915, 11334421166385246472, 11366955436283154290, 11427669527783216714, 11435317971193910343, 11450155829072260260, 11501836423231658128, 11525990614937321935, 11575006504010367684, 11620723368572304136, 11640790821587527510, 11686687512134889320, 11700250267245279522, 11836489821055203117, 11920990871666492470, 12007359558749435052, 12073878010796862563, 12127819746327544963])
  | 6, 7 => (fromLimbs [12153121226877768434, 12236758486557724250, 12259134716419980738, 12302655065992055849, 12307088670539837726, 12363885498453508682, 12424590866878125794, 12489918951555599679, 12526904671591053806, 12539455218873727535, 12593586160597323382, 12609847572504814945, 12639827475025768552, 12765408930052855838, 12786638781612662769, 12825447801167893877, 12876277450629516995, 12912181109498809717, 12927207580865785664, 13075186804991732808, 13135560116639526870, 13156240478665350785, 13214388894143720306, 13250743322703151449, 13293632110212069748, 13307017246953057880, 13367457916532447677, 13399645599758526150, 13449484292901171108, 13548678976375359439, 13575660901551352452, 13630596818922795108])
  | 6, 8 => (fromLimbs [13745762922424500400, 13827374271813310837, 13863807478661419143, 13923732739286378110, 13990599831010611715, 14048126472656709966, 14114644924695504866, 14148544160979445451, 14193888140774742579, 14286630731117707580, 14316285753736524996, 14432392399228216784, 14538405888779376379, 14580222132767847316, 14644071473089254980, 14771107702262217457, 14786874462794670498, 14818726391240382157, 14883634595616269270, 14902355370219407966, 14918092031613936406, 14927484467962001188, 15036613466628335628, 15053549368809433060, 15069664876383204426, 15096432177730070085, 15235437913805382691, 15285249153533620912, 15314319669751433894, 15342445207261019297, 15371889754996208655, 15376752680183312802])
  | 6, 9 => (fromLimbs [15462265397450351310, 15488206875376639285, 15659474679224716492, 15671363732832446340, 15792542687455104373, 15856695566013142532, 15881590819968103119, 15897978937702914669, 15987918666738644132, 16025606712725074986, 16144762303967222679, 16248057392748169438, 16285556361380397295, 16308065812538636228, 16335486004748682314, 16393819060866305106, 16425780880349306918, 16467894280233827695, 16499832550411806575, 16572160358032163221, 16595289195022502436, 16618655427730532037, 16780153052861876165, 16883764624893521959, 16956680336221771169, 17012035201895755837, 17076299753889523958, 17159553198099421168, 17166303486547202460, 17192856584987697292, 17198253129793635238, 17260095938693402494])
  | 6, 10 => (fromLimbs [17302005357706231634, 17349233350681741738, 17368435058545147379, 17493005259207874517, 17571341936553781465, 17587953474201185480, 17671435290427424735, 17728814155136864668, 17750678506501056701, 17839111522367910577, 17871294652920846198, 17893172649398796218, 17959631066389689256, 17978803117503683147, 18093112615542392448, 18113323894130336174, 18179842346158890569, 18275378945890150575, 18308645907146858453, 18354126325169978475, 18427900158082070034])
  | 7, 0 => (fromLimbs [3185559586984521396, 10901378227130635094, 2811168788])
  | 3, 0 => (fromLimbs [9400011974080379793, 3575041568])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [6917529035157274631, 720575940916150272, 27021597764222976, 1688849860263936, 123145302376448, 8796093026304, 549755814272, 13835058081051967504, 1152921507291201536, 144115188176519168, 9007199263129600, 268282213433344, 44273800085504, 81135436990318592, 1158348831440502800])
  | 4, 1 => (fromLimbs [8589934595, 579839586230861824, 22517998173831234, 4685150987351490560, 297255167592562688, 347348917353972000, 4921344226937012324, 4611686052787126288, 2305843010824306690, 17629960, 585467951558164480, 703687441779971, 24576, 1924145350400, 51539607648])
  | 4, 2 => (fromLimbs [9223372036854775808, 576460752306834464, 2342172112527032320, 1407374886322181, 5197294707474038784, 324541747659025220, 4901078028613845568, 3])
  | 5, 0 => (fromLimbs [9223372042223484929, 504403158668148736, 40532396646334464, 281474978021376, 52776558166016, 1099511627776, 4920218365705093632, 30064771111, 288244740401397761, 54044093294051328, 2251799821025280, 393216, 4398046515200, 274877908480, 17179869232])
  | 5, 1 => (fromLimbs [5764607532697911303, 576460752907403264, 4504837689442449, 2533274791968768, 123145302360064, 5497596157952, 481056539136, 9223372062625760260, 2594073385633841153, 140808140701564928, 5197153969993940992, 1459729229221498899, 1298166990636056576, 824648468480, 103079215216])
  | 5, 2 => (fromLimbs [6917529027641081863, 508065666394226688, 9007199284101329, 281474976710656, 158329674416128, 8796093025280, 68719477312, 4611686025139537952, 864691129797312512, 4629700558805008384, 11258999068426528, 492581209636864, 17592186052608, 1924145348608, 68719476848])
  | 5, 3 => (fromLimbs [5764607527933202952, 360287970189639680, 17171229890838528, 1407374885388288, 17592186044416, 8796093027328, 618475291136, 13835058101722695712, 1152921507022766081, 9367492452040048640, 5629516983632180, 140737488879616, 68190208, 2324367581118464, 86977880192])
  | 5, 4 => (fromLimbs [2305843017803628551, 576460752370532352, 18014398538842112, 1970329200361472, 17592186109952, 2199023255552, 2638336, 4611686022722355200, 2017612633330417665, 90071992547409920, 4503599636807680, 57175980900352, 235343866855702528, 4260096, 120259084336])
  | 5, 5 => (fromLimbs [8070450537616637960, 432345564697329664, 31825572405444608, 1688849860788224, 10092707502425636864, 7696883647488, 274877907072, 8589934604, 2017612633330417664, 18014398626923332, 7881299349995520, 2324420377021251584, 17592186073088, 6827967210653696, 120259084304])
  | 5, 6 => (fromLimbs [3458764517041766402, 504403158601039872, 2341871806245240832, 844424931132420, 5192667962816937984, 3298534886400, 0, 13835058063872098332, 2305843010287435777, 72057594106090056, 1048576, 1477743627731468288, 4398046514432, 1924145348864, 14993125411745955856])
  | 5, 7 => (fromLimbs [5764660579838984193, 576460752773185536, 1175439502773059584, 1407456555302924, 10164765096463630336, 1099511627776, 618476618240, 1267775561531396, 288241442134949890, 126100789683814400, 7340032, 3765501869691437056, 12288, 256, 120259084352])
  | 5, 8 => (fromLimbs [1152921509975572741, 648518346878240784, 13510798919860224, 1970324837761024, 52776558264320, 58835966768716800, 549755814080, 4294967304, 486544514, 126100789583151104, 3377699727867904, 633339115536384, 30786360213504, 2199023257344, 1158348832313712768])
  | 5, 9 => (fromLimbs [5841503526580158725, 72077403031076864, 9007199284101120, 1688849862361088, 137507949903872, 5497558141952, 206161592640, 1267771266564104, 2882303763664601088, 966501859328, 1125899914182656, 1477743627730944000, 8796093049088, 2199023256832, 154618822688])
  | 5, 10 => (fromLimbs [4611686022722355201, 72061185100349440, 16778369, 4363386880, 52776558198784, 7696581396480, 137438953472, 13835287883277139984, 2017617101170147329, 18014398526259200, 9437184, 70368744701952, 235962368, 256, 85899345936])
  | 5, 11 => (fromLimbs [1152921508901814279, 360289086948245504, 22519236165369856, 1407385690177536, 114688, 23089744183299072, 2113764, 8359967371363876880, 1152921507291201538, 279256760320, 7881299354189824, 281474977038336, 30786325585920, 81135986670567936, 171798691920])
  | 5, 12 => (fromLimbs [8070450534395412482, 360287970323857408, 1157425104250994688, 5838931223558225996, 70368744259584, 8796093025280, 415809700352, 15302084640, 2305843010287435776, 4773815605093466440, 10133099165778208, 1189513255086129152, 13194139557136, 9078942388454400, 34359738480])
  | 5, 13 => (fromLimbs [9, 216172782248001536, 2341871806236852224, 844429292487756, 436989901343424512, 3072, 20283859228688640, 9223372075509481484, 2017612635209465857, 144115604821902148, 4194304, 2324068513956298752, 4398046531585, 14709266556389888, 120259084432])
  | 5, 14 => (fromLimbs [3458764523484217348, 648518346878222336, 22517998157824000, 792752314908672, 70368744194048, 3298534884352, 485350474240, 9223372041149743140, 450365599881625601, 72057594037932804, 7881299358384128, 492581209571328, 30786325585920, 274877909248, 68720136320])
  | 5, 15 => (fromLimbs [2147483658, 576460752638967808, 4503703813882049, 9297962905683886080, 123145302343684, 2199023262720, 343598973440, 13835094373525618716, 1152921506754330625, 897782382592, 3145728, 327680, 1389395669415890944, 1374389535120, 34359738416])
  | 5, 16 => (fromLimbs [9223372046518452229, 288250185144862992, 36028797052518400, 0, 10164765096463581184, 7696883654656, 206158430400, 13835058098501535776, 2017612634672594944, 18014398526259200, 291608075877482496, 281474977234962, 13195432460288, 274877908992, 120259084320])
  | 5, 17 => (fromLimbs [1152921504606846984, 288230376353056784, 13510798882111488, 2533274790658048, 123146179035136, 7696581401600, 274877907392, 17179869216, 288230376420147202, 54043195545223168, 7881608855027712, 3765572238435614720, 30786325598210, 82333629715382528, 5071102246125661])
  | 5, 18 => (fromLimbs [8070450534395412490, 216172782113787152, 40532396667305984, 562949953683456, 123145302360064, 324550543752043520, 68721590784, 34359738396, 864691128455149634, 126100789599928320, 1125899907891200, 0, 37189881366073344, 2697244837888, 145272973820016])
  | 5, 19 => (fromLimbs [10376293541461622788, 576460752773185536, 9007199267324113, 1970324838285312, 140737488420864, 2199023259648, 481036337472, 197652, 1152921505430057090, 36029763520823296, 2251799813685248, 422212465524736, 30786325598208, 1924145350400, 120259084384])
  | 5, 20 => (fromLimbs [9223372042223484929, 40553597141778432, 228906758045696, 2251813841272832, 70368744259584, 5497558147072, 481036337600, 1267741201793052, 576460753395064962, 126100789700591616, 3377699720527872, 1171287746837741568, 21990300717056, 2473901162752, 1078534272])
  | 5, 21 => (fromLimbs [5764924461086167560, 144115188478509056, 18014398526259200, 262144, 52777233547264, 4954531336153992192, 481037926916, 13835058085346934804, 2594073388049760257, 54043195562000384, 10133142388080640, 2324209251444523008, 4399322632192, 1924159047424, 137438953536])
  | 5, 22 => (fromLimbs [1152921512123039744, 216172782315110400, 0, 562949956042752, 123145302458368, 4398046519296, 39424638681350336, 13835058098231836688, 2017625897263169536, 279189651456, 1125899907891200, 655360, 17868290818048, 1536, 17179869264])
  | 5, 23 => (fromLimbs [8070450539764121607, 216172782113783808, 13511023323512832, 1125904270229504, 35184372252672, 1099511636992, 3958791615807680, 4295033876, 2035711833553240064, 54043195612332032, 7340032, 211106232598528, 43980600397824, 2473901164544, 5422928787673168])
  | 5, 24 => (fromLimbs [10376293551125614856, 648518346811113472, 40532396650529921, 1970324838547456, 35184372088832, 1099511635968, 68719477184, 1267741201793052, 2829391003528472642, 18014398509481984, 5629499535261696, 562949953748992, 181305069373755392, 824633722880, 17179869296])
  | 5, 25 => (fromLimbs [11529215053584662529, 360287970189639680, 7036962498150400, 16215210458349305856, 87960930222080, 347348917353972736, 20284408984502468, 38654705668, 1441151881026994177, 180143985245814784, 3145728, 422212465262592, 21990232580096, 2473901163776, 87045185664])
  | 5, 26 => (fromLimbs [2305900467286179843, 504405374804164608, 27021597785194496, 1970324838285312, 876724224, 1024, 21409759135531456, 13835058055282163732, 2415932481, 4665729214006165504, 26046628400, 211106232795136, 26388279103488, 1924150659072, 85899345968])
  | 5, 27 => 0x200000006
  | 6, 0 => (fromLimbs [8070450537616637953, 72057594306363392, 40532396646334464, 786432, 158330349813760, 7696581399552, 128, 212240103998496, 864691130602696770, 162129586618892288, 297237575411695616, 492581209440257, 21990334300160, 0, 120259084416])
  | 6, 1 => (fromLimbs [8071066542227324933, 360287970323857408, 22517998149435392, 10450602935313235968, 87960930304004, 9895604659200, 618475290688, 13835058085346934820, 2594073385365405697, 4755801206587129856, 4908923593834889504, 281474977038338, 217333866392743936, 2199023256832, 17179869312])
  | 6, 2 => (fromLimbs [9223372045444710400, 576481935618999568, 4503599644147809, 2251799815782400, 17592186060800, 7168, 549757927936, 4611686039902224384, 1152921505412153345, 4755801206637461504, 9520609612266471464, 70368744308736, 21990232576000, 1924293265408, 17179869296])
  | 6, 3 => (fromLimbs [9223372044370968583, 576460752370532352, 31525197395788929, 281474978545664, 35185181720576, 5497558144000, 68719477312, 13835058089641902116, 1441151881026994176, 4755801206570352640, 9007199262081328, 2612650737603706880, 4398046515200, 1924149610496, 68719476784])
  | 6, 4 => (fromLimbs [1152930584167710728, 504403158735257600, 36029021464559616, 16215210458348257280, 10164765101366837248, 7696581398528, 481036337664, 13835058085346934800, 1441151880758558720, 4755801206620684288, 5629499537358864, 262144, 39582418628608, 1374389536512, 51539607552])
  | 6, 5 => (fromLimbs [10376293546830331911, 576460752840294400, 16777441, 2251799815520256, 140737626898432, 40822667716076544, 549755814464, 30064903200, 536884290, 54043195595554816, 9007199255789568, 492581209702400, 91233076826349568, 274877909504, 120259743872])
  | 6, 6 => (fromLimbs [1152921504606846979, 72057594105036800, 36028832485998592, 16215210458348781568, 10092707502425784320, 8796135235584, 549755814016, 2464039917584412, 576460753645600768, 126100789583151104, 1125899907891200, 3765572238435155968, 30787601727488, 512, 17179869312])
  | 6, 7 => (fromLimbs [9223372044370968584, 216175548609594384, 4194304, 2533274792230912, 140737488371712, 8796093025280, 549755814400, 4611686057082093596, 2305843011629613056, 144115188142969668, 7881299356286976, 633338310688768, 2523176875691376640, 1099511630080, 34359738512])
  | 6, 8 => (fromLimbs [1152921504606846977, 72057594105036800, 31525197425147904, 281485783334912, 131072, 1099511636992, 343597384128, 30064771076, 1152921504606853186, 18015090133434368, 1125899915231232, 2324420357677121536, 13194139561984, 549836621824, 85899345936])
  | 6, 9 => (fromLimbs [9223372037928517639, 576460752303423488, 241625464832, 1970324837236736, 725220277495136256, 347067442377263104, 343597383936, 4611686039902224416, 2594073385902276610, 90071992564187136, 313809436672, 1747959605373698048, 39582621007872, 1280, 68719476816])
  | 6, 10 => (fromLimbs [8070477203994837000, 648518346408460288, 4194304, 1407374883553280, 87960930336768, 5497558146048, 21410240171868608, 13835058093936869408, 1152921506754330625, 4755801829407719424, 5629521285873720, 492581209833472, 35184406724608, 81137361060103936, 120259084304])
  | 6, 11 => (fromLimbs [3458764519189250057, 504405375005491200, 31525197425147904, 2533274792493056, 123145709289472, 3298560319488, 549756355072, 13835058059577131028, 288230376688582657, 18014398660476928, 5629499537358848, 524288, 13194139553792, 10205666929017344, 120259084368])
  | 6, 12 => (fromLimbs [4611686023796097027, 360287970659401728, 18016821978333184, 2533274791444480, 339869696, 8796412059648, 68719476800, 13835058055282230304, 864691128723570689, 144115188210073600, 1125960313208832, 211106232729600, 4096, 1374402185216, 51539607680])
  | 6, 13 => (fromLimbs [9223693377717936392, 432345564697333264, 36028797023158272, 2251799814733824, 436989901343309824, 2199023262720, 206158430272, 4611722336670842916, 1441151882369171456, 67108864, 7881355459297280, 351843721281536, 1370255370999582720, 2199023255808, 68719476736])
  | 6, 14 => (fromLimbs [1152939380260732933, 72057594105036800, 31525197425147904, 844424931442688, 5192791107846684672, 5497558144000, 2269941755544128, 8589934604, 2305843009750564866, 90071992580969028, 3377699721576448, 70368744505344, 35184372121600, 158824454632245504, 34359738368])
  | 6, 15 => (fromLimbs [1152921514270523399, 144115188142964736, 18014398538842112, 281474978545664, 70368744226816, 8796118458368, 618475290944, 4614167650531016732, 1441151881026994177, 54043887152398336, 5629499543650304, 562949953421312, 35184372109312, 2473901163776, 567485438885904])
  | 6, 16 => (fromLimbs [9223372037928517636, 469797904, 40532396684083200, 2251814915276800, 158329674514432, 0, 512, 36318243454996, 1342177281, 4755801206637461504, 4503651443802164, 211106232598528, 30786427322368, 1924145349376, 85899346048])
  | 6, 17 => (fromLimbs [9223372039002259457, 288230376621493520, 31525197420953600, 2533274792493056, 70368744292352, 4398046516224, 206158430208, 13835058089641902084, 576460754182471680, 162129586702778368, 5629499535261696, 2900881109980545024, 4398046539776, 549831378944, 154618822800])
  | 6, 18 => (fromLimbs [5764607523034234881, 144115188075855872, 18014398522064896, 1407374884077568, 17593129893888, 9895646863360, 343597384128, 4611686035607257100, 864691130871054338, 18014398643699712, 1125899907891200, 3765572238435155968, 39582418604034, 274877908992, 9179264])
  | 6, 19 => (fromLimbs [9223372040076001287, 504403158869475856, 9007199288295424, 1125899909201920, 17592186060800, 7696581399552, 481036337152, 4294967300, 2594088849395169346, 50331648, 1125899908939776, 562949953421312, 37189881297915904, 274877908992, 137438953616])
  | 6, 20 => (fromLimbs [9223372036854775811, 648521937470901520, 40532396658917376, 281474976972800, 158330282704896, 7696581399552, 68719477312, 4611686031312289796, 2305848577638793217, 36029488642916740, 5629499538407424, 562949953683456, 39582418636800, 2199023257344, 17184592000])
  | 6, 21 => (fromLimbs [1152921505680588808, 648518346811113472, 36028797048324096, 2380152403066093568, 131072])
  | 7, 0 => (fromLimbs [9223372045444710408, 576460752840294400])
  | 3, 0 => (fromLimbs [5764607531926176257, 3146784])
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom3.dm Dom3.roots 5 s ws hint
  | 2 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | 3 => checkCutEntry Dom4.dm Dom4.roots 5 s ws hint
  | 4 => checkCutEntry Dom2.dm Dom2.roots 4 s ws hint
  | 5 => checkCutEntry Dom5.dm Dom5.roots 5 s ws hint
  | 6 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | 7 => checkCutEntry Dom7.dm Dom7.roots 5 s ws hint
  | 8 => checkCutEntry Dom8.dm Dom8.roots 6 s ws hint
  | 9 => checkCutEntry Dom9.dm Dom9.roots 5 s ws hint
  | 10 => checkCutEntry Dom10.dm Dom10.roots 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x6 : ∀ i, 6 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 6 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := (range_split z4x0 z4x6)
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
private theorem z5x30 : ∀ i, 30 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x36 : ∀ i, 36 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x42 : ∀ i, 42 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x54 : ∀ i, 54 ≤ i → i < 60 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x60 : ∀ i, 60 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x66 : ∀ i, 66 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x72 : ∀ i, 72 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x78 : ∀ i, 78 ≤ i → i < 84 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x84 : ∀ i, 84 ≤ i → i < 90 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x90 : ∀ i, 90 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x96 : ∀ i, 96 ≤ i → i < 102 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x102 : ∀ i, 102 ≤ i → i < 108 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x108 : ∀ i, 108 ≤ i → i < 114 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x114 : ∀ i, 114 ≤ i → i < 116 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 114 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 116 → Z 5 i = true := (range_split (range_split (range_split (range_split z5x0 z5x6) (range_split z5x12 (range_split z5x18 z5x24))) (range_split (range_split z5x30 z5x36) (range_split z5x42 (range_split z5x48 z5x54)))) (range_split (range_split (range_split z5x60 z5x66) (range_split z5x72 (range_split z5x78 z5x84))) (range_split (range_split z5x90 z5x96) (range_split z5x102 (range_split z5x108 z5x114)))))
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
private theorem z6x144 : ∀ i, 144 ≤ i → i < 150 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x150 : ∀ i, 150 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x156 : ∀ i, 156 ≤ i → i < 162 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x162 : ∀ i, 162 ≤ i → i < 165 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 162 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 165 → Z 6 i = true := (range_split (range_split (range_split (range_split z6x0 (range_split z6x6 z6x12)) (range_split (range_split z6x18 z6x24) (range_split z6x30 z6x36))) (range_split (range_split z6x42 (range_split z6x48 z6x54)) (range_split (range_split z6x60 z6x66) (range_split z6x72 z6x78)))) (range_split (range_split (range_split z6x84 (range_split z6x90 z6x96)) (range_split (range_split z6x102 z6x108) (range_split z6x114 z6x120))) (range_split (range_split z6x126 (range_split z6x132 z6x138)) (range_split (range_split z6x144 z6x150) (range_split z6x156 z6x162)))))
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
private theorem z7x24 : ∀ i, 24 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split (range_split z7x0 z7x6) (range_split z7x12 (range_split z7x18 z7x24)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8x0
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
theorem hbar (s : Nat) (hs : s < 9) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 9, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 9, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 9 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom11

namespace Dom12
def dm : Nat := 0xffffffffffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17213013553708058752
def pairs : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 37), (6, 7), (6, 22)]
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
  | 8 => 1
  | 9 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x69904ec9
  | 6, 0 => 0x69904ec9
  | 7, 0 => 0x69904ec9
  | 8, 0 => 0x69904ec9
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 8, 0 => 0x0
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom11.dm Dom11.roots 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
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
private theorem z8 : ∀ i, 0 ≤ i → i < 0 → Z 8 i = true := by omega
private theorem z9 : ∀ i, 0 ≤ i → i < 0 → Z 9 i = true := by omega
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
end Dom12

def dom_63 : Nat := Dom12.dm
def roots_63 : List Nat := Dom12.roots
def goal_63 : Nat := Dom12.tar
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := Dom12.lower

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
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [8, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨circuit, by simp [circuit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem tableBits : ∀ r : Fin 64, goal_63.testBit r.val = (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 tableBits (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78022__k10_aux

theorem PEqualNP.Outside.V_meta_78022__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553708058752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78022__k10_aux.upper, PEqualNP.Outside.V_meta_78022__k10_aux.lower⟩
