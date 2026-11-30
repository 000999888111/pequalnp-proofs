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

namespace PEqualNP.Outside.L_meta_86001_aux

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

section RunFacts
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
end RunFacts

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

def dom_61_2 : Nat := 0xcccccccccccccccc
def goal_61_2 : Nat := 0xfffafaaafffaa0a0fffafaaafffaa0a0fffafaaafffaa0a0fffafaaafffaa0a0
def roots_61_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeaa8eaa880808080eaa8eaa880808080eaa8eaa880808080eaa8eaa880808080
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31_32 : Nat := 0xffffffff00000000
def goal_31_32 : Nat := 0xeee8eaa8eee8eaa8eee8eaa8eee8eaa8eee8eaa8eee8eaa8eee8eaa8eee8eaa8
def roots_31_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeee88080eee88080eee88080eee88080eee88080eee88080eee88080eee88080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xe8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee88aa88ee880000ee88aa88ee880000ee88aa88ee880000ee88aa88ee880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55_8 : Nat := 0xff00ff00ff00ff00
def goal_55_8 : Nat := 0xeeeeeaeaeeee8080eeeeeaeaeeee8080eeeeeaeaeeee8080eeeeeaeaeeee8080
def roots_55_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59_4 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_59_4 : Nat := 0xeeeeeeaaeeee8888eeeeeeaaeeee8888eeeeeeaaeeee8888eeeeeeaaeeee8888
def roots_59_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccc0c000ccc00000ccc0c000ccc00000ccc0c000ccc00000ccc0c000ccc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62_1 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_62_1 : Nat := 0xfffcfffcfffcc0c0fffcfffcfffcc0c0fffcfffcfffcc0c0fffcfffcfffcc0c0
def roots_62_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa8a8a8a880808080a8a8a8a880808080a8a8a8a880808080a8a8a8a880808080
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53_10 : Nat := 0xcc00cc00cc00cc00
def goal_53_10 : Nat := 0xfffffafaffffa0a0fffffafaffffa0a0fffffafaffffa0a0fffffafaffffa0a0
def roots_53_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8a8a8e8e88080e8e8a8a8e8e88080e8e8a8a8e8e88080e8e8a8a8e8e88080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeee8eaa8eee88080eee8eaa8eee88080eee8eaa8eee88080eee8eaa8eee88080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_61_2
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (6, 7), (6, 22), (10, 26), (11, 15), (11, 27), (11, 43), (14, 15), (14, 30), (14, 46), (18, 19), (18, 22), (18, 26), (34, 35), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [3, 3, 3, 6, 6, 10, 11, 11, 11, 14, 14, 14, 18, 18, 18, 34, 38, 38, 38, 42, 42, 42, 50, 50, 50]
def r2sG : List Nat := [7, 19, 35, 7, 22, 26, 15, 27, 43, 15, 30, 46, 19, 22, 26, 35, 39, 46, 54, 43, 46, 58, 51, 54, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [15406755357447, 19834799527450, 46239670535982, 12121105376007, 6610258105095, 19851979396634, 19804332099363, 41859458210311, 15440710865671, 41859458931222, 46343000823342, 46192611165987, 55139497810454, 41794564654883, 19804801145363]
def xsM : List Nat := roots_61_2.map (· &&& dom_61_2)
def goalM : Nat := goal_61_2 &&& dom_61_2
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 38
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc72e67
  | 4, 0 => 0xf32b5140a12ecaa49b7f9bed99c15b93162a2f00
  | 5, 0 => 0xf32b5140dcb2ef20da91cb3dd3245c2cbd1c8287bab6064cb411fbcdb38f6d13b0704aa1ac071bf89dcd7cb6995053a99836eb009023e63e834504ea8188635473bd99796c6b37cb671053784d1c31fa4bcf7de548d135d4452aee9244472cca4251ba6b3b9dd91e2d86e6ea2c8078142bd900b11776b98015c397f114b6b408135402120dc1ae7609c6ec9e05a56952053b870b02b5d63e
  | 6, 0 => 0xf3c9374df32b5140ed74fc66d67d09ded34c3437b38f6d13b19d8ef2acaa285bac071bf8a86fa66a8600bbb38084c7035ab2ea4e4251ba6b3b9dd91e36eafe3e14ec70e51133ede20388c29300cfc650
  | 7, 0 => 0xf32b5140
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808080000000000000000000000000000000000000000000000000444444444444444400000000000000000000000000000000000000000000000044004400440044000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000cc00cc00cc00cc0000000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000000000000000cccc
  | 0, 1 => 0xc8c8c0c0c8c8c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000888888888888888800000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800
  | 0, 2 => 0xcc88cc88cc00cc00000000000000000000000000000000000000000000000000cc88cc8800000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c800000000
  | 0, 3 => 0xcccc8080cccc8080000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0c0c0ccc0c0c0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc880000
  | 0, 4 => 0xcccccccc88888888000000000000000000000000000000000000000000000000cccccccc88880000000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc8888cccc0000
  | 0, 5 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2160e3
  | 4, 0, 0 => 0x2475538a502b859390091f55140248553d0075838a4
  | 5, 0, 0 => 0x755386056b755284591d64e295d54e2815a1d54e296b74e283595d54e295d55038a5921759395e75538a591d386156481538a591d38a155d54e280592254c296464e2825
  | 5, 0, 1 => 0x92154e256454e282575654e2964755284591d3860d6475a54a591d5ce296a75338a591d64e216675538a591d6cb296454a1025add50e296474a1035ad538a09647d538a5
  | 5, 0, 2 => 0x91d54e295d38a0c15add64e29647553ca591538609648d238a5
  | 6, 0, 0 => 0x9e475538a602454e282591d54e34a692275538a6024755284591d55238a6a6475538a691d54e283691d71538a602475938a501d54e281591d54e286691d54e287691d55338a6ae475538a692175538a6
  | 6, 0, 1 => 0x91d54e284602475538a591d54e2896aa475538a6
  | 7, 0, 0 => 0x2475538a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffe380000000000000000000000000000000000000000000000000000000000380e200000000000000000000000000000000000000000000000000000000001f8f1e70000000000000000000000000000000000000000000000000000000001c7f01f00000000000000000000000000000000000000000000000000000000003f8fff0000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000fff
  | 0, 1 => 0x70e180000000000000000000000000000000000000000000000000000000000070e18000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0
  | 0, 2 => 0x380fe000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000380fe00000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070fdf0000000000000000000000000000000000000000000000000000000000070000
  | 0, 3 => 0x1c070000000000000000000000000000000000000000000000000000000000001c07fff0000000000000000000000000000000000000000000000000000000001c070000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000003f0ff80000000000000000000000000000000000000000000000000000000000070e180000000000000000000000000000000000000000000000000000000000380fe70000000000000000000000000000000000000000000000000000000000380000
  | 0, 4 => 0x1ff81c70000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001f87fe00000000000000000000000000000000000000000000000000000000001c77e180000000000000000000000000000000000000000000000000000000001c071c70000000000000000000000000000000000000000000000000000000001c07000
  | 0, 5 => 0x1fff0000000000000000000000000000000000000000000000000000000000001ff8fe00000000000000000000000000000000000000000000000000000000001ff8e180000000000000000000000000000000000000000000000000000000001ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x102490000000000000000000000000000000000000000000000000000000001b66c300000000000000000000000000000000000000000000000000000000001324c20000000000000000000000000000000000000000000000000000000000168d1a60000000000000000000000000000000000000000000000000000000000c5b01f00000000000000000000000000000000000000000000000000000000001b8b4d00000000000000000000000000000000000000000000000000000000000076fb0000000000000000000000000000000000000000000000000000000000000249
  | 0, 1 => 0xd73edb0000000000000000000000000000000000000000000000000000000000972e59000000000000000000000000000000000000000000000000000000000097080000000000000000000000000000000000000000000000000000000000008424100000000000000000000000000000000000000000000000000000000000120e4000000000000000000000000000000000000000000000000000000000004993cf000000000000000000000000000000000000000000000000000000000040108200000000000000000000000000000000000000000000000000000000000803c0
  | 0, 2 => 0x17bcfe400000000000000000000000000000000000000000000000000000000017b890400000000000000000000000000000000000000000000000000000000013a4fe000000000000000000000000000000000000000000000000000000000013a4da000000000000000000000000000000000000000000000000000000000013a090000000000000000000000000000000000000000000000000000000000012044a00000000000000000000000000000000000000000000000000000000000dfbfdf0000000000000000000000000000000000000000000000000000000000df8904
  | 0, 3 => 0x1e576fb0000000000000000000000000000000000000000000000000000000001e476fb0000000000000000000000000000000000000000000000000000000001e474b20000000000000000000000000000000000000000000000000000000001e400000000000000000000000000000000000000000000000000000000000001bf6ff90000000000000000000000000000000000000000000000000000000001b76ef900000000000000000000000000000000000000000000000000000000017bdfef00000000000000000000000000000000000000000000000000000000017bdda6
  | 0, 4 => 0x1ff9bcf0000000000000000000000000000000000000000000000000000000001ff99860000000000000000000000000000000000000000000000000000000001ff8b4d0000000000000000000000000000000000000000000000000000000001ff89040000000000000000000000000000000000000000000000000000000001fe7ff20000000000000000000000000000000000000000000000000000000001f77efb0000000000000000000000000000000000000000000000000000000001edf7ff0000000000000000000000000000000000000000000000000000000001edf5b6
  | 0, 5 => 0x1fffdb60000000000000000000000000000000000000000000000000000000001ffcfe40000000000000000000000000000000000000000000000000000000001ffaf5d0000000000000000000000000000000000000000000000000000000001ffad14
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61_2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61_2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61_2 == dom_61_2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61_2 goalM u ys) : RunD dom_61_2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61_2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split (range_split z5_0 z5_16) z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_61_2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61_2 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61_2 roots_61_2 goal_61_2 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61_2 goal_61_2 := by
    have h0 : isConstB dom_61_2 goal_61_2 = false := by decide +kernel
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

end S_61_2

theorem low_61_2 : Lower dom_61_2 roots_61_2 goal_61_2 8 := S_61_2.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (6, 7), (9, 41), (11, 15), (11, 43), (13, 15), (13, 45), (14, 15), (14, 46), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 9, 11, 11, 13, 13, 14, 14, 33, 33, 33, 34, 36, 38, 38, 40, 42, 42, 44, 44]
def r2sG : List Nat := [7, 35, 7, 37, 7, 41, 15, 43, 15, 45, 15, 46, 35, 37, 41, 35, 37, 39, 46, 41, 43, 46, 45, 46]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [5510999122695, 36305411180325, 36296854931235, 6610662335239, 37396518143779, 6619285824775, 37525870486819, 39724860188965, 44122839590185, 37525870487843, 36305545791269, 36296989411107, 44040647280430, 46239670535982, 44122839589673, 48438727477038]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 4
  | 5 => 39
  | 6 => 24
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa31c0c4432ac7a96266438390f1fce07
  | 5, 0 => 0xffb638c3fe9a0552f641318cee021f3cd54d9339d508e921c99008f2ba73a3f9a7e1de7ea1c0b4b89ef3d3db92571f74913aec0388e2183d8469eb3b7b1ce2dc71f40ace5ba073fa5b61388b57ee549056c7f03d54e97e2453d7f7b54fada6a44b1aab454adb6fd642c1d77f42829c103c7075a13b21efc12a48ff951b2929df180ceb6713645f700f1fce070afba44c086cf2f1040f1dd303b0c7d7
  | 6, 0 => 0xfe9a0552f641318cf11b066eaf535e0ea1c0b4b8a12a17a39f39fa5295fc1c0b8c5e12727ea52a9a7445a6b56b7180a36949f7d6686e9bda6594bfe25ba073fa5b61388b55c13d204d7877b92fef2b28270b03de160058940f1fce070da784ce
  | 7, 0 => 0xf1fce07
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xcccc000000000000000000000000000000000000000000000000000000000000c8c80000c8c80000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a0a00000a0a0
  | 0, 2 => 0xf0f00000c0c00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc00008888
  | 0, 3 => 0xff000000ff000000000000000000000000000000000000000000000000000000ff000000f0000000000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000fa000000fa000000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 0, 4 => 0xffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ffa00000ffa00000000000000000000000000000000000000000000000000000ff000000ffff
  | 0, 5 => 0xffff0000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1f5912d007d840a401f69121257d844c5
  | 5, 0, 0 => 0x9645113165711304595c611196544c10259584460965611303595f60e315f61244c57d83050165611301595961131657d844c596361125657d744c589f611316871844c5
  | 5, 0, 1 => 0x95d61131657d118457d844c015c61130a581844c015c611300561130201657d840c59df59131657d84c7595f44c11657d8446595f6112d657d544c595e611316585844c5
  | 5, 0, 2 => 0x2581844c595c611316561130257d844601667d844a595f30511657db34c5
  | 6, 0, 0 => 0x95f61130a695f61130069637d844c695f61134c69647d844c695f61444c695f6113cc60257d130450257d8446595f611305695f61130669e57d844c69a57d844c695f71844c60257d844c595f6113026
  | 6, 0, 1 => 0x2571844c50256113025a257d844c695f611309601f611300595f61344c695f611307695f6d844c6
  | 7, 0, 0 => 0x257d844c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc30000000000000000000000000000000000000000000000000000000000ff8c100000000000000000000000000000000000000000000000000000000000c9732c000000000000000000000000000000000000000000000000000000000038f0e3000000000000000000000000000000000000000000000000000000000007ffff000000000000000000000000000000000000000000000000000000000007f01f000000000000000000000000000000000000000000000000000000000007f0000000000000000000000000000000000000000000000000000000000000000fff
  | 0, 1 => 0x3680000000000000000000000000000000000000000000000000000000000000060cd30000000000000000000000000000000000000000000000000000000000060c1000000000000000000000000000000000000000000000000000000000000073ef000000000000000000000000000000000000000000000000000000000000730c000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000000000030c
  | 0, 2 => 0xc70c100000000000000000000000000000000000000000000000000000000000c700000000000000000000000000000000000000000000000000000000000000c00f0c0000000000000000000000000000000000000000000000000000000000c00f00000000000000000000000000000000000000000000000000000000000036ffff000000000000000000000000000000000000000000000000000000000036f0000000000000000000000000000000000000000000000000000000000000368cd300000000000000000000000000000000000000000000000000000000003680c3
  | 0, 3 => 0xf80fe00000000000000000000000000000000000000000000000000000000000f80f000000000000000000000000000000000000000000000000000000000000f803e00000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000f78fdf0000000000000000000000000000000000000000000000000000000000c770000000000000000000000000000000000000000000000000000000000000c00fe00000000000000000000000000000000000000000000000000000000000c70f1c
  | 0, 4 => 0xffff1c0000000000000000000000000000000000000000000000000000000000fff3ef0000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ff0ffc0000000000000000000000000000000000000000000000000000000000f87fef0000000000000000000000000000000000000000000000000000000000f870000000000000000000000000000000000000000000000000000000000000f80fec0000000000000000000000000000000000000000000000000000000000f80fff
  | 0, 5 => 0xffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1295d70000000000000000000000000000000000000000000000000000000000a408000000000000000000000000000000000000000000000000000000000000496228000000000000000000000000000000000000000000000000000000000018d0a2000000000000000000000000000000000000000000000000000000000003b55f000000000000000000000000000000000000000000000000000000000003b01f000000000000000000000000000000000000000000000000000000000003b00a0000000000000000000000000000000000000000000000000000000000000555
  | 0, 1 => 0xb698820000000000000000000000000000000000000000000000000000000000b69dd70000000000000000000000000000000000000000000000000000000000a60d5500000000000000000000000000000000000000000000000000000000005bf7ff00000000000000000000000000000000000000000000000000000000005bf7ff00000000000000000000000000000000000000000000000000000000005bf2aa00000000000000000000000000000000000000000000000000000000005847e0000000000000000000000000000000000000000000000000000000000043275d
  | 0, 2 => 0xe72f5d0000000000000000000000000000000000000000000000000000000000e72a080000000000000000000000000000000000000000000000000000000000e72f5d0000000000000000000000000000000000000000000000000000000000e40f400000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffaaa0000000000000000000000000000000000000000000000000000000000b69dd70000000000000000000000000000000000000000000000000000000000b69dd7
  | 0, 3 => 0xfc4fe00000000000000000000000000000000000000000000000000000000000fc4fe00000000000000000000000000000000000000000000000000000000000fc4fe00000000000000000000000000000000000000000000000000000000000fc4aa00000000000000000000000000000000000000000000000000000000000f7bfdf0000000000000000000000000000000000000000000000000000000000fffaaa0000000000000000000000000000000000000000000000000000000000fc4fe00000000000000000000000000000000000000000000000000000000000e72f5d
  | 0, 4 => 0xffffff0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffaaa0000000000000000000000000000000000000000000000000000000000ff6ffd0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffaaa0000000000000000000000000000000000000000000000000000000000ff6ffd0000000000000000000000000000000000000000000000000000000000fc4ff5
  | 0, 5 => 0xffffea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split (range_split z5_0 z5_16) z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_31_32
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 33, 33, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [35, 37, 41, 35, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [55118191273251, 37525870486819, 41923883442981, 39724860188965, 41923916997923, 37525870487843, 46321963509027, 44122839589673, 48559456330542, 55118258645283, 41923883444517, 46343253468462, 46321862845225, 48520953209637, 41923916998947, 48542276723502, 61715227747113, 57317180973861, 46343539799598, 61787955864378]
def xsM : List Nat := roots_31_32.map (· &&& dom_31_32)
def goalM : Nat := goal_31_32 &&& dom_31_32
def NN : Nat → Nat
  | 4 => 3
  | 5 => 48
  | 6 => 25
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafd37c515f5ce3511933c25c
  | 5, 0 => 0xfe5aaef7f6231615f10bf213eb289c15e3f30ce8e05c220bdee8ffb1dc1b0d52da15f4e2cd07a878cce3300ecbba9a76c6aee843bac05386b8694a06b740b46eb72fa6d6b10a609b98c2c66d891d1cfd837263dc7dc2892577dc40c7764c6cf37523d75b6761f1c7643ce693636d008b608578e95f5ce3515d69a9385afe27275786533a563e80145116d3de48efc330430c6d323c2f10113a877c60239e6b931d05c19c1b99c4030e094e0c0c70127509f3bf1206d2e61d0467640c00ef901f
  | 6, 0 => 0xf10bf213eb289c15db85cf97ccc7d25dcbba9a76c6e47c5fb740b46ea3321dd28f19090277186efb7523d75b6b1890e067e5bb3d608578e95f5ce351531e2a99527e04584fbea8484995ef473c415933358964b82f5e14ef273b926c1dcf2103059706fd
  | 7, 0 => 0x5f5ce351
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000000000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000555500000000
  | 0, 1 => 0xc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000088888888000000000000000000000000000000000000000000000000000000005555555500000000
  | 0, 2 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc888800000000000000000000000000000000000000000000000000000000cccc000000000000
  | 0, 3 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f000f00000000000
  | 0, 4 => 0xffff333300000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff0000000000000000000000000000000000000000000000000000000000fff0f0f000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ffcc000000000000000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 0, 5 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa0000000000000000000000000000000000000000000000000000000000ffff888800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xba348d499f6923540b2548d4
  | 5, 0, 0 => 0x69240d0d677da345585f692356a7da34557da40d15667d348d599f74f356668d1435a1f692355f692340599f712356c7da48d59a06922d6a7da488599f488115f6924085
  | 5, 0, 1 => 0x7da491356d7d948d5a9f69231697da48d57da552356691a48d59a5612355f692202599f692215f69648d599f694356b7da40d57da48d09667da48d5a9a48d0d6648d1035
  | 5, 0, 2 => 0x9df692355f6922075a9f692355f69240d589f692355f69234757da48e35667da5c957da48d05667da2055692343096669234357da48d19667db48d57da34509667da3455
  | 6, 0, 0 => 0x99f69234a60267da488599f69848d699f692343601f69234250267da48d59a07da48d699f69748d6ae67da48d699f692348699f692342699f692349699f6923456b667da48d699f6923cd699f79a48d6
  | 6, 0, 1 => 0x2a7da48d501f69240d599f69234c6aa67da48d6026692343599f69240d60267da34559a57da48d699f75a48d6
  | 7, 0, 0 => 0x267da48d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fe00000000000000000000000000000000000000000000000000000000000003f1ffff0000000000000000000000000000000000000000000000000000000003f1f1170000000000000000000000000000000000000000000000000000000000cfcf0f00000000000000000000000000000000000000000000000000000000003fc0ff0000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000000ee80000000000000000000000000000000000000000000000000000000000003ff8
  | 0, 1 => 0xe0000000000000000000000000000000000000000000000000000000000001ffff000000000000000000000000000000000000000000000000000000000001c007000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe3ff8
  | 0, 2 => 0xfceef00000000000000000000000000000000000000000000000000000000000fc00700000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000e0ee800000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000e0ee800000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000e0000
  | 0, 3 => 0x3c03f000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000033e3ef800000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033000000000000000000000000000000000000000000000000000000000000003003000
  | 0, 4 => 0x3fff1170000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003f03ff00000000000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000003f030f00000000000000000000000000000000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000003ce00000000000000000000000000000000000000000000000000000000000003c1ff07
  | 0, 5 => 0x3ffff000000000000000000000000000000000000000000000000000000000003fff0f00000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000003ffcee80000000000000000000000000000000000000000000000000000000003ffc0070000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2ac0880000000000000000000000000000000000000000000000000000000000151b77f00000000000000000000000000000000000000000000000000000000015191160000000000000000000000000000000000000000000000000000000000cb4b0d000000000000000000000000000000000000000000000000000000000036c0bb000000000000000000000000000000000000000000000000000000000000377f00000000000000000000000000000000000000000000000000000000000026690000000000000000000000000000000000000000000000000000000000002440
  | 0, 1 => 0x22424e0000000000000000000000000000000000000000000000000000000000153f77f000000000000000000000000000000000000000000000000000000000153d33f000000000000000000000000000000000000000000000000000000000153c0000000000000000000000000000000000000000000000000000000000001411304000000000000000000000000000000000000000000000000000000000110903200000000000000000000000000000000000000000000000000000000000242290000000000000000000000000000000000000000000000000000000002ac2cc0
  | 0, 2 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffdbbf0000000000000000000000000000000000000000000000000000000003ffc8800000000000000000000000000000000000000000000000000000000003befefb000000000000000000000000000000000000000000000000000000000334b4f20000000000000000000000000000000000000000000000000000000002ae6ee90000000000000000000000000000000000000000000000000000000002ae4aa90000000000000000000000000000000000000000000000000000000002ae4880
  | 0, 3 => 0x3c93f440000000000000000000000000000000000000000000000000000000003c908000000000000000000000000000000000000000000000000000000000003befefb000000000000000000000000000000000000000000000000000000000375b7f6000000000000000000000000000000000000000000000000000000000336f6fb000000000000000000000000000000000000000000000000000000000334b4f200000000000000000000000000000000000000000000000000000000033480800000000000000000000000000000000000000000000000000000000003003440
  | 0, 4 => 0x3ffd9960000000000000000000000000000000000000000000000000000000003ffc8800000000000000000000000000000000000000000000000000000000003fdbff60000000000000000000000000000000000000000000000000000000003fdbfc40000000000000000000000000000000000000000000000000000000003fdbcf20000000000000000000000000000000000000000000000000000000003fd88800000000000000000000000000000000000000000000000000000000003ef48800000000000000000000000000000000000000000000000000000000003dbff7f
  | 0, 5 => 0x3ffffc40000000000000000000000000000000000000000000000000000000003fffcf20000000000000000000000000000000000000000000000000000000003fffcc00000000000000000000000000000000000000000000000000000000003ffeee90000000000000000000000000000000000000000000000000000000003ffdbbf0000000000000000000000000000000000000000000000000000000003ffdb840000000000000000000000000000000000000000000000000000000003ffcaa9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31_32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31_32 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31_32 == dom_31_32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31_32 goalM u ys) : RunD dom_31_32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split (range_split z5_0 z5_16) z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_31_32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31_32 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31_32 roots_31_32 goal_31_32 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31_32 goal_31_32 := by
    have h0 : isConstB dom_31_32 goal_31_32 = false := by decide +kernel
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

end S_31_32

theorem low_31_32 : Lower dom_31_32 roots_31_32 goal_31_32 8 := S_31_32.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (5, 21), (6, 7), (6, 22), (9, 25), (10, 26), (11, 15), (11, 27), (13, 15), (13, 29), (14, 15), (14, 30), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 11, 11, 13, 13, 14, 14, 17, 17, 17, 18, 18, 18, 20, 20, 24, 24, 28, 28]
def r2sG : List Nat := [7, 19, 7, 21, 7, 22, 25, 26, 15, 27, 15, 29, 15, 30, 19, 21, 25, 19, 22, 26, 21, 22, 25, 26, 29, 30]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [6618881594631, 5510729634567, 18713224087317, 18704667838227, 19804196308755, 6610258105095, 19864560735507, 19817165358870, 18713358698261, 19864628107539, 22067828822810, 21994629629717, 22012011090709, 22011809498901, 22063550698265, 22016087623446]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 54
  | 6 => 25
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x26e022e5
  | 4, 0 => 0xd6c5be85cf2c67f0bdb54fdfac05225e4c1bbac241abf4362c3d4c092be6a4f5122428c7
  | 5, 0 => 0xfae08918de66a692db28c8b0d95bcf74d9371b56d68db2b9cfea91c3cb919aa2c6d1279cc56e12e7c5159104bdb54fdfba706dd2ac05225ea8c00fb3a571db92a3d6d9bc8fafa10d8c616cec8a60803e83fb0bac82ee5fda81ea162e7c1887fa6f5141bc6baa581369ddf1346872c11d64d480335e1d4aa85dde826f55fbf4bf537bfbe75299e96d526e44fc4ca62407439e85fd4166ee5a4111cb143a6b8d413644681c32f633fb30f5474d305a4c6e2b67b4162637312d1e160bf01d973d961ac7d7cf1749ddc8158632871211c2ed1072b843104f441f
  | 6, 0 => 0xfd575aabe40c141be0bddffac5159104be3a6442b4992a82ac05225ea0508cfd8fafa10d8c616cec818360617ecfa1837702c5a9744473ec69ddf134554c825e5299e96d3a6b8d4130706e42276bea4325303d37206585ea1b8a7ef1126b25b70241d3e1
  | 7, 0 => 0xac05225e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000f0f0f00000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333
  | 0, 2 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc888800000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000cc00cc00
  | 0, 3 => 0xff00cc0000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0fff0ff00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0a0a000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f000f000
  | 0, 4 => 0xfff0f0f000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffc0ffc000000000000000000000000000000000000000000000000000000000ff88ff8800000000000000000000000000000000000000000000000000000000ff00ffff00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000
  | 0, 5 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x264cd3
  | 4, 0, 0 => 0x9d3380402d9933900aa74ce4aa16d33940aa74c940216d6290085b48c402a4ce0900aa94cd4
  | 5, 0, 0 => 0x2a6d54ce502a85b4c9502aa53387502a4ce1c4502a4ce1c650226d3380502aa5338b502a85d4cb502aa5b4c9502a81b4ce502a6d3244502a89b4ce502a91b4ce502a9e14ce502a793387502aa1b4ce5
  | 5, 0, 1 => 0x2a95b40e502a79b388502a85b48e50214ce1c0502a79b4ce502a9db4ce502a84e207502aa584ce502a6d3381502a85a4ce50216d3240502a853387502a85b5ca502a85b248502a8db4ce502a7db4ce5
  | 5, 0, 2 => 0x2a9de4ce502a6d3383502a8544ce502c85b44e50216d33805000aa74ce402daa94ce502a85b4ce50296d3380501b4ce10050216d64ce502aa5b4ce502a6d3384502a6d33865aa96d338a601e6d33805
  | 5, 0, 3 => 0x2a99b4ce502e79b4ce502a6d3385502a71b4ce502a85b4cd502d8594ce5
  | 6, 0, 0 => 0x2a6d33845b6a85b4ce6aa16d33886baa85b4ce6aa16d33ce602a79b4ce5aa16d338c602a853387502a85b4c95aa585b4ce6aea85b4ce6aa16d84ce6aa175b4ce6aa16d33806aa16d340e6aa16d94ce6
  | 6, 0, 1 => 0xaa16d33876aa985b4ce6aa16d338460216d33805aa179b4ce6aa16d74ce602a85b4ce5aa16d338a602aa5b4ce5
  | 7, 0, 0 => 0x2a85b4ce5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcfc3c30000000000000000000000000000000000000000000000000000000000c003c000000000000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000003fc03f00000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000fc3c300000000000000000000000000000000000000000000000000000000000fc0030000000000000000000000000000000000000000000000000000000000003fff
  | 0, 1 => 0x3030000000000000000000000000000000000000000000000000000000000001cf4f000000000000000000000000000000000000000000000000000000000001cc0c000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000c0c00000000000000000000000000000000000000000000000000000000000003030000000000000000000000000000000000000000000000000000000003fe30b00000000000000000000000000000000000000000000000000000000003f1cc4c
  | 0, 2 => 0xfffff00000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000003c3c00000000000000000000000000000000000000000000000000000000000e33b300000000000000000000000000000000000000000000000000000000000e030300000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000003380
  | 0, 3 => 0x3c033800000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000331ff7f00000000000000000000000000000000000000000000000000000000033ffc3f0000000000000000000000000000000000000000000000000000000003303c3c0000000000000000000000000000000000000000000000000000000003300c0c00000000000000000000000000000000000000000000000000000000033000000000000000000000000000000000000000000000000000000000000003003c00
  | 0, 4 => 0x3f03c3c0000000000000000000000000000000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000003ce3ff30000000000000000000000000000000000000000000000000000000003c03ff00000000000000000000000000000000000000000000000000000000003c03fc30000000000000000000000000000000000000000000000000000000003c03fff0000000000000000000000000000000000000000000000000000000003c03fc00000000000000000000000000000000000000000000000000000000003c03c00
  | 0, 5 => 0x3ffffc00000000000000000000000000000000000000000000000000000000003fffc3c0000000000000000000000000000000000000000000000000000000003fff3b30000000000000000000000000000000000000000000000000000000003ffcf4f0000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003f03ffc0000000000000000000000000000000000000000000000000000000003f03fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcb42c20000000000000000000000000000000000000000000000000000000000c902c0000000000000000000000000000000000000000000000000000000000036d53f000000000000000000000000000000000000000000000000000000000036c03f000000000000000000000000000000000000000000000000000000000036c02a000000000000000000000000000000000000000000000000000000000002400200000000000000000000000000000000000000000000000000000000000240020000000000000000000000000000000000000000000000000000000000001515
  | 0, 1 => 0x2243535000000000000000000000000000000000000000000000000000000000153df5f000000000000000000000000000000000000000000000000000000000153df5f000000000000000000000000000000000000000000000000000000000153ca4a0000000000000000000000000000000000000000000000000000000001109d1d00000000000000000000000000000000000000000000000000000000000257170000000000000000000000000000000000000000000000000000000002ac20a00000000000000000000000000000000000000000000000000000000001518848
  | 0, 2 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffeaea0000000000000000000000000000000000000000000000000000000003c93fc0000000000000000000000000000000000000000000000000000000000334bd3d0000000000000000000000000000000000000000000000000000000002ae77b70000000000000000000000000000000000000000000000000000000002ae77b70000000000000000000000000000000000000000000000000000000002ae62a20000000000000000000000000000000000000000000000000000000002883780
  | 0, 3 => 0x3c93fc00000000000000000000000000000000000000000000000000000000003c92ac0000000000000000000000000000000000000000000000000000000000377ff7f000000000000000000000000000000000000000000000000000000000336fd3f000000000000000000000000000000000000000000000000000000000334bd3d000000000000000000000000000000000000000000000000000000000334bd3d000000000000000000000000000000000000000000000000000000000334a8280000000000000000000000000000000000000000000000000000000003003d00
  | 0, 4 => 0x3fdbffd0000000000000000000000000000000000000000000000000000000003fdaae80000000000000000000000000000000000000000000000000000000003ef7ff70000000000000000000000000000000000000000000000000000000003ed3ff50000000000000000000000000000000000000000000000000000000003cb7fd70000000000000000000000000000000000000000000000000000000003c93fd50000000000000000000000000000000000000000000000000000000003c93fc00000000000000000000000000000000000000000000000000000000003c93fc0
  | 0, 5 => 0x3ffffea0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffeaea0000000000000000000000000000000000000000000000000000000003fdbffd0000000000000000000000000000000000000000000000000000000003fdbfe8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (5, 21), (6, 7), (6, 22), (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 17, 17, 18, 18, 20, 20]
def r2sG : List Nat := [7, 19, 7, 21, 7, 22, 19, 21, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5510729634567, 18713224087317, 18704667838227, 6610258105095, 19804196308755, 6618881594631, 21998907754262, 21994629629717, 22016087623446, 22011809498901, 19864560735507]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x678b910d1fb98b0a009dd4b9
  | 4, 0 => 0x678b910d1ee7c5011e9a961113f21d4b0e6372010323bab2
  | 5, 0 => 0x6dc1642c678b910d1a705e4b0e63720104ef3307
  | 6, 0 => 0x678b910d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000000880088000000000000000000000000000000000000000000000000000000000033003300000000000000000000000000000000000000000000000000000000000f000f
  | 0, 1 => 0xff00f00000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f000c00000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000e000e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xcb744965440c823
  | 4, 0, 0 => 0xcb7440ca744b974350c41040cb4140d9744
  | 5, 0, 0 => 0xcb74050cb744dcb7450cb414cb7425
  | 6, 0, 0 => 0xcb744
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3330000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000cf00000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000ccc00000000000000000000000000000000000000000000000000000000000003c3
  | 0, 1 => 0xffc0000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000c3c0000000000000000000000000000000000000000000000000000000000000c300000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000003c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb770000000000000000000000000000000000000000000000000000000000000b620000000000000000000000000000000000000000000000000000000000000a3500000000000000000000000000000000000000000000000000000000000005df00000000000000000000000000000000000000000000000000000000000005ca000000000000000000000000000000000000000000000000000000000000015700000000000000000000000000000000000000000000000000000000000004880000000000000000000000000000000000000000000000000000000000000142
  | 0, 1 => 0xfff0000000000000000000000000000000000000000000000000000000000000fea0000000000000000000000000000000000000000000000000000000000000ebd0000000000000000000000000000000000000000000000000000000000000ebd0000000000000000000000000000000000000000000000000000000000000ea80000000000000000000000000000000000000000000000000000000000000ebd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (9, 25), (9, 41), (10, 26), (11, 27), (11, 43), (17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 11, 11, 17, 17, 18, 18, 24, 24, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [19, 35, 25, 41, 26, 27, 43, 19, 25, 19, 26, 25, 26, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [19864628107539, 19804801145363, 26427641109017, 26465875333914, 26461597209369]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 3
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc3827481618139c75b0c62dc
  | 5, 0 => 0xeaaab64ad3d4756ac38274817628b61a4cac355d4599038c37f8ccf4
  | 6, 0 => 0xc3827481
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a0a0a00000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 0, 1 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb987650a8764098754
  | 5, 0, 0 => 0x987605987645b98765c98765b98735b97625b87615
  | 6, 0, 0 => 0xb98765
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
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
  | 0, 0 => 0x66867300000000000000000000000000000000000000000000000000000000001861ef000000000000000000000000000000000000000000000000000000000018618000000000000000000000000000000000000000000000000000000000001860000000000000000000000000000000000000000000000000000000000001e79e10000000000000000000000000000000000000000000000000000000000078e783000000000000000000000000000000000000000000000000000000000007e07f0000000000000000000000000000000000000000000000000000000000001fff
  | 0, 1 => 0x1ffff800000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001f87f800000000000000000000000000000000000000000000000000000000001f81f80000000000000000000000000000000000000000000000000000000000187187c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16eb6f30000000000000000000000000000000000000000000000000000000000bbebef0000000000000000000000000000000000000000000000000000000000bbebef0000000000000000000000000000000000000000000000000000000000bbe04a0000000000000000000000000000000000000000000000000000000001441410000000000000000000000000000000000000000000000000000000000028a283000000000000000000000000000000000000000000000000000000000003e04a0000000000000000000000000000000000000000000000000000000000001fb5
  | 0, 1 => 0x1ffffff0000000000000000000000000000000000000000000000000000000001ffe04a0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001fc1fb50000000000000000000000000000000000000000000000000000000001d75d7c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_55_8
def pairsG : List (Nat × Nat) := [(9, 25), (9, 41), (10, 26), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (24, 25), (24, 26), (28, 29), (28, 30), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [9, 9, 10, 11, 11, 11, 13, 13, 13, 14, 14, 14, 24, 24, 28, 28, 40, 42, 42, 42, 44, 44, 56, 56, 60, 60]
def r2sG : List Nat := [25, 41, 26, 15, 27, 43, 15, 29, 45, 15, 30, 46, 25, 26, 29, 30, 41, 43, 46, 58, 45, 46, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [15441115097359, 26427641109017, 15449468836111, 26435743452954]
def xsM : List Nat := roots_55_8.map (· &&& dom_55_8)
def goalM : Nat := goal_55_8 &&& dom_55_8
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x57865478
  | 4, 0 => 0xc22d231e6791188015c5e4d0
  | 5, 0 => 0xfa2330d0c9b32fd6c22d231e9192a4a67ef3d89f7a5e756527f195c025d0a8d8122ba2c0
  | 6, 0 => 0xc22d231e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00c000cc00c000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 1 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xd753
  | 4, 0, 0 => 0xca98550ca7540db854
  | 5, 0, 0 => 0xda9855ca8525ca9855c98515ca9535a98505ca9845cba855ca8655
  | 6, 0, 0 => 0xca9855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 24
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
  | 0, 0 => 0xe000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001fb0000000000000000000000000000000000000000000000000000000003fffe040000000000000000000000000000000000000000000000000000000003f1f1c30000000000000000000000000000000000000000000000000000000000cf303f00000000000000000000000000000000000000000000000000000000003f0fff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x3fff0000000000000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000000000000003f0ffc00000000000000000000000000000000000000000000000000000000003c0f000000000000000000000000000000000000000000000000000000000000330cfc000000000000000000000000000000000000000000000000000000000000e0e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2acae5c0000000000000000000000000000000000000000000000000000000002248e4800000000000000000000000000000000000000000000000000000000015353fb0000000000000000000000000000000000000000000000000000000002acac0400000000000000000000000000000000000000000000000000000000015151830000000000000000000000000000000000000000000000000000000000cb30370000000000000000000000000000000000000000000000000000000000370b6a000000000000000000000000000000000000000000000000000000000000f6dd
  | 0, 1 => 0x3fffdb70000000000000000000000000000000000000000000000000000000003ff09220000000000000000000000000000000000000000000000000000000003fcffdd0000000000000000000000000000000000000000000000000000000003c8f495000000000000000000000000000000000000000000000000000000000334cfc80000000000000000000000000000000000000000000000000000000002aeae7c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55_8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55_8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55_8 == dom_55_8) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55_8 goalM u ys) : RunD dom_55_8 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55_8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_55_8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55_8 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55_8 roots_55_8 goal_55_8 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55_8 goal_55_8 := by
    have h0 : isConstB dom_55_8 goal_55_8 = false := by decide +kernel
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

end S_55_8

theorem low_55_8 : Lower dom_55_8 roots_55_8 goal_55_8 7 := S_55_8.noCircuit

namespace S_59_4
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (5, 37), (6, 7), (6, 22), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (20, 21), (20, 22), (28, 29), (28, 30), (36, 37), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62)]
def r1sG : List Nat := [5, 5, 5, 6, 6, 13, 13, 13, 14, 14, 14, 20, 20, 28, 28, 36, 38, 38, 38, 44, 44, 52, 52, 60, 60]
def r2sG : List Nat := [7, 21, 37, 7, 22, 15, 29, 45, 15, 30, 46, 21, 22, 29, 30, 37, 39, 46, 54, 45, 46, 53, 54, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [15415108834567, 41803154589477, 22012347356693, 48438727477038, 41803657913607, 22016087623446]
def xsM : List Nat := roots_59_4.map (· &&& dom_59_4)
def goalM : Nat := goal_59_4 &&& dom_59_4
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd10535dc
  | 4, 0 => 0xeb9aeba9c13633308b9a79a089a9a1a2
  | 5, 0 => 0xfc11aec4d9a821449980a90d89a9a1a26c7847d95dfaef255a59efe722a2d92a212d34bf16a2ecc7156cead3
  | 6, 0 => 0x89a9a1a2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 0, 1 => 0xf0f0f0a0f0f00000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f0a0f0a000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000
  | 0, 2 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3ce53
  | 4, 0, 0 => 0x45c72a020d39500c51ca90624e55
  | 5, 0, 0 => 0x418939160c398aac49ca05831272ac18928d60c3944b062ce55839872ac5893956093942b0620e55
  | 6, 0, 0 => 0x10624e55
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70718000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000e70000000000000000000000000000000000000000000000000000000001ffff180000000000000000000000000000000000000000000000000000000001f8f8e7000000000000000000000000000000000000000000000000000000000067981f00000000000000000000000000000000000000000000000000000000001f87ff0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x1f878000000000000000000000000000000000000000000000000000000000001f87fe00000000000000000000000000000000000000000000000000000000001f878000000000000000000000000000000000000000000000000000000000001e0780000000000000000000000000000000000000000000000000000000000019867e7000000000000000000000000000000000000000000000000000000000198000000000000000000000000000000000000000000000000000000000000019867e00000000000000000000000000000000000000000000000000000000001980000
  | 0, 2 => 0x1fff8000000000000000000000000000000000000000000000000000000000001ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x157573900000000000000000000000000000000000000000000000000000000011247200000000000000000000000000000000000000000000000000000000000a9a9ef00000000000000000000000000000000000000000000000000000000015656100000000000000000000000000000000000000000000000000000000000a8a8c6000000000000000000000000000000000000000000000000000000000065981f00000000000000000000000000000000000000000000000000000000001b85ad0000000000000000000000000000000000000000000000000000000000007b7b
  | 0, 1 => 0x1fffed60000000000000000000000000000000000000000000000000000000001fe7ff20000000000000000000000000000000000000000000000000000000001fe7ed20000000000000000000000000000000000000000000000000000000001e47a520000000000000000000000000000000000000000000000000000000001bbefef0000000000000000000000000000000000000000000000000000000001bb848400000000000000000000000000000000000000000000000000000000019a67e000000000000000000000000000000000000000000000000000000000019a0480
  | 0, 2 => 0x1fffed60000000000000000000000000000000000000000000000000000000001ff8484
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59_4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59_4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59_4 == dom_59_4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59_4 goalM u ys) : RunD dom_59_4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59_4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_59_4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59_4 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59_4 roots_59_4 goal_59_4 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59_4 goal_59_4 := by
    have h0 : isConstB dom_59_4 goal_59_4 = false := by decide +kernel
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

end S_59_4

theorem low_59_4 : Lower dom_59_4 roots_59_4 goal_59_4 7 := S_59_4.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 22), (10, 26), (14, 30), (14, 46), (18, 22), (18, 26), (20, 22), (24, 26), (28, 30), (38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62)]
def r1sG : List Nat := [6, 10, 14, 14, 18, 18, 20, 24, 28, 38, 38, 42, 42, 44, 50, 50, 52, 56, 60]
def r2sG : List Nat := [22, 26, 30, 46, 22, 26, 22, 26, 30, 46, 54, 46, 58, 46, 54, 58, 54, 58, 62]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [19817686768150, 19834799527450, 41859458931222]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa91103de
  | 5, 0 => 0xa91103de
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f0000000000000000000000000000000000000000000000000000000000006398e000000000000000000000000000000000000000000000000000000000005274d000000000000000000000000000000000000000000000000000000000000de3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe08000000000000000000000000000000000000000000000000000000000007d5f7000000000000000000000000000000000000000000000000000000000006bbae0000000000000000000000000000000000000000000000000000000000056f5d000000000000000000000000000000000000000000000000000000000007ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_62_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 21), (5, 37), (9, 25), (9, 41), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (33, 35), (33, 37), (33, 41), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 9, 9, 11, 11, 11, 13, 13, 13, 17, 17, 17, 33, 33, 33, 49, 49, 49]
def r2sG : List Nat := [7, 19, 35, 7, 21, 37, 25, 41, 15, 27, 43, 15, 29, 45, 19, 21, 25, 35, 37, 41, 51, 53, 57]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [5510729634567, 18713224087317, 18704667838227]
def xsM : List Nat := roots_62_1.map (· &&& dom_62_1)
def goalM : Nat := goal_62_1 &&& dom_62_1
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbdf9b4584ced5003
  | 5, 0 => 0x4ced5003
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000008888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x544246885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fc00000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000071c0000000000000000000000000000000000000000000000000000000000000003fc000000000000000000000000000000000000000000000000000000000000038380000000000000000000000000000000000000000000000000000000000000707
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff6f600000000000000000000000000000000000000000000000000000000007e24a4000000000000000000000000000000000000000000000000000000000071d2520000000000000000000000000000000000000000000000000000000000493fc0000000000000000000000000000000000000000000000000000000000024b9390000000000000000000000000000000000000000000000000000000000124f0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62_1 == dom_62_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62_1 goalM u ys) : RunD dom_62_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62_1 roots_62_1 goal_62_1 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62_1 goal_62_1 := by
    have h0 : isConstB dom_62_1 goal_62_1 = false := by decide +kernel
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

end S_62_1

theorem low_62_1 : Lower dom_62_1 roots_62_1 goal_62_1 6 := S_62_1.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (6, 7), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 33, 33, 34, 36, 38]
def r2sG : List Nat := [7, 35, 7, 37, 7, 35, 37, 35, 37, 39]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [5510999122695]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x257ee561
  | 4, 0 => 0x257ee561
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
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
  | 0, 0 => 0x3e0000000000000000000000000000000000000000000000000000000000000031c0000000000000000000000000000000000000000000000000000000000000293000000000000000000000000000000000000000000000000000000000000006f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ea000000000000000000000000000000000000000000000000000000000000035d00000000000000000000000000000000000000000000000000000000000002b700000000000000000000000000000000000000000000000000000000000003ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_53_10
def pairsG : List (Nat × Nat) := [(10, 26), (11, 15), (11, 27), (11, 43), (14, 15), (14, 30), (14, 46), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [10, 11, 11, 11, 14, 14, 14, 42, 42, 42]
def r2sG : List Nat := [26, 15, 27, 43, 15, 30, 46, 43, 46, 58]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [15441115097871]
def xsM : List Nat := roots_53_10.map (· &&& dom_53_10)
def goalM : Nat := goal_53_10 &&& dom_53_10
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1e69b7d5
  | 4, 0 => 0x1e69b7d5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c000c000c000c0000000000000000000000000000000000000000000000000008800880088008800
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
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
  | 0, 0 => 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c800000000000000000000000000000000000000000000000000000000000002250000000000000000000000000000000000000000000000000000000000000172000000000000000000000000000000000000000000000000000000000000009e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53_10 == dom_53_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53_10 goalM u ys) : RunD dom_53_10 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53_10 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53_10 roots_53_10 goal_53_10 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53_10 goal_53_10 := by
    have h0 : isConstB dom_53_10 goal_53_10 = false := by decide +kernel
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

end S_53_10

theorem low_53_10 : Lower dom_53_10 roots_53_10 goal_53_10 5 := S_53_10.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 21), (5, 37), (6, 7), (6, 22), (9, 25), (9, 41), (10, 26), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 9, 9, 10, 11, 11, 11, 13, 13, 13, 14, 14, 14, 17, 17, 17, 18, 18, 18, 20, 20, 24, 24, 28, 28, 33, 33, 33, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [7, 19, 35, 7, 21, 37, 7, 22, 25, 41, 26, 15, 27, 43, 15, 29, 45, 15, 30, 46, 19, 21, 25, 19, 22, 26, 21, 22, 25, 26, 29, 30, 35, 37, 41, 35, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [6610258105095, 6618881594631, 18713224087317, 18704667838227, 5510729634567, 19804196308755, 19864560735507, 19864628107539, 22011809498901, 5510999122695, 22063954667797, 18713880173077, 22012347356693, 26461934069017, 19817030682390, 22003336939286, 19804801866262, 18730992932377, 15449334355207, 15406755357447, 15406755355143, 41859458931222, 18713225135909, 22012414335509, 36305411180325, 15415041988871, 30808507750933, 26435608971034, 22046774467093, 46239804753710, 18748172801561, 41803203285767, 5506619477767, 30859980579609, 22067828560662, 36296854931235, 26461597209369, 46192611165987, 18704735279379, 12121037677319, 41794564654883, 41829394162439, 26465875333914, 19804734035475]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 84
  | 7 => 292
  | 8 => 135
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x754421fc6f0c22d80d77c784
  | 6, 0 => 0xd5f0f092d5de79fbd4e034e8d299cc26c8721513c5643218c52154fec291ff04b1857d8db02be350ad0e3d8baad832fdaa5cb66aa540cb2e9fccbae49cf000b59a787a599791ee6196df6599969896b495bb424f8e1023668744a6f8872085af8439d46b84149d9083d3f0b080f736817b98f5687413a80673e4a314734bd99470bc839a6b43cd8a655e134e63440c7261cbeb9557ebd8e057530f60536068ee51ac20304aae3b9e4943d7a94846aca847ab784b474b423e436382a23dbd4b0a3c73d1683c6adc4237854be636bd7d74354b0a45342e277a32973ec625433d231a0f2ada13412e62096e943808f317a506d5268206165d760500713304e549e4
  | 6, 1 => 0xff2252acff1aad76f97998eef92649b5f8bcae25f7c5a04af7988adbf60e9054f575c6d4ee2cb29fee13d9ade919e04ae8d9024ce85d85b9e5ce2fbfe580cb8ae41b3a0ae334917cdfd3e388d87949a8
  | 7, 0 => 0x3644f7dd3542ae73345ddff534487e1233cd017f3140401c30ddf4912e3b996a2a6347522a47f4e429af2b6429259dd728a4a83e27d2573727bb223c27b32aa82648e3a824f59d082416c07e23f0c29e232c6add229030a4224d3e3d2208064121eaa96f211778dc204fb0ae1df73f721d85da9b1c96ea491c228a231b9ff3ad1b24771a1ac6e6c71aa1953a1a07944f19ddb2d519ba301a16c91dcd16446b9c163cc66615af65f11396313e11bd00b7104862a50ee7b93a0ecc23a60e38b6fe0d7f85ab0c9359830b5bfccf0af197a6096f6e7c0919997807a7264907073daf065bd6fd06237d4e060e01a40535f29d020b934d0198403d015517830029bfef
  | 7, 1 => 0x6be5d2566a8281de6a41599e69ee0a6569846ed5689b9903683daa906805cfb767be1d3b66d0a35665b3f9f76579a4ac64c8c42e64497e5c6414205d6332600f62d73fc8601579706008d5905f18482b5ecd913b5d797f965d24c09a5c7fd5c75b34bf745af3513e5a859b9259a0c2fc597ca1b3592546695810d46d574ab38e5695f06f56488c3a54de0ffe5462936b545f13eb5395ea58538cf5324fbdd0064d1a0f054b50406a4a9428d249e8ddff49bb2fc34850b42847b76ea347703dcb46de75944640bf1845fdca9c45a7f5984486548a445ca64c43c1fcc941b8ea3b40e5429a3e8cd15e3d2c7c353b05d6f73a4fc2063939d5c33872edd936b521a2
  | 7, 2 => 0xa84d0c96a81e07a4a7db1328a7853e24a6e98352a692d1eba5323c56a4f5e82aa37a73fba34d458fa1033ae0a09db9cc9fc0bc2f9ce44dc09b5bed5b9b36b6809b258fe999f80ac698f4208d9873ca0f9848d5ba977d710296055025949f308d9402840892bb0e589117715e90f610e68fa972eb8d1b84e68b6e900e8b4b712b89acfcb189312aef87de9c8a8412bccd83fe99eb83c7f1fb839c61958397403a82f4c16882c96d8a80ab0b5c7f6323277e877dce7cb8d26e7961f72778a66659779ce73276132263751532dd73bb015973515c0b73437dc270607efa7019ef696fb8decd6f410f6b6f13e0ff6e70a20f6dafa0f16c8c37936c85f2fa6c64553c
  | 7, 3 => 0xe1760161df942e03de961afadd2c37d2db4f33a9dae51d0fd9b417f4d9288e6bd872797ad7e8ebedd689012bd4061f74d2b422bed2917054d23dc786d1e7bd46d1537ebad1296545d037e7afcef767cfcbd5b4f2cb5a385fcb18ca29c9f4a6dfc8a7967dc7fcec2ec72863d7c69f77c7c501ec89c46ac8f7c416706bc3e2d77bc2138c1cc1f2c1fcc19d30e4c1980f89c0f590b7c02abdb5bebb555abe663abdbc62e41ebc5031b5bb75fc4ebab9a1bdb87338fbb865d7beb7dce78eb782175db75432adb66e795fb5f36f3fb413f1b2b3c1e194b1bbd0a8b1522b5aafdfb82baedf1679aeb40751ae265fb5ae1abeb8adbaafa4ac71715eac0421faa994b72f
  | 7, 4 => 0xfe811e1cfe2b8d04fcf048affa56aa6cfa510104fa0234daf8b45253f87e7dd9f7efd299f666a70df65d10a6f6338be1f582e6acf31ff462f2d35972efdd5beeede0877aed215bcfed0092ebeca5df3cec6b46deebefca4beb24ce88e9d187e8e9bbe516e93d2869e5dbe277e5786fb8e52b9b8ee48f6155e34c8c7de3212e0be28853e8e274b8a0e25fc445e232c2d0
  | 8, 0 => 0x76f0de33749b988673a1eeb7721cd8336db8095f697c130366fb4c915cde0cce5bec8f3859e9c31b5640306856240dff55f35c3e5550dd6c523dc21151bf3f2b505beeb34f943bc44f5ddbaa4e1717654bb8974e4b02825d499b08ca48b0ac9d430588364214fad140ccbe133f49363a3c9d75a23c21f90f3be08ad93afd7b253a476634396f572d358e7c13354bc4fd34746a9f32ba82ac3264f1943129ad3f2d90db782d6df75a2cb7e2692b81626d2a6cf07128a4a83e2774c460275958f226beaf6f26bb2fef2219ec0a20df43cc20292edb19b1d448175a929b1415063f0f8898390e7e15130d61f2fb0cabde0a0c22507d0acf09dd06291d83058ce34a
  | 8, 1 => 0xec164c1ee9b38944e4191cbbe1283faae088d44ddfdba1afdd4db3aadc240579da8fa153d96359b3d87f9952d58853add3fa20bfd0dd3a20cf9551ebc8d8951dc5e58a67c5690328c52f7576bf01fb40beb2f988be4be64fbde1cfb5bc18011aba477786b837fe7bb702d21ab59a84ddb4e46fecb4d0d4a4b0f236feb080f6ebaf95e2ffaa87c3f1a98c5b5da77ce252a5103ec2a499e38aa494c22fa3f2435d9db654639bfcd79299ed5e879882e2ec9710a45895a996be94b8834e944ede0093f42b8d9351acbb9117715e8f6e24048ebf00228d5eaaf98acf54ff8a81f0ca867726a1811023557ecd8d627e22428f7bf0d3337a7a23a87a372f2c79e15a28
  | 8, 2 => 0xff939ceffc3650befa6ea56df4642245f13569a4eef3064ded80931e
  | 9, 0 => 0xf33b5fd0f2854adfd1efb8f3a6563cc3a1f16def9b34b1218a7994f87cea112d76f0de33764e5f61705b5d9f61ca40085fbac6fd5cde0cce42b779a321b9f7ae1561a43a0e7e151305169eb0
  | 10, 0 => 0x42b779a3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x77007700770077000000000000000000000000000000000000000000000000005500550055ffff0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000000077770000777700000000000000000000000000000000000000000000000000005f5f00005f5f000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000003f3f00003f3f00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 1 => 0x44444444444444440000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000333377773333777700000000000000000000000000000000000000000000000033333f3f33333f3f00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000050505050505ffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 2 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005050505050505050
  | 0, 3 => 0xcccc4444cccc4444000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 4 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaeaea0000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc8080cccc8080
  | 0, 5 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 6 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0ffa0fff0ffa0000000000000000000000000000000000000000000000000fff0aaa0fff0aaa0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 0, 7 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaa0ffffaaa0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff5050ffff5050000000000000000000000000000000000000000000000000ffff4444ffff4444
  | 0, 8 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xdd6a428255bab485042b75aaca0b5
  | 6, 0, 0 => 0x88ed6a43029a23e6aa121866ead4243021a1981628405688dd6911629a23e486050866ebd4242201a23760a121166eb56141601a22d5090c0465ab12140a0196a8222c280688f142430219bad222c500688b54244245a1bf5aa10986
  | 6, 0, 1 => 0x88f96a422299bad529080066eb54243019a1b05090885688dd7a848459bb0506058065a6058a0a01a22d4884c0a686ed6a84461a1b75290808688dd6ac282d9bad5690c14688f9418162198284860280688f16a848459bad5090c096
  | 6, 0, 2 => 0x88dd6a94841a22d5060582688dd2111421a23b5ea121866ec96a84845a22d5091018686b56141615a23760a0c0b688f96a8222da22d486050265ea12180a019baf4860500688f56a848619bad56a1211686dd828222da1ad222c5056
  | 6, 0, 3 => 0x6eb55a8302da22d5084c986869088a1015a23e5a6058a688a12213021a1b75ea1118686c14181615a23e60a1218688ed4243021a2375e90c0a66eb54254861a2375890a08688dd4111621a23c5aa0c0b686bd4242215a1b75e9088a6
  | 6, 0, 4 => 0x88dcc0b1421a22d5090c0d66ec96a8302d9bb0509088065a9088a0a01a1af4860505688ed6a84845a1b75aa480b686b12141015a1a8222c405688f94242221a1b7222c50866ec96a43029a22d5090c03600dd6ab485161ad52908056
  | 6, 0, 5 => 0x88d16a84861a23e5ea1218686dd6141621a22848604026
  | 7, 0, 0 => 0x86e9bad50445bc46ecd6a84845e1b75e90c1314f0dbad52a088b788dd424305043808690c0a101580446eb521114d0dbad504480b788dd6a84878c3c36eb54182a2ddbad5090c9100f0ddb75aa121176eb5424223c03c37ef96a84861e1c16ea121110edd6a84884c007
  | 7, 0, 1 => 0x111bad50445b436eb541d3261e1c16ebd42430e0223e5090c08686dd6a8488c8b8086dcc0b14219bad5090a1100f0dbb45aa1218786f9baf5090c3c36ea12181e21e1bf6ed96a430f11bad58a0c0b786dd424302013c36eb54243035e1b75aa088b14f0d7a848609857
  | 7, 0, 2 => 0x86dd218262843c36eb96a42229e1b86eb542430f0dba84860908786a121822202bc36cb52193015c04476b542430d11bad506058a782dd6a8484403c46ed96a84845e1b7486088a10f0de375090c0877cdd6a84844038086a0c0b1015a1b75aa122122e022375ab12146
  | 7, 0, 3 => 0x6eb5424303c03c46eb54243245e1ad5090d980af0dbac4860a08786dd418222c43c46eb5424223ddbad5090c0200f0dd375a90c0a786dd6a8486023806ec14243001802d486050500d0d424304c4057010dbad484453435cb54242215e1bf6ea121810f11bad50909917
  | 7, 0, 4 => 0x6eb52182628038086dd8284845a2375aa121422e021ad484450566eb5424304803c35aa121e3015d6a8486088500f0dd375aa0c0b76eb5218222803bc6eb54243001c02d506058500d0e1375a6058a700dd6981628030088b54244261a1b75cb541116f0d42432604057
  | 7, 0, 5 => 0x111f2d50908b0086dd69116299bad5890c1400edd6a83044580786dd6a830585bc376dd6a43029e1be6ed542430f0d6ac5060585786dd426486043c37cdd2181421e1b35aa12110af0dbad5090e9175aa1218261403bf6eb54243001e1b766b521114f0d42430504057
  | 7, 0, 6 => 0x86dd6a4264453c36eb14242221e1ad506058a0af0db2d5090885786f9ba8302c43c47cb54243029e2375aa121d30f11dad5090c13786dd9ad50445bc46ecd6a43029e1bc6eb542422e021ad5890a0560111bb05090c30086b54111615a1b75060a0b10eb542432602807
  | 7, 0, 7 => 0x7cdd6a4302803c36eb52213029c0436eb561416c0222d5090c0260111bad302c53436ea12112021e1b75a9119814eb54243050280786dd6a43260ab806ebd4243001a1ad50909910af11bad5090c0f786dd6a8486063c37edd6a84845e1b75090c130ef0e0b750605887
  | 7, 0, 8 => 0x111e2d5090c3446eb52182629e1b762b542430f11bad5090c12788dd628486043c35aa12192215e1b7509088a10f11bad486088a786ddb2d50445bc35aa12111e15e1ba6ea121110f11bb35aa0c0b76eb5426486003c36eb54a43245e1b752a121110f0dbad484478a7
  | 7, 0, 9 => 0x86dd7a8486053b75aa12112001e1be6eb521114f11bad5890c14786b542428442bc16eb54181601e2375090c0a10f11bad506088b788ddb2d50605b8086dd7a848459bad58a121100ef9bad5060580788f96a84e90c38088dd4242221a1b75eb142430edd6a830505807
  | 7, 0, 10 => 0x86b54243a602bc380dd6a84861e1b35a90c0a0af11f2d5091098786dd6a43a60538086c1424301580446ebd42430d0dbad505088b786dd7aa5090c3c37add6a84861e1b75a90c1114edd6a84844500774dd6a8484403b75aa54242201e1b7509111810f0dbad5088c137
  | 7, 0, 11 => 0xdd6ab5090c30086dd828302da2375aa0c1416e021ad302c50568705dad5090c3c36ea121b3021e1b75aa122030e0223e5a90c0a686b5424303c2bc374dd4243021dbaf5090c1300f0dbad486078a78705bad50445bc46eb54264861e1be6eb541116f0dbad48605027
  | 7, 0, 12 => 0x86dd6a43660a3c36eb541e304de1b75090c1610f0d6a4304c505786dd6a848600bc35aa12182415e1ac5090c080af11bad58a1211786dd6a4304853c36eb54181609e1b75aa121f22f0d6a43044505786edbaf5090c3c366b54181615dbad509111800f0dbb35a6058a7
  | 7, 0, 13 => 0x86b562430502bc36eb14181621e1a848605080af0d6a83044585786d96a8302c2bc46eb54242229e1b75a6088b14f11f365aa1218786f1bad50605bc46eb54a84845c0436eb54a420c021a8484440560111f2d50605b446eb54242241c0436e9088a10d11bad5090c157
  | 7, 0, 14 => 0x86ddb2d48648b8086dd7a43029a2375ea121826f0dbad4860b8a7010dbac4850430086dd411162180446e90c0a10c01bb25aa1218686edba8486043c36eb54244445dbad5090d9800f0dcb75aa1211788f96a848609bc36eb54243039e1b75aa121a22ee9bad5090c007
  | 7, 0, 15 => 0x86dd424223c43c36ea12213021c0446ea0c0b10d0dbad508cc13700b5424221403435aa13243015e1be6ec142430f0e1375a9088a700dd6a4222803436ea12132221dbad5090c1600e021af5090c05686dd6ac30505bc47cb54243261e1b7506058a10eb562848602807
  | 7, 1, 0 => 0xdd6ac485003006eb54111601a2375090c1310f11bae5aa1211786f9bad302c53bb6eb54243001e1ad5060a0b0af0dba84864888788dd424304443c46ed96a43261e23e5aa121828f0dbad5090d9176eb5628302c03c36eb54182e2de1b75aa121f30eb542430282807
  | 7, 1, 1 => 0x86b54a848442bc374dd6a42229e2375090c9810edd6a8484c880786dd6a848708bc35aa12112015e2375aa121b30f0dba84850888786b542430542bc36eb54243c45dbad506058a00f0dc375aa1211786b562848442bc384dd6ac4851e1b75aa109930f0e1375aa088b7
  | 7, 1, 2 => 0x86dd6ac50445bc35aa12111415e1be6ea121110f0dbad5090c037
  | 8, 0, 0 => 0xdd6a848608807010dbad5090c167010d6ac5090c057010e1375aa0c0b70001bad50605806010dba84864c087010dbad5090d987010dd375aa1218700016a84860280600021b75aa12116010e1375a90c0a70001bad48605006010dba848609887010dbae5aa12117010dba848608887010dbb65a90c987
  | 8, 0, 1 => 0xdd6a84864c007010ddb75aa12187010e0b75090c08786dd7ad5090c13886dd9ad5090c0a8010dbad58a0c0b7010d6a848605057010df375090c087010dbb35aa121178709bad5090c13800dd6a84860980700021ad50908856010dba84860a08700021b75a9088a68709bad5090c118010dbad5090f187
  | 8, 0, 2 => 0x10dbad5091098786dd6a8486098a800022375aa0c0b6010dbad509119878709bad5090c14800dd6a84860a00786dd6a8486088a8010dbad50909917010dbad506058a7010dbb65aa121170111bb35aa1218786dd6ac5090c13800021b75ab1214600021b75aa088b600022375a90c0a68709bad5090c988
  | 8, 0, 3 => 0x10dbad5090c11786f9bad5090c0a886edbad5090c138010e0b75aa12117010df375aa121170111bad5090c987010dbad5090a11700021b75a90c0a60111bad5090c13786dd6aa5090c138010dbad5090c9170105bad5090c0070111bad5090c1170111bb65aa12187010dbad509088f700f9bad5090c007
  | 8, 0, 4 => 0x10d6a848608857010db2d5090c057010dbad486088a7010dbb35aa0c0b7010de375aa1218700021ad50605856000223e5aa1218600021b75a6058a6010dbad5090c0f7010dbad5090c027010d9ad5090c057010dbad5090e987010dbb35a90c0a700021b760a121860111bad5090c14700021ad48605056
  | 8, 0, 5 => 0x86f9bad5091098886ddb2d5090c11886dd9ad5090c988010d6a84864c057010dbad5890c147010dba848605087010dbad506088b7010dbb65aa0c0b700021b75090888686dd9ad5090c138010d6a848609857010dfb75aa12187010dbad486098a786f9bad509d2188010dbad5090c127010dbac5090c087
  | 8, 0, 6 => 0x8709bad5090c0a88705bb35aa1218800dd6a848605007010e1375aa1211786dd6a84864c1180001bad50908806010dbad50992187010df375a90c0a786dd9ad5090c148010d6a84860a05700021b75ea121868709bad58a1218800dd6ac5090c007010dbad5090c17700022375090c08686ddb2d5090c138
  | 8, 0, 7 => 0x21b74860508686f9bad5090c9880111bad58a12187010dbad509088a78705bad5090c138010dd375aa12117010dbad52a1211786f9bad5090c1388705bad5090c118010dbad50908907010dbad5090c15786f9bb65aa12188010e0b75aa0c0b7010dbad58a12117010df375aa0c0b7010dbad5060a0b7
  | 8, 0, 8 => 0x21b750605886010dbad5091118786f9bad5090c1480111bad5090c0a7010dbaf5090c13700021a84860405600022375aa12116
  | 9, 0, 0 => 0x8705bad5090c3c37cdd6a84861e1b75aa121828f0dbad5090c98786dd6a848609bc36eb54243045e1b76cb542430e021b75aa0c0b686dd9ad5090c38086b5424301580436eb521814c021b75aa121860111bad5090c3436eb54243029c0436eb542422d0dbad58a12187
  | 9, 0, 1 => 0x4384dd6a84861c0375aa121800c021b75090c086
  | 10, 0, 0 => 0x21b75aa12186
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc0ff0ff000f8000000000000000000000000000000000000000000000000003e00f80f8fffff00000000000000000000000000000000000000000000000000003fff000fffff00000000000000000000000000000000000000000000000000003fff000fc7f800000000000000000000000000000000000000000000000000003fff000e3fc700000000000000000000000000000000000000000000000000003ff8000e04c000000000000000000000000000000000000000000000000000003f1f0001ff3f00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 1 => 0xe0ee8038e04c000000000000000000000000000000000000000000000000003ffff1ffff1c73800000000000000000000000000000000000000000000000003f1fffffc7fc7f800000000000000000000000000000000000000000000000003f1ff1ffc71ff3f00000000000000000000000000000000000000000000000003f1f117fc71c33800000000000000000000000000000000000000000000000000cfcf0f33f03f0700000000000000000000000000000000000000000000000000ce0f08338fffff000000000000000000000000000000000000000000000000003fc0ff0ff000ff
  | 0, 2 => 0x1c0000071fb000000000000000000000000000000000000000000000000000001c0000071c038000000000000000000000000000000000000000000000000000000000001fb38000000000000000000000000000000000000000000000000000000000001c038000000000000000000000000000000000000000000000000000000000000380700000000000000000000000000000000000000000000000003ffffffffffc7f800000000000000000000000000000000000000000000000003fe3ff8ff8e04c0000000000000000000000000000000000000000000000000033030f0cc0e00c0
  | 0, 3 => 0xe0ee8038e04c000000000000000000000000000000000000000000000000000000ee0000e3cc000000000000000000000000000000000000000000000000000000e00000e3c07000000000000000000000000000000000000000000000000000e0ee8038e3cc0000000000000000000000000000000000000000000000000000000e0000e38c7000000000000000000000000000000000000000000000000000e0ee8038e04c0000000000000000000000000000000000000000000000000000000e0000e00c00000000000000000000000000000000000000000000000000001c0070071fb3f
  | 0, 4 => 0x3300000cc01c0380000000000000000000000000000000000000000000000000001c0e7007ffbff0000000000000000000000000000000000000000000000000001c0e700700000000000000000000000000000000000000000000000000000000e0ee8038e3cc7000000000000000000000000000000000000000000000000000e0e00038e3c00000000000000000000000000000000000000000000000000000e00e0038e00c0000000000000000000000000000000000000000000000000000e000003803807000000000000000000000000000000000000000000000000000e000003800000
  | 0, 5 => 0x3c03f00f00fff0700000000000000000000000000000000000000000000000003fe3ff8ff8fffc000000000000000000000000000000000000000000000000003c03f00f00fff000000000000000000000000000000000000000000000000000331f0f7cc7ffbff0000000000000000000000000000000000000000000000000331f0f7cc700000000000000000000000000000000000000000000000000000033030f0cc0ff8ff00000000000000000000000000000000000000000000000003fe3ff8ff8fc4f8000000000000000000000000000000000000000000000000033030f0cc0fc0f8
  | 0, 6 => 0x3ffc000fff0000000000000000000000000000000000000000000000000000003f03ff0fc0ffff800000000000000000000000000000000000000000000000003f03f00fc0fff3800000000000000000000000000000000000000000000000003f00000fc01fb3800000000000000000000000000000000000000000000000003c1ff07f07fff3f00000000000000000000000000000000000000000000000003c1ff07f070000000000000000000000000000000000000000000000000000003c1f000f07fc03800000000000000000000000000000000000000000000000003c03f00f00fff38
  | 0, 7 => 0x3ffc0e0fffe00c000000000000000000000000000000000000000000000000003ffc007fff1fb3f00000000000000000000000000000000000000000000000003ffc000fff1fb3800000000000000000000000000000000000000000000000003ffc000fff1c03800000000000000000000000000000000000000000000000003ffc000fff0380700000000000000000000000000000000000000000000000003fffff8fffe04c000000000000000000000000000000000000000000000000003fff0f0fffe00c000000000000000000000000000000000000000000000000003ffcee8fffe04c0
  | 0, 8 => 0x3fffffffff0000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffff00ffffff0000000000000000000000000000000000000000000000000003fff0f0ffffc0f800000000000000000000000000000000000000000000000003ffc0e0fffe38c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3480920d2000b000000000000000000000000000000000000000000000000000240080090248c90000000000000000000000000000000000000000000000000000377f000b6a6d00000000000000000000000000000000000000000000000000003556000902200000000000000000000000000000000000000000000000000000274d0008220400000000000000000000000000000000000000000000000000002440000800000000000000000000000000000000000000000000000000000000131f0001222400000000000000000000000000000000000000000000000000000000fff6dddb
  | 0, 1 => 0x2ac2cc0ab0c048000000000000000000000000000000000000000000000000001d99916766187300000000000000000000000000000000000000000000000000151b556546983300000000000000000000000000000000000000000000000000151931f5461a334000000000000000000000000000000000000000000000000015191165461833000000000000000000000000000000000000000000000000000cb4b0d32d037060000000000000000000000000000000000000000000000000088080022024c490000000000000000000000000000000000000000000000000036c0bb0db000ff
  | 0, 2 => 0x153d30454f3fb120000000000000000000000000000000000000000000000000153d03254f3d97b000000000000000000000000000000000000000000000000015193365463fb79000000000000000000000000000000000000000000000000011090324423c879000000000000000000000000000000000000000000000000000242290092784f00000000000000000000000000000000000000000000000003fdbdd6ff6d87b000000000000000000000000000000000000000000000000002ac2cc0ab0c0480000000000000000000000000000000000000000000000000022424c0890c0080
  | 0, 3 => 0x2ae6cc0ab9c148200000000000000000000000000000000000000000000000002ac2ee0ab0e7cc9000000000000000000000000000000000000000000000000028a6e69a29e7c4f00000000000000000000000000000000000000000000000002ac2ec0ab0e7c80000000000000000000000000000000000000000000000000022666e9899e78cf00000000000000000000000000000000000000000000000002ac2ce0ab0e4cc9000000000000000000000000000000000000000000000000022424e0890e48c90000000000000000000000000000000000000000000000000153d33f54f3fb7f
  | 0, 4 => 0x33490b2cd27c8f90000000000000000000000000000000000000000000000000377f7ffddfffbff0000000000000000000000000000000000000000000000000377f7ffddfdb3b600000000000000000000000000000000000000000000000002ae6ee9ab9e7ccf00000000000000000000000000000000000000000000000002ae6ec0ab9e7c8200000000000000000000000000000000000000000000000002ae6ce0ab9e5ccb00000000000000000000000000000000000000000000000002ae4aa9ab967ccf00000000000000000000000000000000000000000000000002ae48a0ab965ccb
  | 0, 5 => 0x3cb7f6df2dfff4f00000000000000000000000000000000000000000000000003ed3fc4fb4fff8000000000000000000000000000000000000000000000000003c93f44f24fff000000000000000000000000000000000000000000000000000377f7ffddfffbff0000000000000000000000000000000000000000000000000377f7ffddfdb3b60000000000000000000000000000000000000000000000000336f6fbcdbff8ff00000000000000000000000000000000000000000000000003bcbcf2ef2fccf90000000000000000000000000000000000000000000000000334b4f2cd2fc8f9
  | 0, 6 => 0x3ffc880fff4959200000000000000000000000000000000000000000000000003fdbff6ff6ffff900000000000000000000000000000000000000000000000003fdbff6ff6ffff900000000000000000000000000000000000000000000000003fd9bb6ff67fff900000000000000000000000000000000000000000000000003dbff7ff6ffff7f00000000000000000000000000000000000000000000000003dbff7ff6fdb73600000000000000000000000000000000000000000000000003dbfc72f6ffdd7b00000000000000000000000000000000000000000000000003d9bf76f66fff79
  | 0, 7 => 0x3ffece0fffedddb00000000000000000000000000000000000000000000000003ffdbbffff7ffff00000000000000000000000000000000000000000000000003ffdbb6fff7fffb00000000000000000000000000000000000000000000000003ffd8b2fff7ddfb00000000000000000000000000000000000000000000000003ffcaa9fff6fddf00000000000000000000000000000000000000000000000003ffecc0fffc959200000000000000000000000000000000000000000000000003ffecc0fffc959200000000000000000000000000000000000000000000000003ffecc0fffc9592
  | 0, 8 => 0x3fffffffffdb7b600000000000000000000000000000000000000000000000003ffffff0009222400000000000000000000000000000000000000000000000003ffffc4ffffff9200000000000000000000000000000000000000000000000003fffcf2ffffddfb00000000000000000000000000000000000000000000000003ffeee9fffefddf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 69 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 69 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 69 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 12
  | 6 => 388
  | 7 => 2059
  | 8 => 770
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcd730e2f6842aace495147dadb0d1bca0d3eb988280c44574572c406e63ab4248e940d942b779a335b6d30c17968d8d
  | 6, 0 => 0x32503ad131e36bd93139f1ca3037bc2b2f98de682bac62dc2b81626d2a0bb94929eb5da629e188d328adcea728a4a83e2779c54f26bbf4eb25b7ff1b24aa73a3249d0b20242df0e322e858bd22d2ddb12244ea16213869ba202e994320292edb1f32f90b1ed08c671e661b081e576d6d1d600c9e1c1146c21744f8bf1594fa381571ec0c148d569f1459641213277a97126bf40112491fba119217d8116269e70fa22a3f0f8898390eb903040e7e15130e2fb7100dd7b8d40cabde0a0c8d67dd09b8a7910985e8ad08e406de0804dac907acb22207a7ba5207a7264906e433630653330105e4b9fb058adacd0407793403a600a301af582a01aa037000c21760
  | 6, 1 => 0x5b3567f95a657cac59ff79ff597ca1b3592ce62f58e66ead56a640ba56488c3a53d1b7ef53629db253009c0851c3d9c051872e0e517996e551758ad84ff122394f5ddbaa4d11e8b04c57099f4c30865f496f52fb4952e235490aa71f48cbb65d487e0c1b48558c39480104604760df274734e63a46e4d62d4675c8f9464d91074605aa1845a7f59844b7429b446e880f4454025044081bfe43686f9d42b779a34273161b41da886c41d2b5e941cdfba641c4ac5640345cc33df59e8a3c9d75a23c21f90f3be08ad93a84e7713a3e6b533939d5c338d9b8ce38b24b9338a341073827c47437f9373e35b4a5d53500bb4a33abea14330c3a59330a043032b049dc
  | 6, 2 => 0x878d3873870b766e8687bc2f85e13e5584b550fe84a0e5f7842ebc3f831d6c2c8315b24682c96d8a8207ccac81556ecc7f6b346f7ec1d06c7ba3862e7b28099b7afb0e987a7a23a87a60be6779e15a28794e884678ad1f3a78a3ffca77a4037f767fef0d76676d1f7594f4237540a7b3749529887481e5b0743d2db173a334de735fedef732cd8d9729d1c6c71acb9637182e331716d65b4704d5e58702ce8d76fe4edb86fba228f6f3ea5fc6ecfff346e21c3316b1a44016a8772f96a23e4c368fc91a868eb1e25680c889867bc3f5c67aab8ca66ddb9bf66ae9df6628880aa61efe0ad60bfdce0606752435f3e629d5e9e0f5a5e2f68925cde0cce5bc1552b
  | 6, 3 => 0xabdd680fabaac6cdab7e78f1ab2f4a3aaada2ddaaab01f51aa2fbb67a9955fb4a953fed7a8531185a84e6079a81e07a4a53677e3a475ea75a4505ea7a3ab4432a3600842a30cd68fa2c08215a2330895a20403a39f199a879e79cff99dc5f1299db654639d86e1f19d1defb299bc1fc899a2dd35998a496e98577af4981fcaf497b27ae397b1f96997ac0d10977d710296181c3c960550259512c83994f8851494d2bf9d947487529377c72d9369199291d2873e91c37a5d91636d0190e2f04490d30dd68f7a66348e94547e8d5eaaf98d5404a58d4755aa8ccbd9178c9dac058bddb7ec8b7945308adfe61a8acf54ff8a81f0ca8a80a9f98a4c857587c882f4
  | 6, 4 => 0xd1a15af0d1296545d0d30150d006234dcc64bb85cbb71614cb2403b0ca536b4ec9880156c944a8e3c8e36414c8e0b569c8bcd3fdc8b790a1c8af96e4c603fb3ac55059f0c423a3c7c3a93421c38e21afc2739fc1c2449acfc1fecd57c1415c39c07b57e6c0179d13bfa40e66befd53babe657855be4be64fbe083947bd9e9db7bd12b085bbcbb14abb00ba17b98678cdb9753144b969d830b95e4c43b8e76ab4b7f60488b7dce78eb75c3d88b702d21ab6a4cf19b6a06fdbb60dfd17b482de3bb4009ee4b3c814eab3089d7fb2cd0cc0b258115db1a4042db0f236feb0e8ce19b0a652f6b09debbbb06d5186adf67d3bad96d095acfe0715acb59749ac1225d6
  | 6, 5 => 0xfdaa0749fb996854fb3f1139fb06b309fae73b35fa6bbea2fa1c8938f9f8dd85f9a10ca5f98f41f5f910170cf8d12158f7fa745bf7a2b804f60897dcf5a82443f568a6a7f4c8f82ef45300e6f37a90b1f3175066f1834cb6f0873a4cef23b46aeef3064dedbb0078ed80931eec18ecc5ec164c1eebf74c8aea79c113ea2cb678ea1f7f07e91a925be8bb259ce8308ab6e81c1783e77599a9e754ce26e6f7f439e6ee6dd1e6a0c38fe623bbd4e47813f7e2d9fa0fe276b9c4e1c9114de175263be0a4ee03dffd3fe0defb0a41dd92dd54dd1a69d6db2bd0d2da47bf27d9af5a0fd872797ad71df03fd6209a43d57f4301d46b24b2d4061f74d34aae40d343e014
  | 6, 6 => 0xff939cefff2b818cfecd4941fe186c62
  | 7, 0 => 0x8c6f6e608b46af1086695760865d84f081c74db07f70b8707f1b6d607ca96c507c038b30790b29f078179cf068bc39d0651b5d5064cb80906291d830608061805bdadfa05ad2f34057ed236053be8df052aa49505169eb0050c65e00509fa1f05071120048cecaf048cd7a504824cd40479bbe1046088880442bd8604427d3b043f87dd0430da420355cd58033b05b5030a418d029aef9e0294122e028de01e023f5c5b02363de201cde88101c9b31e019fd7670191869801660357015fcb3e0159116c014ecf68014268c70124c53e011c6a1500f9b8fb00ea38dd00d76e0200a87773009b3f2200955441006fb9d3006c2684006c092000481fea002d875e
  | 7, 1 => 0x115e1032115b67ca114c695c11408e9a110f8d8e1106ad5710de35ff109410fb105fce3110424357102c2b4a1001b9520fec104b0fde41e30fb1a7760f8009980f7093b80f53334a0f2f25820f1bfb200f06017a0ed6563e0ec4f4730e7e15130e7db3450e67dc250e05ccb20dfb96ef0df565b60d9cbe430d61f2fb0d5a81df0d570f570d49c4170d05cbda0cf439bf0cabde0a0ca165b80c825c970c232aad0ba0f9160b2c8ce60b2912830b1469690acf09dd0ac7b95d0aad79ad0a83e0780a7a55280a7677f50a6c0b770a42024c0a2deef809ee1b6f09d9969709c0e32809b8a7910989c7c30975b315092be94c0903dbc508e3547c08df973908c7c039
  | 7, 2 => 0x19399e181921f28d18f302eb18b0c2f61871d5381860cf55185955ec183afea718261f78181c7acd1813153417ddd95917d64a9117c5c22e17b7e34f175a929b17135e9f16d21d8816b50ee916b01e541691aff3165ce3e9164042a2161648bc160c7aef15d3b4e415c9c2b915ba6e63158c470e1561a43a15608d7b15602014155ed0bb153fc09e15183b8314e907ff14db292014cc203914c7c3fb14c0d43c14a1e5f21490fa1e14466a841436a4701420fefd1415063f13ea83c213e90d2b13aad82f1384028513346ed11317dd2b130a5a8912ddb43412bb814412a8595d129e663b125d0b7e1228cbf912245a68120061e011bd50f41187183a11676f9f
  | 7, 3 => 0x229eb02f2289ec0b2257ddbb225693612241e41521e6cbde21c636b821b9f7ae21a5f96820887980207793912062e2841fecb1011fea900e1fd3c25f1fb72b911fa939b01fa565611f49539e1ed94da01ed55caf1eb325a31ea663541e2d04af1e0aec781de95c481d98a19b1d948ff71d826c881d825b1b1d81c57f1d5bd8171d1165dd1d07cbc61cfd2fc91cd038361cc5aa5e1ca481c01c1ffead1c03a2d41bf04d8c1baefe391b8548e61b61a0cd1b52f3321b27d2611afecaa01ada281f1ac819931a9c7f661a63b4731a5d20641a4dc7a41a4058c31a33b1c31a0dc40d19fc1ed919f37e0719c7c79119a917ce198e7f10198d9870198916cb1980bc29
  | 7, 4 => 0x2aa00b9d2a8999b02a6540552a4993872a3198e02a245e7b2a222ab32a0eaa442a023a7d29faee4829ed6e3b29e942c429e188d329da34ba29d4eeb929c478db2989cbc0296b38aa2964176b29428e4b29025cbe28e3a3d128e1d56328d3f68428a46344285879f1284514cc2824ea9a27c3516e27b3f541279f070c276fb0f92750b4f62710b40c26f168c926eeeb7b26beaf6f26bb2fef26ad11912686b911265b05052639a0bd26146422260a164f26049315258d713625685a9d253ef9ad24f9d1c424f9338f24dd90d224c9ba2d24429b14243e5010241577b92414ae9a23e6546623aa74da237f0a23233e519822c96b3022c4f10a22baad2d22ac7653
  | 7, 5 => 0x330a8e35330961a6326bf53f3264f1943252e2e0324417603228b423318125c63177ea8831752de7315024ba3118539930dba214304d4878303f34b8302ca777301b2a85301052cd2fbf30b22fb1aafd2f954dd02f86b33f2f5e6cbe2f2d39052f20329b2f1d2f5b2f15a0e52efbd9642ea523322e9b5e9e2e8af7a22e8a65942e873b042df877932df013cb2dec4b6b2de6358a2dda71352d90db782d5ab92f2d52d1502d4518622d3e70562d2f60a22d1995702d17f6e82cf085992cc4f9662c6e59e62c42325c2c40d19a2bbea46f2baf6f8f2badab652b87620c2b81faf52b81626d2b811d732b4ef7cf2b13e5c22b0fca262b09ceab2afe09d52ac54d63
  | 7, 6 => 0x39c6347939ab24c439a3fedd396f572d38facf2638ed825b38da452b38c6876638bbb16438a80b97389cbe363899ed1838889640387c22163878ec6d383a0cba38334b9d382f747e3821da66381fcf143819736d380d7bfe37a858aa37a858a73791ff6b3766c8503743a61d3722370136de7a8736cd76be36c744ae36a3758d366fa2723669c03b3652e112364691d83626250435f2a55735e74864359f67e7358833f835874944358164d83579865d353aa3c634ceb8d1347c735e346ff1c93466ebee3442a8cf34064f6c33df688433d8677333cd72f733c45c1b33b85c4333b6f9a333a0067c338d060c33864f1f3351133033496ad53330c746332a82ad
  | 7, 7 => 0x4214fad1420d2e5642048bd541d22c9a419ac200417fec1d412c1b38410d769640e1c31a40c96f0f40bbc12740936de1405ffdff4042c3c8403af74d401a1c4f3fd62b933fd3ef6d3fca826d3fb404613fb101cf3f8398af3f5aa7ff3f55675e3f3bf5403f2afc363f15457d3f086e6d3e4bacc13e444aad3e3c0ae43de291263dc57c4b3d97a1ca3d946b583d7dc3333d67d4943d3e89f93d2562093d0e52963cfaa5163cedc83e3ce1683c3cd948b53cbde0b03cba78eb3c7e70e63c407f353c21f90f3bf021da3be08ad93bcc8c933b7fb1233b5dab7f3b40a23f3b33d6c03a8e04dd3a8b1a653a8512d93a6924c33a64e63a39fa66b039de4fb639ddbebc
  | 7, 8 => 0x4a1e617149f3d2f349e579ed49e125c649ab509c4987e82849827473497253c1493c34104939f53049226c8f49148db04905a446490584c948f0ff0048e6246948c35a8b48c32bdf48b568f848b0ac9d487e5127480eeebd47f8a88e47e43cbf47768264476a5be9476086824755b8444727debc471a541a471718c4470caff646c9322546c7c63546c6bba6469949b54667f2b7466764c546230322459774c244fe769744d46f7844ae84d94493839c4458f2e54454cdd144218173441caf3c440fd5ef440913f44408d56743eb0c0643d7832c43be7d4943a9f8484397d140437b1753433cb82e431f7df74305883642e7b5af42b779a342691ba0425bc8a4
  | 7, 9 => 0x511f563e50e499dd50ca08b8509f5416509f358a5096359d506b190f50694d92505beeb35059633d501f9e514fc559f74fb909274fb50f3e4fa260824f8c57c24f49dd644f0d6f114f086f2e4eec3b944e9a87094e6d16534e5372144e3b68614e3a3a904e2cfa994e2ce2974e086b364de2370b4dc7b19a4dc27b5b4dace24a4d84259f4d77b7814d2ff4d14d2e7a0c4d244e3f4ce115d74cd6bec54cba876a4ca859dc4c8a818c4c77c2484c7463374c70a3534c46545e4c3dfc2c4c29021d4c1e35cd4c16af5f4bf147df4ba1260e4b9665454b77d19c4b5e75fd4b4c4aa34b0c2c394b093b3e4aeba8ec4ab9f0674a83c1d64a77d2104a3f5f3c4a2e5349
  | 7, 10 => 0x58e3d83358d7b5fd58b5610058b3c4b758817b3f585d4a97584e132a583d5a595817addf5808a353578e67bf578d26c0577d053757685cd7575675b3573f8ef45727b7f4571462ac5707fb6756f411bd56d3b3db56c5d00a568d8c7e567ee6cd5672a487567043f556403068563603f25600570755f6748055f35c3e55c07eb85588bc465571ce4a554910f154fd3cee54d5ab8054b47b9854acafc454a96c0954a16d3c546df95f5467b4c65459014c5458332454324e15540a4dbd53f747b753dd4ed053ca920853c01499537c0e45533b7ec152ce9ec252a2b5415291c96d5290d1fd528d48c35253af2952534f94523dc21151e93bed5184d1d451608443
  | 7, 11 => 0x610c35a86108511860d62fb160afae3b60ad45a2607f1ebe6058ad0a6049964d601d48af6012a1605fbac6fd5fa8e5035f44ff9c5f411ea25f3e2dba5f27f51b5f26c7b65ef408b65ef083785edbff035ebac33b5eb5ede35e82f8175e5e95475e5492d85e394d3c5e1defa85e0e53495dfe16575ddb6fc75dd41be55dd08b735dd00b6d5daed4655da1a8b85d8bf1475d7bf2db5d5fdc975d53729c5d0b15675d05efb15cde0cce5c91de815c4918f65c3b8dfc5c33c1815c0bbbc75bccb9a15bb03c075b8e88025b65c3955ac679ad5aadae925a9469955a8322685a5bc66559fcbebe597e76b4597bfa89595c1952593c1d17592f0198590d716858e6c546
  | 7, 12 => 0x6a4320db6a08291469da0c1f69b2eaed694fc71e6909578d68e9f868682efe61682a009568201ef1680f799368090f8967f05e3367eb4a3067b7d8a267891a306786b847672edba16725e9c567133b29671066ce66fb4c9166e5ae6b66e4732066b2ba9b66b0a48a66a1a4a4669e5573669a4886663dd1146625b9e96617db0a660b8442653315e46532bf6465291588651506a464a0c73f649ea5e0643ac4066433ac9f641ca4e76413866e6407b8f163e50b4763a6a9d36390b0186378333e633659f86320cbf7631fb15363020dca62dd8f1e6285bfff62256876621d1ce6621bcd5661d669a461d0c2e561ca400861a45f8b61878faf613fcc2c61381f97
  | 7, 13 => 0x705b5d9f704aa12a703b0e08701d07ab70120e997005f1236fb9b8376f7770976f6fa41c6f1873fa6f089c3c6ee8713b6ee314666edb0ec36ecfcc7c6ec7a3626ec28c856e7acf386e5e503d6e4e17c76e4a87c96e16b7eb6e0e67d66dec12c46dcc76296dc17e2d6db8095f6dab2ce86da2ccf46d916c166d7e78d66d78f77c6d5f3c0d6d547e0c6d35546a6ccc398e6cac52696ca3a3626c6129046c49cc986c41d5016c2bf7316c0124906bf899566be1bd3a6bd931506bc8f9716bba30316ba0665d6b715d986b70d1e96b67104f6b302ff16b1a64bf6b0d63fc6b0959bc6ae5c9b86ac5c8b56abcdfc56aac31a36a92584e6a91b37d6a7ff6686a77afd0
  | 7, 14 => 0x7746c83977439b8c77231e6a7713b4c076f0de3376df94a676d00d2c76b871ac76ac7aab769e1cc876863e3b7677af7c76607b8d7654909976509acf764e5f6176461d72761a42bc7607603675cfa8b475a28569756ef7e97557aff17554e386755160847523065074d0803174cf39e474ae2b347485a1e9746dc153746a0e0a74601fa77423efdb73f993ba739a9980734eaa0d733d888d73275b5972f6a99872e9411572bb7e8b729cd65c727718da7262aa5172542ac672464c2172286c4f721cd83371fa6e1e71c52b6a71b7c8f271b731cf719075737179360f71752fd77166cf8770e9cc8f70e34a0670d6da3270b68b1c70a579f8709d46b97066c393
  | 7, 15 => 0x7f4af1e47f2c02b87f1811177f0df4cc7eeeae697eddc2a37edbceae7ed513f37e9f2c737e9aa7927e7a7cc27e704a887e05acff7dffd2af7df703d67dc60fd37db173387da0a7537d8b663e7d76052a7d2a63907cea112d7ca8786f7c79c7f27c4c7c107c4bfba17c4260817c1e2ac87c140d477bf0d3337be9041f7bd019c77bbafb617b86605a7b665f577ab1cd807aaf2d897a7f40357a7a23a87a2bf4367a11764d7a03bbf579f52aa979f05dc079ee9d3679e15a2879cce61979bb6d1e79952bdb797234ad796fc1e1795cf9c57911f99d78efdc9278e9916b7872d026786ea1ff78493a7f7819d3857800865577abf413778560f7777652a777499f10
  | 7, 16 => 0x880c62cc87f2d3ba87ef605987ea0dcf87e088dd874f01c78708035287062e3086fcb5f186c3fb2e869b7594867f605d867726a1865cbae8860c78ef85f1f72685c39cf2858e52b8854276918505aadd849e475c846ef56584594c5e844c64498433dbed8422cac983e4146483e15c9383a2a62e838341f483629097833df9038323a63b82c52c6282b11d7e828511a4827963fa82763972827580778265c20c821853fe81c7d89a817f943c817be6a2814d04b78123ee888121dfbc80b2da9b80b2a53b80ad9dba80aa07e380a78bdc80977014807ff0398069eaef806266ad80428191802c5a277fe1a60d7f86a8967f82bf8b7f7db79c7f75ea277f54e5c7
  | 7, 17 => 0x8f9d1d5f8f80fc978f7e431c8f7b76b18f6ecc898f20258d8f1f96978f052a2c8ebf00228e7679718e3f8c778e27cd4e8e2302ba8dc1abf58dc0b2f38da6f0c78da207fd8d2f53818d08c8b48cd7ccae8cd766ed8ca456c68ca442688ca14df68c7bea548c73f3678c66e23c8c436b5e8baeb2c18b74ea068b27f4e18adfa09e8abb56b98aa44b2d8a81f0ca8a7994f88a571a718a37c65d8a0b34fc89ecd54589e4bd8189d9702089ba9fdf89b3921789a86b2589a3f71c899073348983c187897dd414894cf98589061e6888f4b3ca88ede02888e50a9488d9be1688ceb15588a4fc218890c621888f7ea4884d6a8e8824c165881f30c0881c0d428816e949
  | 7, 18 => 0x98bfc7629882e2ec98411d8197a53cfb97a4a4a197a0022597752692975ead64973a7c86971ff6ff9710a458970d416896f60d79968d4d5f967fbfcb9625511595fc862995e5515995ddc41b95d4c56f9595a4cf956ca7b19566b56d94fe5d2694e6ecf594d4832a94c7ea7294c5229a94a609ff94a0b6d39499c431945dc25794302b6c942a4f2093f42b8d93d352af939a9e619365df50931be89e92fea01592e04bde92d773ea92beb26492ba7ebb92b8eaa092002a6a91f7c8fb91ed9b5991d9edf1919a80f8918b01699182d757916d6bf1916407a091503a309147ad6a9132e67190e77650906d26119061f6a58ffab9bb8fe45b0a8fc42d338fa19e1f
  | 7, 19 => 0xa3744415a33952fca32cb193a3147353a2efe0c0a2cd8bc3a29245d0a26534afa2501c7ba2410cc7a21dede4a1f16defa0c59c23a0c208bfa0bf578aa0a52996a02193399fada3039f7f4df99f5ea4e59f4a44a19f281e6a9f1c706f9f0c76639ec0d7899ebdf6969ea7d34d9e4b2ef19e418da49e1370af9e04794b9dbc54029db654639daae7359da9d51f9d9a91c89d92fd0c9d45ceeb9d235cf89cfa7ec49cdfd9b79cd4fd939cd2d1879cd0c7aa9caba4cf9c9a324b9be41d5a9bd769ee9bcb613f9b34b1219b2cc6529b1a7f259a8abc959a8554239a7a06c29a6914bc9a29c03f9a07492d99ce680e99be6db899a181bf99997187998cea0d99485b8a
  | 7, 20 => 0xab79c6cbab65e76cab583dfdab227451ab193334aae6feafaab1140caaa935daaa99e01daa904610aa8b3282aa3f67bcaa2cb15caa0d8b20a9e21b64a9c3b08aa99ee458a98e4816a97a0c43a96b0c4ea9679bafa9647ee6a94c64a9a93be014a93868c4a8e9f882a8e5934da8cb32a4a8b61457a8a29808a89d0c9ca851a7e3a81c3a5aa7fbc882a7e69d5ca7060bf0a656ba0ba6563cc3a63f2c4fa63c52c1a5f12d82a5ed4e39a5ed1e7ba5b66d6ea5b36a13a5a6ca44a57519cca56effffa55beef2a53255c5a4eede4aa4dede88a4c4fe3ba4ae7b11a499e38aa494c22fa44634c2a40b50aca3ea76e2a3e8b401a39ec2eea398e729a390017ea3780a8c
  | 7, 21 => 0xb2d40c22b2a97617b266fd64b258530ab20f961db1ff7463b1f9d931b14c7d40b0de38b8b0a47233b09b89e2b07bc511b077cf95b06379a0b0377981b028f5a0b0231954b017831cb006be1aafe7876aafc49eb7afa8260baf9cc68aaf9abc18af94d2ccaf76925faf75ff26af616e2baf332a10af0c12d5aeef6ae1aeb38838ae97cff6ae8285a5ae75712bae61e220ae1e846dae110966adec3e13ade6658dadbae7b2ada4f757ad9c65faad87ecd6ad86bf71ad783fe6ad3bbe89ad096b8bacff3eeaacec63f0acd55422acba04cfacb48a93aca06ab9ac9944f7ac7b9e87ac610a62ac41cfbeabdd680fabd8f0d3abd053b4abc6268babc24d7cab97ffd0
  | 7, 22 => 0xbc0c13bcbbf021b9bbd8ef37bba66d37badd43f2bac49c6dbaa1ccbcba9cdb19ba460977ba1aa2e5b9e4f0ccb9e29b05b9ab745ab94d1047b932cbabb9218214b91d4ce9b8fcb82bb8ef4caeb8c9f8fbb8767b00b8405c07b7ef6c85b79ef288b793d28db7694f48b76604d2b75d88c1b751bcc3b7083aceb702d21ab6f964b2b6be7634b6919842b68386c9b66f714eb60f96a1b5f6eebfb5bed785b593ef12b5863046b577eebdb55ab486b5446adbb512b256b4c2adf4b4bad623b4b954c9b4acbb32b4abe74eb4a8fae1b47be621b44008a2b432738eb4309820b41b0a9db40596d8b37c045eb36df0c6b322ff62b31e2f22b2fd0e45b2fc9ecab2e06130
  | 7, 23 => 0xc3606443c35efbefc35defe2c2ec71a1c2dde247c2d42780c2c56a8ec2a091e1c295b246c27c2edfc26131dec25c674ac23c3efdc1be6840c1b77a4ac1a3757dc1a1c197c154e976c14fa851c12c896ec1224828c111313ec1053da7c1041042c0cf2dc7c088640ac031db64c0171c7cc01695c8bfa41077bf83682fbf7db259bf58e8f0bf39cbf0bf0b557cbf08b98fbf01fb40befa2055bee3383dbede1fbabeb226a6be942098be907f01be51e5eebe4be64fbe4769d9be18d688be110a0dbde1cfb5bdc7151dbd9641e5bd6a8f7fbd41015bbd3951efbd2fc437bd1c3529bcfc0514bcc91ac8bc398ae1bc2c003fbc28c4e9bc1a5d6dbc18011abc0c7999
  | 7, 24 => 0xcad25745ca740502ca5180ccca48fbdaca2ab66fca0e29ffc9c359b5c97fa584c9363a22c934441dc927feb1c85e0905c82cddd4c80388e2c7e3fd3fc7d22c68c7b65101c7b46166c7ac8334c7ac348bc7a27e22c79abe3bc7914283c75d6c25c6dfc8e3c6d2c7e1c6c77138c6a95673c6919570c667cc40c641ee37c63265b2c62aba48c626c6e8c60d321bc6068286c5ff83fec5eadd1ec5d6acb5c5ae265bc5a7e1c2c5736c6ac52f7576c509723ec5057f75c4e635f6c4e09fabc4d7a737c4cfc905c4cab54cc4b48854c4a4bbb4c496691ec453a13bc41a1b53c3f915e2c3d7b039c3b9c3cac3b83a47c3b4db41c391afb2c38b1211c3651e39c364d83b
  | 7, 25 => 0xd1d421fed1879d90d173caa4d1581d0ed1549688d14d3a21d1375c51d12d3400d0e5095fd0e05608d0dd3a20d0d79133d0ad1508d0325876d02e62c1d01a1eb0d0188098d00c244bd006234dd004fd63cfa1a4c1cf96c9c3cf94ce8dcf84fccdcf564008cf33b5c0cf0b0317cef3ff30cee24fd2cebc0d39cea2794cce515e0ece3e5449ce3dbbbece1f1d8dcdf58458cde52a59cdc288cbcd93f135cd3bc669ccf052c5ccc7daa6ccba3bdccc6e82bfcc513b19cc396419cbfd28a9cbedcfe9cbeb5df9cbd77c2fcbb9f257cbb8063dcba4f72bcb67cfd6cb531a22cb49dedecb46a5f8cb2f7209cb2d3d5ccb22d64bcb20c46ecb099803cb08702acae6a019
  | 7, 26 => 0xdab03a9fdaa5d2c4da60bae0da5018b2da4ab022da446b89da42d052da410646da3ac1adda1bab7ed9c4f2dfd9924a17d9719f58d96359b3d93db002d931e8a7d920e647d91b4e74d8c89669d8c3f1bfd8b0bc51d8af4f05d889df63d86386c7d85d0165d84d19d6d84ccd00d80862e0d803eed7d7661623d7492ad9d7322c12d7272a2ed70862e2d6b73d34d6adc8bdd67f4dd9d65cc42ed62134f7d615987fd5e66ef7d5877e98d56625ebd5583fe0d53d3f77d520c64ed4fb6d4fd47916cad46c70aad4238b19d405b4dbd4001a12d3d2caa2d3ab69cdd3980975d2f75b26d2e0b7d0d2cc6b2ad28d9f00d282c284d277a55ad26dffcbd25e91a6d1efb8f3
  | 7, 27 => 0xe2d732e2e2a0b98ae298b8f8e27844dae2433ca3e1ccafbce15e97d0e152e27ee1283faae1151f08e10a457be0f77e7be0894e56e05cd451e041dc16e0274349e01ebd33dffa78b3dfdba1afdfd9a991dfd44c62dfafa89bdf7b7600df7206c2df68aecadf204264dee983e1dede789bdecf68e7de74f913de5cb0fbde1fa90dde18e6c8de0e2346ddf155d3ddd55853ddc64cabddb7dd18dd6521e7dd5eacb4dd4f56b5dd4db3aadd420304dd0995b1dcfabaabdcd2e8c7dccf1ccddcc1922bdc1c3838dc05489adbe204b1db9d6b3ddb93cc5bdb8afdaddb84b914db4f7d39db38cec9db375ea8db29872fdb29855cdb237500db041fb0dae9e1fadae0a906
  | 7, 28 => 0xea58eba1ea42ff39ea39f55dea0209f1e9f83c15e9e0e609e9cf7cc3e9ab449de9076d44e8e376bce8674cf3e849f352e7f96942e7b0d071e76202ffe75d0324e74be456e73f702ce7393813e729414be7283c3de6f5a3e6e6d0b57ee6ad2c24e6a36757e69515eae63d73aee6118099e60fff99e606f433e5fe2f5ee5e2bbe9e5cb74e9e5c83741e5c2ba49e56d3923e55fd490e55c4d4fe55bb08ce54c555fe5499e93e52d0e51e5179d48e504ee61e4e9731ae4e88dfde4c89be1e4aa967ae4a6b616e4891cbce48548d0e45c7de4e44f55b6e3ecbae8e3e18a9be3c6ad28e369b96ce3627887e35c33eee358b1ffe2ff2848e2f02cffe2ef9098e2ee6b60
  | 7, 29 => 0xf193a1eff15a4793f1510a14f13569a4f105951df0fd6e19f0c52c6af0899645f0556ec8f0346202effaa880efd4f348efaf60deef5b4d9feed743b2eed63fa9eecf8408eeb4af79ee8dd083ee812039ee40024bee20b3eaee1c04b4ee1641d6ee02495bedd0785ced8692bded80931eed804e24ed7d44f8ed7c682aed7abd14ed56b179ed302685ece6cd05eccef605ecbba0bdecb4322bec9f3c4eec989f45ec647106ec3462fdec2d7d95ec2b22aaec297df4ec164c1eec04ee7febf76258ebf03b1eebde9129ebca1dd1eba5c6a6eba28b6aeb93c63beb85b3b1eb7dc701eb667229eb3c36aaeb03cd4beaf7f023eae366f4ead62371ea99b7d8ea6cc730
  | 7, 30 => 0xf808cdccf80299a1f7e041b5f7d9ceb5f77bde39f77446d5f73028dcf72a0023f7001ccbf6f01bfdf6af2fc8f68be8d3f683528bf681b3f2f639d07af5c3fe68f5ab4c3ff58b144bf568a6a7f56603abf52ab2dbf5089257f4dbe8a1f4d74db7f49f240af469637df4642245f462ddedf4535bf8f44d45f4f41d94b0f3e2aa94f3dd72f6f3b0d898f3a1e699f3983283f390e940f389ecdef377c984f341502cf33b5fd0f33384e5f32330ecf317844af30e72ccf30d3746f2f3ae00f2eb8b36f2d77e27f2a62c7df29edce5f29b4df7f2978429f2854adff281cb5ff26d9b06f265e2cdf219ff2bf20c2781f201c04cf2000644f1febaa9f1e2cc0df1b0dbae
  | 7, 31 => 0xfecffd16fec4ed6ffeb9a99cfe8a2fcbfe88ed5bfe5cb65dfe3fafe6fe2a185cfdfab3d3fdf6b6b9fde4e8a1fdde0471fd904c97fd7ee1d4fd7e81a8fd16c02afcfeb677fce27d60fcdeef09fc93c17dfc65f621fc50f767fc465d48fc3650befc19af77fc0708cbfbf342e7fbe1c5f5fbccf7fafba32f8efba2b59bfb992bf4fb227cb8fb19fc8afb192d73fb006274faecb30cfad9fd75fac963dffac274d4fab495f5fa87c6f1fa7b52c7fa72f38afa641ed8fa55713dfa54b192f9d9be86f9b835b8f9afb2a4f9aef702f986e623f942d6cef9092d95f9050bc6f8f8ed24f8f03dcbf8eb2a3df8c7e701f8bf6874f8ba5c5ff8b72109f87511f0f868f0ec
  | 7, 32 => 0xfff37a59ffe1c1d7ffcceadcff77da54ff6dda91ff670545ff6283a0ff3e3073ff2325baff231777fef288eb
  | 8, 0 => 0x15ff8a4715f86a801561a43a1460a7d9141a4f1c14121a0c13b5da6d135211a2131bfefa1317dd2b1308cd7712b8884a12ae5da312798028124e263511eb7ccf11d74806119811441187183a1142fa411134c93410d1aa96103ead2a0f5c5cfb0f3d84400f3badb20ea68d810e8414b20e7dd0190dfe576f0d9cbe430d4d98860cf91d9f0cea20e10c867e660c2cfbb60c167f100b989d440b41c7720a9628be0a71f95609ee1b6f06ecbabd06b07a0306634425064612c705c61dd605ad2f3405a3eb0a059e8b170590310f05869eb105169eb00296f579023f103c01a603fb0198251c0129b75501013f3600dd496a0086a50c00368d390027347900103def
  | 8, 1 => 0x2b698d6c2af4104e2a73350a29e942c429c478db2964176b2889888f2775450f2705880d26d2458e26a4b5bf265363bb264ea12126396ad4261c309d258a6ea4255ffecb246554a6242965152310763b23038dd422c735132236825921e9d24d21b9f7ae21a5f96821698b152081cc612064873a203e530f1fd3d3851fb72b911f3d31db1eb3facb1e7c63c91e739d441e7359ed1e1aa3ae1e08e1531d989e101d81c57f1ca0b1831c53b96d1c1ffead1bea35011b8548e61b78d4bc1b61a0cd1b52f3321b2d157f1a5d39541a4058c31a0ece70196672e11922d7aa191531f418e3fb0a183e8305181aa94117d07b001729918f170db67f16b50ee91606144c
  | 8, 2 => 0x4079af63405c8f3d3f8b9abe3f086e6d3ee6de3d3ebd45083e277fff3e1c8eb63dc32c533d8620523d18fbc93d0124c93cedcf813cd7d7c23c9f3cdf3b3c318a3a8b9b213a8b1a653a861c993a305add3950034038ad846e3899ed18387c2216386a3ed237a1ed1c378f31e8375fd1e836f4981f36c744ae3678c0eb366fa272363c57f436224d1b361b1af4359f67e7359275fc357bcd57355e29ce3518dab134e1dc033481847a342cdee934064f6c339be830330961a6326a062132176901315024ba31381b0730ccd1eb3055c0a6302ca7772fc976f62f5be1482f1362052efbd9642eedfa852e9e70832e8ed5cd2de85b922d014b912cf3c0ef2cf08599
  | 8, 3 => 0x51efbb6051d2062b51bb2a0f515c2919514aca6d51099cc650c4b4ed5059633d5038abd64fb2394c4f9b055d4f8c57c24f0fba7a4ed5e3f64e9d19034e79bd534e5bae794e2ce2974e0e9fc94e00c0ea4de27c5e4dc27b5b4d17706a4cd8ba054c4c79c44c173de94bff26be4bf147df4b7591cb4b62f61f4b0c2c394aee73794ac0774d4a3f78dc4a0d197449e125c6499cfa0a4951a01349226c8f49148db048fa38cc48f889f848f0bd7d48ebd2aa484e6acf475141bb46e1bded46e149a245f6b58445c07cca457c5ed145179a8f44d9dfff44cd758b43a9f84843555fb0433f660a42b779a342815d8a41d9fb7841d622d341a4b5d6413f306a413ca696
  | 8, 4 => 0x668c4770663575426554bad1651506a464ffcc4e64cf00c564789948645092fc6449b75d63669d956347643b633af01163353df463275f156292bf226284e04361ca40086129ea2960d158045fd513de5fbac6fd5f492eb65eebace45ec2fe405e480ed45e22a7545dc82fa15d93d62e5d7bf2db5d6275f45d3a46645d23bf8f5d1d08615c91de815c0095e65ba915895b4388f85b2acd595af03eb05aa8a6b95a73054d5a7078f85a437adf5916f5625905159658a5f177584e132a581fb8f656da22f0568ff7f1567ee6cd55df5df855ab6c46558b875054ed1c7554c1de1054b47b985423f49e531915d153169294530ec13f52acbe7d5275541c520a3fab
  | 8, 5 => 0x7ab2c9087aa1574779a4d76c791d9b417900675a78925775785a178978493a7f77d135d07733bc5377211a3f76f0916b76db0b2e76bdf4b976b015da766385db764e5f61764692e675d426907540089874f2245d74e1bd61745a681c73f60c3a7341d2fd7333c42e727daf3d7260e48f71be65bd70cdf074707cee8d705b5d9f7005f1236fa6c90d6f6c29a26ebe77696e9f1e276e834bca6e38e6f66e34ebde6ddedbb86ce170276cd622c66bed6d236be1bd3a6bcb63fb6b6909ce6b58c0516b46b4d16b1be3666a7ff6686a0139de69c0add469c031bf69bac96869b2eaed692e70ee6920920f68ff5c7d68b561d0683fb3fc67f1c0d3679d352a67425c61
  | 8, 6 => 0x8e21c9a38d7f04bb8c8386ea8c76bee98bedc1998bc68b508b8fda438b3e939c8ab84b5d8a8bfac78a7994f88a59f30f8a18c28889f226db89c220d689beef4c897643b68968a0cb88ede028886bb2a5877910e2876b3203872610b887080352869b7594868cb4248635a6fc85f48e9f85e99b548558bace85520fcd85210b03850f030e8492c7cd83f048fb83d9bb2c83c5bc52838341f483233d8082d3eb99828511a482739f208241b05982121d0d81bd8a2f80f3ebfa804281917fe35f827f97da8d7f4590c97f27d8097f1797dc7ebd26667e8559377e1a8a567dd5c4a57dad4e397d356db97d33ff317cea112d7c439fcf7bc86ac17b4614867ac854af
  | 8, 7 => 0xa4a02823a36baaf7a309310ca1f16defa1c6431fa1b25c0ca141bf77a07b39919ffd08839eab30d29e58572e9da1794d9d61744b9d42bc1d9d3508f49d2d50bb9ce015509c48de239c27c3cd9b34b1219b1dd7b09aec1f2b997d4564996c23f498fcecee98553ede98411d81981b7e9297a5128c974e731796e3fc3596a4b77d9680ac86965f3458965531e69603a49895c0f43f956125c6955a089894331b65937e642c936159ab93602c46934043b892b08ece929a9c84928df768928cbda59272b1cc925c0be491b98d12913f54419074f28c906d26119011f582900c696690061e318fe9ad8f8f9d1d5f8f78512d8f6680978e7679718e35cdb08e27eed1
  | 8, 8 => 0xbb3f92c0bad4da24bab08b31ba45dd7fba2399e2b97e2118b9782853b85c2f59b84d21e0b81d78f4b7610a65b6be7634b69fded2b5c9ec3db55b444cb559ed2fb5195244b47be621b3f8265db37ef559b32b1ae2b315333eb2f03ccbb2dc7687b272f2abb253eee6b2306866b1c4caceb1b17014b18cc501b12375bdb0f51e5bb0e1dcffb07bc511b04d71d7b0480e0db02268afaf935789aec64c0eae8d3699ae5c9576ae064aa9adab993dad85a160acac34b6ac3ab49dab681b8eaabfa2cbaab1140caaa935daaa8df529aa38618daa2867c5a9cb11c2a98e4816a9647ee6a909e4c1a8e78fc4a8d69abba8098f40a661d0dfa6563cc3a5e4c2a9a4dede88
  | 8, 9 => 0xd697c1d4d62ad27fd5d13c99d56748abd4fb6d4fd3a21f4ed38eac86d355d4ffd2f75b26d27a66b2d23ddddbd1efb8f3d1d3f658d17f337bd0e5095fcf6e15b1cef7401aceeb1ad8cecb96dfcea2794cce8cc780ce6324cfcdd2d617cbfcbae9cb46a5f8ca5eb5a5ca35eab9c9a019fdc8df6e8fc7ad77bcc7554d2ec73804a5c707ac1ec689fa79c6398efac5dca5abc5d3e588c59d6c30c4eae2e7c4ac2c82c3d681efc3598a1dc33e8ebcc31b6fd9c2afde01c23de552c1c6e06ec1c16a74c110cb7dc1043454c07ccfeebef4bb49bef1afedbe907f01be4f311bbe2639d5be107ab6bddd5bacbd5c9ba0bd3f82f8bd2744b8bcf5d0c6bcc8e334bc5e25f5
  | 8, 10 => 0xe9d3bc26e8b54ab1e8b03ee3e812cbdfe7a75556e73f702ce73c37a0e7283c3de606f433e5179d48e48a3599e4625a30e45c7de4e3ed24d8e3d420a8e33582dbe2f6cc76e2f02cffe2e94854e2e453e9e2bbea35e21fca1de1e7aed7e1ccafbce1c2a466e1b94d76e0f3695fe0d9cf49e0d27efae07b344ee04a17a1e044fe41dfb32b5bdf91a28ddf7fbf91df71e0b2dee29a6adede789bdec9aaa0dec49712de7f8515ddfd151addd7f9c9dd9de376dd547ea2dd0995b1dcd6712cdb3f7080da8008d2da7890dfda26b2c9d9ed2281d9eccea3d9e7a089d9b9b7a8d988b69cd958a3e4d8e7dfa1d8653959d7d8277ed7c2c847d7c0c947d7661623d69e993f
  | 8, 11 => 0xff5a28fefed37441fe9afd92fe809189fe091979fdf560cffce2758bfcb0a9dbfc3e0176fbefb591fbe5e7c4fb7259a6fb192d73fac274d4fab495f5faa130d0fa7b52c7fa101145f9acd0faf9092d95f8b72109f80ff336f80fe67ff7c476a1f76d67adf725d631f6e94291f6657479f646c3bff62cba88f5db2627f5210d0ef5089257f50771aef33b5fd0f30eb1d1f2854adff1c7ebb4f1c31697f17a65ebf15afe71f14d1f92f11d8484f1027f58f0f10dbef05fc8f2f053c1fdf045784cefdfd1c7ef4adc1aef0e3eb4eeae7dabeeab662cee6bbfe2ee570e7dee22ff53ee185818ed71b5aeed5ae6a4eaf7dac4eabceb59ea555bf2ea39f55de9f23fa9
  | 8, 12 => 0xffcceadcffa13466
  | 9, 0 => 0xdee29a6add9de376c3d681efc2afde01bad4da24b6be7634b47be6218ab84b5d7f4590c97e1a8a565e22a75455df5df851bb2a0f5059633d4f8c57c24aee73793e277fff34064f6c2efbd9642eedfa851e7359ed1b78d4bc1729918f1606144c1142fa41
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x190204803010019020480301000005010d206000000010d10a000000010d10a0010d520c13040010d30481300000005010d206000000010d10a0000000000000000005010d206000005010d206
  | 6, 0 => 0x2104000000000000100000544402020000000002101000000000e106000000010d10a0000053440200000000010d10a000000380a200000000480e20000000000061080000000002100000000090d20000000434c12000000004806200000000190120200000524402000000001901202000000010d107000000010d104000005344020300000544802020000002802201000000380a200000000190d204000000390120200000510812010000002806200000000290d200000000280220000000038812000000053440203
  | 6, 1 => 0x204802010000000006101000000480a203000000480e200000000000000800000534402010000003802200000000010d10700000434c12000000005881200000000010d1040000001802200000000480e200000000000e10600000038022010000002802201000000480620000000000121060000020480204000000000a10000000048022000000003802201000000290d2040000000012100000000380a2020000000000001000000000a10100000028022010000003802201000005448020200000000000070000020480205
  | 6, 2 => 0xe1040000002802201000000480620300000000121060000003806204000000000a10700000000121000000000000000000000090120200000028062030000005881200000000480220100000434c1204000000090d200000000480220100000104402000000000002100000000190d200000005344020100000434c120000000434c1200000000380a202000000480e20300000204802010000001802201000005348020100000000021010000002901202000000190d20400000434c1200000000010d10a0000003806202
  | 6, 3 => 0x3802201000000000a10600000000c11020000053480201000005010d204000000000000a00000000061040000001802200000000190d200000000010d106000005110120200000000841070000000000009000000090d200000000000000800000434c1200000000010d10000000524402000000003806202000000380220000000000121040000003806203000000090d204000000280620100000019012020000002802200000000280620100000000000010000000012103000000000e10700000000021020000004802201
  | 6, 4 => 0x54440202000000000000a000000010d1000000003806204000000010d1060000000002101000000000a10800000534802010000000012107000002048020200000018022020000002806204000000390120200000039012020000003802205000000000000200000534802010000004802200000000000e1070000000000007000000280220500000434c1200000000000e10400000540c12010000051081201000000380a201000000000210600000038022010000004802201000000380a20400000000061000000002802202
  | 6, 5 => 0x54440202000000380220400000028062010000001802203000000010d10a000000000a10600000028022040000051081201000000380620100000008812000000053440202000000480a20100000434c1200000000488120000000204802050000001802205000000001210600000524402000010d510c1304000000380620000000028022030000000006107000000010d10400000000021040000053480201000005444020200000000000080000004802203000002048020200000534402010000003806201000000010d106
  | 6, 6 => 0x1210200000028022020000001802204000005348020100000008812000000043481200000001044020000000520c120100000048062010000004881200000000000e10100000038022010000003806200000000010d106000000000e106000000001210800000029012020000003802200000000190d200000000000e100000005110120200000204802030000001802203000000180220000000000021070000030481200000000010d10400000434c1200000000000610000000510c120100000511012020000003901202
  | 6, 7 => 0x5040a200000002048020200000434c1200000000180220200000534402000000000901202000000010d106000000380a20100000434812000000000006102000000280220100000524402000000000012106000000090d20400000019012020000004806201000000000e108000000000000600000434c1200000000010d1080000000006106000000010d107000005110120200000009012020000002802200000000010d10a0000000002101000000380220100000520c12040000053480202000005010d206000000090d200
  | 6, 8 => 0x3806201000000180220100000059012020000000012106000000010d107000000000e1030000000000000000000380a205000000000000a000000280220400000000000020000000081100000000000e104000000010d10a000005408120100000000021010000000006108000000000a104000005344020100000000000040000054440202000000000e106000000290d20000000000000090000002802201000000000e100000000088120000000434812000000053480202000000480a201000004348120000000000c9107
  | 6, 9 => 0x290d200000000188120000000038022020000000002101000000380620500000544802020000053480203000000000000600000028062050000051101202000000290d200000000000e104000005108120400000510c12010000054480202000000000a1040000054081201000000180220100000434812000000005901202000000010d1080000000006106000000000210100194434813000000004806201000000010d108000000180220100000540812010000002802200000000480220000000059012020000002806202
  | 6, 10 => 0x534402020000001881200000000010d106000000000e106000000380a2010000003802203000000388120000000540c1201000000280220100000009012020000002802201000000188120000000048022030000003802204000000380a201000000000210600000540c1201000000280220300000048022000000000000006000000000e1070000002806203000000008410700000000121070000002802202000000480620300000038022000000000002106000000010d106000000388120000000000061010000001802200
  | 6, 11 => 0x180220100000038062010000020480202000000000000100000204802010000001802201000002048020100000059012020000001802201000000280620200000029012020000000006106000000000000a000005010d2040000002901202000000000210700000104402000000000002104000005348020100000018022030000001802204000005448020200000000000070000053480201000000380a2000000000006107000000090d20000000000000010000002806200000000388120000000038022020000002802201
  | 6, 12 => 0xa10000000028062010000001881200000000000e108
  | 7, 0 => 0x10000000002101000000000210100000000000010000003802204000000000000600000000021080000001802200000000000210300000000021060000000006100000000010d107000000001210100000000021060000001802200000000380a2040000000002102000000280220100000000021010000000002102000000008110100000000061070000000002101000000480e2000000000002101000000000610600000000021010000000000002000000004010100000000c910100000000021060000002802204
  | 7, 1 => 0x10d1060000000002107000000010d10600000000021010000003806203000000000000800000000000000000003806202000000000a1010000000006104000000380a2020000000006101000000000210800000048022010000000002104000000010d10400000000801010000000012101000000000e101000000010d10400000000811000000000041100000000000e10200000028062020000000000002000000010d100000000010d10000000048022000000000000006000000280220100000038022000000000006102
  | 7, 2 => 0x3806204000000001210800000000021070000000000007000000000a102000000008010100000018022020000000002100000000280620200000000c9100000000000a104000000000a101000000000210400000434c12040000001802201000000000210100000028062040000000012100000000000a101000000008010200000534802010000000002102000000000a100000000000000400000000000060000000002104000000010d10600000000000070000000000009000000000610200000000021010000000002101
  | 7, 3 => 0x21040000000000006000000000a1010000000000008000002048020300000000000070000000002101000000180220300000000061070000000000007000000000e101000000000a102000002048020400000000801010000000002106000000000000900000018022040000000002100000000290d2040000000002108000000000210100000000c91020000000041100000000000210000000048062020000000081100000000000e10400000000c0101000000000e1010000000000006000000000a1010000000040104
  | 7, 4 => 0x10440200000000000a107000000090d200000000280220400000028022020000001802201000000480a2030000004802201000000190d200000000000e1010000000012106000000000a1030000000000001000000000210100000000c910000000000000020000001802204000000010d106000000001210000000000000020000000081100000000280220300000038062010000000002102000000010d10600000000000040000000000001000000000e106000000280620400000038022010000000000008000000000a101
  | 7, 5 => 0x8410100000000000070000000012102000000000a1020000000040101000000000610800000204802010000000002103000000000a100000000000e107000000000210700000018022010000000000000000000380220400000048022020000000041100000000001210300000000000020000000002102000000000e10400000000000010000000000008000000380a203000000000a102000000480a2030000003802203000000190d20000000048022030000000000009000000000610000000534802030000000000006
  | 7, 6 => 0x2107000000004110000000000811040000003802200000000010d10400000000121020000000002100000000000000100000000c1101000000000e103000000008510000000000000010000000002100000000000a10100000038062020000000101102000000000a10000000000021080000000002102000000000a10100000048062000000000000004000000000210200000000c910000000000000010000001802200000000000a10200000000021020000000012100000000010d1080000000002106000000480a201
  | 7, 7 => 0x6000000000e104000000010d10800000000021020000000000001000000000a101000000000a108000000010d10000000000021010000000002104000000000e102000000000000000000000061000000000002102000000480a20100000000411000000000002101000000380a20100000000c110100000000811000000003802202000000000e10200000000061040000000012103000000010d1070000000006101000000000210100000000021000000000000000000000008010100000000021000000051101203
  | 7, 8 => 0x6104000000380a20200000048022020000000012101000000000210200000000801010000002806203000005244020000000018022030000000002103000000001210100000048022000000000000002000000000a1060000002806203000000000000300000000c1100000000000e1010000000881200000000000610100000001011020000000000000000000000000800000028022020000000002104000000000000600000000061020000000000004000000000e10000000000061060000000002104000000190d204
  | 7, 9 => 0xe1060000000002101000000000a10100000000021010000000000003000000000a1000000000000003000000090d20000000000000040000000000002000000480e2020000000002101000000000000700000000c5100000000000210600000000000060000004806203000000000000a000000000a10400000000021080000000000004000000090d20000000204802040000020480202000000280620000000018022020000004806203000000290d2040000000000006000000000610300000000811050000000002106
  | 7, 10 => 0xa102000000000000600000000401050000010440200000000000210400000000061010000000002104000000000000900000000061000000000006102000000000a102000000190d20000000000c410100000000000040000000002102000000010d1060000000000007000000000000a000000000e106000000000a10500000000000010000000000008000000000e10000000000000060000000002101000000380a200000000010d10700000000121040000000002104000005344020100000000000070000000002101
  | 7, 11 => 0xa103000000000e1010000000000008000000000a1010000004802201000000000000a0000000040104000000000000800000000000040000020480201000000000a10200000000021010000002802202000000010d1070000000002106000000000a1040000000012102000000480220400000434c1200000000000e104000000000000800000000000060000000040101000000000210000000000811000000000012100000000000000800000000000000000000006101000000000e1050000000012101000000000e108
  | 7, 12 => 0x80101000000000e10000000000c91010000001802200000000000e105000000000000100000000121030000000006100000000000a1010000000002100000000000210100000028022010000000002101000000000000100000000000070000000002101000000000a104000000004010300000000000000000000040104000000000a10600000000c9101000000010d1040000004802202000000090d2000000000000006000000000610000000000000060000004806201000000000a10500000000851000000000006104
  | 7, 13 => 0xa100000000010d100000000000e10000000000c11000000000000002000000000e1000000000000002000000000a108000000001210000000000021030000003802203000000000a101000000000e107000000000e10000000000021010000000006103000000008110200000000061000000053440202000000000a100000004348120000000204802020000001802200000000004110000000018022020000000081100000000000e104000000010d1040000053440202000000000000800000000061000000000000004
  | 7, 14 => 0x1000000000000700000000401010000000000007000000000e108000000000a10000000204802010000000081102000000010d103000000000a10700000000061060000000000006000000000e101000000000e108000000010d108000000000e10800000000021000000000000007000000000a1010000002802201000000000e1040000000012100000000000610600000000401010000003806202000000000000600000038022000000000040101000000000a101000000000a101000000000000b0000000000008
  | 7, 15 => 0x210400000000021010000000006102000000008410300000000021020000000000008000000000a10400000000c11000000000000008000000000210200000000061020000000000002000000000a104000000000a105000000480a201000000000a10000000000000000000000012100000000000e107000000000a10600000000061000000000002106000000000e10300000000000010000000006105000000000610800000000021070000000002104000000010d104000000480220400000000000080000000006101
  | 7, 16 => 0x81102000000000e1060000000006105000000000e1010000000002100000000000e10600000000121060000000000004000000004110000000204802020000000000001000000000a10600000018022020000000101102000000000a1020000000081105000000280220200000000c0104000000000e104000000000000600000000000020000000080101000000000a1000000000002107000000010d106000000000e104000000000e105000000000610000000000021010000000000000000000010d1000000000012108
  | 7, 17 => 0x10d10400000000121030000000000003000000000210000000000000040000000000008000000190d2000000020480201000000000000800000048062000000000006100000000000a10200000534802010000000006101000000000000900000000851000000000084101000000010d100000000000a1010000000002100000000000a102000000480620000000000841010000000006104000000000e10600000000021000000000081100000000000a1000000003806200000000000a101000000000a1030000000002104
  | 7, 18 => 0x21050000000006101000000380a204000000010d10a00000000000060000000006108000000000210100000000021010000000000007000000000000a000000000e102000000000000300000000021040000000000007000000000a10200000000021000000000000000000000480e20000000000121010000010440200000000000e10100000000000080000000002102000000000000200000000021000000000000007000000480e20000000000121000000000002101000000000e101000001044020000000000c1100
  | 7, 19 => 0x21010000000000009000000000a104000000000a103000000000e10600000000000060000000006107000000000000200000000c1100000000000000000000000c11000000020480201000000000a102000000000a108000000000a101000000000000000000018022010000000006108000000000a101000005348020300000000021040000000000002000000480a20300000000121020000000002104000000000e101000000000610000000000061080000000006101000000000000a00000000000060000000000006
  | 7, 20 => 0x2102000000000e10100000000000010000000085100000000000e1020000000002100000000480a201000000000610400000000000030000000012106000000000a10500000204802030000000000004000000000210200000000c110400000000061040000000006104000000380620000000000061050000000012103000005244020000000028022030000003806200000000000e101000000000a1010000000080103000000000a100000000000210300000000021000000053440203000000000e10600000000c1100
  | 7, 21 => 0xa10100000000121040000000012100000000008010100000510812040000000080102000000000a1020000000002103000000000e1030000020480202000000000e108000000180220200000000c110100000000061060000000002100000000000a101000000000a101000000000a10700000000061060000000000004000000010d107000000000a101000000000a100000000000210100000000401010000003901202000000000210000000534802010000000000004000000000000600000000021010000000081103
  | 7, 22 => 0xc11010000000109103000003248420300000000411000000000006100000000000e1000000000012101000000000a100000000000210200000000061000000000012100000000000000a00000000021080000002802201000000000e1070000000002100000000000000a0000000000002000000000a107000000000e104000000000000000000000061030000000006100000000001210000000000061000000000080101000000000a101000000001210800000000c9102000000000a107000000280620100000000c1104
  | 7, 23 => 0xe102000000000a1020000053480202000000001210000000038062040000000002100000000000e1080000000012106000000380a2010000000002101000000000e1000000000002103000000090d2040000000000009000000000a1010000000002103000000000210600000028062030000000101102000000000610200000000c51000000054440202000000000000100000000000060000000002108000000000210400000434c12040000000000006000000000a102000000000000600000000121000000002806204
  | 7, 24 => 0xa103000000000610100000018022000000000012106000000000a102000000000000700000000c01050000000002100000000380a2030000000006103000000000610600000018022000000000012102000001044020000000434c1200000000190d2000000000006102000000480a2010000000006101000000000610200000000000030000000006101000000000610000000000000010000000002106000000000e101000000480620300000000811000000000002108000000000210100000000061060000000040104
  | 7, 25 => 0x6101000000000210400000000021010000000006100000000000e1070000000002102000000000210200000000061080000004806201000000000e1010000003802200000000000a102000000010d10000000000121000000000080104000000000000600000000000070000000012101000000008010100000000c1100000000480e2030000000002106000000000000200000038022000000000002100000005348020200000000c9101000000380a20200000000000030000002806201000000380a204000000480a202
  | 7, 26 => 0x401010000000000008000000380a202000000000210000000000061070000000002101000000000610100000000000020000003802201000000001210100000000c9101000000000a1010000000006100000000000e108000005244020000000000021030000000012102000000000a10700000000c01040000000006104000000380620000000000c4101000000001210100000000801040000000012102000000000e1060000000006101000000010d108000000010d10000000000061070000000006100000000000e102
  | 7, 27 => 0x1210800000534402020000000000006000000480e202000000000a1010000000000000000000010d108000000000a1010000000080102000000010d100000000000a10400000000061070000001802200000000000210500000000841040000000012101000000010d1040000000080105000000000e107000000000a10200000038022020000000000000000000000000200000000401000000000080101000000000210100000000121040000000000007000000000e1000000000000002000000090d204
  | 7, 28 => 0x6000000008110200000000021060000003806201000000000000700000018812000000000012101000000000210100000000121000000000006101000000010d1000000000002100000000010d10600000000c9101000000000a104000000380220300000000021010000000084107000000000e1040000003802200000000000000800000000811010000000000007000000010d1040000000000002000000008410100000000061010000000000009000000000a102000000280220100000000401020000000002106
  | 7, 29 => 0x480e200000000190d200000000001210000000434c12040000000002100000000000a1000000000000009000000280620200000001011020000004806201000000000210200000028022000000003802201000000000210000000000000040000000085100000000000000300000038812000000000012101000000000000600000511012020000000081100000000000a1010000000002108000000480a202000000000e1040000000002104000000000610000000000021000000000006102000000010d1000000004806200
  | 7, 30 => 0xc91000000000006102000000000610600000000021000000000000002000000000e1080000000000006000000000000000000000811000000000012104000000000a1080000000006107000000010d100000000000a1010000000002100000000008110000000048062020000003802201000000000a104000000000210600000510812010000000040101000000000a1010000003802201000000190d200000000000a10100000000000030000010440200000000000e100000000008410100000000121030000000000008
  | 7, 31 => 0xe1010000000000004000000000e10100000000121010000000006107000000000000000000000021020000000000003000000000000600000000021070000000084102000000480a20400000000c510000000000c11000000000002104000000000210400000000811000000000012100000000000210200000001011020000000000009000000000000000000000021000000000006108000000000e1040000000006100000000000210600000434c12000000000002103000000000a10400000000021030000000000004
  | 7, 32 => 0xc91050000000012106000005348020200000000021010000000081100000000008510000000000000090000000006104000000480a20200000000061020000000080104000000000e106000000480e20400000534402010000000002106000000480a20100000038062020000000080104000000000000400000000000080000000000009000000000000a000000000e10000000000000000000000002104000000010d100000000000210000000000851000000000080104000000000e1010000000006101000000000a100
  | 7, 33 => 0x10d10400000000000070000003802203000000010d10000000000021030000053480201000000000a1020000000002101000000380a203000000000e10000000000021000000000084101000000000210000000000000080000000002100000000280620200000000061040000053440201000000000a104000000010d10a0000020480201000000000a102000000000a1060000000002101000000000610200000018022010000000002100000000000a101000000010d106000000000e10000000000000070000000000000
  | 7, 34 => 0x210100000000c91040000000006100000000000000000000000021070000000000006000000000a10100000038022020000000012103000000480e2030000000012104000000290d200000000000000a0000000002104000000010d1000000000000001000005244020000000000061060000000002102000000000000900000000000000000003806200000000000000100000048062020000000000006000000010d108000000000210100000000801050000000002101000000000e10400000524402000000000006103
  | 7, 35 => 0x2102000000480e204000000000a1010000000002108000000000e101000000000210100000000801040000002802200000000008010100000000021040000000085100000000000210100000000021000000000000004000000000210700000000c510000000534802010000053440203000000010d100000000000000a00000048022010000000002101000000480a204000000000000700000000c5100000000000000800000000061010000000002108000000000e1010000053440203000000000e102000000000000c
  | 7, 36 => 0x4806201000000480a204000000000210100000000c01010000000000000000005348020300000000021000000000901202000000000000800000000121010000053440201000005010920300000028062020000000002101000000000a107000000480620400000000000000000004802204000000000000400000510c1204000000008410400000000021020000000002104000000000a101000000010d1040000000080101000000000a101000000000e103000000000a102000000010d10000000000811000000000041100
  | 7, 37 => 0x610400000000c51000000000006100000000000000c000000000e1000000000002100000000001210000000000061010000000080101000000010d10000000000061000000004802200000000480220100000000c11000000000002101000000000210200000000021040000053480202000000000000800000048022040000004806202000000000a1040000002802200000000000a10000000000c1102000000000e10700000000061000000000084104000000000210300000000000060000000000009000000010d106
  | 7, 38 => 0x2104000000000000800000028062010000000002102000000010d10700000038022040000000002102000000000a104000000010d104000000000a106000000000000400000000000020000002802201000000000a104000000000a105000000000000a000000000000100000000401000000000101102000000000a101000000001210800000000061030000003806203000000280220400000008c92030000000002104000000000e103000000000a102000000000000400000000021000000000000007000000010d100
  | 7, 39 => 0x800000534402020000002802202000000000610000000204802040000010440200000000000a1020000000002102000000000e102000000290d200000000010d10000000000c110000000000000080000002802203000000000a108000000010910200000048062040000000012101000000000a10100000000021060000000002104000000000000100000000021070000000000009000000000e105000000000210600000001011020000000002102000000000210400000000021010000000002101000000000a100
  | 7, 40 => 0xe103000000000000200000000000020000000002102000000590120200000000c510000000038022030000053440200000000000e1000000003802202000000280620200000000061000000000002104000000000000100000000061070000000012102000000000000a00000000000040000000012106000000000a10100000000061010000000002101000000000a10400000000021000000000000009000000480a2030000000006101000000000a1020000004802203000000000e10200000000121030000000006102
  | 7, 41 => 0x3802204000000000a1020000002802200000000000a10000000000801010000000040105000000000a1000000000002102000000000e10100000048022040000003802201000000000000900000000061000000000002102000000010d10a0000002802202000000000a1040000000000008000000001210300000000c910200000000000030000000002102000000000000b0000000000007000000010d1040000000006104000000000000600000000411000000000000008000000290d20000000028022040000000081100
  | 7, 42 => 0x61010000000002107000000000a108000002048020400000000021040000000000006000000000000600000018022040000000085100000000290d204000000000000c000000000a1030000000000006000000000e1080000000006102000000000e10000000000401020000000000002000000010d100000000280220000000000000080000004802202000000000a104000000000e104000000000610100000000021000000000000004000000000a10000000000401040000000081100000000008010100000000c0101
  | 7, 43 => 0x7000000000000600000434c120000000000c910100000000121010000000002104000000010d10600000534402010000003802201000002048020100000000c9100000000000a1010000000006104000000000e10600000000000010000001802201000000280220400000000061040000000040102000000000a10100000000000000000000000009000000000a10800000048022000000000000006000000000e101000000000e104000000000610500000000c5100000000000e101000000000a1080000000000009
  | 7, 44 => 0xc0100000000008410400000000021080000003806200000000000610200000000021050000000002100000000001210000000000841010000000084104000000008410500000038062000000000006100000000000a1000000020480203000000000000a00000000000090000002806203000000000000a0000000080100000000000210100000000000010000000006103000000000210000000544802020000000000007000000000210000000000c510000000000000020000000002104000000000610100000000c1100
  | 7, 45 => 0x21010000000040105000000290d204000000000210100000000401000000000000002000000380a20100000000021050000000012102000000000610300000000c910100000000c1100000000000a1060000000040104000000000000900000038022020000000002100000000000a106000000010d104000000008510000000000000060000053440203000000000e100000000008510000000000c9100000000000a10200000000061020000000085100000000004010100000524402000000000081100000000000a104
  | 7, 46 => 0xa1040000053440202000000000a105000000010d10a00000000021010000000002102000000000610200000000021010000000002102000000290d20000000000801040000000012100000000000210200000000c5100000000000610800000028062010000000041100000000000e1010000000084102000000001210600000018022020000000101102000000000a105000000000610400000000000090000000002104000000380a200000000000e101000000000e1030000001802204000000000a1010000000084101
  | 7, 47 => 0x81101000000290d20400000434c120400000000021010000000002102000000000a106000002048020300000000c11000000000081101000000001210400000000021010000000002100000000000000600000000c91010000000000003000000000e10600000000021020000000012108000000000e1020000000040102000000190d204000000000000a00000000061030000000006106000000090d204000000380a20300000000061080000000000007000000000610400000000000010000020480202000000010d100
  | 7, 48 => 0x210100000000c5100000000000e10400000000811000000002806200000000000e10000000000021030000000000006000000000a1060000000002104000000000a102000000090d2040000000040101000000000a10200000000c110100000028062000000002802203000000000e10200000000061000000000081100000000000e1020000000081100000000000e10100000000061060000000081100000000000a1060000000081102000000000000800000000000070000002802203000000480e2030000000006101
  | 7, 49 => 0x8000000000a1030000000081100000000000a10300000534402010000000012104000000000a108000000008410500000511092030000000012100000000010d10a00000000000020000000006100000000000000200000000c9104000000380a2010000000002102000000380a2000000004802203000000000a101000000000e1010000000002103000000000e10000000434c12000000000002107000000380a201000000000e1010000000040103000000000e1080000004802203000000090d20000000434c1200
  | 7, 50 => 0x4010100000000411000000003806201000000000e101000000000e100000000000000a0000000040103000000000a10200000000021030000000002101000000000a1030000000012100000000000e101000000000e10100000000021010000004802200000000000a102000000000e10100000204802020000000012100000000000210100000000021020000000084105000000008010200000000121000000000012101000000000000600000000000060000004802201000000000e10000000000061000000000006102
  | 7, 51 => 0xc0101000000000a1010000004802201000000000000a00000000c9104000000000210400000000c91050000000000006000000000a1010000000000004000000000210800000000c1102000000000610500000000121080000000000002000000010d106000000001210200000000121010000000002101000000010d1040000000012101000000000a100000000000a1000000000012108000000190d204000000000e1040000000012108000000008110000000000000010000000084102000000000a1040000000080102
  | 7, 52 => 0x84105000000180220300000000000020000000006104000000000210000000000021030000000012104000000008110000000001011020000000002104000000000a10100000000121000000000000000000000000e1000000000006100000000000e1020000000006100000000010d1060000003806203000000000e1000000020480204000000000a10100000000000060000000000006000000000a101000000000000c000000000a1080000002806201000000000e1010000053440202000000000e106000000000a100
  | 7, 53 => 0x3000000010d10a0000000000002000000380620100000000021000000002802200000000001210200000000121060000000080105000000010d107000000090d20400000000121060000000000008000000000210600000000c9101000000000a1050000000002101000000000a101000002048020300000000000090000003802202000000010d104000000290d200000000000610200000000000070000001802203000000380a2020000000000006000000000a104000000000a102000000000e1000000000006108
  | 7, 54 => 0x600000000811050000000006103000000000e102000000000610300000000000040000002806200000000000210500000000c4104000000000210800000000061000000000002101000000000a1060000000000006000000480e2000000000012101000000000000300000000021010000000101102000000000a102000000000e1070000000084107000000000a10400000038062010000000084101000000480a201000000480e2020000000006101000000008410300000000021060000000002100000000000e104
  | 7, 55 => 0x480e204000000001210200000000021020000000000002000000000000700000000021040000002901202000000000000900000000021060000000000008000000000e10100000000c110500000000841070000000000004000000380a2000000000002102000000000e100000000480a204000000000210100000510c120100000000061040000000002102000000000000300000000000000000000006102000000000000300000001011020000000002102000000090d200000000000210400000000c91000000000006106
  | 7, 56 => 0x2107000000000e1020000000002101000000480620000000000c110200000000c910500000000c910200000000c110100000000121010000000002100000000000e101000000000610100000000021050000000002107000000010d10000000000021030000000081100000000010d104000000000a102000000000a104000000001210600000028022000000000000009000000280620000000000121060000000084102000000000e10200000000000040000000006106000000000210200000000000090000000000003
  | 7, 57 => 0x121080000000002104000000000210100000000061010000000000000000000000a1000000000002100000000000e103000000010d10700000000061010000000002100000000480e200000000000610000000000021000000000012102000000001210100000000021070000000002100000000000e10400000000021080000000002101000000000000000000000000020000000000007000000380a2000000004806200000000001210600000000000060000000040104000000000210400000000021020000000012103
  | 7, 58 => 0x210000000000021080000000012101000000001210100000000c1105000000000a108000000010d1060000000006101000000000a1010000000006107000000000000800000000021080000000002100000000000a10400000000021010000000040102000000000000400000000801030000003806202000000380a2040000000000009000000000000a0000000041100000000000210800000048c92030000000000009000000000210800000000c91010000000006102000000000e10000000000000070000000006101
  | 7, 59 => 0x4010100000000000000000000002100000000008110000000000021030000000006101000000000a102000000010d10800000000000070000000000007000000000e106000000004010100000000000090000000000001000000001210200000000021050000000000008000000480620100000000021040000053480201000000010d1060000000006108000000010d100000000000000600000000000090000000000008000000010d1000000000002101000000290d2000000000040102000000000a107000000000e101
  | 7, 60 => 0x6101000000000a10600000000121020000000000008000000008110000000000021060000004806204000000000610200000000c9100000000000210200000000121080000000002101000000000a10100000000121010000000012100000000000000200000001011020000000000008000000000a10000000000121010000053480203000000001210000000000000090000000081100000000008110000000000021040000000080101000000000e1020000000002104000000480a2030000000002105000000010d104
  | 7, 61 => 0xa000000000610200000000841020000000006104000000480e20300000000021080000002802201000000480e2020000000012101000000000e10400000000000040000000002101000000000610300000000000070000000002106000000000a102000000000a10400000000021060000000000006000000000a1020000000002106000000000e10100000019012020000000000000000000380a203000000480a202000000000a101000000008110000000000c9100000000380a20200000000801020000000084104
  | 7, 62 => 0x90d20000000028062000000000081100000000480a202000000010d1000000004802200000000008110100000000021000000000002102000000010d107000000010d1000000000002101000000000000100000000021010000000101102000000380a2040000002806200000000000a10400000048022000000000084102000000010d104000000000a1020000002802202000000000a100000000480a204000000380a20100000038022000000000002104000000000210100000000021020000000081101000000010d100
  | 7, 63 => 0x38022040000000081100000000010d108000000000a10200000028062010000000000001000000010d10800000000000010000004806200000000380a20000000000c410500000000021020000000012106000000010d104000000000e10000000028022030000000002102000000000a107000000000210100000434c120400000000c91070000000000004000000280620400000000c5100000000000e10300000018c920300000028022040000004802202000000480e204000000010d10000000000000060000053480202
  | 7, 64 => 0x48022030000000006101000000000210000000000061020000000012101000000010d1080000000002106000000380a201000000008410100000038062040000000002101
  | 8, 0 => 0x80104000000000e1020000000006103000000000000700000000000070000000084102000000000610300000000000030000000084104000000000210200000000000070000000006100000000000000100000000000060000000000000000000001210100000000000060000000081101000000000000100000000000040000000000008000000000000000000000c9100000000000a104000000000a1020000000000003000000000000100000000c91000000000081102000000000000100000000121000000000000001
  | 8, 1 => 0x60000000000001000000000000600000000000020000000041100000000008510000000000c1104000000008010300000000021030000000000002000000010d1000000000041100000000000000400000000c910300000000000040000000081101000000000210300000000000050000000000008000000000000100000000c9103000000000a102000000000000100000001011030000000000006000000008010100000000000010000000000000000000000a100000000010d10400000000000060000000081102
  | 8, 2 => 0x800000000c110200000000000040000000109103000000000000100000000801020000000000000000000000a10200000000021000000000000000000000008010200000000021000000000000000000000000000700000000000000000000000001000000000210100000000801040000000000001000000000000400000001011030000000000000000000000000500000000401030000000000003000000008110100000000c910400000000401030000000000002000000000000600000000021020000000000004
  | 8, 3 => 0xa10100000000c51000000000000006000000000210200000000000060000000000006000000000a1010000000109102000000000000400000000000040000000084103000000000000400000000c910400000000000040000000000005000000000000000000000841030000000006100000000000000a000000010110200000000061000000000000007000000000a10100000000c110400000000000010000000002101000000000000800000000811020000000000008000000000000100000000000010000000000008
  | 8, 4 => 0xc1103000000004010200000000801030000000006100000000000000200000000000010000000000002000000000000400000000000010000000000006000000001210300000000000000000000000006000000000e10400000000801040000000000002000000000a1030000000000002000000000a10200000000c1101000000000a10400000000c9100000000010d10000000000121000000000000000000000000000200000000c910000000000000010000000012100000000000e10000000000000010000000000003
  | 8, 5 => 0x411000000000000000000000000a10300000000000070000000006101000000000000100000000000020000000101103000000000000400000000c11010000000000001000000000000100000000000070000000101103000000000000100000000000010000000081100000000000000800000000121010000000000008000000000000a0000000000008000000000a101000000000e10000000000000010000000084101000000000000100000000801030000000000008000000000610000000000000030000000000006
  | 8, 6 => 0xc91030000000002104000000000e10300000000021000000000000004000000010d100000000000a104000000000a10200000000121010000000000006000000000a101000000008410300000000000090000000002102000000000000200000000c1100000000000e10100000000000090000000002101000000000000100000000c91010000000006103000000000610400000000000080000000000001000000000000000000001091030000000000007000000000000a000000004110000000000000070000000109103
  | 8, 7 => 0x61000000000000001000000000000000000000401030000000000007000000000e100000000000610000000000000000000000040104000000000210000000000021010000000000000000000008510000000000000080000000000002000000000210400000000000080000000006100000000000000400000000c1102000000000000200000000000060000000081101000000000000600000000000070000000006101000000000e10400000000121020000000040101000000000210300000000021000000000000002
  | 8, 8 => 0x10d100000000000610200000000000070000000000006000000010d102000000001210200000000000070000000000000000000000000300000000841040000000012100000000008110000000000841010000000040101000000000a10200000000000040000000000001000000000000200000000021010000000000001000000000000000000000c1103000000000000800000000000040000000002100000000000000200000000811000000000040103000000000e1020000000002101000000000000100000000c9101
  | 8, 9 => 0x1210100000000841010000000000007000000000a102000000000000400000000c91020000000000006000000000000a000000001210400000000000000000000000006000000000000000000000021040000000002102000000000000400000000c910200000000000040000000002103000000010d10300000000000080000000000001000000000000400000000841030000000000001000000010d1000000000000001000000008410400000000000060000000000008000000000a10100000000c11020000000000006
  | 8, 10 => 0xa10100000000801030000000081100000000000e10000000000c110100000000801040000000000000000000010910300000000000060000000000003000000000e1030000000000008000000000610000000000061020000000081104000000010d10300000000411000000000000004000000000610000000000c1102000000000000000000000801010000000000001000000000a10100000000000000000000040102000000000000600000000000080000000002100000000001210200000000851000000000000001
  | 8, 11 => 0xc1100000000000000000000000c91040000000081101000000000000600000000061020000000040102000000000a1020000000000007000000004010100000000000010000000080101000000008110400000000000000000000084102000000010110300000000000040000000000001000000000000200000000c110400000000c11010000000000001000000010d1020000000040100000000000000900000000000040000000012104000000000210200000000c9102000000008110000000000000010000000000000
  | 8, 12 => 0x811040000000002100000000008510000000000000070000000002101000000000610100000000c910100000000000040000000002101000000000000400000000000060000000000001000000000000500000000000010000000002104000000000000700000000000020000000000000000000000210200000000c5100000000000000100000000c9102000000000000000000000c1101000000000000100000000c1102000000008110300000000000000000000000006000000000000000000000000040000000109103
  | 8, 13 => 0x10d103000000000a1030000000040100000000000000300000000000000000000006102000000000000000000000811030000000000001000000000000000000000000000000000000008000000000210100000000c91040000000000002000000000000000000000c9101000000000a1010000000000000000000000000200000000801040000000080102000000000a104000000000a10300000000021030000000000003000000008110200000000021000000000084102000000000000100000000851000000000040102
  | 8, 14 => 0xa10200000000841020000000000006000000000000a00000000000010000000000004000000000a1040000000081102000000010d1040000000000003000000000000600000000c1100000000008410200000000c9104000000000000800000001091020000000000004000000000210200000000c910200000000000020000000000008000000000a101000000004010100000000801010000000000000000000000a10200000000021020000000000004000000010d103000000000210400000000c11040000000101102
  | 8, 15 => 0x60000000080102000000000000500000000000010000000109102000000010d1040000000081103000000000e10100000000811030000000000009000000008110000000000841010000000101102000000000000200000000000070000000081100000000000a104000000000e100000000000000a0000000000006000000000e100000000000000000000000000000000000006100000000010910200000000401020000000006100000000000000000000000c5100000000000000000000000000070000000080102
  | 8, 16 => 0x60000000000003000000000a103000000000000300000000c11000000000000001000000010910200000000801010000000000000000000000e1010000000000001000000000e101000000000000600000000000070000000000002000000000a100000000000210300000000000000000000040100000000010110200000000c1101000000000000800000000021030000000000004000000000000000000000401000000000080101000000000e10300000000000010000000084102000000000a101
  | 8, 17 => 0x10000000000000000000000000a000000000000000000000c9103000000000000100000000000000000000006101000000000000000000000000000000000000001000000000000100000000801020000000101102000000000000600000000c51000000000000001000000000000400000000c51000000000002100000000000000100000000000020000000080103000000008510000000000000070000000002100000000000000400000000000020000000085100000000000a103000000000000900000000c1100
  | 8, 18 => 0x400000000000010000000000000000000001210400000000000020000000040101000000000000000000000000020000000000001000000000a100000000000000000000000000040000000040100000000000000100000000000010000000012101000000000000a000000000000800000000000010000000002101000000000000700000000c9101000000000e10200000000000060000000000004000000000000100000000000020000000002100000000000000600000000000010000000000001
  | 8, 19 => 0x40100000000000000a00000000c11010000000000009000000000a10300000000811010000000000004000000000000700000000000060000000084101000000000000100000000000040000000000002000000000e104000000000a1010000000000009000000000000100000000000090000000000006000000000a10400000000c910000000000c9103000000000000000000000c9100000000001210000000000000020000000000004000000000a1000000000000003000000010d10300000000000000000000101102
  | 8, 20 => 0xe104000000000a1000000000000004000000010d102000000000000200000000021020000000012104000000000e10100000000c1100000000000a1020000000041100000000000000200000000c11000000000002101000000000a104000000000000200000000c1104000000000e103000000000e1020000000000008000000000000400000000c110300000000000080000000081103000000008110000000000000010000000081104000000001210300000000401000000000000006000000000a1020000000000002
  | 8, 21 => 0xa1030000000002104000000000a104000000000000400000000000000000000002100000000000000600000000021010000000002104000000000e10100000000c91000000000006101000000000a104000000000a101000000001210000000000801010000000000006000000000210300000000c110200000000c51000000000000007000000000610400000000000060000000002104000000000000400000000c5100000000000a100000000001210200000000811010000000000000000000000000a0000000000006
  | 8, 22 => 0x10d1040000000000000000000000000100000000000060000000000002000000000000a0000000000007000000000610200000000811040000000081102000000000a1010000000000004000000004010100000000c9101000000000610400000000000010000000000001000000000610000000000021030000000040104000000010d10200000000c91030000000000001000000000610000000000000060000000000007000000000e1020000000002101000000000000800000000c910100000000021010000000000001
  | 8, 23 => 0x12101000000000000600000000000070000000084101000000004010200000000c1103000000004010400000000c1103000000008410400000000000020000000012103000000010d1020000000000007000000000210400000000021020000000012103000000010d10000000000000030000000000004000000000a103000000000210300000000401040000000002102000000000a10300000000c91020000000000001000000000210400000000411000000000000004000000000000800000000000020000000000006
  | 8, 24 => 0x21000000000000002
  | 9, 0 => 0x3000000000000300000000000020000000000004000000000000300000000000010000000000004000000000000100000000000000000000000000000000000000200000000000010000000000000000000000000000000000000010000000000002000000000000200000000000000000000000004000000000000200000000000010000000000000000000000000300000000000040000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61_2 roots_61_2 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_31_32 roots_31_32 8 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 6 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 7 => checkCutEntry dom_55_8 roots_55_8 7 s ws hint
  | 8 => checkCutEntry dom_59_4 roots_59_4 7 s ws hint
  | 9 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 10 => checkCutEntry dom_62_1 roots_62_1 6 s ws hint
  | 11 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 12 => checkCutEntry dom_53_10 roots_53_10 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53_10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split z6_64 z6_80))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 292 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 292 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split z7_256 z7_272) z7_288))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 135 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 135 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) z8_128)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 11]⟩], 16⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

theorem wit_sz : wit.size ≤ 11 := by decide

set_option maxRecDepth 40000 in
theorem wit_ev : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by decide +kernel

set_option maxRecDepth 40000 in
theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.L_meta_86001_aux

theorem PEqualNP.Outside.L_meta_86001 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4008214656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  exact ⟨PEqualNP.Outside.L_meta_86001_aux.wit, PEqualNP.Outside.L_meta_86001_aux.wit_mono, le_trans PEqualNP.Outside.L_meta_86001_aux.wit_sz (PEqualNP.Outside.L_meta_86001_aux.lower s hs), PEqualNP.Outside.L_meta_86001_aux.wit_ev⟩
