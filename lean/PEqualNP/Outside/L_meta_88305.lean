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

namespace PEqualNP.Outside.L_meta_88305_aux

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

def dom_31_32 : Nat := 0xffffffff00000000
def goal_31_32 : Nat := 0xeee8eac8eee8eac8eee8eac8eee8eac8eee8eac8eee8eac8eee8eac8eee8eac8
def roots_31_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee88aa88aa008800ee88aa88aa008800ee88aa88aa008800ee88aa88aa008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55_8 : Nat := 0xff00ff00ff00ff00
def goal_55_8 : Nat := 0xeeeeeaeaeaeae8e8eeeeeaeaeaeae8e8eeeeeaeaeaeae8e8eeeeeaeaeaeae8e8
def roots_55_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62_1 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_62_1 : Nat := 0xfffcffccfff0fcc0fffcffccfff0fcc0fffcffccfff0fcc0fffcffccfff0fcc0
def roots_62_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeae0e8c0eae0e8c0eae0e8c0eae0e8c0eae0e8c0eae0e8c0eae0e8c0eae0e8c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47_16 : Nat := 0xffff0000ffff0000
def goal_47_16 : Nat := 0xeee8eee8eae0eae0eee8eee8eae0eae0eee8eee8eae0eae0eee8eee8eae0eae0
def roots_47_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8c8c8e0e0c0c0e8e8c8c8e0e0c0c0e8e8c8c8e0e0c0c0e8e8c8c8e0e0c0c0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa0aa00aaa0a000aaa0aa00aaa0a000aaa0aa00aaa0a000aaa0aa00aaa0a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61_2 : Nat := 0xcccccccccccccccc
def goal_61_2 : Nat := 0xfffafafafaf0faf0fffafafafaf0faf0fffafafafaf0faf0fffafafafaf0faf0
def roots_61_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23_32 : Nat := 0xff00ff00000000
def goal_23_32 : Nat := 0xe8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8
def roots_23_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa88aa8888008800aa88aa8888008800aa88aa8888008800aa88aa8888008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45_18 : Nat := 0xcccc0000cccc0000
def goal_45_18 : Nat := 0xfffafffafaf0faf0fffafffafaf0faf0fffafffafaf0faf0fffafffafaf0faf0
def roots_45_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58_1 : Nat := 0xa0a0a0a0a0a0a0a
def goal_58_1 : Nat := 0xffccffccff00cc00ffccffccff00cc00ffccffccff00cc00ffccffccff00cc00
def roots_58_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15_48 : Nat := 0xffff000000000000
def goal_15_48 : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8
def roots_15_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeac8eac8e8c0e8c0eac8eac8e8c0e8c0eac8eac8e8c0e8c0eac8eac8e8c0e8c0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_39_16 : Nat := 0xff000000ff0000
def goal_39_16 : Nat := 0xe8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0
def roots_39_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_27_32 : Nat := 0xf0f0f0f00000000
def goal_27_32 : Nat := 0xee88aa88ee88aa88ee88aa88ee88aa88ee88aa88ee88aa88ee88aa88ee88aa88
def roots_27_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57_2 : Nat := 0xc0c0c0c0c0c0c0c
def goal_57_2 : Nat := 0xffaaaaaaaa00aa00ffaaaaaaaa00aa00ffaaaaaaaa00aa00ffaaaaaaaa00aa00
def roots_57_2 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60_1 : Nat := 0x2222222222222222
def goal_60_1 : Nat := 0xfff0ff00fff0f000fff0ff00fff0f000fff0ff00fff0f000fff0ff00fff0f000
def roots_60_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeee8eac8eae0e8c0eee8eac8eae0e8c0eee8eac8eae0e8c0eee8eac8eae0e8c0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31_32
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [35, 41, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [37525870159395, 40828784681766, 57385765381685, 61787955864378, 40828700010019, 46322064958249, 57334226889013, 54035692004917, 55186910684707, 61753596912442, 61788022973242, 61753664021306]
def xsM : List Nat := roots_31_32.map (· &&& dom_31_32)
def goalM : Nat := goal_31_32 &&& dom_31_32
def NN : Nat → Nat
  | 4 => 3
  | 5 => 28
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafd37c515f5ce3511933c25c
  | 5, 0 => 0xe3f30ce8dc1b0d52cd07a878cce3300ecbba9a76bac05386b10a609baecd9a488de7e228837263dc7dc2892577dc40c7764c6cf37523d75b636d008b608578e95fef68c05f5ce3515afe27274684411f3c2f10111d05c19c0eac844f0e094e0c0c70127509f3bf120467640c02a103ae
  | 6, 0 => 0xcbba9a76c6e47c5fa4918cb0a3321dd277186efb7523d75b6b1890e067e5bb3d608578e95f5ce351531e2a99527e04584fbea8483c415933358964b82f5e14ef273b926c1dcf2103059706fd
  | 7, 0 => 0x5f5ce351
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff00000000
  | 0, 1 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 2 => 0xff00aa0000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f000f00000000000
  | 0, 3 => 0xfff0fff000000000000000000000000000000000000000000000000000000000fff0ff0000000000000000000000000000000000000000000000000000000000fff0f0f000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ff00ff0000000000
  | 0, 4 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffc0c000000000000000000000000000000000000000000000000000000000ffff888800000000000000000000000000000000000000000000000000000000ffff000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x99d2c8481848b214091f2c84
  | 5, 0, 0 => 0x6122c401606122c458d848a215848b200565848b21606122c8580b20205606080c2581830b21616122c8581748b21606142c8591848b21606922c758182c409626122c85
  | 5, 0, 1 => 0x71848b21606123c558184840d522c804058122c805606132c8595844b216061234b581854b195848e2c8581e48b21607d02c85
  | 6, 0, 0 => 0x81f6122c8681848b20660206122c458184902c8681848b201601848b20050206122c8581a6122c8681848f2c868e06122c8681848b200681848b205681848b20369606122c8681848b24868185922c86
  | 6, 0, 1 => 0x2048b201581848b288681b6122c86
  | 7, 0, 0 => 0x206122c85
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
  | 0, 0 => 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe3f1c0000000000000000000000000000000000000000000000000000000003f1f1f30000000000000000000000000000000000000000000000000000000000cfcf0f00000000000000000000000000000000000000000000000000000000003fc0ff0000000000000000000000000000000000000000000000000000000000003fff
  | 0, 1 => 0xfceef00000000000000000000000000000000000000000000000000000000000fc000000000000000000000000000000000000000000000000000000000000001c0e300000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000e0e0c00000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0e3
  | 0, 2 => 0x3c000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000331f0f300000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033030f000000000000000000000000000000000000000000000000000000000033000000000000000000000000000000000000000000000000000000000000003003000
  | 0, 3 => 0x3f03ff00000000000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000003f030f00000000000000000000000000000000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000003ce3f0c0000000000000000000000000000000000000000000000000000000003c1ffe30000000000000000000000000000000000000000000000000000000003c1c0000000000000000000000000000000000000000000000000000000000003c03f00
  | 0, 4 => 0x3ffff000000000000000000000000000000000000000000000000000000000003fff0f00000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000003ffce0c0000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x141134200000000000000000000000000000000000000000000000000000000011090e000000000000000000000000000000000000000000000000000000000000242250000000000000000000000000000000000000000000000000000000002ac2c1800000000000000000000000000000000000000000000000000000000015191c20000000000000000000000000000000000000000000000000000000000cb4b07000000000000000000000000000000000000000000000000000000000036c0bd000000000000000000000000000000000000000000000000000000000000377f
  | 0, 1 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffc880000000000000000000000000000000000000000000000000000000000377f7ff000000000000000000000000000000000000000000000000000000000334b4f80000000000000000000000000000000000000000000000000000000002ae6e3d0000000000000000000000000000000000000000000000000000000002ae48000000000000000000000000000000000000000000000000000000000002242438000000000000000000000000000000000000000000000000000000000153d3e7
  | 0, 2 => 0x3c91b420000000000000000000000000000000000000000000000000000000003c90800000000000000000000000000000000000000000000000000000000000377f7ff000000000000000000000000000000000000000000000000000000000375b7fa000000000000000000000000000000000000000000000000000000000336f6fd000000000000000000000000000000000000000000000000000000000334b4f800000000000000000000000000000000000000000000000000000000033480800000000000000000000000000000000000000000000000000000000003003440
  | 0, 3 => 0x3fdbffa0000000000000000000000000000000000000000000000000000000003fdbfc20000000000000000000000000000000000000000000000000000000003fdbcf80000000000000000000000000000000000000000000000000000000003fd88800000000000000000000000000000000000000000000000000000000003ef7f7f0000000000000000000000000000000000000000000000000000000003dbffe70000000000000000000000000000000000000000000000000000000003dbc8800000000000000000000000000000000000000000000000000000000003c93f42
  | 0, 4 => 0x3ffffc20000000000000000000000000000000000000000000000000000000003fffcf80000000000000000000000000000000000000000000000000000000003fffcc00000000000000000000000000000000000000000000000000000000003ffeebd0000000000000000000000000000000000000000000000000000000003ffecb80000000000000000000000000000000000000000000000000000000003ffcaa50000000000000000000000000000000000000000000000000000000003ffc880
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 z6_16)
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

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (9, 41), (10, 11), (17, 25), (19, 27), (19, 51), (24, 25), (26, 27), (26, 58), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [3, 3, 9, 9, 9, 10, 17, 19, 19, 24, 26, 26, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [11, 35, 11, 25, 41, 11, 25, 27, 51, 25, 27, 58, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [9909045895947, 26427642226969, 36296922303267, 11008843850507, 28601029894923, 46219086403851, 9909313935627, 36322859489577, 61753192418106, 37396720257827, 55078713232186, 55087303166778, 26427642219289]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 4
  | 5 => 39
  | 6 => 24
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc382748136049d5a1864943514ec5499
  | 5, 0 => 0xf92935bdf3a9eb6bf3859761e0bdc63bcfa484d7cec2c468ce7e844cccdc9e5ec3827481c1228dd0ba0f5bffb9879e319bb9864593b906c5925f5c6880445aa77712a6b2674a875b61f3978d5d82690156065f3a54363a354ef32d694cac355d4599038c37f8ccf426f145cd26bc2b5e1f667e7f1ba5db2b1b891d4416a6bae61475eb730f49a64c0b8a9bfc0b59138306d5b4db061f7558026c8c29
  | 6, 0 => 0xe017dec6cd1774a2ccdc9e5ec3827481afe09bc3a4e07297a17346f2925f5c6887084d0275bef6de72783b7e6e9b733a6c35459f6b87e637652e56205a3c9a365878c3dd4cac355d4599038c418db97037f8ccf42a5942f414d4acce006bb7a1
  | 7, 0 => 0xc3827481
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080808080800000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0000000f00000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 0, 1 => 0xc0c0c0c0c000c000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c080c080c080c080000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a080a080a080a080000000000000000000000000000000000000000000000000a000a000a000a00
  | 0, 2 => 0xf000f000a000a000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f000a000f000a000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 3 => 0xf0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f00000a0a00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000f000f000f000f00
  | 0, 4 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a000000000000000000000000000000000000000000000000000000000f0f08080f0f0808
  | 0, 5 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x95e6102d4095e447402578c250095e3484
  | 5, 0, 0 => 0x95e61019657902c3595840b096589840a59645102d6565840b57984902d65798185595e5d02d6578b14359606102d65798409585e6102d6560b1425a5c6102d657983cb5
  | 5, 0, 1 => 0x9585102d6579840b5958406096540b0c257982c501656142c5595e6131d657982c55a1e5902d657d840b595e69021655102c8595e60d2d65614406595b6102d655102c35
  | 5, 0, 2 => 0x257d02c359de60e2d656102c1595840b116579540b595e4060d6575840b5
  | 6, 0, 0 => 0x95e71840b69e579840b696379840b695e6102c7695e61038b695e6102c269a579840b696279840b695e61030b602579840650257902c35a2579840b60256102c2595e6102c6695e6102c0695e61440b6
  | 6, 0, 1 => 0x95e6102c8695e6102c3602561440b502579840b595e69840b696479840b695e6102ca60257982c55
  | 7, 0, 0 => 0x2579840b5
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
  | 0, 0 => 0x1830000000000000000000000000000000000000000000000000000000000f3ce200000000000000000000000000000000000000000000000000000000000ccb25c00000000000000000000000000000000000000000000000000000000003ff1ff00000000000000000000000000000000000000000000000000000000003c71c3000000000000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000003803c0000000000000000000000000000000000000000000000000000000000000fff
  | 0, 1 => 0x334c2000000000000000000000000000000000000000000000000000000000003340000000000000000000000000000000000000000000000000000000000000030da30000000000000000000000000000000000000000000000000000000000030c2000000000000000000000000000000000000000000000000000000000000c31df00000000000000000000000000000000000000000000000000000000000c01c0000000000000000000000000000000000000000000000000000000000000019f000000000000000000000000000000000000000000000000000000000000001c
  | 0, 2 => 0xc3801c0000000000000000000000000000000000000000000000000000000000c380000000000000000000000000000000000000000000000000000000000000c00e1c0000000000000000000000000000000000000000000000000000000000c00e0000000000000000000000000000000000000000000000000000000000003f7dff00000000000000000000000000000000000000000000000000000000003f70000000000000000000000000000000000000000000000000000000000000030c3c0000000000000000000000000000000000000000000000000000000000334da3
  | 0, 3 => 0xfc7fc30000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000fc01c00000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000f00f800000000000000000000000000000000000000000000000000000000000cfbfff0000000000000000000000000000000000000000000000000000000000cc0fc00000000000000000000000000000000000000000000000000000000000c38e3c
  | 0, 4 => 0xfffda30000000000000000000000000000000000000000000000000000000000fff1df0000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ff8ffc0000000000000000000000000000000000000000000000000000000000ff4fe30000000000000000000000000000000000000000000000000000000000fc3fdf0000000000000000000000000000000000000000000000000000000000fc30000000000000000000000000000000000000000000000000000000000000fc0fc3
  | 0, 5 => 0xffffc00000000000000000000000000000000000000000000000000000000000fffe3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1555a70000000000000000000000000000000000000000000000000000000000a20800000000000000000000000000000000000000000000000000000000000048a258000000000000000000000000000000000000000000000000000000000015f1370000000000000000000000000000000000000000000000000000000000145102000000000000000000000000000000000000000000000000000000000001f037000000000000000000000000000000000000000000000000000000000001a03500000000000000000000000000000000000000000000000000000000000006ed
  | 0, 1 => 0xb75da70000000000000000000000000000000000000000000000000000000000b759020000000000000000000000000000000000000000000000000000000000b75da70000000000000000000000000000000000000000000000000000000000a30ca500000000000000000000000000000000000000000000000000000000005df7ff00000000000000000000000000000000000000000000000000000000005c07c800000000000000000000000000000000000000000000000000000000005df7ff000000000000000000000000000000000000000000000000000000000049a6fd
  | 0, 2 => 0xebaefd0000000000000000000000000000000000000000000000000000000000eba8100000000000000000000000000000000000000000000000000000000000ebaefd0000000000000000000000000000000000000000000000000000000000ea0ec80000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fff9120000000000000000000000000000000000000000000000000000000000ebaefd0000000000000000000000000000000000000000000000000000000000b75da7
  | 0, 3 => 0xfe5fca0000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000fe09000000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000ebaefd
  | 0, 4 => 0xfffdb70000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fff9120000000000000000000000000000000000000000000000000000000000ffaffd0000000000000000000000000000000000000000000000000000000000ff5fef0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fff9120000000000000000000000000000000000000000000000000000000000ff5fef
  | 0, 5 => 0xffffda0000000000000000000000000000000000000000000000000000000000ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_55_8
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [9, 9, 9, 9, 10, 10, 12, 12, 24, 26, 26, 26, 28, 28, 40, 42, 42, 42, 44, 44, 56, 56, 60, 60]
def r2sG : List Nat := [11, 13, 25, 41, 11, 14, 13, 14, 25, 27, 30, 58, 29, 30, 41, 43, 46, 58, 45, 46, 57, 58, 61, 62]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [11033973230859, 28626665474841, 13233232088589, 61753192418106, 28626427710731, 28690583718681, 28626665482521, 46218583083817, 61684473989946, 46291311204666, 48417871891213, 46219151674891, 13233501572621, 30825417411341, 13237241056014]
def xsM : List Nat := roots_55_8.map (· &&& dom_55_8)
def goalM : Nat := goal_55_8 &&& dom_55_8
def NN : Nat → Nat
  | 4 => 13
  | 5 => 47
  | 6 => 24
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc22d231eb745ea4ba49f9df392f57a93745c87456c5f21e66067d893518177a92c2d329d28e58b6224213d0f1e00eb290e482d2a
  | 5, 0 => 0xe4b84b41e022e807d179dc07cdf81260c9b32fd6c22d231eabeef5749f3c3e669ba3364b998249639678a3238ab0eb9d8679e55785dd434b81e4821d80de57037ef3d89f7a5e7565717cc41c60bc90d35e04de5458b9d345585c82c2518177a950bc6de649c3f6ed46fd8e053d64d06137252ae635dec3a9300a03b12f77a2782e1881892e0baf3127f195c01de717e01c38ca691a8ef0fd17f899e0170905c716610b281309f21d108a7e9d0d5f11680b6392aa09f205d705444531
  | 6, 0 => 0xc9b32fd6c22d231eb34ee5e6a5c90d3699b6023e964e51979224071e8b28a92c7ef3d89f7a5e75657771784875db05a76d93d5d36b383860686746ca5962781e49ab94343d53052735dec3a92b5ada05287f8e3c27f195c01689962c11f32cff
  | 7, 0 => 0xc22d231e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000000f000f00
  | 0, 1 => 0xe000e000e000e000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a000a000a000a000
  | 0, 2 => 0xf000ff00f000ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000ea00ea00ea00ea00
  | 0, 3 => 0xff00aa00ff000000000000000000000000000000000000000000000000000000ff00aa0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f800f800f800f800
  | 0, 4 => 0xff00ff00a000a000000000000000000000000000000000000000000000000000ff00ff0088008800000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fa00f000f000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00
  | 0, 5 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ff00ff00aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2575638a502c8ce190095d691402c75039008ce280402b8ce290095d614402c8ce2900a6338a402474e290095d6d0402d88e2900b232854
  | 5, 0, 0 => 0x95d386115d59338a596274e2965756386574e2840d6c75a38a596358a156a75634a595d6cb295d58e283595d60e296975638a595d64e296675638a596058e256c58e2825
  | 5, 0, 1 => 0x95f58e2965756285575638a055e75638a595d3ce296575648a575638a016d71638a502c8ce292b75638a558e28205658d538a5b1d38a115d58a1415b1d58e296575644a5
  | 5, 0, 2 => 0x257561855756386056c8d638a595d68e216574e284595d58e296775638a595d590396c7563865b2374e29655d638a595d5941d6574a1445b1d38b295d38a1015
  | 6, 0, 0 => 0x25756285501d58e281595d58e30a696175638a695d59438a695d58e285695d71638a695d58e288695d58e284695d58e287602c75638a595d59538a695d69638a6025756386595d58e2816a2575638a6
  | 6, 0, 1 => 0x2574e284502575638a595d6d638a696375638a695d58e2866b6575638a695d58e2ca695d58e2896
  | 7, 0, 0 => 0x2575638a5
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
  | 0, 0 => 0xfffff00000000000000000000000000000000000000000000000000000000000fc71cf000000000000000000000000000000000000000000000000000000000033cf3f000000000000000000000000000000000000000000000000000000000033c00000000000000000000000000000000000000000000000000000000000000fc0ff0000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000000f3f
  | 0, 1 => 0x38e3000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 2 => 0xcff0ff0000000000000000000000000000000000000000000000000000000000cc30c00000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000038e3f00000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000038e300000000000000000000000000000000000000000000000000000000000038e30000000000000000000000000000000000000000000000000000000000000000f
  | 0, 3 => 0xf03f000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f03f000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000cfbef00000000000000000000000000000000000000000000000000000000000cc30cf0000000000000000000000000000000000000000000000000000000000cc30c00000000000000000000000000000000000000000000000000000000000cc30c0
  | 0, 4 => 0xffc0000000000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000fc30c00000000000000000000000000000000000000000000000000000000000fc3fc00000000000000000000000000000000000000000000000000000000000fc30c00000000000000000000000000000000000000000000000000000000000f3bf300000000000000000000000000000000000000000000000000000000000f03f0f
  | 0, 5 => 0xffff000000000000000000000000000000000000000000000000000000000000fff0c00000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ffce300000000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000ffc00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x82110000000000000000000000000000000000000000000000000000000000ab2ca0000000000000000000000000000000000000000000000000000000000054514e000000000000000000000000000000000000000000000000000000000032cb1d000000000000000000000000000000000000000000000000000000000032c80800000000000000000000000000000000000000000000000000000000000dc0fb00000000000000000000000000000000000000000000000000000000000037f70000000000000000000000000000000000000000000000000000000000000315
  | 0, 1 => 0xcd34e20000000000000000000000000000000000000000000000000000000000abaeb10000000000000000000000000000000000000000000000000000000000ab88000000000000000000000000000000000000000000000000000000000000a22e0000000000000000000000000000000000000000000000000000000000008924a0000000000000000000000000000000000000000000000000000000000054d35f00000000000000000000000000000000000000000000000000000000005013040000000000000000000000000000000000000000000000000000000000441042
  | 0, 2 => 0xcdf4fb0000000000000000000000000000000000000000000000000000000000cd34e20000000000000000000000000000000000000000000000000000000000c034000000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffc8080000000000000000000000000000000000000000000000000000000000fbbfb50000000000000000000000000000000000000000000000000000000000efbef30000000000000000000000000000000000000000000000000000000000ddf7ff
  | 0, 3 => 0xf6ff0c0000000000000000000000000000000000000000000000000000000000f6c8080000000000000000000000000000000000000000000000000000000000f23f040000000000000000000000000000000000000000000000000000000000f208000000000000000000000000000000000000000000000000000000000000efbef30000000000000000000000000000000000000000000000000000000000ddf7ff0000000000000000000000000000000000000000000000000000000000dd37e60000000000000000000000000000000000000000000000000000000000cdb6f3
  | 0, 4 => 0xffd84a0000000000000000000000000000000000000000000000000000000000ffca190000000000000000000000000000000000000000000000000000000000ffc8080000000000000000000000000000000000000000000000000000000000fffcea0000000000000000000000000000000000000000000000000000000000ff3fe60000000000000000000000000000000000000000000000000000000000ff3ce20000000000000000000000000000000000000000000000000000000000fbbfb50000000000000000000000000000000000000000000000000000000000f6ff5f
  | 0, 5 => 0xffff0c0000000000000000000000000000000000000000000000000000000000fffcea0000000000000000000000000000000000000000000000000000000000fffc080000000000000000000000000000000000000000000000000000000000ffeeb90000000000000000000000000000000000000000000000000000000000ffeca80000000000000000000000000000000000000000000000000000000000ffdb5f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 46 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55_8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55_8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split (range_split z5_0 z5_16) z5_32)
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
  scr dom_55_8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55_8 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55_8 roots_55_8 goal_55_8 8 := by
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

theorem low_55_8 : Lower dom_55_8 roots_55_8 goal_55_8 8 := S_55_8.noCircuit

namespace S_62_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (9, 41), (17, 21), (17, 25), (19, 23), (19, 27), (19, 51), (33, 35), (33, 41), (37, 39), (37, 45), (37, 53), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 9, 9, 9, 9, 17, 17, 19, 19, 19, 33, 33, 37, 37, 37, 49, 49, 49]
def r2sG : List Nat := [7, 11, 35, 7, 13, 21, 11, 13, 25, 41, 21, 25, 23, 27, 51, 35, 41, 39, 45, 53, 51, 53, 57]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [9917130540813, 9908574291723, 18730437643545, 18713325145365, 36296922303267]
def xsM : List Nat := roots_62_1.map (· &&& dom_62_1)
def goalM : Nat := goal_62_1 &&& dom_62_1
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4ced5003
  | 5, 0 => 0x878921625dfb08a2534137d94ced50030e619fdd
  | 6, 0 => 0x4ced5003
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 0, 1 => 0xaaaaaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x865435
  | 5, 0, 0 => 0x875435864315865425865435654305
  | 6, 0, 0 => 0x865435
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
  | 0, 0 => 0x707c070000000000000000000000000000000000000000000000000000000000707c0000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000e0038000000000000000000000000000000000000000000000000000000000000700700000000000000000000000000000000000000000000000000000000007f8ff800000000000000000000000000000000000000000000000000000000007ffc3f0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7afd6f0000000000000000000000000000000000000000000000000000000000787d200000000000000000000000000000000000000000000000000000000000452bd200000000000000000000000000000000000000000000000000000000002e14b9000000000000000000000000000000000000000000000000000000000012f04f00000000000000000000000000000000000000000000000000000000006d0fb000000000000000000000000000000000000000000000000000000000003ad42d0000000000000000000000000000000000000000000000000000000000003dfb
  | 0, 1 => 0x7fc204
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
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
  scr dom_62_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62_1 roots_62_1 goal_62_1 7 := by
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

theorem low_62_1 : Lower dom_62_1 roots_62_1 goal_62_1 7 := S_62_1.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 21), (17, 25), (18, 22), (19, 23), (19, 27), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 9, 9, 9, 10, 10, 12, 12, 17, 17, 18, 19, 19, 20, 20, 24, 26, 26, 28, 28]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 21, 11, 13, 25, 11, 14, 13, 14, 21, 25, 22, 23, 27, 21, 22, 25, 27, 30, 29, 30]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [4406788295430, 9917130540557, 9908574291467, 22072005428757, 9917366342925, 11012447996678]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3f3241fd
  | 4, 0 => 0xac05225e2a3f73ac13ca62c2
  | 5, 0 => 0xfed79471c5159104be3fb924ac05225e8c616cec778bdbcc6d53695f5299e96d3a6b8d41
  | 6, 0 => 0xac05225e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000cccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa953
  | 4, 0, 0 => 0xcba8750a86540ba974
  | 5, 0, 0 => 0xba8765ba8705cba735cba875ca8715dba875ca8755cb8725cba845
  | 6, 0, 0 => 0xcba875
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
  | 0, 0 => 0x6c3f6000000000000000000000000000000000000000000000000000000000006c00000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000003f93c09000000000000000000000000000000000000000000000000000000000338f3f80000000000000000000000000000000000000000000000000000000000e7cf8700000000000000000000000000000000000000000000000000000000001fc07f0000000000000000000000000000000000000000000000000000000000003fff
  | 0, 1 => 0x3ffcc070000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e03f8000000000000000000000000000000000000000000000000000000000031830780000000000000000000000000000000000000000000000000000000000c7cc070000000000000000000000000000000000000000000000000000000000c70c07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16ed7f600000000000000000000000000000000000000000000000000000000016ec24000000000000000000000000000000000000000000000000000000000016497a40000000000000000000000000000000000000000000000000000000002912809000000000000000000000000000000000000000000000000000000000128d360000000000000000000000000000000000000000000000000000000000064868400000000000000000000000000000000000000000000000000000000001b405b0000000000000000000000000000000000000000000000000000000000003dbf
  | 0, 1 => 0x3ffeedf0000000000000000000000000000000000000000000000000000000003ffc2400000000000000000000000000000000000000000000000000000000003e4bfa400000000000000000000000000000000000000000000000000000000039b797b0000000000000000000000000000000000000000000000000000000003ffeedf0000000000000000000000000000000000000000000000000000000002d72c9f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47_16
def pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (18, 22), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [17, 17, 18, 19, 19, 19, 20, 20, 24, 26, 26, 26, 28, 28, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [21, 25, 22, 23, 27, 51, 21, 22, 25, 27, 30, 58, 29, 30, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [22063684851221, 22064089674521, 53962811315733, 28661159441177, 22072662365462, 55186371777843]
def xsM : List Nat := roots_47_16.map (· &&& dom_47_16)
def goalM : Nat := goal_47_16 &&& dom_47_16
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2688d7c
  | 4, 0 => 0x7dad8a6a73240d526ee37643
  | 5, 0 => 0xfeefc616eddd1af5d827a5f7d7c737eba534a52973240d521b7e40381a28733105dfb75b
  | 6, 0 => 0x73240d52
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000c0c00000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 0, 1 => 0xffff0000f0f00000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb753
  | 4, 0, 0 => 0xdb854ca98550a9754
  | 5, 0, 0 => 0xa98655a98505ca8525ca9845cb9855ca9855ca9535da9855c98515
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
  | 0, 0 => 0xe000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001c03b0000000000000000000000000000000000000000000000000000000003fe3fc40000000000000000000000000000000000000000000000000000000003f1f1c30000000000000000000000000000000000000000000000000000000000cfcf3f00000000000000000000000000000000000000000000000000000000003fc0ff0000000000000000000000000000000000000000000000000000000000003fff
  | 0, 1 => 0x3fff0c00000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003f03fc00000000000000000000000000000000000000000000000000000000003c03f0000000000000000000000000000000000000000000000000000000000033030c000000000000000000000000000000000000000000000000000000000000e0e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2ae6cac0000000000000000000000000000000000000000000000000000000002ae4820000000000000000000000000000000000000000000000000000000000153d37b0000000000000000000000000000000000000000000000000000000002ac2c8400000000000000000000000000000000000000000000000000000000015191430000000000000000000000000000000000000000000000000000000000cb4b32000000000000000000000000000000000000000000000000000000000036c0ed00000000000000000000000000000000000000000000000000000000000037df
  | 0, 1 => 0x3fffced0000000000000000000000000000000000000000000000000000000003ffc8200000000000000000000000000000000000000000000000000000000003fdbfdf0000000000000000000000000000000000000000000000000000000003c93f12000000000000000000000000000000000000000000000000000000000334b4cd0000000000000000000000000000000000000000000000000000000002ae6ebc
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47_16 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47_16 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47_16 == dom_47_16) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47_16 goalM u ys) : RunD dom_47_16 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47_16 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47_16 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47_16 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47_16 roots_47_16 goal_47_16 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47_16 goal_47_16 := by
    have h0 : isConstB dom_47_16 goal_47_16 = false := by decide +kernel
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

end S_47_16

theorem low_47_16 : Lower dom_47_16 roots_47_16 goal_47_16 7 := S_47_16.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 35), (4, 6), (5, 7), (5, 21), (17, 21), (18, 22), (19, 23), (19, 51), (20, 21), (20, 22), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 17, 18, 19, 19, 20, 20, 33, 34, 34, 36, 37, 37, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [6, 7, 35, 6, 7, 21, 21, 22, 23, 51, 21, 22, 35, 35, 38, 38, 39, 53, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [4407460828422, 21999646872838, 22063819720213, 37525466187299]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x47baa070
  | 5, 0 => 0x47baa070
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38c38000000000000000000000000000000000000000000000000000000000030638700000000000000000000000000000000000000000000000000000000000f1376
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff2040000000000000000000000000000000000000000000000000000000000fe0fe00000000000000000000000000000000000000000000000000000000000ebcdfb0000000000000000000000000000000000000000000000000000000000b5fb9f00000000000000000000000000000000000000000000000000000000005f3776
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (9, 41), (12, 13), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (33, 41), (37, 45), (37, 53), (40, 41), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [5, 5, 9, 9, 9, 12, 17, 17, 20, 24, 28, 33, 37, 37, 40, 44, 49, 49, 52, 56, 60]
def r2sG : List Nat := [13, 21, 13, 25, 41, 13, 21, 25, 21, 25, 29, 41, 45, 53, 41, 45, 53, 57, 53, 57, 61]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [9917366342925, 18730437643545]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x995298d1
  | 5, 0 => 0x995298d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222222222222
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
  | 0, 0 => 0x1ff80000000000000000000000000000000000000000000000000000000000001f07c0000000000000000000000000000000000000000000000000000000000018c63c000000000000000000000000000000000000000000000000000000000014b52300000000000000000000000000000000000000000000000000000000000338df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff81000000000000000000000000000000000000000000000000000000000001f27ca00000000000000000000000000000000000000000000000000000000001adebd000000000000000000000000000000000000000000000000000000000015b56700000000000000000000000000000000000000000000000000000000001fffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_61_2
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 35), (10, 11), (10, 14), (18, 22), (19, 23), (19, 27), (19, 51), (26, 27), (26, 30), (26, 58), (34, 35), (34, 38), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [2, 3, 3, 3, 10, 10, 18, 19, 19, 19, 26, 26, 26, 34, 34, 42, 42, 42, 50, 50, 50]
def r2sG : List Nat := [6, 7, 11, 35, 11, 14, 22, 23, 27, 51, 27, 30, 58, 35, 38, 43, 46, 58, 51, 54, 58]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [11008843850507, 28601029894923, 37396720257827]
def xsM : List Nat := roots_61_2.map (· &&& dom_61_2)
def goalM : Nat := goal_61_2 &&& dom_61_2
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf32b5140
  | 5, 0 => 0xf32b5140
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000008888888888888888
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
  | 0, 0 => 0x1fe00000000000000000000000000000000000000000000000000000000000001c1fc00000000000000000000000000000000000000000000000000000000000039c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff20800000000000000000000000000000000000000000000000000000000001e1fc00000000000000000000000000000000000000000000000000000000000139d3400000000000000000000000000000000000000000000000000000000000948e3000000000000000000000000000000000000000000000000000000000004a79e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61_2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61_2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
  scr dom_61_2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61_2 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61_2 roots_61_2 goal_61_2 6 := by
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

theorem low_61_2 : Lower dom_61_2 roots_61_2 goal_61_2 6 := S_61_2.noCircuit

namespace S_23_32
def pairsG : List (Nat × Nat) := [(33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [33, 34, 34, 36, 37, 37, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [35, 35, 38, 38, 39, 53, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39729273053990, 54022974547491]
def xsM : List Nat := roots_23_32.map (· &&& dom_23_32)
def goalM : Nat := goal_23_32 &&& dom_23_32
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaccce520
  | 4, 0 => 0xaccce520
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aa00aa00000000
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
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000030600000000000000000000000000000000000000000000000000000000000000f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe00000000000000000000000000000000000000000000000000000000000000ebc0000000000000000000000000000000000000000000000000000000000000b5f00000000000000000000000000000000000000000000000000000000000005f3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23_32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23_32 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23_32 == dom_23_32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23_32 goalM u ys) : RunD dom_23_32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23_32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23_32 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23_32 roots_23_32 goal_23_32 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23_32 goal_23_32 := by
    have h0 : isConstB dom_23_32 goal_23_32 = false := by decide +kernel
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

end S_23_32

theorem low_23_32 : Lower dom_23_32 roots_23_32 goal_23_32 5 := S_23_32.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 41), (10, 11), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 33, 33, 34, 40, 42]
def r2sG : List Nat := [11, 35, 11, 41, 11, 35, 41, 35, 41, 43]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [9909045895947]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12562096
  | 4, 0 => 0x12562096
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000a0a00000a0a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_45_18
def pairsG : List (Nat × Nat) := [(18, 22), (19, 23), (19, 27), (19, 51), (26, 27), (26, 30), (26, 58), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [18, 19, 19, 19, 26, 26, 26, 50, 50, 50]
def r2sG : List Nat := [22, 23, 27, 51, 27, 30, 58, 51, 54, 58]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [28669749375771]
def xsM : List Nat := roots_45_18.map (· &&& dom_45_18)
def goalM : Nat := goal_45_18 &&& dom_45_18
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc43df182
  | 4, 0 => 0xc43df182
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c0c00000c0c000000000000000000000000000000000000000000000000000008888000088880000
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
  | 0, 0 => 0x38000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c800000000000000000000000000000000000000000000000000000000000002740000000000000000000000000000000000000000000000000000000000000123000000000000000000000000000000000000000000000000000000000000009e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45_18 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45_18 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45_18 == dom_45_18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45_18 goalM u ys) : RunD dom_45_18 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45_18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_45_18 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45_18 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45_18 roots_45_18 goal_45_18 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45_18 goal_45_18 := by
    have h0 : isConstB dom_45_18 goal_45_18 = false := by decide +kernel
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

end S_45_18

theorem low_45_18 : Lower dom_45_18 roots_45_18 goal_45_18 5 := S_45_18.noCircuit

namespace S_58_1
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (9, 41), (17, 25), (19, 27), (19, 51), (33, 35), (33, 41), (49, 51), (49, 57)]
def r1sG : List Nat := [3, 3, 9, 9, 9, 17, 19, 19, 33, 33, 49, 49]
def r2sG : List Nat := [11, 35, 11, 25, 41, 25, 27, 51, 35, 41, 51, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36322591050537, 9909045500171]
def xsM : List Nat := roots_58_1.map (· &&& dom_58_1)
def goalM : Nat := goal_58_1 &&& dom_58_1
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01b32dc
  | 4, 0 => 0xe01b32dc
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000808080808080808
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
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000ce0000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf920000000000000000000000000000000000000000000000000000000000000ce80000000000000000000000000000000000000000000000000000000000000a7d00000000000000000000000000000000000000000000000000000000000005c7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58_1 == dom_58_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58_1 goalM u ys) : RunD dom_58_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58_1 roots_58_1 goal_58_1 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58_1 goal_58_1 := by
    have h0 : isConstB dom_58_1 goal_58_1 = false := by decide +kernel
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

end S_58_1

theorem low_58_1 : Lower dom_58_1 roots_58_1 goal_58_1 5 := S_58_1.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [4406788295430]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa8d115124b7f6b1d
  | 4, 0 => 0xa8d11512
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8d140d03
  | 4, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000030700000000000000000000000000000000000000000000000000000000000000f600000000000000000000000000000000000000000000000000000000000000c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40000000000000000000000000000000000000000000000000000000000000ebb0000000000000000000000000000000000000000000000000000000000000b5f00000000000000000000000000000000000000000000000000000000000005f600000000000000000000000000000000000000000000000000000000000005e4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_0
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_15_48
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55186910754099]
def xsM : List Nat := roots_15_48.map (· &&& dom_15_48)
def goalM : Nat := goal_15_48 &&& dom_15_48
def NN : Nat → Nat
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8a5bc14c44028f35
  | 4, 0 => 0x8a5bc14c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x68841083
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff60000000000000000000000000000000000000000000000000000000000000f240000000000000000000000000000000000000000000000000000000000000cd20000000000000000000000000000000000000000000000000000000000000ab9000000000000000000000000000000000000000000000000000000000000054f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15_48 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15_48 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15_48 == dom_15_48) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15_48 goalM u ys) : RunD dom_15_48 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15_48 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_0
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
  scr dom_15_48 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15_48 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15_48 roots_15_48 goal_15_48 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15_48 goal_15_48 := by
    have h0 : isConstB dom_15_48 goal_15_48 = false := by decide +kernel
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

end S_15_48

theorem low_15_48 : Lower dom_15_48 roots_15_48 goal_15_48 5 := S_15_48.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_39_16 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_39_16 : Lower dom_39_16 roots_39_16 goal_39_16 5 :=
  lower_iso isoMv_39_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32

def isoMv_27_32 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27_32 : Lower dom_27_32 roots_27_32 goal_27_32 5 :=
  lower_iso isoMv_27_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_57_2 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_57_2 : Lower dom_57_2 roots_57_2 goal_57_2 5 :=
  lower_iso isoMv_57_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32

def isoMv_60_1 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_60_1 : Lower dom_60_1 roots_60_1 goal_60_1 5 :=
  lower_iso isoMv_60_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58_1

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 35), (4, 6), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (17, 21), (17, 25), (18, 22), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 5, 9, 9, 9, 9, 10, 10, 12, 12, 17, 17, 18, 19, 19, 19, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [6, 7, 11, 35, 6, 7, 13, 21, 11, 13, 25, 41, 11, 14, 13, 14, 21, 25, 22, 23, 27, 51, 21, 22, 25, 27, 30, 58, 29, 30, 35, 41, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [9917130540813, 22012415846677, 18730437643545, 18713325145365, 22063684847125, 11012447996678, 4407460828422, 19809213551878, 37401399596294, 37470119073030, 9908574291467, 22012415845141, 11008843850507, 11033973163531, 28626665474841, 20912246818566, 40703457037062, 40703457692422, 37405694563590, 36322591050537, 20912349452565, 22072276949269, 61753125045818, 26427642226969, 40768538028309, 13233501570573, 13207176284934, 22063819720213, 13216457040653, 36296922303267, 28669749371659, 9917399893517, 30825417213453, 22072273864213, 37525331445283, 61788223904058, 4411755795718, 40764243052053, 54022435571235, 53962541827605, 37396720257827]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 5
  | 6 => 132
  | 7 => 507
  | 8 => 244
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe812f67cc05feb30bd8331018a3bc8e63294dd26
  | 6, 0 => 0x7b28099b77b0883b7744dfae77259cda76d8ef9575628073743d2db173fc3566734bd9946a8772f967aab8ca654b05bf61e64e8d614d42ef60bfdce05960c6225925466957530f6053c7b4484bbfbd304941462b45788c1f3fbe28e93d6a3aa23c90e5203b222c1b39270f8337809ff036bd7d7435c3f55a3248999f3099cb893095dc552e973eaf2bdbe56d29bb47072937eecd28cf661928abb43f2779c54f249d0b201d188b841cd4a8b61af0977e18f9649117bb35ff1739582816eb0e04152e636e14a16e65101091050d3f24990c176ef40bc176ff08f317a506e4336306165d760407793401af582a0162b12201241d94011138840026e37e00090601
  | 6, 1 => 0xf6671af1f575c6d4eca992adec09f2dfea742c98e85d85b9e580cb8ae131b184dd14f6ced98dd0c7d88ca20ed792b42fd4e034e8d2a0744dcc74602ccc69275acc64bb85cc1639eac9880156c8ed3a25c6f21d8dc3db19e1c013a7a9bedf2cdebc624cb9bb843030b95c3c2ab8e76ab4b72d7180b64c0e50b5a4fcd4ac7d335aaad5a17faa9fb6c0a989f5cfa5ab77aea35c9dd6a2cebd7fa1d961df9ff245ee9fce55ce9e499af29ddb9f0f9bf317ee9b04580f99e27cfe99aeb74594d2bf9d91d2873e90d496ca8fdacb3a8f7a66348e4d0a488c9dac058b4fa25b8b1537598a63c16d8779863785e097ab8250d0be81556ecc7efa30547d5745f97b37ae42
  | 6, 2 => 0xff6ffa63ff2b818cfe0907acfaf243d0
  | 7, 0 => 0x204fb0ae204a72201fd3c25f1f15ac8f1efe2b8f1c96ea491c193f401bc7d4b01bc210541b9d622f1ac819931a4dc7a419ba301a1980bc2918261f7817ddd95917c5c22e179c23cf1673385e16358c21160c7aef15d3b4e414e907ff144baa9113967e2f12bb8144127638531261995311bd50f4117804a4109410fb108bef570f115ba20e19c3470d7f85ab0d3dec4f0d3586890cba81470cb5970c0c7bcab90c687b0e0c232aad0bd5dce90bcc18bf0b985bbe0b80dabe0af197a60a7677f5091999780844bf8307ff7b8107f4e762064cb809057c0b7a04824cd4046088880442bd8602f1f859029f514b01b747fc016603570155178300d76e0200a28bea
  | 7, 1 => 0x3f78cd7a3f2afc363d62290f3d3e89f93d2c7c353cba78eb3c21f90f3c21b4153bcc8c933a4fc2063a348f8b39c6347938bbb1643812097437a858a7364691d83610a039357f73883579865d350ff6a134ecd7be34717ed0345ddff534426a9133cd017f33a95ef333511330330bca3f3252e2e032440aae31b7dc6e31959d4e306cb522301052cd2f67316b2e8a65942e450d9e2dd37e3b2dcb18752c009a592bf5c8d22b81626d2b811d732aad756929cdf5ee29af2b642989cbc029259dd72918b2d62713cf0026d622c326b73eba26ad11912648e3a82533899e2491fa552447fb332409402823f0c29e237aefb8232c6add22baad2d21eaa96f20f506ac
  | 7, 2 => 0x6332600f6330b2ce62d73fc861d0c2e5617d2067615bf9fd60d6575360afae3b601d48af60094bd85f5675315ef408b65ecd913b5d71535d5d464d8d5d0b15675cb746015c929b395b3bed485a7ee54859d5a23b593f58435925466957dd7a9356488c3a55a5888d54acafc4548f43ef5462936b545f13eb53f747b752a2b54152036f3851dc865551564c5850e2359450d8a92350173fb74feca1414fbdd0064f49dd644e5372144e3cd4e24d84259f4d5b0f8d4d11c68b4c16af5f4b50406a4b2472944adf762949cc486f49c3e2a949bb2fc3476a5be946de7594469949b545a7f5984449f595441caf3c43c1fcc94336825240e5429a40419ef2401a1c4f
  | 7, 3 => 0x85c3b149842cf7f28422cac983c7f1fb814d04b780d851b580b2da9b809286e3808b00fd7f6323277e704a887d327abc7cdf2fa47c60a6ce7be611d379a30aba797234ad78b0103577e0dac777b0fd7077abf41377a1c37776d07db476c6508b7677af7c75e005e5759d11627508aada74cf39e473d644c7739a998073764210730c5ff8727718da722a71d272286c4f71d8f93471b7c8f2719e52c170eea42e70a579f87037bb136ff70bd36f13e0ff6edb0ec36e7147e16dfc396c6d6074136c85f2fa6be5d2566bba04806b302ff16a8281de682a0095680f7993672edba1671066ce665c520e663dd1146625b9e965b3f9f765ac519f64d39d296433ac9f
  | 7, 4 => 0xa748d152a692d1eba5b66d6ea39ec2eea3105a4fa2a97873a16a86e7a15d9d05a1561606a12818cfa0c208bfa0bf578a9fc0bc2f9f7986cc9f5eff5f9f3c616f9ec0d7899da9d51f9d45ceeb9caba4cf9be41d5a9b5b3fbe9b353f739a6914bc99ef520099ed5e8799e5b62f997374ef996ad43e97a3eae79756cee9970d41689605da2495bff56c956ca7b19512475994fe5d2694e56e8494d417ce94302b6c939a8dab9329f8a291ed9b5990b57f648fa972eb8f5f73c98e92684e8de04c348d9c69668d94f5ad8d6705438d5eaaf98d1b84e68cc6a3578bb8582e8b6e900e8aad0e2a894ebb5e894c575888a82a54880118d887fc390c87b2ceb485f6241e
  | 7, 5 => 0xc7ac8334c7914283c73b6a4ac70b1e59c572eafec528ebdcc4f8da37c4d7a737c4cfc905c4b48854c4597455c42e642ac3651e39c233b062c22bf79cc20018d3c1f2c1fcc1e69464c1980f89c154e976c088640abf8cfbf6bf2dc342bf239619bebb555abe660ee3be4ba155bd323f75bd20e303bc5c3127bbf021b9bab9a1bdb7dce78eb7892a55b5f6eebfb5f36f3fb4c2adf4b413f1b2b370e1a9b1eb36f8b1bbd0a8b1522b5ab0de38b8b08e74bcb085e999b028f5a0b0244a97b01a1d6eaf7112d2af616e2baeef6ae1aedf1679ae82ff77ae2a8799ae1abeb8ade6658dad58a5d0abe9eccbab583dfdaa904610aa8b3282a9eed033a8e9f882a7853e24
  | 7, 6 => 0xe504ee61e3ecbae8e3cc7821e28853e8e26cad09e0f77e7be041dc16df942e03df1659addea3b72dddf8e307dd6521e7dc9f55a6dbcabd8fdb4f7d39db4f33a9da446b89d96edbf4d8aa8433d8811cb7d872797ad85746ffd84d19d6d803eed7d7e8ebedd7abb4fbd72da707d6f190e2d6adc8bdd689012bd612c66fd5bdba7cd5b38d53d5583fe0d4067395d405b4dbd30c22d4d2943644d28cefadd282ff82d282c284d215039fd1e7bd46d18b6727d1879d90d173caa4d04632e9cfd981f8cfb854c2cf94ce8dcf84fccdcf770a8ccbedcfe9cb5a385fcb20c46ecb099803ca2351cdc9997d21c934441dc91c5dc6c8399a9ac82cddd4c7d22c68c7b46166
  | 7, 7 => 0xfff37a59ffcf0a7cff9fd7dbff3e3073ff231777fe88ed5bfdfab3d3fd16c02afd1287fffc465d48fc17630bfbccf7fafb83ad54fb2b821dfb07d043fad9fd75fa510104fa0234daf9b835b8f8f03dcbf8eb2a3df87e7dd9f766edbbf641e9b1f5c486c0f318916ef2bca34ff281cb5ff219ff2bf1febaa9f1510a14f0e272b8efff3dc9ef676cb2ef4ab59fef444dcfef04ed08eebe29a5ec0419a9ebefca4bebca1e5deba5c6a6eb7dc701eb121e74ead62371e9e0e609e9bbe516e94b1ad5e8ba254ae8a52d7ee849f352e7c700b7e6fd8a69e6ebf6a2e61c8455e60a407ee56d3923e55c4d4fe52d0e51
  | 8, 0 => 0x45f6b58444cd758b434ac032425327d7405c8f3d3c38e0113c21f90f3a861c993899ed18387c2216372fb92d35f0ac8c359f67e7358e7c13342cdee933d93c6b32ba82ac315024ba3129ad3f2f1362052cb7e2692c9946a22b81626d28a4a83e2882e2b226beaf6f26bb2fef265363bb258a6ea424cb7b292438a259233e51982219ec0a21a5f96820292edb1fb72b911e739d441c1ffead1b78d4bc1b70b1901b52f332196672e1183e8305175a929b16a61199131bfefa12b8884a123247971187183a1004221f0fc22fb60f8898390e7e15130e7dd0190cabde0a0c90ab8f0c867e660c22507d06cd9ad406291d8305c61dd605ad2f3403f1b95200273479
  | 8, 1 => 0x88edfe0d88ede028869b75948492c7cd838341f4833df903828511a48276397281bd8a2f804281917e05acff7dfd47397d7d57bc7d303bbe7cea112d7c0721267b4614867ac854af79e15a2878bca81273b9b90973b2320a73a1eeb7721cd83370675391705b5d9f7005f1236eba99336c4b6e046bcf90f36b89f08a6a7ff66869b2eaed6709aa61668c47706449b75d6379a67661aa3368602f2d625fbac6fd5ca9ea895c9fbd605b0171135aa8a6b959e9c31b596cee2e567ee6cd56240dff54b47b9853b7a8b553346db952acbe7d51bf3f2b51099cc6505beeb3500139404e2ce2974d17706a4c173de94bff26be4b0c2c394a0d197449226c8f48b0ac9d
  | 8, 2 => 0xc7d3f23bc7466283c4eae2e7c33e8ebcc278c27bc1c5a5bec1a069d3c150c440bef1afedbe4be64fbddd5bacbc18011abbec3344bba736d9b9782853b8665c82b85c2f59b7610a65b511b645b4e46fecb37ef559b0e1dcffaf01b67aae064aa9adab993dace974c5aab1140caaa935daaa8df529aa07d0ffa909e4c1a8d9852aa80fa957a661d0dfa5d7b751a4dede88a494c22fa4711fa3a302d5f5a2359dfca141bf77a02ef21b9db654639c48de239a95b69e99ed5e879710a458950fbbe39502be1694b8834e944ede009442b06893f42b8d917fb21d9117715e9037c66b9011f5828f7fd14d8d5eaaf98d3d413a8b8fda438a8bfac78a81f0ca8a18c288
  | 8, 3 => 0xff939cefff5a28fefe5cb65dfc3650befbe5e7c4fb74cedafac274d4f96feb04f9323ec7f9092d95f762f14af6655c2cf34c8d5af171c893f15a4793f109fd47f0f10dbeeef3064deeae7dabee1e2c58ec164c1eebc28ee5ea39f55de878be20e73f702ce6a7c695e5179d48e4625a30e3d420a8e2f02cffe21fca1de0d27efae088d44ddfdba1afdf91a28ddec9aaa0dec49712de2834c3dd4db3aada8fa153d7d8277ed4fb6d4fd3fa20bfd17f337bd0e5095fd0317033cf9551ebcf6ea403cea2794ccdd2d617cb46a5f8c876c3be
  | 9, 0 => 0xf2854adfdee29a6ad1efb8f3bad4da24b6be7634b47be621a6563cc3a1f16def8ab84b5d876dd2497f4590c97cea112d76f0de33705b5d9f5fbac6fd5cde0cce55df5df85059633d4f8c57c242b779a334064f6c2efbd9641e7359ed1b78d4bc1729918f0e7e151305169eb0
  | 10, 0 => 0x42b779a3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303000000000000000000000000000000000000000000000000010101010f0f0f0f00000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000000f000f0f0f0f0f0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000000077770000777700000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000070f070f070f070f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000050f050f050f050f000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030f0f0f0f
  | 0, 2 => 0x33ff33ff33ff33ff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000111111111f1f1f1f
  | 0, 3 => 0x8888888888888888000000000000000000000000000000000000000000000000880088008800880000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000575757575757575700000000000000000000000000000000000000000000000055ff55ff55ff55ff00000000000000000000000000000000000000000000000055557777555577770000000000000000000000000000000000000000000000005555555555555555
  | 0, 4 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000aaa0aaa0a0a0a0a0000000000000000000000000000000000000000000000000aa888888aa888888000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000a8a0a8a0a8a0a8a00000000000000000000000000000000000000000000000008888ffff8888ffff
  | 0, 5 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bb00bb00bb00bb00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 0, 6 => 0xeeaacc00eeaacc00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 0, 7 => 0xeeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceeccaa00aa00000000000000000000000000000000000000000000000000eecceecc00000000
  | 0, 8 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 0, 9 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000faf0faf0faf0faf0
  | 0, 10 => 0xfefefefef0f0f0f0000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef00000fef00000000000000000000000000000000000000000000000000000fdfdfdfdfdfdfdfd000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0
  | 0, 11 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff005500ff005500000000000000000000000000000000000000000000000000ff003300ff003300000000000000000000000000000000000000000000000000ff000000ff000000
  | 0, 12 => 0xfff0fcf0fff0fcf0000000000000000000000000000000000000000000000000fff0faf0fff0faf0000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ff888888ff888888000000000000000000000000000000000000000000000000ff55ff5555555555000000000000000000000000000000000000000000000000ff555555ff555555
  | 0, 13 => 0xffffaaaa00000000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff555555555555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0
  | 0, 14 => 0xffffffff00000000000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaf0f0a0a0
  | 0, 15 => 0xfffffffff0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x78d57e09c5ef7e09c04bdf55f383d7c6ebf1a02f7d504e045
  | 6, 0, 0 => 0xeeeda2b1e11b55b82acb006f1aa0982c11b75f68ac7806d55e0b45611bc416cd15826bf04c160401bbc1807c2026d57cc161e01bbea807c7846efaa0c03a11bb6a82d15846d56da2b1e01bbeb82aca046efba0ab2c11bc6acb7da186
  | 6, 0, 1 => 0xdfaa0ab2c11bc6a8300f846efaafc8688dbc71bf053966efbafb4303dafc282acb026ef05dab2c11afc1807c1006d57e01f1e01b7ea68ac7846efa9a2b1c11b86a82d15846f1aafb4562dbbeabed158d6f1ba0b45611bbf382c0c046
  | 6, 0, 2 => 0xef7e0982c09afab2c3c1006f1bafc16861bc73cb7da2b6bf05dab2c01b54282d9a2b6f105db45611b55f68ac7006efaa0ad2411bc6a8cd15846d50a0b43011b9df82c0c006eeacb0f0809afbb68ac7806d505fb45611afbd68ac7826
  | 6, 0, 3 => 0xd504c160801bc6abf19a186f1aafb45631b55f82d1590682d9a2b0401bbeebf00f8f6efc60a72c11b53668ac7806ef7cc161e09a0b430101006d4d0c0f0801bbf360ac7846f1ab2df5659bc4156582026efc5a271e11b55f82d15866
  | 6, 0, 4 => 0xef7e01f1e09bbea82acb116f1ce0b05611bbdf8300e826ef7e0c0407dbbeabf00e8f6f1c60b44e11bbeebeacb0f68505a2b0809b5416cacb006e77d82b1e01b74168ac2006e37da271e01bbeab6acb0f6efa9a2b223dbc6abf21a186
  | 6, 0, 5 => 0x82eda2b0801bbdf68ac7026f1aadc15659a0bd68ac202601df55f8271753d68ac7846efcefb0303dbc6ebf0601f6edaafc15659bbee82d0c046f17e0982c09bbd582d9a2b6d50a0ab2c11afd782d15826d50601f0801b8df829cb006
  | 6, 0, 6 => 0x82acb040401bbeabf35a266d4acb0f0801bc5f8cd15826bf0a0b43009bc6abf1a01f6bf05fb45609b75f82d0c006f17e0c03e09b7eabeacb0f6e1aafc156599a2b1e101006f1aafc18075b5417aacb046f1bafc15659bc6ebf19a2b6
  | 6, 0, 7 => 0xe305a270801afb4303c1006efb9a2b1e11bbea82acb056efba0c03e11bbc130582026efa8c161e11bbb668ac7826f1aafc85659bc6abf195966efa9a2b1e15b55f8504c166eed0c0f0809b55b8505a2b6f17e4345609bc73bf058186
  | 6, 0, 8 => 0xf105a180809bbf1be9cb0f6efbafc68301b9c160ac2006
  | 7, 0, 0 => 0x3bb4563c202601df55f6cd158f701df564bf05a18701e354180d1584701aafd882d0c00701defc166acb02701aafc16ad0c00701df569bed0c0f701defc16860b02700037ea82d1584601df55f66acb0f701df9e9bf05a18701df55f6860b0f701dfaea82d0c047017e0c068ac10070003c73bf0582b6
  | 7, 0, 1 => 0x3beebf05a18601df55fa505a18701df6eabf04c16701df55082d1584701df9ea82acb04701df560bf05a2b701df74168acf84701df55f82d1599701df54160acb04701df55f8260b1570003beabf15a2b6000355f8505596601df55f68acd0f701df55f68ad40f701df55f8904c167000355f8300f806
  | 7, 0, 2 => 0x1defc168bcc027efaafc178d15a480002fc17ad1582601e2fc168ad202701defde68ac782701df54168ccc04701df55f68bcc0f701e38eabf055967000355f7ad158f601df5415658202701df54168ac904701aafc282d1598701df541689cc04701aafc180acb00701df55f82a8c16701df55fb8d158f7
  | 7, 0, 3 => 0x1df5345660784701df75f8d05a2b701aafb4563c100701df55f82acd16701df55f82ad41670003bc15658202601aafc168ad180701df55f82e9a18701df55f82d959670002fc176d1580601df5ea82acb04701cf55f68ac78070003bea5658784601aafb460ac780701df5416ad1584701df569bf04c167
  | 7, 0, 4 => 0x1e355f82ad3967000355f82f5596601e355f82ad216701df55e68ad20f701df55fbcacb0f701df534567c784701df96abf05a18701e36eabf05a18701e39ea82d1584701df55fb905596701df54168ace84701e354168c1584701de0b45660202701df55fb505a18701d755f82d0c00701defcc82d15827
  | 7, 0, 5 => 0x1df55682d9a2b701aafc16890c00701df54382d1584701defc482d1582701df55f82dda2b701aafd082d1580701cf55f82acb00701df55f9505596701e355f82d0c1670003bdf82d0c02601de9c168ac202701df55f82d15a6701e354168ac20270002fb4563c100601defde82acb02701de0b4567c2027
  | 7, 0, 6 => 0x1e355f82d15a8701df562bf05a2b701df55f68c0c0f701df54178d1584701df55f82f159f701dfa6abf05596701defc168b958270003c6acb7da2b601df5415660b0470003c4168ac202601aafc15658100701aafc168ac900701aafc1689cc00701aafcf82d1580701df6dfb105a18701df55f99055967
  | 7, 0, 7 => 0x1e355f82d1798701df55f8905596701c755f8505a2b701df5415aacb0470002fc15658100601defc682d158270003beabf04c16601df55382acb04701df55f68607827000355f5658780601df55e82ad216701df541567cb04701aafc16ad1580701df55f82d1198701df55f8d0601f701df9eabed0c0f7
  | 7, 0, 8 => 0x3bf382c1584601e354168acc04701df55fa105a18701df9eabf04c167017e0b4567c100701df55fa905a18701aafb4567c78070003bf182d138460003bdf686078260003c6a82acb04601aa6c168ac2007017e0b45660100701defd882d15a8701aafb45660780701defc882d1582701df54156589047
  | 7, 0, 9 => 0x1cefd882d1580701dfadf82ad39670003beab6d158f601df55f9105596701e354168acf84701df9e9bed158f701aafc282d15a4701defcd82acb02701df55f8260b02701defb456a8782701df55f9f05a18700035416860200601df55f8d0559670003bea82e97ab6017e9c168ac100701df8ea68ac7847
  | 7, 0, 10 => 0x1aafd382acb00701df55f82d158370003beebf0601f601aa0b45658200700035416cd1580601df55f9705a2b70003bdf8260b02601ab2df82d158070003beabe60b0f601aafc178d1580701aafd868ac780701aafc170d15a4701aafc15660b00701df55f82ad496701df55fbb05596701defb456587827
  | 7, 0, 11 => 0x1dfaea82acb0470003bea82d1591601df55f687cc0f701defc156a8b02701df55f9d05596701df66abf05a18701e39eabf05a18701aafc15658900701df534569c784701e355f82d1818701defd282d1582701df55f56a8b0f701df8ea82acb0470003beebed158f601df568bf05a18701df54382acb047
  | 7, 0, 12 => 0x1df54482d0c04701c755f68ac780700039df82c1580601defc068ac782701df55f68c558f701aafd882acb00701defd382d0c02700038df82d1380601de0b466ac202701e355f82d0c02701df569beacb0f701defb45eac782701defc1687cc02701df561bf05a1870003beab705596601df53466ac7847
  | 7, 0, 13 => 0x1aa0c068ac20070003beabf0601d60003b6abf05a2b601df54168a8c0470003bebbf05594601defc16ad0c02701df55f82f1a1870003beebf05596601df55fb0d0c0f70003c5f82d0c02601df55fa505596701df6ea82d0c04701df55f6ad0c0f701defc168acf81701df9dfb105a187000354282d15846
  | 7, 0, 14 => 0x1df56982d0c04701df55fa704c16701df55f82d1589701df54166acb0470003bdf8300f82601ab1df82d1580701df5345ead20f701df55f5eacb0f701df5416860b04701e38ea82d1584701df55f82d1223701df55f82d15a170003beabf00f8f601df565bf05a18701df541569cb04701df55f82e5a2b7
  | 7, 0, 15 => 0x1df56982d9a2b701df55882d1218701df55fb104c16701d755f82acb007017e0b4569010070003c6abf04c16601aafb4569c780701df54168ad404701df55fb305596701c755f82acb00701aafb45690780701e2fc168acb027000355faf05a2b601df55f82d15a270003c6ab705a2b601defc15eacb027
  | 7, 1, 0 => 0x3beabed158e601df54a82d1584701e355f82d0f9870003bdf82acb02601aafc482d0c00701df55f82d158b7000386abf05a2b601df54168c9584701e354168ad384701defc168ad182701df566b705a2b700035417ad158460003c6ebf05a2b601df55fa731a2b70003bf3bf0581860003bdf76d158f6
  | 7, 1, 1 => 0x1dfa6a82d1584701e2fc180d1582701df55fb6d158f701e355f82d18ab701df54180d0f84701aa0b45610100701df566bf05a2b701aafc1569cb00701df563bf05a18701df54c82d1584701aafc15690b00701e2fc168bd582701b755f82d0c00701cf54168ac200701aa0b460ac200700037eabed158f6
  | 7, 1, 2 => 0x20b45610100601df55f5658782701defc16890c02701df55f689cc0f70003534563c200601df568bf35a2b701e355fb105a18701df55f6890c0f701df55f82ad196701defc168acf82701df561bf05a2b70003bdf82ed596601e355f82d5a18701df75f68acf8f701df55f60acb0f701aafc16860b007
  | 7, 1, 3 => 0x1df55fa721a2b701df54168b9584701df5eabeacb0f701defc168ccc027000355f82fda2b601df55fb10601f701df54168ac384700037eabf05596601e355f82bd596701aafc168ad400701df55f68ccc0f701df54482d1584701dfaeabf04c16701defcf82d158270003c6abf0601f601df5417cd15847
  | 7, 1, 4 => 0x3c6abf21a2b600035415658200601df54682d1584701df55f68ace8f701df45f82d1582701aafca82d1580701defb45660782701df55f8290c1670003beabf0569260003c6abf19a2b601df9ea82d0c04701aafc168bcc00701df54168c0c047000355f8505a18601df55fb70559670003bdf56587826
  | 7, 1, 5 => 0x3bea6860784601df55f82d0c13701aa0b45660200701df54168ad484701df5415658a04701defb4567c782701dfac168ad384701df565bf35a2b701defc168ace82701de6c168ac202701df5416860202701defc168ad01f70003c5f82eda2b601df55f829cc16701df54f82d15a4701df55f9f055967
  | 7, 1, 6 => 0x1df54d82acb04701e355f82c1596701defc15660b02701aafc482d1580701df53456a8784701df9e5bf05a2b701df56882d15a4701df568bf05596701df55f5660b0f70003bea82d1585601aa9c168ac200701defc382d1582701df55f82d1418701df9dfb0d158f701aa0b4567c20070003bc168602026
  | 7, 1, 7 => 0x1defde82d0c02701defc1567cb02701e355f82d139870003bc16cd1582601df6e9bf05a18701df9e982d1584701e355f82d1218701df5345658784701df55fbcd0c0f701df55f567cb0f701df55f8b05a2b70003bea6cd158f601de0b456a8202701e375f82d159f701df55fb905a18701aafc168ac3807
  | 7, 1, 8 => 0x1df55f9905a18701df5415658a84701aafc682d1580701aafc28301a2b701cf55f82d0c0070003bea8260b04601aafc168c0c00701defc15aacb02701df55f9505a18701df567bf05a2b701aafc15658980701df55fad05a2b701e355f82acb02701df55f5aacb0f701df56968ac784701de0b456582027
  | 7, 1, 9 => 0x1df565bf05596701aafc15658a00701d6fc168ad380701df54156a8b04701aafc882d1580701dfa6abf05a18701df55868ad20f70003bee82d1584601df55fb0acb0f70003c5f82acb026017e6c168ac100701df55282d158470003bf1bed138f601aafc16860100701e35eabf05596701df9dfb1055967
  | 7, 1, 10 => 0x1df55382d0c04701e355f82d159d701e2fc168acc02701df560bf05a187000355f6860780601df55e82d1218701df55fbd04c16701df55f68acf0f701df541687cc0470003bea82d9596601df55f82d158a701df4df82d15a8701df55f8f05596701aafc168ad48070003bf3bec158f601df56582d15a47
  | 7, 1, 11 => 0x3bf1bf05396601df5416ad0c04701df55f82d159b701aafcd82acb0070003c6a82d0c04601c754168ac200701de0c068ac202701df54168c5584701df55f82e959f701e2fc168acf82701df55f82d0c07701df54068ac784701df55f68acb8f701df55f82f9a18701df56982acb0470002fc168601006
  | 7, 1, 12 => 0x1df55f82d158c701defc382acb0270003bea8300f84601df8eabeacb0f701e355f82acc16701df55f82d1588701df96a82d15847017e0b45658100701df55f82b15967000355b82d1580601e39dfb105a2b701e355f8cd159f701df55882ad216701aafb45658780701d754168ac200701df55f8260b137
  | 7, 1, 13 => 0x1df55f82d1498701df55fbb05a18701defb466ac782701df55f8260b14701df54180acb04701dfadf82d1398701e354168acb04701df55f8905ab4701e355f82acf96701df55f9105a1870003c6a82d9a2b601df55f9305a2b7000355f8260b00601cf55f8505a2b701defb45690782701df55f8d05a187
  | 7, 1, 14 => 0x17e0b45eac100701df54168ad18470002fc282d158260003bc176d1584601aafd382d0c00701defc482d0c02701df6eabed0c0f701df9ea68ac784701aafb45eac780701df53460ac784701aafc1687cc00701df55f82d15a5701df9c168c1584701aa0b4569c2007000375f82d1580601e355f82b55967
  | 7, 1, 15 => 0x1defc168a8c02701aafc174d1580701df55f9d05a18701df534563c202701defc15690b02701df55f569cb0f701aafc068ac780701df55f68a8c0f701e355fb105596701df55f5690b0f70003c71bf05a276
  | 8, 0, 0 => 0x1df55f8905a2b701df55f82f9a2b7efab4df8301a2b80002fc168ac10060003beabf05a18601df55382d15847000355f68ac780601df55e82d15a4701df55fbd05596701df54168acf84701dfa6abf05a2b701df54168acc04701df55f8301a1f701aafc168ac100701df55f9905a2b701cf55f82d15807
  | 8, 0, 1 => 0x1defcd82d1582701df55f82d0c027000355f82acb00601df55f8d05a2b7efd755f82d19ab801df9eabf05a18701df55f82d15967efaafdea705a2b801df55f82d1818701df55f82acb137efaafcd82d1582801df55f82d172b70003c6a82d15846efaafde82d15988efcf55f9b05a2b801df55f82d15877
  | 8, 0, 2 => 0x1df55f9b05596701df55f68ad50f701df8ea82d1584701aafd382d1580701aafc168acf807efaafc168cd5a480003bdf82d0c0260003beabed0c0f6efaafc168ad3a4801aafc168acc00701df55f82d15a9701df55fbb05a2b701df55f82acb147efcf55f82d15aa801dfadf82d15a7701df55f9105a2b7
  | 8, 0, 3 => 0x1df54168ad384701df55f82ad51670003beebf05a2b601df55fa505a2b701df55f82acb15701df564bf05a2b70003beabf04c16601aafd882d1580701df569bed158f701defc168acb0270003beab705a2b601df9e9bf05a2b701df55f68acb0f701dfaea82d1584701defc168ad502701df55f9d05a2b7
  | 8, 0, 4 => 0x1df55f82d5a187efaafd382d15aa80003c6abf05a186efab4df82d1598801c755f82d1580701defc180d1582701df55f82d18ab701df55f82e9a2b701df55f80d158f7efaafd89b05a2b801df569bf05596701defc168bd582701df55fa705a18701df54168cd584701df55f68bd58f701df55f82d0f987
  | 8, 0, 5 => 0x1df55f68c158f701df9df82d182b701aafc168ad380701aafc168ad2007efaafd882d1596801df55f8301596701e355f82d159670003bdf82d1582601df54168bd5a4701df55f82bd5967efab4dfa705a2b80003beabf0601f6efaafc682d159f801df96abf05a2b701df55fb105a18701d755f82d15807
  | 8, 0, 6 => 0x1df55fb705a2b7efd755f82d15aa80003bdf68ac782601e355f8301a2b700037eabf05a2b601e355f82d17ab7efbb55f82d159f801dfaeabf05a187efaafd39d05a2b80003beabf05596601df55f68ac7827efaafcf82d17ab801df55f82d15a370003bdf82eda2b6efaafd382d17ab801df9eabed158f7
  | 8, 0, 7 => 0xefaafc168ad524801df55f82d5a2b701df55f82d19987efcf55f82d1598801df55f82acb02701df55f82d1592701df55f82d1398701df55f9f05a2b7000354168ac200601df55f82d1218701df55fa105a2b701df9eabf05596701df75f82d159f701df55f82c1596701df55f82d159f7efaafd88301a2b8
  | 8, 0, 8 => 0xefaafc882d15a4801df55f82d159d701df54d82d1584701e355f82d182b701defc168acc02701df568bf05a2b701df55f68acc0f7efab4df82d15a48efaafc168acf828efaafc168ad39680003bdf82acb026efaafc168ad216801df5eabf055967efcf55f82d159f80003beabeacb0f6efaafc168acc028
  | 8, 0, 9 => 0x1df565bf05a2b701df54168ad504701df55f82f1a2b701df55fb0d158f701df55f82acc1670003c5f82d15826efaafc168bd5a7801df9dfb105a2b7efaafde9b05a2b801df55f8705a2b70003bea82d0c04601defd382d1582701e355f82d1582701defc168acf82701df55f68acf8f701e39eabf05a2b7
  | 8, 0, 10 => 0x1df55fb10559670003bf1bf05a2760003c6abf05596601aafcd82d15807efaafd382d1598801df55f82acb127efaafd3a305a2b801df55f82b5596701df56982d1584701df55fa705596701df54168acb04701df55fbd05a18701df55f82acf9670003bea82d9a2b601df55f8f05a2b7efaafd382d15a38
  | 8, 0, 11 => 0x1df563bf05a2b7efaafd8a705a2b8efaafd882d159f801df54180d1584701df55f82d15977efaafc174d15a4801e355f82d159f7efaafc168c15a48efaafd882d15988000355f82d0c00601df55f82d159e701df8eabed158f70003bf3bf0582b601e355f82d15987efaafd382d159f801df55882d15a47
  | 8, 0, 12 => 0x1df54168c15847000355f8505a2b601df55f8905a187efd755f82d1598801defc168cd582701df55f68cd58f701dfaeabf05596701defc168ad202701df55f68ad38f7efaafde8301a2b801df8eabf05596701e355fb105a2b701df55f68ad20f701df55f8705596701aafc168acb007efcf55f82d19ab8
  | 8, 0, 13 => 0x3bea68ac784601df55f82d1593701df569bf05a18701df55f82cd596701df55f82d0c16701e38eabf05a2b701df54168ac202701df55f82ad396701aafc180d1580701df55f82d1518701df55f82ad2167efab4df9b05a2b8efd755f82d159f801df6eabf05a18701df9ea82d1584701aafc168bd5807
  | 8, 0, 14 => 0x1defde82d1582701e355f82d15a7701df55f82d17987000355f82f5a2b601e355f82d15a4701df55fbcd158f7efaafd382d19ab801df55fb905a2b7efaafd382d15a7801df55f82d159a701df55f82d15a87efaafd382d15a48efaafc168ad39f80003bc168ac2026efaafc168ad21f801df55f82d9a2b7
  | 8, 0, 15 => 0x3bea82acb04601aafc168c1580701df55f9505a2b701df55f82d192b7
  | 9, 0, 0 => 0xefaafc168acfbf7d57e0b45661c077d57e0ab2cc03bdf82d1582601df55f68ac7b77d57e0b45609fbf3d57e0b456fdf55f82d182b701df55f82d15b77d57e0c068adfbeabf05a2f56fdf569bf05a2b7efaafc168acb3f7d57e0b456a9c077d57e0b430ddf55f9b05a2b7
  | 9, 0, 1 => 0xd57e0b45601bbeabf7a0b456e03bea82d15846efaafc168cd5bf7d57e0b4569dfbeabf05a2b48fdfaeabf05a2b7efc755f82d15bf7d57ec4168adc078d57e0b456ddf55fa705a2b7
  | 10, 0, 0 => 0x3beabf05a2b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 60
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
  | 0, 0 => 0x307040c1030f00000000000000000000000000000000000000000000000000003000400f3f3f0f000000000000000000000000000000000000000000000000000fffffc0fff0ff000000000000000000000000000000000000000000000000000ff03fc0ff00ff0000000000000000000000000000000000000000000000000003f003cf3f3f0f00000000000000000000000000000000000000000000000000000fffc000ffff00000000000000000000000000000000000000000000000000000fffc000fff1000000000000000000000000000000000000000000000000000000003fffffff
  | 0, 1 => 0x33f3c3cf3f3f0f0000000000000000000000000000000000000000000000000003f383ce3f3f0f0000000000000000000000000000000000000000000000000033f3c3cf3f3f0f0000000000000000000000000000000000000000000000000033f3c3cf073f010000000000000000000000000000000000000000000000000033f3c3cf3f300f000000000000000000000000000000000000000000000000003383c30f3f3f0f0000000000000000000000000000000000000000000000000033f043c13f0f0f00000000000000000000000000000000000000000000000000307040cf3f3f0f
  | 0, 2 => 0xfffc7ff1ffcfff00000000000000000000000000000000000000000000000000fc7c7cf1c3cff000000000000000000000000000000000000000000000000000fc7c7cc000000000000000000000000000000000000000000000000000000000fc700031c3000000000000000000000000000000000000000000000000000000f00c403100cf0000000000000000000000000000000000000000000000000000007038c0030fe000000000000000000000000000000000000000000000000000fffc7ff1ffc0ff00000000000000000000000000000000000000000000000000fc0c443fffff1f
  | 0, 3 => 0x38000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffc7fff10000000000000000000000000000000000000000000000000003f3bbce073fe100000000000000000000000000000000000000000000000000ffffc7ffc7ff1100000000000000000000000000000000000000000000000000fffffffffff0ff00000000000000000000000000000000000000000000000000ff8fffffc4fff100000000000000000000000000000000000000000000000000ff8fc73fc4f011
  | 0, 4 => 0x7000003b000000000000000000000000000000000000000000000000000000000038000000e0000000000000000000000000000000000000000000000000000000000038000e0000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000038003800ee00000000000000000000000000000000000000000000000000000038000000e000000000000000000000000000000000000000000000000000000038000000e000000000000000000000000000000000000000000000000000000fffc038ffff
  | 0, 5 => 0x3800e003000000000000000000000000000000000000000000000000000000000000038000e00000000000000000000000000000000000000000000000000fc7c7cf1fbcffe00000000000000000000000000000000000000000000000000f00c403100cf0000000000000000000000000000000000000000000000000000007038c03b0fee00000000000000000000000000000000000000000000000000007038c000000000000000000000000000000000000000000000000000000000007038003b00e000000000000000000000000000000000000000000000000000007000003b000e
  | 0, 6 => 0x73800e3b3000000000000000000000000000000000000000000000000000000003800e003f0000000000000000000000000000000000000000000000000000ff8fc73ffcf01f000000000000000000000000000000000000000000000000000383830e3c300f0000000000000000000000000000000000000000000000000003838300000000000000000000000000000000000000000000000000000000000380000e3c0000000000000000000000000000000000000000000000000000000380000e3c000e000000000000000000000000000000000000000000000000000380000e3c0000
  | 0, 7 => 0x3f3bbc00000e00000000000000000000000000000000000000000000000000003f3bbce3c300f0000000000000000000000000000000000000000000000000003f3bbc00000000000000000000000000000000000000000000000000000000003f3830e3f300f0000000000000000000000000000000000000000000000000003f0000e3f0000000000000000000000000000000000000000000000000000000383830e3c3f0f0000000000000000000000000000000000000000000000000003838300000f000000000000000000000000000000000000000000000000000003838300000000
  | 0, 8 => 0xc00c003000cf0000000000000000000000000000000000000000000000000000cc0c3c30f8c0fe00000000000000000000000000000000000000000000000000cc0c3c30c0c0f000000000000000000000000000000000000000000000000000ff8fff3fc4f0f100000000000000000000000000000000000000000000000000fc7c7cf1c3cff000000000000000000000000000000000000000000000000000cc0c3c3fffffff00000000000000000000000000000000000000000000000000cc0c3c30c0c0f00000000000000000000000000000000000000000000000000003f3bbce3f3fef
  | 0, 9 => 0xcc0fbc3ec0f0f000000000000000000000000000000000000000000000000000c00f803e00f00000000000000000000000000000000000000000000000000000cc7c3cf0fbcffe00000000000000000000000000000000000000000000000000cc7c3cf0c0c0f000000000000000000000000000000000000000000000000000cc7c3c30fbc0fe00000000000000000000000000000000000000000000000000cc7c3c30fbc0f000000000000000000000000000000000000000000000000000cc700030fb000e00000000000000000000000000000000000000000000000000cc0c3c30c0cff0
  | 0, 10 => 0xcfffbff0c0c0f000000000000000000000000000000000000000000000000000cc0fbc3ec0fff000000000000000000000000000000000000000000000000000cc00003ec0000000000000000000000000000000000000000000000000000000ff8fff3ffcf0ff00000000000000000000000000000000000000000000000000cf8fbf3efcf0ff00000000000000000000000000000000000000000000000000cf8fbf30c0c0f000000000000000000000000000000000000000000000000000cf8fbf0000000000000000000000000000000000000000000000000000000000cf8c3c3efcc0f0
  | 0, 11 => 0xf00fc03f00ff0000000000000000000000000000000000000000000000000000f00fc00000000000000000000000000000000000000000000000000000000000f00c003f00c00000000000000000000000000000000000000000000000000000f003803f00300000000000000000000000000000000000000000000000000000f000003f000f0000000000000000000000000000000000000000000000000000f00fc03f00f00000000000000000000000000000000000000000000000000000f00c403f00cf0000000000000000000000000000000000000000000000000000f000003f000000
  | 0, 12 => 0xfc0fbc3fc0f0f000000000000000000000000000000000000000000000000000fc0c3c3fc0cff000000000000000000000000000000000000000000000000000fc0c3c3fc0c0f000000000000000000000000000000000000000000000000000f38fc30e3c300f00000000000000000000000000000000000000000000000000f383833f3c300f00000000000000000000000000000000000000000000000000f000003f38000e00000000000000000000000000000000000000000000000000ff8fc73fc4f01100000000000000000000000000000000000000000000000000ff8fc73fc4f011
  | 0, 13 => 0xfff038c000000000000000000000000000000000000000000000000000000000fff0003fff000e00000000000000000000000000000000000000000000000000ffffc73ffff01100000000000000000000000000000000000000000000000000ffffc73fc4f01100000000000000000000000000000000000000000000000000fffc7cffffcff000000000000000000000000000000000000000000000000000fff0003fff000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fc0ffc30c0c0f0
  | 0, 14 => 0xffffffc000000000000000000000000000000000000000000000000000000000fffc3cf0c0c0f000000000000000000000000000000000000000000000000000fffc3c3fffc0f000000000000000000000000000000000000000000000000000fffc3c30c0c0f000000000000000000000000000000000000000000000000000fff3833fff300f00000000000000000000000000000000000000000000000000fff3830e3c300f00000000000000000000000000000000000000000000000000fff038ffff0fee00000000000000000000000000000000000000000000000000fff038f0c000e0
  | 0, 15 => 0xfffffff0c0c0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10404081020c000000000000000000000000000000000000000000000000000000000003121504000000000000000000000000000000000000000000000000000db92f40eda0bb000000000000000000000000000000000000000000000000000db02f40ed00bb000000000000000000000000000000000000000000000000000090014332150c00000000000000000000000000000000000000000000000000000ddfc000fb7f00000000000000000000000000000000000000000000000000000d568000ea510000000000000000000000000000000000000000000000000000000037dff7f7
  | 0, 1 => 0x32d2c1cb321d0c0000000000000000000000000000000000000000000000000032d2c1cb321d0c0000000000000000000000000000000000000000000000000032d241c9220c080000000000000000000000000000000000000000000000000032424089020c000000000000000000000000000000000000000000000000000022920148200008000000000000000000000000000000000000000000000000002202000b1215040000000000000000000000000000000000000000000000000010d041c1220c080000000000000000000000000000000000000000000000000010404083121d04
  | 0, 2 => 0x5df47fd1ef4efb0000000000000000000000000000000000000000000000000054647091434ec0000000000000000000000000000000000000000000000000005464708000080000000000000000000000000000000000000000000000000000546020114304800000000000000000000000000000000000000000000000000050445091024e400000000000000000000000000000000000000000000000000054647091434ec0000000000000000000000000000000000000000000000000000db02f40ed00bb0000000000000000000000000000000000000000000000000000000003121504
  | 0, 3 => 0x90894238112e000000000000000000000000000000000000000000000000000000800210110400000000000000000000000000000000000000000000000000ff6f76bdc7eed100000000000000000000000000000000000000000000000000ff6f76bdc7eed100000000000000000000000000000000000000000000000000bb4b46ad86ac1100000000000000000000000000000000000000000000000000afbb2f6ceda0bb00000000000000000000000000000000000000000000000000ab0f56ac84ea5100000000000000000000000000000000000000000000000000ab0b062c84a011
  | 0, 4 => 0x54f020137b0480000000000000000000000000000000000000000000000000005464f890494ae20000000000000000000000000000000000000000000000000050d089533a152e000000000000000000000000000000000000000000000000005044d093125f440000000000000000000000000000000000000000000000000044b4b9527953ee0000000000000000000000000000000000000000000000000044b4b9506942ea000000000000000000000000000000000000000000000000004424b8125953e600000000000000000000000000000000000000000000000000009ddfc238fb7f
  | 0, 5 => 0xa20b802e10b1040000000000000000000000000000000000000000000000000089998f66bcb13f0000000000000000000000000000000000000000000000000054f4f9d37b5fee000000000000000000000000000000000000000000000000005044d093125f440000000000000000000000000000000000000000000000000054f4f9d37b5fee0000000000000000000000000000000000000000000000000054f4f9c02008080000000000000000000000000000000000000000000000000054f438137b46e20000000000000000000000000000000000000000000000000054f0a9537b15ae
  | 0, 6 => 0xf6fba03f7bb58400000000000000000000000000000000000000000000000000f24fd0bf12ff4400000000000000000000000000000000000000000000000000ab9b8f6ebcb13f00000000000000000000000000000000000000000000000000ab9b8f6ebcb13f00000000000000000000000000000000000000000000000000ab9b8f4820000800000000000000000000000000000000000000000000000000ab9b0e2ebca03300000000000000000000000000000000000000000000000000ab92896ebc112e00000000000000000000000000000000000000000000000000ab92002ebc0000
  | 0, 7 => 0xfffffffcedeafb00000000000000000000000000000000000000000000000000ffffffeebcb93f00000000000000000000000000000000000000000000000000ffffffc820080800000000000000000000000000000000000000000000000000fffbaf7fffb5bf00000000000000000000000000000000000000000000000000fff2203fff048000000000000000000000000000000000000000000000000000fbdfdfffbeff7f00000000000000000000000000000000000000000000000000fbdfdfdb325f4c00000000000000000000000000000000000000000000000000fbdfdfc8200808
  | 0, 8 => 0xd04dd0b712ff4400000000000000000000000000000000000000000000000000cdbdbf76fdf3ff00000000000000000000000000000000000000000000000000cd2dbe36ddf3f700000000000000000000000000000000000000000000000000ef2f3e3ccde2f300000000000000000000000000000000000000000000000000dd6d7eb5cfeef300000000000000000000000000000000000000000000000000cd2d3e37dff7f700000000000000000000000000000000000000000000000000cd2d3e34cde2f300000000000000000000000000000000000000000000000000ffffffffffffff
  | 0, 9 => 0xef2fbe3eddf3f700000000000000000000000000000000000000000000000000e20f903e10f34400000000000000000000000000000000000000000000000000ddfdfff7ffffff00000000000000000000000000000000000000000000000000ddfdfff4edeafb00000000000000000000000000000000000000000000000000ddfdbf77fff7ff00000000000000000000000000000000000000000000000000ddfd3e37ffe6f300000000000000000000000000000000000000000000000000ddf9af77ffb5bf00000000000000000000000000000000000000000000000000dd6dfeb7dffff7
  | 0, 10 => 0xfffffffcedeafb00000000000000000000000000000000000000000000000000ff6ffebfdffff700000000000000000000000000000000000000000000000000ff62203fdf048000000000000000000000000000000000000000000000000000efbfbf7efdf3ff00000000000000000000000000000000000000000000000000efbfbf7efdf3ff00000000000000000000000000000000000000000000000000efbfbf7cede2fb00000000000000000000000000000000000000000000000000efbfbf4820000800000000000000000000000000000000000000000000000000efbf3e3efde2f3
  | 0, 11 => 0xf24fd0bf12ff4400000000000000000000000000000000000000000000000000f24fd08800080000000000000000000000000000000000000000000000000000f24f103f12e64000000000000000000000000000000000000000000000000000f24b803f12b50400000000000000000000000000000000000000000000000000f246d0bf125f4400000000000000000000000000000000000000000000000000f24b003f12a40000000000000000000000000000000000000000000000000000f24650bf124e4000000000000000000000000000000000000000000000000000f242003f120400
  | 0, 12 => 0xff6fbe3fdff7f700000000000000000000000000000000000000000000000000ff6ffebfdffff700000000000000000000000000000000000000000000000000ff6f3e3fdfe6f300000000000000000000000000000000000000000000000000fbdfdfeebcb93f00000000000000000000000000000000000000000000000000fbdb8f7fbeb53f00000000000000000000000000000000000000000000000000f2d2897f3a152e00000000000000000000000000000000000000000000000000fb4fd6ac84a81100000000000000000000000000000000000000000000000000fb4b063f96a411
  | 0, 13 => 0xfff6f9c820080800000000000000000000000000000000000000000000000000fff2a97fff15ae00000000000000000000000000000000000000000000000000fffb263fffa49100000000000000000000000000000000000000000000000000fffb262ca4a01100000000000000000000000000000000000000000000000000fff670bfff4ec000000000000000000000000000000000000000000000000000fff2203fff048000000000000000000000000000000000000000000000000000fff2200820000000000000000000000000000000000000000000000000000000ff6ffebccdeaf3
  | 0, 14 => 0xffffffc820080800000000000000000000000000000000000000000000000000fffffffcedeafb00000000000000000000000000000000000000000000000000ffff3e3fffe6f300000000000000000000000000000000000000000000000000ffff3e3cede2f300000000000000000000000000000000000000000000000000fffbaf7fffb5bf00000000000000000000000000000000000000000000000000fffbaf6ebcb13f00000000000000000000000000000000000000000000000000fff6f9ffff5fee00000000000000000000000000000000000000000000000000fff6f9fced4aea
  | 0, 15 => 0xfffffffcedeafb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 121 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 121 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 121 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 121 then wireAt i else 0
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
  | 5 => 7
  | 6 => 615
  | 7 => 3313
  | 8 => 999
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda48d724d82f42667651f9da5e2d8aab532a6f1242b779a311c5c0f8
  | 6, 0 => 0x1c620da11b9d622f1b544ecf1ac91f151a6f4af81a2dc39b1a0f2ada197c445218f26c4c18d861fb1832896717c6219b17c1f8db174a0ecc16a6119916716f5b163df63616072dc7157f189215521548147d259612fe840a12f8fd59121c758111f45ea911c821b0117e334c10edd1320fa22a3f0f8898390f124bee0f115ba20e7e15130d1e5eea0cabde0a0c236eef0bd5dce90bc2b1ca0b09be840ab3b82d099abdc4096e943808e4bcd00871ca5707d6fdfe077b76f807404c1306af56bb05941c82053f9f8604773d4504759a920400d7c303dc8ef4034b623b031c678902f6549d0289dcf6017222db013f199600ffd4c500bbc0690061e8f000054bc7
  | 6, 1 => 0x357914e534c5f97434a2c092343eb057338e8f4533693c76330bb31b325ef77832257abc31968b4130dbf583309a3899308984503037bc2b2fd39b2d2f0b59812ef74e3e2e6465742c41a44e2be61f7b2b87ab452b81626d2b3f49ac2af5fb432aa96431292f8a3b2909654c28d92a4328ce93e328a4a83e28342ad127fa285b27ad080c26d3ff3726c09f492629ae6e25f2abea25b7ff1b259c3dab24d87e4323e3e51a23de173323dd7682235384ea2312fd3622c8d56122bb5ff72244ea1621fbc41421a6ca70213869ba2106d90820bc756a20292edb1ff545b31fc65dff1fb4a5da1fa0bfc01f40029b1e8255921dc96b4f1d600c9e1d1ce7c81c96ea49
  | 6, 2 => 0x4e6543824dcff21e4d7c0ddb4cdb24e34c8b898f4c7acf5f4c30865f4c2fdd6d4c1941d44bfc812c4bf409854b329a3b4aae3b9e49655a5148cbb65d48a5cb1448558c3947fc363747cdaa5647acad43464d910745a7f598451f7c0844171c5a4409d3184389d593434ac03242b779a3429d7e914251be56422278a241cdfba6413a622b406aeb143fd62b0b3fc0c4623fbef51f3f17e77e3f1793363ec197f13ea952223df59e8a3df10d423d9f94a43d8e30e53d513e8d3d2c7c353cb53f9e3c86b61d3c4874793c21f90f3ac40ac73abe6baa39a211693979c0e53918d44f390f71bb37962c63376135eb372fb92d3719223736b3346a35e80980358f6bef
  | 6, 3 => 0x6dd56b946d2438756cb081016c61f74d6c163f496bcf90f36b43cd8a6a1513e569985b8768eb1e2568d39ef7688dbb566862f30467893657673859b666b349566604ed64654a77cb653a105f64dfefff64d39d2963f5006b629080c262501bbd61f07bb661e294536118463c606bbcf76068170f5fbac6fd5f6caf135e7088c05e2f68925e1ca47d5d71535d5d26770c5d134e685ba71b2b5b599cb35b10b1b25aa8a6b959d5a23b59a6e7a4596304d6583af02f583448d95833dde55796e9b0577ef39e575cee6456d169c956488c3a546ec5c4533e153353346db952d1c58551bcbf8e51564c585145b7eb510b81b6508c358f5076c1ad4fb16bbf4f1bb824
  | 6, 4 => 0x878cc8968787073e8744a6f88592ffbe858b93b384a61ded845167778423f8138421f2788315b24681d6ea8381bd8a2f81929ba381351b1480d851b580d45def80b9199a803400287fa442d37f936f117e21fdaa7ce8aa237cdf2fa47c95abe27c4c85097c1d1ccc7c0b0c277ba3862e7b6ec17b7b3778cb7a41313a79e15a2878f508fd77c0ccca77abf413779b891b7706ceb776721d75765bdd3275ce6c6f73ff138473b9b90973b76afc735b7bd8730a5f69727253ef724441d3722eeeb6722a71d271c6cf5171acb9637128cd1c710c539970eea42e705b5d9f7037bb136fb90c2e6f922f606f2f5c266ed6f5bf6ecfff346ea198596e5999b26e33e01f
  | 6, 5 => 0xa1caad00a19e0ceea1535073a0aff565a0a2c6a8a099576aa08c2699a079f8419f6b79719e1b11719de751349db654639bdc250d9b8f302a9b0e1c399afee4e09af3cbb99ae2463f995fc4af98e95f2d9896b53f9705c2cf96d86ce2960ca4fe9596f4c09546850294ab739f93b996fe93a1e0219363647292d1b9c992c480a29275f2ae926ae7a991c81f31919f4e7b90fd764c9082705d8ff4ff9a8f2dbf2c8f2257d88ecae2cf8e8df0778e6afd808d5eaaf98d3ef40c8cd3a5008c5104fd8bff8c5f8bb136488ba80bb78ad061938a841f888a81f0ca8a5e4e3e8a2caa5389f06cc389a7c4718934bc8a88de424488bf2e0d88a82a5488325b04880118d8
  | 6, 6 => 0xbbcbb14abba3ae25bb404d62bb1c8bc3bb1235d8bb018765bacb1a69bab9a1bdba84c515b985928ab82f3d27b7a30225b7610a65b68f51dab607aff3b59b224db511b645b4ad65dfb4465147b39a081ab36d65c4b3088cf5b2c425d9b29fdd0ab254f826b224d027b1efab08b1aef324b0b01378b0a652f6af5975deae9172e1ae5f9710ad6936ecac1f1206aae3998eaa8b5e6aaa8313a0aa07d0ffa970a96da8bba588a84e6079a7e70b74a7853e24a6a3bddea621259fa5deeb59a59e2e6ca58d967ca57708b2a55d9ed3a4b989ffa47ac71da4711fa3a3ffc12ea3d373cba3c76bcba3ab4432a372506ba335aacda2c2ba56a26cae21a24833a0a227ac03
  | 6, 7 => 0xd343e014d2de25f4d2a0aeedd282ff82d22550e0d215039fd0d5bbebd0b43e4bcf38b1eeceb893c9ce5ba581ce266e6ccc4a930ccc074e3dcb5a385fcb1c4c97caf5a39dcaac7cc4ca5bf32aca403b90c8cc1ba5c88f18d1c87716afc83f9268c7c3a218c77f38fbc718e5dbc6ce6bb3c6a44c39c5ffdd1ac5720bbac5368674c52c43f5c4f7a12bc4f33c23c4c317e4c4b0bd76c42e642ac42d6449c423a3c7c415635ec3d40d4dc37aa9e1c376efa7c35a3d98c28c44a4c276432dc24f89c6c219efd3c1e8e25fc1385894c0de19bfc0b25433bfb0ffd1bfa40e66bf48e46ebef159a6be657855be60ea5fbe4be64fbe20f7c3bd36ed7abcc98b0ebbec3344
  | 6, 8 => 0xf3d6a6a3f318916ef2da6a70f20efe76f1d24826f0f9ec74f08fa295f042241df00cd768eef3064deea1b9c3ed3e6f98ed3dc024ed252459ec3b96caec164c1eebefca4bebb11d4aeb0a3d14ea5b02eeea1f38a0e919e04ae8d9024ce865a1a2e8001871e7b0615ce78811c5e763fd9fe6ee6dd1e5c21b2ce4a745e5e40c8193e389f5f5e2fac4fee2cad771e2b602bfe239d3cee08eafa2df5d199fdefc4b6fdefb0a41debb7b52de72f46ede29cd95de2834c3dd3122c8dce4bda1dc1f9140dbffdf8adb695c3ddb4f33a9db361871d9c77036d97d2debd87949a8d81dd525d79c7859d6e25d60d6209a43d5e36182d5258347d50b5653d4006ee8d38116ee
  | 6, 9 => 0xfff9fcc0ff939ceffe7add08fdd853bffdd3a58ffd1d4291fcfcb63cfcdf97c7fc934034fc3f5bf1fb382a76fb07d043fac52187fa6bbea2f9ef6757f9c87769f97998eef96feb04f8c3bf6ff7ce6b90f6dae056f6bf844df68e595af65f22a4f656e46ef61961d9f5a10cb3f598460df596df8af56543d6f55da781f5544461f4af0255f46a6070f4591915f4525d5ef4483035f3f37f0df3d7f7e8
  | 7, 0 => 0x48faf4c045a691d04427d3b042b899703f7cba003b853e603b2369003ae4e9903ab13ef0389d21f0376fe1b0355cd580318307a030d3b30030a418d02fa793702f6549d02ea715a02e9d44b02c16857029bda2f029aef9e0293b4520292873c028de01e028da25d0289e80802885a130285087d0284a245027c6a3c0273d6790257ffd0020b934d01f00f2c01eac28901cde88101abdea4019fd7670191869801866a3601794b5f0165a78a015fcb3e014ecf68014268c70124c53e011eaa2f010ab0bf00f9b8fb00f76a5900ce59c000bd765f00b6512f00b349360097915100955441006eefee006c26840031a7ea002e9cb3002d875e0029bfef00296567
  | 7, 1 => 0x9643386094cc1c40941c54b093abf6a0938c975092be94c08fadadf08e6fd4608df973908c7c03908c5dc3f0865d84f0856ca2608522b47083004ee081c74db080fe2c3080a8eb707fab1ba07f70b8707ed8a3207d530e907d1c87f07ca96c507c20e270790b29f078f1e53078c6002078179cf073d42b70737882a072f1b21071cbf990711d49e07073daf06fb5c5206b5fac606ad70f9068bc39d0684017d0663ee92065eb570065964650651b5d50644c92306291d83060f596e060e01a405f2790c05e9221005c61dd605bb39cb05ad2f3405a9e53f0590ddec057729b60535f29d052aa49505169eb00509fa1f04e553f804e37e8404d0089104ba8cc3
  | 7, 2 => 0xea800b80e9765830e974d5b0e7e15130e7db3450e79ef230e7515ed0e5d94ed0e5672a30e4f8ba70e39d93f0e1f184a0e0550e70dfb96ef0df565b60df1ea5d0de1cc4b0db9c7830da6941f0d8eedc30d570f570d49c4170d4430e80cec37f80cd88bf40cd7607a0c97cf590c8a4ae10c867e660c825c970c77bbc50c6d8e9c0c22507d0c0bf6ea0c0ba5d40bd3d3cb0bd124900bb2ffb10ba77e000ba1d1190b8ad6cc0b7f14bf0b41c7720b2c8ce60b21b7f30b2179b20af23e1b0acf09dd0ace38ec0abf97180ab8b2690aad79ad0a9628be0a7e53d60a7d079a0a5e33fe0a3d884a09ee1b6f09eb9e2109d9e3c409d9969709d1727609bd51ef09723fd9
  | 7, 3 => 0x13aad82f13a8dfe0138cad001368a9861358d1f21351e37613346ed11330db9c1320e8dc130a5a8912ed063c12eb997712ddb43412b8ab4112aabf8d12a8595d12892ebd125d0b7e12300b71122515fe12245a68122261f8121b1123120d1dd3120a8f09120061e011e60d5011c1f92a11bf1a8111b4bd5b11ae78c21187183a116a87581161181a115e1032114c695c1144e41f1120d6461119f0ef10de35ff109bbfbb10835d3110705cfe104862a50ff114460fc7e3a30fb1a7760f9aa5fd0f8898390f808c130f7ac0e10f79216c0f77871a0f7093b80f2c4f190f16fff20eef2d5f0eed14a20ee7b93a0ee2d2210ee271f80ed019dd0ecc23a60eb9803e
  | 7, 4 => 0x18e3fb0a18c40ebb18b079651891280c188349881882b16918781c341862a4c91860cf55185acc4d185955ec183afea7181c7acd18103f8817c5bde017bcd81e17bba65117b7e34f17a3f1f5179c6b23175a929b173aec271729918f171f64aa171cf5b016d77b9d16d21d8816c91dcd169fae7416995adb1695814b16859a0f1665ef1c165ce3e916573f00164042a2161648bc16066cd915f4eac915f3a94215d3ee2015cb6ef015ba6e6315af65f1159b6205159392c6154b3952153fc09e14ee289d14db292014cc203914c0d43c1480f23a147d342b14696ac214649f8f14466a841433f3701421b37a1415063f14009f0a13e0e2a713b5055813b3a35d
  | 7, 5 => 0x1e2d04af1e19b2591e184c7d1e0ecd901df8f12c1d98a19b1d948ff71d85da9b1d83b5c31d825b1b1d81c57f1d7215931d70c9b71d6198e01d2aeaa91d2a81d31d160c6b1d06d2eb1cfd2fc91cfc95851cd93b5f1cd584061cd038361ca81a3a1ca0b1831c8e80241c5d76581c397d011c32bad41c228a231c1ffead1c0c1b4b1bd1fa481bcc3d7d1bc176551b78d4bc1b62a5db1b6003b71b52f3321b27d2611b1c36fd1afecaa01ae9b4a21ab64be91a9329761a87fcc01a8148131a6a04de1a4058c31a39c2a21a2660db1a0dc40d19fd5caf19fc1ed919f9a28419f37e0719a917ce198b4576198916cb19774199196672e119399e181921f28d18f302eb
  | 7, 6 => 0x24c9ba2d24bf6a3624b5fa3e2469840124429b14243d9f36243971d5242f629b2414ae9a24136d5123e6546623e3ab7623d0e82e237418ee2373cc5223679dba23663a0f2360aec52359c6d0233e519822d2ddb122c96b3022c4f10a22c1441e222531802219ec0a22040c5021f73ff421e6cbde21c636b821bfee5721ab6b1121a5f9682177d4282155a5e22145e84921357f5020f42dff20df43cc20be360620b7f16d208879802064873a2063e54f2062e284203e530f20292edb2014c6442009a42c1fecb1011fb72b911fa939b01fa565611fa23c8a1f3387171f116b981efda3231ee07af31ed55caf1ea4ddda1ea327491e7359ed1e589d301e4aed73
  | 7, 7 => 0x29b291b72993f8e92993998d298b593d29891a6329428e4b29342757292576e3290f977f28e3ecc328d6af5928c93b9c28c73e9828bd116f28a4a83e28a4634428a1dfb028a101cd287e8ef6287085f9286658d0285879f1284514cc2823303428222a1a2803ddcb27d2573727b87eed27a685a5279f070c276d7c64275f05d4275958f2273165cc272630b12710b40c26f168c926eeeb7b26beaf6f26bb2fef26a8a45026830862266cd792265b33f6265b0505265363bb2639a0bd2629067d260a164f25f85c3825f20eed25ea501825e4685525e030e425de985025d992dc25a9dff2259fb2c9259a3137258a6ea4258a599a24f9d1c424f59d0824cbf971
  | 7, 8 => 0x2db09fc22da94f942d7f44742d7484b62d70ced82d5ab92f2d52d1502d4fca342d4b28f82d3e70562d2f16c62d1e3c9c2d1894d92d17f6e82d076f792d06d0c22d014b912cfe0cfa2cf3c0ef2cdf3e6c2cb7e2692c86b1b52c7c27652c7afb6d2c5dadfc2c58dac22bfc7bed2bde94e32bbea46f2baf6f8f2badab652bada1a72b8dfed32b87620c2b5913022b35846d2b26d94b2b25f1c52b2253022b19bbf42b13e5c22b0fca262af8e8dd2af68de12ad9fd9b2abd4cd92aa00b9d2a9cb57b2a97a7b92a95810c2a6540552a4993872a2ab54a2a2491622a245e7b2a222ab32a1706c02a121f8d2a00355d29f9c57229ed6e3b29e942c429da34ba29d4eeb9
  | 7, 9 => 0x330961a632eb626b32def36c32d484fe32d045d132ba82ac32a1bcd5329fbf89329f1328326c1c09326a54943264f1943185f30f318125c6316ddd4c3157bf6e313027203122199e3118539930dee9b130ddf49130dba21430d5282030cca4c4309e97613078e78b3078c08130625d63303f34b8303037e9302ca777301b2a853016b5f92fc5bf282fbf35272fbbf89b2fb1aafd2f8f1ff32f86b33f2f8141142f7e6ae62f3594f12f311afe2f2d39052f1d2f5b2efbd9642ef04e032ee5d0702ede35262ecd9b512ec30bf92eba05a82ea523322e9b5e9e2e9987ce2e8e6a142e8af7a22e41d80f2e3b996a2e3a69332e2eb6002e28d5a52dfdbfd52df74162
  | 7, 10 => 0x3747e8a737468a163743a61d372fb92d36e3b36d36e2575236b521a236a56c413679dd0b3669c03b366946d036648703364adee33648c2183644f7dd363e94ef36282139361d50e73618de163615bd7835fe022a35f0e23f35e7486435d89aaa359f67e7358ad894358833f8357bcd5735787e26356512d0353aa3c6350a1aa334f524f934d2fbb734bdde7034b74566349995fb34962a6d3492603134886bc33466ebee345154f5344f47aa344da13934487e12343eb05734345738342cdee934171dd8340993c534064f6c33da662c33d93c6b33d6627333b85c4333a8219a33a2828e3398d185338d9c58338d060c3389f6ab336a01d233193e9a330a8e35
  | 7, 11 => 0x3c5112f13c407f353c3ab5c83bee29753be497a23bdc2ed73bc8e96e3bbe60cd3b9f7aeb3b8aa58d3b5dab7f3b40a23f3b35cfbe3b34c0e23b33d6c03b1bb4d23b05d6f73acedf3f3a8e04dd3a8512d93a67daad3a678d5f3a64e63a39fa66b039e1752a39ddbebc39c282b039775201396f572d3956e3ad3926b9f839234c07390ed69f3909b49e390153ab38ed825b38e1a69e38da452b38c8629238c68766389cbe36389a48a7389622173884b8a9388012b1387c22163872edd9386585533864ee273856408c38422411383a0cba382f747e382eb67e381fcf1437d8b58137d1fc6e37a858aa379a989f37962c633791ff6b37596ec3374e2d403748575a
  | 7, 12 => 0x40e1c31a40bbc127409c406a408a06cf4079f6e6406f21e9405c8f3d4052419f4041a8df403af74d4028922d3fed881a3fe000373fd62b933fd3ef6d3fcf86193fb404613fb101cf3fa66a2d3f8aca813f81c3a53f8054793f66b3033f5aa7ff3f4622693f3bf5403f291ad13f227ddf3f1e2b9c3f15457d3ee6de3d3ebac68e3eadce583ea0e9bc3e79bb8a3e5f35843e56ef7b3e444aad3e3a3ac43e38dfb93de291263dd0b65a3dce4f973dc07c953da8061b3da1e2333d9f5ecf3d946b583d9457913d8f565c3d7dc3333d64e4c33d18fbc93d10cdeb3d0b3b903d0124c93cff2e683cd396533cbde0b03cb227733c9f3cdf3c9ce34e3c9addd13c78ad2f
  | 7, 13 => 0x45f28fa645f126ed45db1de445b797dc45b50183456daacd4504d9ca44fe769744ee3ad244d1a2c744cd758b4490ec0c4486548a448343824458f2e5442e32fa440fd5ef4408d5674404974c43eb0c0643e5620b43df582343db6ae443be7d4943aea1a443a9f848439406ca43686f9d4356b11543555fb0434bdc18434ac032433f660a433cb82e431f7df743130f034305883643008d1e42f2e4ce42ecbb3d42e7b5af42b779a342b29e20428dbbfe4288da78425bc8a4425ac010424d728e424539a7424083084214fad141c6f7e341b8ea3b41b7ba0441b50f1d41af2a254170bcbe414d83594149098f41320659412c1b38410d769640fe085a40eca964
  | 7, 14 => 0x4ab9f0674a9a544d4a9428d24a83c1d64a7c767c4a77d2104a579d824a3f5f3c4a25f4994a1a0e9a49f3d2f349eb066449e125c649d9a14a49c2c56749868e014975de444943f32c4939f53049148db0490584c948f6d72e48efd81348b0ac9d48a811f848a6ffde489ed1bc485a11cb48455c6a483b2f41482bd0f54827cfeb4824b168480eeebd47f15e5b47e720b847e43cbf47b76ea347b1a8094795ee6d47946ea9478b713d4772c4c347703dcb4755b8444727debc471a541a471718c4470caff6470853b246f1b31146ed067a46ec901e46df279b46c932254687df064667f2b7466764c54663e3a046377eb5463369994632f1c646260195461c63f9
  | 7, 15 => 0x4fff2dd54ffcc3574fe66b574fc559f74fb50f3e4faafd564fa260824f8c57c24f8562834f7599534f159ccf4f0eed5e4f0494734ef54bfc4ead0bcc4ea817a54e9a87094e67282b4e2cfa994e23904c4e18a5394e0a16a24dffcf964de2370b4dc9c7c04db9926b4d77b7814d55cdd44d5109994d3fd3814d3fd1c54d3d159f4d2ff4d14d159afc4d0bceb24cfd734b4ce115d74cd6bec54cc34f264c7b14224c70a3534c2eb5784c1fc4a74c173de94bff26be4bf147df4bd15be94bb8d2fa4bacc54f4b9665454b8c97694b83f37a4b83bc6a4b83735c4b81ba084b5e75fd4b25a97b4b2478044b226b904b1cd1974b0c2c394aeba8ec4acdf8d54abd1d0b
  | 7, 16 => 0x551f842c55067f9c54fdc76d54f505d054f251df54de0ffe54ba7ac554b47b9854b456dd54a96c0954a6cc3b5488605d5467b4c6545833245433068754324e155416d04b540a4dbd540174e053dd4ed053ca920853ca41c253c014995395ea58538c2b2c53346db9533428bf531108d652dbe80452ce9ec252be5c1152b1ef95529ae6de52943af55291c96d5253af29525316e9524e709e52477438523dc211522f315451ed228251e9127651dd55d151d2062b51bb2a0f51b101cb518820f7517e9cbd5160844351470435513cd70c5137e92951099cc650ef354250eca9cc50dc89c550c24f90508e1ebc508708d3506958575059633d50490acd50013940
  | 7, 17 => 0x5a5bc6655a04722359fcbebe59c84b7059a0c2fc5996f4f559952f0b597bfa89595c1952593c2d6b5936765a592f019858f47f0f58eb4e3858d7b5fd58cb5ee558b5610058a9df50588ac93558817b3f5859718358413d465817addf5817540b5813f0b45810d46d580611d557d21cf85795fc8d578e67bf578d26c0578969f3577431cb5764b649575675b3574ab38e5727b7f4571462ac570c318b5707fb67570239f156e8a03d56d29d1756c5d00a56a94294568d8c7e567ee6cd5672a487565f733c56569ab4564a529556427f9256403068563d70e0562fa21b5618ad155600570755df5df855d72eec559d3a72557cb75455739b7c5571ce4a556f0695
  | 7, 18 => 0x5ed473b85ec41cb35ebac33b5ea6e3535e682cee5e56e6485e5492d85e394d3c5e2099215e1ccb875dfe16575debf6475de083ce5ddab89c5dd41be55dd08b735dc738015d994f8a5d8c46d45d8bf1475d796a795d5fdc975d53729c5d48a8d45d2ed8a35d1e66bc5d0eae245ce6bbf35ce03b8c5cde0cce5cb55e505ca6fca85c9fbd605c91de815c7a05f25c79bb025c50e6185c33c1815c10eb415c0bbbc75c0a53315bea2b975bdd230c5bccb9a15bb301c65b8c3f8e5b6fefcf5b6a25605b34bf745b3409c15b2acd595ad883ea5abc6cf25aadae925aa8a6b95aa52f8d5a97dc395a97a4eb5a9469955a8bb72c5a8322685a7707165a6fa4e45a6afd25
  | 7, 19 => 0x643ac4066413866e640f62e36407b8f163fb6a7f63e8d04763e50b4763b42a7363b3fbc96394908863939f33638acc66637c7ea6636b8ef76349d0ac6329de7c6320cbf7631fb15363112f0b63020dca62fa02de62e3cf4b62d2e70062bf39f962729ccd626ef88962623a35625d86976247a48a622beca5620aa7726202e0dd61f63a0061f427ee61de9b7b61aa336861a45f8b61874d90613f4bb661381f9761306f51610c35a86108511860dc0ef760bd229660b772cb60ad45a2607f1ebe60690103604fd85a6049964d604693fd6042b36460409ff7602f2d626017f973601579706008d5905ffe18ca5fbac6fd5f4569945f3e2dba5f18482b5ef6b169
  | 7, 20 => 0x69ac57256962df38693c91ca69218327691a8b4369148b686909578d68fa082568eefaff689f50ef689b990368962c40684a905368342dbe68329f33682efe6168201ef1681c5af3680bbea968090f896805cfb767fd902f67f849e667f4aa3e67f1c0d367eb4a3067d9415267a2a10667a0936667852479677d84d8673f974f67240676671ea51e67133b2966fc748866e5ae6b66e4732066d044b066b2ba9b669e5573669b518a661f8dfe6617db0a65fd862665f140fe65d6d88f659df39f65959c7265438d016542ebe4653315e46532bf64650bdfd7650aa1d365088ed264f4abb564cc071564c8c42e648a2c2b647899486475e069646d8437646b28aa
  | 7, 21 => 0x6d8815996d76e7956d66356b6d5f3c0d6d5b00e46d547e0c6d483b2f6d1675326d04d5956d04869a6ccc398e6cac52696c8c37936c80742d6c66f60c6c64553c6c4b6e046c41d5016c2bf7316c2229556bf899566bf58d8b6bd20d4e6bcf90f36bcb63fb6bbdf9a36bbbe0b36ba0f1c86b8b43666b76748c6b7188956b691dbd6b3934176b3457826b0d63fc6b09bc616afee7646afc1fc26aefc37a6ae5c9b86ac8e69f6ac69eeb6ac5c8b56abcdfc56aa508c56a91b37d6a8f01346a72fda46a729fe46a4320db6a41599e6a40c74a6a2a46cf6a27cc6b6a258de66a13aebb6a08bb056a02e0d66a00c0a569dcc40d69da0c1f69c0add469b37b9c69b08c90
  | 7, 22 => 0x71fa161671e12dcc71c7957571c52b6a71c4843571b7a43771aa199571a26241718d4b85718aa31d717f4ee0716250b7715dd49f7158096d7130886e712881977112daa9710997a570f943ac70f147e770e34a0670cc75eb70b68b1c70ab1a3770607efa705b5d9f704aa12a701d07ab70120e997005f123700050ab6fe51c126fe18fc46fc30bf66fb8decd6fa5e0046f9a15cd6f8476496f71e1b36f7090bd6f567eab6f43e1be6f410f6b6f3a9e9a6f2349176f0f44366ef0320b6ee8713b6ecfcc7c6ec28c856ebe77696eb15a926eaec77d6e6a31206e16b7eb6e0e67d66e01e9f06dec12c46de93f766dd08b0e6dcc76296dab2ce86da1609e6d916c16
  | 7, 23 => 0x777d8546777652a77770db527766a9637746c8397744f9e777231e6a77211a3f771f39f8771b4a3a76f0de3376e1a5f076df94a676d6e32176b871ac769e1cc876703b8876607b8d765bdd3276549099764e5f6176461d727623dab17613d46a760760367605ae2175de346375ce6c6f755160847539d2697523065074d0803174b7658874ae2b3474a44fa47485a1e9746a0e0a744ac9477444601074068ac973fa28f273f993ba73e9209c73e2848473bdd053739381597382342773627f6173437dc273275b597306471f72fca04172e9411572e5367072da4e4c72d7a0b572bb7e8b7292c9e072739f547247341e724693b772464c2172301b0f721cd833
  | 7, 24 => 0x7c4c7c107c4bfba17c458a8e7c433c4b7c4260817c1abb197c170b2e7c1140187c08287b7bfa0c557bd0c6937ba3c0797b9474917b908d837b86605a7b665f577b25fb187aface357ae6a9707ad7bf5b7ad3415f7aa705327aa157477a7f40357a55c08d7a44d4b97a36543c7a3225fd7a18b65479f7001d79f52aa979e5550479e15a2879cce61979c2eecc79c219c979ad37e379952bdb7985117779737713797004af796fc1e1796deb3979684f627915ad7b7911f99d78e3378f78d1319678a6665978a46f127893519d78925775788f951178768cc37872d0267853edba7851225b784337a87812897277ed90ec77bfba4c77abcbfa778509c2778424c2
  | 7, 25 => 0x80aa07e380a78bdc808e972880822666807ff039807692fa8069eaef806266ad805c9073804787518018916b7fe1a60d7fd8d7587f75ea277f65878f7f5f0e0b7f54e5c77f4f5e1f7f4af1e47f4590c97f308ae77f2c02b87f1811177f172bf77f0df4cc7f0507a47ef1d4827eeb3f2f7eddc2a37edbceae7ed8b83c7ecd8d627eadd0e57ead80c27e79e8eb7e4b58517e31a93f7e25afd37e1a8a567e1111297e05acff7dffd2af7dfd47397dd765af7dc60fd37dc3639f7dbf1e687db173387da51d3c7da0a7537d8e4bce7d7d57bc7d5fc8b57d566ba87d44009e7d3c8e947d303bbe7cea112d7cc7af397cb1fb967ca8786f7c88cd607c69c65e7c4faf81
  | 7, 26 => 0x867726a18672012f861a00e985f1f72685c3cf3c85c39cf2859d9b7c857f1b668544e6468542769185355bfe8512e7e384e44c5a84d1eb3684c93e8b84b0006a849e475c8475b53384594c5e8450d9fa844c6449843b6fd88433dbed84064fcd83fe99eb83e4146483c0be0983bec71383b00fae839d36e3838f94ca838341f4836a4ef3833df9038323a63b832330d582dd367682c92c1882aa7af282a1ab698276397282758077826a3ebd8265c20c82585f9482435da3821853fe81f114c781e0e92681cf546f81b77d6f81b591e281a42827818f3264818c8a24817cef80817be6a2815ba2a381303d8c8110235580ef38b780bbb31480b2a53b80ab0b5c
  | 7, 27 => 0x8a59424c8a553e488a4dce858a4b88898a0b34fc89fab42489ecd54589d9702089cdf33589ba9fdf89b9a4c589a3f71c899a2ad28983ce318983c1878974814d893fe42c89312aef88f823fd88f4b3ca88ede02888e50a9488ceb15588bd66ca88788e54886a7e17886050ee88416ce58826fc398824c165881f30c0881af3898816e94988107e088803a86a87ef605987ec230287e75edb87e088dd87de9c8a87c1b0e187bbe0dc87ab2db787a5f8ba878be23f878343c2877779c3876dd249872d9429871ec9f8871506e98710d22a8709807d87062e3086fe088a86fbbef286e4b06486e19d5e86dc11db86cb537786b63847869b7594868f8bfa868cb424
  | 7, 28 => 0x8f15bfe78f052a2c8ee425888ec3721a8ebf00228eac1af08e9fcbf58e977e6c8e965ddb8e7885f48e7679718e6e276a8e63fa418e596ff18e3f8c778e3f5deb8e323b688e27cd4e8e2302ba8e1426838e0cfa578dd8c5358da6f0c78d869bbd8d85e2d38cfa91f68ced12b28cd916648cd766ed8cae17488ca14df68c51c7138c4a4e318c48137a8c436b5e8c3f36198c3998428c3110cf8c1d33118bddfc858bda66da8bc68b508b8fda438b6f00a08b6aabe78b4b91ec8b4b712b8b3b49c58b370ba88b27f4e18b1fd6d78b1e27148b0cdb878b080e6a8af6fed58ae257588ac24ab88abb56b98ab84b5d8aafa50e8aa701598aa3b04f8a81f0ca8a7994f8
  | 7, 29 => 0x940d963193f42b8d93f0934d93ef500a9381e4a0936ae9979351acbb93342c279322c346931be89e93049ac992f1c10792e33b3d92cc7f6e92c3672592c0ee8f92bdfe3b92b8eaa092a0256692904ad8927345059227aa759225a372921c7d4492002a6a91d399d4919a80f8915bff589147ad6a912821e49117715e911295db90f610e690d48e7390cd968f90cd462590c318fc90c0894f90bd0663908462249061f6a5905e4b309049058a902de3229022657e9021a9fa90104b5a90061e318fe77d2d8fe7744e8fc473788fc284df8fb5d0938facf0ab8f9d1d5f8f980bea8f80fc978f7b76b18f76ecae8f6e24048f6057d08f4a16428f3acded8f20258d
  | 7, 30 => 0x992721c298f4208d98bfc762988a6f269882e2ec984961e098468f5c982e64fb982c402a9823da6497f3060497d8066397ce2acb97a4f38797a4a4a197a0022597885ff997752692975a043b974dbfb4974b40d7973d9af49736bddf971d33db9717cfce97152d2c9710a45896f60d7996f41ab7969f6b1c968d4d5f9689804d96885ed1967fbfcb9669ad799661aced964c30c0963e51e1963ca10f96255115960bb76c960a5d0495ddc41b95d4c56f959b0bcb9595a4cf95955e8d9582ff9e957971049566b56d9551aacc954c87d9954bc9dd951ba0c994fb6bc794d4832a94c7ea7294b8834e94b791e694ad8e5d94aba5ca949f308d945f3018942a4f20
  | 7, 31 => 0x9db654639daae7359d99351f9d65b4079d648c2e9d42c3eb9d0504429cfa7ec49cf2a1969ce7c5ba9cd6119c9cd4fd939cc06e549c9ccc9d9c9c57949c9b27e79c625b659c48de239c1ef4619bccaadf9bc7f7b09bbebdb69b9060219b74bd5f9b5bed5b9b56a6c89b36b6809b34b1219b1dd7b09b0c849e9b08fa599b0094939af887159af6890e9aec1f2b9ad5a6089ace7c4d9aca79e39ab4c0929aaba6e69a95b69e9a8abc959a88f9d89a7a06c29a6324e39a6201359a513e389a3389189a1fbe1c9a07c69999f80ac699e9860699e3b42599ce680e99c74fee99be6db8999fccfb99997187998cf53c9985a136997836b699751813996657c2993558c8
  | 7, 32 => 0xa26534afa25e4bf1a2501c7ba2487bd3a2377ba9a21598f8a1ff017aa1f2e5c7a1f16defa1f0ea91a1ecc184a1d4bf62a170cb80a160432fa13f99cfa0c59c23a0ab1187a0a52996a09db9cca09b5bdda099d7c2a08759d0a0566735a049bbb5a041465da0369f44a0363e9fa02ef21ba0219339a0178350a010db98a0092fe0a008f5839fd738f39fada3039fa1d4049f885efe9f8732b19f7298a79f6868319f6676b19f55b6a39f4a44a19f363d879f3584529f28b2e59f22e88e9f1c706f9f19428c9f0c76639ed7031a9ed600aa9ed4258b9ebfb44d9e5adc459e56566f9e4b2ef19e3e2dc49e2346d49e1860da9e1370af9debfd949dc05c9f9dbc5402
  | 7, 33 => 0xa6f3a76da6e98352a6aa8094a6608c0ea65c3616a6563cc3a63f2c4fa6332d68a603d2e3a602287da5f12d82a5ed4e39a5ed1e7ba5def7aaa5d7b751a5cf7206a5c28e4ea5b36a13a577d75ba57519cca56effffa54be63aa528621ea5095e0da4f38927a4eede4aa4e10d46a4c4fe3ba4b4c121a4ae7b11a49a13d5a499e38aa494c22fa48fe6aca486a606a4711fa3a435c951a4212d34a41794aaa40b50aca3ff875ca3fc7086a3f399afa3f2435da3eb5964a3d373cba3a56a26a3978b47a39257a9a38922d9a37f7be7a37a73fba34d458fa34c1558a344e9f6a32cb193a3147353a30d2ce2a2b35b7ca2a24eeda29f9104a29245d0a284b47ea26ac20e
  | 7, 34 => 0xab555734ab36b5beab227451ab213bb8ab193334aafef900aaf5f8b3aae6feafaab1140caaa935daaa99e01daa8df529aa732844aa2cb15caa0b4a07aa07d0ffa9f3d131a9d947f8a99ee458a99c3196a994b72fa98efbbea97b7c0ca9762739a9647ee6a9585d29a92ef1eea909e4c1a8f425aba8e24e8ca8d6fed1a8cb32a4a8c9d8aaa8b61457a8a73885a89eb231a893383aa893279da85da819a840633ca83d2f6aa8309305a828f69ba822b426a81c3a5aa811c5d8a80fa957a7fbc882a7f526c6a7f31d99a7ea78b0a7d58da6a7cfd832a7c9a009a7b86670a7b45be4a7966e15a7896d58a77ce252a7509ec7a7485cd8a7470e27a732a1a6a71892db
  | 7, 35 => 0xb047d02fb0377981b0231954afd23c0cafc49eb7af9abc18af9144c2af79b774af76925faf75ff26af4dedbfaf4d19aeaf364f0eaf224626af20d37caf1cc9bcaf0c12d5aef5af7aaed6ebcfaed42ed5aeb40751ae75712bae694393ae265fb5ae18ff3dae064aa9adf352c3adec5093ad9683faad70736bad6b321fad6104f6ad3bbe89ad3b090dad096b8bacf45b22acec63f0ace974c5acc719e5acc6a2bbacba04cfacb3b561aca9b064aca06ab9ac7b9e87ac71715eac610a62ac4df83bac41cfbeac38c2aaac0421faabdcca1cabd949efabc00307abbe6e52abb3b900abb1a537aba990fbaba64548ab9f69a8ab8bcb77ab79c6cbab676f4fab5f845d
  | 7, 36 => 0xb58ba30bb57d39f3b5446adbb5121ec3b511b645b50f2cb0b4d0d4a4b4bc49c9b4b954c9b4b838bfb4abe74eb4a1ec86b47be621b44de0f5b44008a2b43f5990b432738eb41b0a9db3fdeb5ab3e7728fb3d062adb3bf8a8eb3b09514b391ac48b379f728b36df0c6b365558ab33f92c7b33f471fb322ff62b308d6f1b2fd0e45b2e06130b2d110c1b29f981cb28d5826b285abbdb27690e8b26e6205b26b0dcfb2478df1b23ecad5b2227a10b21e5031b213093db1ff7463b1fe93d5b1f9e3e0b1ce22c6b1cb86b2b1c06140b1aab58bb1976043b176cf6cb145fdc2b101c6aab0e1dcffb0d25f5ab0cf1072b09debbbb09040a4b077cf95b0746743b062d898
  | 7, 37 => 0xbb7bd45ebb75fc4ebb727797bb6820b3bb3f92c0bb245530bafa413dbaed3e7abae9d770bad4da24ba9cdb19ba558546ba460977ba423037b9e4c7c8b9c577d5b9748a1eb94d1047b9218214b91d4ce9b90b816bb868822fb85c2f59b859f422b84ec179b84d5911b837fe7bb81d78f4b810844bb7f92244b7ef6c85b7b92ec7b7ae1533b7a9ba99b793d28db75d88c1b75c39a0b75432adb751bcc3b751909cb7281d8bb72628a3b7186549b71329c5b6fcccb8b6f964b2b6e98fdcb6dcaf1eb6daf696b6d330d9b6cb1964b6be7634b69b6c10b691c424b68386c9b67c52aeb67647cbb66f714eb635de6ab62fb8d8b60f96a1b601f9d2b5bed785b593ef12
  | 7, 38 => 0xc019f768c01695c8c00c7e66bffe4a7cbffc6d2cbfe17047bfd1f35bbfcbcf73bfbe44d1bfb0cba3bfa35d49bf347acebf01fb40beffe354befa2055bee24cdcbed63309bed0d301bec33186bec0a575bea6503dbe97b2cebe70a23bbe51e5eebe4be64fbe4769d9be3fad52be2639d5be179289be110a0dbe0ade22bdeb6445bde1cfb5bddd5bacbdc9682bbdb42f56bd7e86ebbd6a8f7fbd41015bbd386403bd2fc437bd2fb554bd1c3529bccd4b3fbcc8e334bcbbca35bcb9a3e3bc87fe75bc7e8f37bc63c02abc5e7ccbbc544fa2bc398ae1bc2c003fbc28c4e9bc1a5d6dbc19ed6dbbd772e5bbcf1011bbba8ac3bba736d9bba66d37bb968f55bb80d0ed
  | 7, 39 => 0xc4f8a4c0c4ef24d3c4ee7797c496691ec46ac8f7c469c87ec465a5dcc462ab86c44cc871c4232d1ac416706bc40d9175c406f821c3e2d77bc3e02969c3d681efc3c26a3dc3b4db41c3aeb668c3ad2618c398766ec391afb2c383e608c367270ec3606443c3432490c337f1aac33077ecc31b6fd9c3117bbbc310f424c3007652c2ec71a1c2db04abc2d3426fc2bcb42dc2bc05a5c2b39fdfc2afde01c27c2edfc267cbdec26131dec25c674ac2517deac23b26dcc2363c82c2138c1cc1f9e755c1f8fe15c1eeb825c1e22be2c1d94c5fc1d4fb4bc1bc6550c1a069d3c19d30e4c1947749c13e825dc10d2575c0ffbde0c0f590b7c0d8bcdac031db64c02b94a9
  | 7, 40 => 0xc9656ec8c93c7368c937b716c934d057c91a9764c8fa8ac4c8df6e8fc8d8951dc8c6a66fc8c1bbacc8bf6cefc8a7967dc88fa312c8465139c80388e2c7fcec2ec7fb6ba2c7f451a9c7f2fb8ec7e3fd3fc7d3f23bc7b65101c7ac348bc78a443fc77b3c2bc730d938c72c9218c72863d7c71b0c31c71007f0c6dfc8e3c6d2c7e1c6c77138c6bc9380c6b11a16c6a44c39c6919570c66d7f59c667cc40c664bad1c637c9f1c60d321bc5ff83fec5eadd1ec5e5017dc5d3e588c5c67bfbc5a7e1c2c595198ec5899ec0c577bfccc572feb0c55304acc54fca04c548e825c548d783c541038bc5407cc4c5368674c52f7576c518bf53c512f6b1c510d9fac5057f75
  | 7, 41 => 0xce0f4162cdfa14d2cde52a59cde202f0cdd6b28fcdd2d617cda438cecd7f126bcd77b49dcd6ae6ebcd3bc669cd3462f8ccf052c5ccd019cfccc7daa6ccbe85adcc6e339fcc6d1337cc639849cc5ce581cc513b19cc396419cc375d6acc36f087cc1a159bcc147145cc082ef5cc03cf80cbe02962cbd77c2fcbd5b4f2cbb8063dcba7fedbcb8dd51ccb7281a8cb711f61cb51ce3acb46a5f8cb3988b3cb34f701cb2f7209cb2d7f47cb22a6e0cb08702acafe9774caefe3b0cae6a019cad3949acaaee697ca7e11e2ca6c9484ca48fbdaca0e29ffc9f9a37fc9ecc21fc9db9549c9c359b5c9be5be9c9b0660ac9af8210c99fccd0c98dd445c97fa584c96f57af
  | 7, 42 => 0xd3fa20bfd3f10f9fd39553b9d383a931d37b9b4dd35f8c6fd35ad9f4d32cd217d317dc6dd3152e0bd2f3ad55d2f22ff3d2d1a5eed2c6073ad2b80bfcd2b422bed2a903ffd29df2f9d2849381d277a55ad260d13fd23dc786d2370a95d2361075d231461dd2162300d20d1552d1efb8f3d1a05482d191abc0d17f337bd1581d0ed1145570d0ad1508d0a3555ed0776fbad045b5e6d0346fc3d027ba97d0188098d010ef66d00c244bcfec020dcfe3af21cfe37fabcfc00382cfa1a4c1cf96c9c3cf9551ebcf7d9acacf384970cf1f3ed4cf0b0317cf01a125ceefcea1ceddfab4ceb4067aceafa34ace5b02e5ce597d4cce3e5449ce3dbbbece1f1d8dce1436ab
  | 7, 43 => 0xd9680625d96359b3d9588732d957a573d939b260d931e8a7d9288e6bd91b4e74d906f914d90536a6d8e7dfa1d8c89669d8b0bc51d87f9952d85d0165d85aabdfd850f707d84ccd00d832781cd8198d9fd8080561d7e2f6add7d8277ed7d0f189d7799b21d76d9a26d7587c29d7492ad9d744500ed7322c12d7290a72d70862e2d7002001d6d35949d6b73d34d6a5bda7d68b73c0d67f4dd9d67aeb44d670e039d65cc42ed6360ac3d62134f7d6165ffad60b2572d6073c10d5f4b3e2d5de26ded5ce88c2d5cdca04d58ce416d569a9dcd55f7cb3d52bcb4ed52b0a13d520c64ed4bc76d7d46c70aad4614c63d445852fd42ea9d3d4247caad41d6596d4001a12
  | 7, 44 => 0xde9d2c44de7f46b1de74f913de41358fde312a05de23d5bfde1fa90dde1418d7ddc64cabddb7dd18dd9eb6bddd93fd71dd5eacb4dd4db3aadd420304dd2a54f0dd0995b1dd040b83dcfabaabdcf90b68dccf1ccddcc1922bdcbf3510dcb507e7dcaf7ec7dc5b4c2ddc44c054dc35b29bdc05489adbce5bdddbc7af05dbc6fcfedbc499a7dbb70f05db9b701bdb83fe16db71c496db56751ddb43194adb3a67f6db37660edb35237bdb29872fdb29855cdb23cb92db20061fdafef9a9dae9e1fadae0a906daa10b17da63c868da60bae0da5c901dda5018b2da4ab022da411fa3da3ac1adda2e6ae7d9d792fcd9caa3a2d9c29a4fd9c2325fd99b4180d9891486
  | 7, 45 => 0xe2f6af66e2f29e0ce2ef9098e2ee6b60e2da3c15e2d732e2e2cad771e298b8f8e26a8d37e2662683e250ea6ee232c2d0e22a4450e21fca1de21681bae1fd09cae1fa8566e1f91c91e1ccafbce1b6be3ee1760161e171d949e165e754e152e27ee1283faae11df5f6e10a457be0ff36c9e0f252f8e0ef862ee0e3b973e0d9cf49e0d18bdae0b9173ae0b2b2ede0a16a4de05cd451e01ebd33e00cff6edffa78b3dff5a760dfeb71eddfdba1afdfda7178dfd68d84dfd43056dfcc093ddfbea839dfb32b5bdfafa89bdfa277d1df9dc7dcdf9560dedf7c0fd5df7b7600df75e0f9df7206c2df66edf2df44a7b1df397890df204264dee29a6adede789bdeb3b729
  | 7, 46 => 0xe7b39f5ae7b0d071e7955083e76202ffe75d0324e73f702ce7283c3de712a48ae6f5a3e6e6d9419ae6d0b57ee6ca7473e6ad2c24e6a36757e6971501e695e825e69515eae65de6b5e6548bb9e63d73aee6118099e609d82ce606f433e5e2bbe9e5e14f13e5dbe277e5d45f7de5d018dfe5c83741e5c2ba49e5be7dc8e5b7261de5b44ac5e57e2587e5786fb8e56ae1b2e5499e93e5319237e5179d48e501ca94e4e88dfde4e54ac1e4d73f95e4b78c29e4aa967ae49c8a0de491a641e4625a30e45a7bffe43f1b6de43a6889e420a62fe3fab025e3ecf174e3c6ad28e3a70da7e3a5ddcee383dba9e38241c1e3760cf3e358b1ffe3212e0be31a7a5ae3018797
  | 7, 47 => 0xeca5df3cec989f45ec8449e5ec71f15dec6b46deec56a60cec497f1dec333af8ec2b22aaec297df4ec06b14dec04ee7febf03b1eebdc49dfebd9c278ebd7fcb0ebca1dd1ebc7f551ebc28ee5eb813fa8eb77735eeb628af5eb182985eb15098feafd12e2eaf7f023eaf24c7aeabec0cdeab31e8aeab1c9fdea9248f2ea8e0ff7ea8cb7d9ea81aee3ea63c2d5ea58eba1ea39f55dea0209f1e9f83c15e9cf7cc3e9ab449de995372ee9887643e97bba2fe96ff558e9503c30e93d2869e9306d3be926a1dae8e680b2e8e376bce8b2c92ce8a89c03e88c1774e8796d32e878be20e86f0f45e867be54e86349cbe8529c71e82172bfe7f96942e7e9c17be7c0b59a
  | 7, 48 => 0xf19fcd6bf19c1e9ff193a1eff17a65ebf1628d5cf15a4793f1501918f12c673ef105951df0fd6e19f0e8b557f0db47d2f0cb655ef0c52c6af09b8930f074c6f8f053c1fdf02a6079f026d3a0f02597d4f01ca677f014970eeff44d67efefa548efd4f348efaf60deef885172ef831902ef5f8e80ef321432ef0b0942eef3064deed743b2eed63fa9eeb70349eeb4af79eeb0d630eea98865ee622b56ee20b3eaee1e2c58ede856b9ede0877aedc03d67edb21186edb06ad3edae8b10ed9de86aed7d44f8ed7abd14ed56b179ed52219ced47f473ed35f865ed243597ed1a4080ed189251ed0092ebecee993fece6cd05eccef605ecc601fdecbba0bdecb4322b
  | 7, 49 => 0xf683528bf666a70df6655c2cf6535463f6338be1f6281cb5f61ecacef61da697f5e5463cf5c3fe68f5c357f0f5b9b417f5ab4c3ff59835a5f58f108cf577d637f55c3ef4f52ab2dbf5277aadf5192827f4fad81af4f9312af4ebb8c3f4e56bcbf49f240af49b46c7f469637df44d45f4f42d11bff3ef218bf3dd72f6f3b21d67f3b0d898f3a1e699f3983283f38fa371f38cf389f381f6adf377c984f360add7f33384e5f32a1730f30e72ccf30d3746f2f3ae00f2d35972f2c41b18f29edce5f2854adff261f1e3f25a5c53f25014fff23bfa06f220f913f20f2a2ef208a2b9f2000644f1fcdbc4f1ed8e22f1e7c371f1e2cc0df1d45c2af1c9ec54f1c51099
  | 7, 50 => 0xfc3650befbf65c89fbf342e7fbefb591fbec0709fbe81295fbe5e7c4fbe50f25fbe1c5f5fbc7e46cfbac7402fb89f1edfb779ff9fb52609ffb19fc8afb195303fb192d73fb12a154fae7fa4efac274d4fab495f5faabeaf1faa130d0fa72f38afa0ce30bf9daeab0f9aef702f9ac4f8ef98ede3af9876158f96feb04f966b7b2f9414bd9f9287a1cf92406b2f9050bc6f8c7e701f8ba5c5ff8b72109f8a016c6f87a4a6af87511f0f84fd4fbf84ec7eef82f3da8f80299a1f7e68aa8f7dda69af7db9c7ff7cb8231f7b3f210f77bde39f77446d5f74f43f7f743fdf9f7424647f73a66a0f72a0023f6f4a9c6f6f01bfdf6d3c780f6c722e5f68be8d3f6875a6c
  | 7, 51 => 0xfffb2919fff5eb66ffee5704ffc703bfffc6e326ffabe638ff98826cff939cefff91be5cff77da54ff6dda91ff55b127ff2325baff046885fefc3625fedfda0afecffd16feba4d5efeb8db38fea58edcfe84086cfe811e1cfe63576bfe5cb65dfe41fc05fe2b8d04fe251934fdf6b6b9fd9b65b0fd904c97fd7e81a8fd7e6f06fd7a4023fd634e2cfd4ce9b4fd3afb28fd1e6eeafd1cb528fd058035fcf8d17ffcf048affcee5721fcdeef09fcd3d19afc9f7816fc94efe7fc82fc20fc807a7ffc78f6f8
  | 8, 0 => 0x1279802811eb7ccf11d74806119811441142fa41103ead2a0ffdfe370ff073950fd4c3f50f5c5cfb0f3badb20e8414b20e589c450dfb96ef0d9cbe430d91ebc20d61f2fb0d4d98860cf91d9f0cea20e10cc7aa850bd753a90bb2ffb10b41c7720acf09dd0ab7b9ae0ab0afbb0aa9dacf0a9628be0a2e187209ee1b6f089ab0f30878675807bd347d07af559e076636a70754ea15075140fd06b07a030663442506556796065223ce059e8b170590310f05169eb004d0acec040745c603e36454036df15003601271033b05b502d5abde0296f5790291d00a024a740d01a603fb0129b75501283a1701013f3600f5a3d200dd496a0086a50c0064991500103def
  | 8, 1 => 0x22ea3ac022daf26b225c73322236825921e9d24d20df43cc2081cc61204aaf2d203e530f203cd04e2015ae6f1fd3d3851f9bef851f608b651f3d31db1ee4e3db1ee472391ebb13731e7359ed1e17d8601e08e1531d81c57f1d094b741bea35011be841c11b61a0cd1b325a461b1036f41a974b451a5d39541a45ab1d1a433cbc1a4058c31a2bfa9c1a0ece701a0dc40d19f08aad19e3604919deb3e219b1d448191531f418e3fb0a18787ffd181aa94117d7cb9517d07b001729918f16e8db1816b50ee9168a4efe1662ea0a1606144c15f86a8015f022ce1561a43a141a4f1c1415063f1413d60813b5da6d135211a21317dd2b12b8ab4112ae5da3129997eb
  | 8, 2 => 0x329cbbfb3294bf403264f194319b3e4230f26f09302ca7772fc976f62fbf18df2fa1c82a2f7655c82efbd9642eedfa852ee51d392edbd6b52ea0b9112e46479b2de85b922daad2e42d90db782d770a592d6df75a2d014b912cf3c0ef2cf085992c1543872baacaed2ba064522b48380c2af4104e2a7c85282a6cf0712a6bdfc02a5175e429e942c42964176b292df8a1291abe562889888f284db2db2775450f2774c460272770732705880d26e36c2426aa53c326a4b5bf264ea12126488ebe26396ad4262d41fb261c309d25bece64259eb53024a7e76c246ade962429651523fe6fae23afce9223a7fde62398f3102325e28c231857ea2310763b23038dd4
  | 8, 3 => 0x3ffca0873f49363a3f086e6d3ee6de3d3e9c5ebb3e277fff3e1c8eb63dff89d03d8620523d6d0b963d18fbc93d0124c93cedcf813cd7d7c23c9f3cdf3c9dc2fe3c9d75a23c8fe41f3c3d49423c39fd5e3bf3e2703bd0b7833bc2d8a43b76a7473b5624293b3c318a3b23954e3acd3e823a8b9b213a8b1a653a4766343a305add39de879e396f572d3950034038ad846e37f1b87637dd7e80378f31e8375fd1e83732d33a36f4981f36e4026d36c744ae36b6da9236ad5160366fa272363c57f436224d1b35d89aaa359aee6d357bcd57355e29ce354bc4fd3528ce7834ceb8d134744a7f34064f6c33ab0d08333d92c433193e9a330961a632e7627a32c3d3da
  | 8, 4 => 0x4ec05ebd4e79bd534e7327324e5bae794e0e9fc94de27c5e4de254b54dd111674dc27b5b4d0476064cfd734b4cd8ba054c1e35cd4bf147df4bc969994bb13b214b7591cb4b62f61f4b02825d4afc5e1e4aee73794ac0774d4a9f53ac4a6707154a3f78dc49e125c649d602e849ccf756499b08ca49148db048fa38cc4879fd83484e6acf47f69d26475141bb472e33c146e1bded46e149a24609964845c07cca457c5ed145179a8f43b9f0a343b4257143a9f8484365b3a9433f660a432891ef4309ffd84305883642b779a342815d8a4223bdb94215deda4214fad141d622d341a8390641a4b5d6413ca696410d769640db2d8b40bb28344079af6340455b7a
  | 8, 5 => 0x5d1e66bc5cde0cce5c91de815bff541c5bdfea355b2acd595abc6cf25a73054d5a437adf5a1dcce55a17fce059d66aa059d395c75943cbfb5923c1c658a5f17758905d13584e132a581fb8f65806ebe257c3519857a1024a56fffaeb56dbe56f56da22f0568ff7f15640306855f952e755df5df855bb43f755ab6c465592bd7c557f4cd954ed1c7554c1de1053b3d16b5342fdb7531915d153169294530ec13f52e996fb52de426a52942b72528ca2425275541c523dc211520a3fab51efbb6051d2062b51bb2a0f51ab7a2351a4e007515c2919514f645450a706e85059633d5038abd64fb2394c4f9b055d4f943bc44f8c57c24f717d1d4f624ff44f0fba7a
  | 8, 6 => 0x6be1bd3a6bcb63fb6bc490ee6b7c11ab6b6909ce6b58c0516b46b4d16b1be3666af785736aa2ab606a5eea176a4f22086a2a46cf69f5d2f9692e70ee6920920f68b561d0683fb3fc67f1c0d3679d352a67425c6166fb4c9166742ba766357542651506a464ffcc4e64e30e6464789948645092fc640159026381479263669d95633af0116336351163353df46329b29363275f15631f350062b43c176292bf2262623a3562542af86240ab8761f427ee61ca40086129ea2960c0164560b58bf56001a2b65fd513de5f5d13a95f492eb65f2a63495eebace45edafec85e90082e5e22a7545e1657ce5e06e6065debf6475d93d62e5d7bf2db5d6275f45d2e415c
  | 8, 7 => 0x7b25f4ae7ab597257ab2c9087aa157477a85129f7a2bf4367a14827479c9043d79a4d76c794717d67946d3e3791d9b41791304537900675a78f04d3478925775785a178978493a7f77f10ba277d135d07733bc5377211a3f76fcab1e76f0de3376f0916b76eecc3f76ec02b076db0b2e76bdf4b9766385db764e5f6175ee73ad7540089874f2245d74e1bd61749b988673f60c3a7341d2fd72b28339727daf3d72739f547263b2ee7260e48f714a8ba9710f96de70ffce1070946692707cee8d6fa6c90d6f6c29a26f69601f6ebe77696e9f1e276e38e6f66e34ebde6e1ad9ba6db8095f6d5cb0976d483b2f6d45b13a6cd622c66cbe1d396c8fa51c6bed6d23
  | 8, 8 => 0x8bc68b508bbc73f08b3e939c8b308e208aef68758ada8b1e8ab84b5d8a7994f88a59f30f8a0d10dd89f226db89beef4c897643b68968a0cb89605ac28958e8bc886bb2a5881ad29987cdddd087ca80ca877c8a9f877910e2876dd249872610b887080352867726a18635a6fc862851b985faf2fb85f48e9f8549f6d285210b03851cbe16850f030e84fbb42084e9742a83f048fb83c5bc5283833bd783233d80830766bf82d3eb9982121d0d81102355806266ad7fc0036d7fbd20fa7fb9fc427f97da8d7f5f0e0b7f4590c97f27d8097f1797dc7ecd8d627ebd26667e1a8a567db173387dad4e397d776c2f7d33ff317cd372a07bf0d3337bc86ac17b2b17a1
  | 8, 9 => 0x9b1dd7b09aec1f2b9ab0be7a9a9c46339a36658d99d7582f99bbfbc9996c23f498fcecee985a34f798553ede984899db98411d81981b7e9297a5128c97a4f387978d297c974e7317974a939b9721f5ed96fad2569690ba6e9669ad79963c456d9603a49895a996be94331b65939a9e619396353d93527dd59351acbb934043b892ef4533929a9c84928df768928cbda5927a567e9272b1cc926d751e925c0be491426eab91015b8b906d261190061e318f9d1d5f8f78512d8f6e24048f6680978f46f2108eb06ba68e7679718e4941358e35cdb08e27eed18e2374cd8e0d834f8df2ab598dce939b8d7f04bb8d6fdaea8ce77a638c8386ea8c1a6ee88bedc199
  | 8, 10 => 0xaebd223cae8d3699ae5c9576ada32de2ad85a160ad6e1b08ad1a90a7acac34b6ac8a86ebac23afedabe5308aabbe6e52ab962e79ab94b348aa87c3f1aa3f12b1aa2867c5aa21bb6da9cb11c2a98e4816a9647ee6a8e78fc4a8d69abba80d4bfda8098f40a7bb98b7a77ce252a71939e5a70b5b06a68098aea6563cc3a623790ea5cabbeaa5103ec2a499e38aa3fc7086a3f2435da309310ca2f4f716a1f16defa1c6431fa1946574a0c045e2a0b26703a07b39919ffd08839f9262399eab30d29e6bbe4b9e58572e9e3c45669de9f1209de02fb29da1794d9d61744b9d42bc1d9c97dd089c55bf839c27c3cd9bfcd7929b71391a9b56a6c89b34b1219b308e9f
  | 8, 11 => 0xbeb2f988be4f311bbe3418b4be2639d5bdd38f62bd5c9ba0bd2744b8bcb2dff7bc5e25f5bc545819bbe49247bb3f92c0bb04b807bad4da24bab08b31baa8a17cba9e7ab4ba708858ba45dd7fb97e2118b96ec08eb959c3c0b84d21e0b837fe7bb81d78f4b7a3f583b713f0d0b6edc245b6be7634b67cc233b65f3e8fb644e080b5c9ec3db59a84ddb559ed2fb52557b8b5195244b47be621b3feb3cab3f8265db354b256b32b1ae2b315333eb2dc7687b253eee6b2313513b22e7c90b210ca3fb20ffb62b18cc501b16429bbb12375bdb108215ab0f51e5bb080f6ebb07bc511b02268afb01ae1b0afebec7daf95e2ffaf935789af1123ebaef43dc2aec64c0e
  | 8, 12 => 0xd0dd3a20d0ab600ed0a7e5c1d051c79bcfe713d2cf84bc20cf6e15b1cf2fed9ecf0c769ccef7401aceecb93fceeb1ad8ce412b29cdfcbe79cdae7ca3cd6ebd58cbfcbae9cb26fa2bcb191b4cca5eb5a5c9e65a89c9e24337c9d88a90c9c8daa4c9a019fdc8df6e8fc8d8951dc7ad77bcc7a9b843c7a3ca76c7554d2ec707ac1ec6f762cbc6398efac61b5c10c5d3e588c5c226a0c5690328c52f7576c4ad7d99c4ac2c82c483e9fec4605fcec3fbe96fc3d681efc3935453c37f968dc3598a1dc31b6fd9c30bd3fac2d0e2fcc2afde01c21dcfbbc1c16a74c110cb7dc1043454c07ccfeebfa41077bf74ae55bf4172fabf01fb40bef5700abef4bb49bee065e9
  | 8, 13 => 0xe25263cde1ccafbce1b94d76e1283faae0f3695fe0d9cf49e07b344ee04a17a1dfeb09c7dfb32b5bdfa5c541df7fbf91df6d0221dee29a6adede789bde7f8515ddd7f9c9dd9de376dd547ea2dd1bb31cdd0995b1dc240579dbeeb34dda8008d2da7890dfda52a0c6da26b2c9d9ed2281d9eccea3d9e7a089d9b9b7a8d988b69cd96359b3d8f62b1fd8e7dfa1d8dd76c6d8c00a96d8653959d86400d8d863d13ed7c2c847d7c0c947d7661623d6fe6644d69e993fd64007d5d62ad27fd5d7c256d5d13c99d58853add56748abd4f736c8d4e47617d3c1c38ed3a21f4ed38eac86d355d4ffd30f653ad2f3ad55d27a66b2d229a3e5d1efb8f3d1d3f658d1786b89
  | 8, 14 => 0xf50771aef4535bf8f3e60244f33b5fd0f2e571d9f2854adff22186e7f20a7ebff1c7ebb4f1c1f496f17a65ebf15afe71f14d1f92f11d8484f0c5c7cbf053c1fdf0107b11efeaeca8efdfd1c7efdef6d4ef0e3eb4eec76f65ee6bbfe2ee570e7dee22ff53ee185818ede64ad6ed5ae6a4ed5612f6ecfeda8bec848404ebb77889eb7a065aeb3fcd10eb0c9569eaf7dac4eabec0cdeabceb59ea9e47f9ea782c38ea72c195ea555bf2ea04555ae9f23fa9e9d3bc26e9b38944e8f19d4fe8b54ab1e812cbdfe7a75556e7283c3de7199440e606f433e5c6ac76e5b5122de575a6eae48a3599e4763a0be45c7de4e4402e8ee33582dbe2f7dbbfe2e453e9e2897b1e
  | 8, 15 => 0xffcceadcffabe638ff8b32caff3df527fefc312dfef2bd64fed37441febf47eefe809189fe091979fdf560cffd875a02fd75d7f8fcf8d17ffceb370cfce2758bfcb4afe6fc7cb7dbfc3e0176fbefb591fb192d73fab495f5faa130d0fa6ea56dfa4dc81bf9824cb5f8b72109f80ff336f80fe67ff7fbcecdf7e68aa8f734b506f725d631f6e94291f6657479f637ead7f62cba88f5493ef0f5210d0e
  | 9, 0 => 0xf33b5fd0dd9de376c3d681efc2afde019b34b1218a7994f87e1a8a56764e5f6161ca40085e22a75451bb2a0f4aee73793e277fff2eedfa851606144c1561a43a1142fa41
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1200006424c930200002424c93020000000000003000000000000e000000000000000000000c8101
  | 6, 0 => 0x21000000000002106000000000a100000000000a10600000524402020000000006103000000000000e00000000121040000000105103000000480e2010000052041201000000000000b000000000a104000000280620100000000000130000000105103000000000e105000000480a2010000004806202000005250c2000000000012106000000480e20000000000c1103000000000000a0000000000003000000000610300000001091060000001802200000000380a200000000180220000000001051030000000002106
  | 6, 1 => 0x100000054041200000000000610400000314c4201000000000e10600000000021000000004806201000000480a2000000010440202000000000001200000520c12010000000000007000000000a1050000000002102000000000e100000000000001200000304c02010000000002103000000000000a000000480e2010000003806200000000000000a000000000a103000000000e10300000000c110300000000000070000000909202000000000e100000000380a2010000000012100000000000a10600000000c1103
  | 6, 2 => 0x1051030000010440200000000480e20000000000121050000004806201000000000a1030000000012103000000000e102000000380a200000000000000f00000000000050000000109106000000000000800000000021000000000000004000000000000e000000000a102000000000000e0000002802201000000000000a000000000000e0000000006100000000000e1060000010440202000000000000d00000000061060000000002103000000000e1050000000000012000000000a10300000000061030000003806202
  | 6, 3 => 0x610200000000000100000000000005000000000000600000000121030000003802201000000000e106000000000000c0000000105103000000000a10100000000c810100000000021030000000012102000000480e201000000000e1040000000012101000000000a103000000000e103000000000a1050000000012100000000000610300000048022000000000006105000000000001100000000061010000000002103000000000a100000000000000b00000028062020000002802200000003248120200000524c0200
  | 6, 4 => 0x100000004802200000000380a20100000028022000000000006105000000001210500000520c12010000000000004000004248120200000000121030000000105103000000000001200000028022000000003802200000000480620000000000000120000000006100000000000a1030000001802200000000000a10300000534402020000000109106000000000000800000000c9106000005244020000000000000030000003806200000005310120000000000021010000000109106000000000a10600000000c1103
  | 6, 5 => 0xa106000000380a201000000000e1010000000002102000000010910200000520412010000003802201000000000000f000005310120000000018c9202000000000e10600000534402010000002802201000000000610600000028062020000000105103000000000a103000000480e2020000000000009000000010510300000000121030000003802201000000480a202000000000000f000000180220100000520c1201000005444020000000000000000000004802200000000010910500000000021050000004802201
  | 6, 6 => 0x380a20200000000061010000053440201000000000000e0000000006103000000001210300000000121030000000002105000001044020000000530412000000000006103000000000610300000000c81010000054440200000000000000d00000000000120000000105103000000000000e00000001091050000001802201000000000a103000000180220000000000021000000000000013000000000610300000520c120100000001091050000001802200000000000000a0000002806201000000000a1050000002806200
  | 6, 7 => 0xe106000000000210300000524c02000000000002104000005008520100000540412000000004802201000000000000b000000000000a0000000012103000000000a106000000000a10000000008c9202000000000a1010000000000010000001044020100000000000090000000000008000000000210300000000121030000000002103000000380220200000104402010000003802200000000000000a00000000061060000002802202000000480e201000000000000e0000000012100000000000e1040000002806201
  | 6, 8 => 0x10910600000048c8201000000000e103000000000a103000000000610300000540c92000000000000005000000000000300000000061040000000101100000005304120100000019092020000000000008000000000e1010000000000001000000000a10300000540c120100000000121030000003806202000000000a1000000004806201000000000610600000000061000000004802200000005444020000000104402000000000000000000000010510300000028062020000053041200000000000a106000000000000a
  | 6, 9 => 0xa106000000480a201000000380620100000000c810100000028062010000000006100000000000a103000000000e106000000380620100000028062010000000006106000000000e1000000003806200000000000e1060000001802200000000000a1030000054041200000000000000b00000524c020000000314c42010000002802202000000000e10400000540412010000004802202000000010510300000524402000000000006100000000480a201000000000210100000524c02000000000109105000000480a200
  | 6, 10 => 0x540c120100000008c8201000000000000a0000001802202000000480a200000000000a1050000000006103000000010910600000000c0104000000480a200000000480e2000000000012106000000480620000000524c0200000000000e10500000540c12010000000000010000000380a20000000009092020000000000002000000000210300000028062000000003802201000000000a10300000000061050000000109106000000000000000000000021000000003909202000005404120200000540c12010000054440200
  | 6, 11 => 0x121060000002806200000000000e10500000424c9202000000000e105000000000a103000000000001000000000000000000002806200000000000e10000000000061030000003802200000000000a10000000000021030000052440202000000180220100000514c0200000000000a1020000001909202000000010910600000000021040000054041201000000000000800000520c1201000000000a1010000003806201000000000210300000008c820100000524402000000000109106000000000e1030000000012103
  | 6, 12 => 0x6102000000001210500000000c1103000000000a10600000424c920200000000000100000053041200000000000a10500000001091060000000006103000000000000a0000003806201000000000000c000000480620100000540c120100000028022010000000006103000000000000b000000000a10600000000121060000004806200000000001210000000000061050000053440201000005250c2000000004806201000000000210300000001091060000054041201000000480a20100000048062000000053440201
  | 6, 13 => 0x2103000000000000a000000000001000000000c110200000001091050000000105103000000000000000000038022020000000105103000001044020100000000c81010000000012102000004050020000000000000100000000002101000005304120000000000061000000000000014000000000610300000000000100000000002103000000000000300000000121030000003802200000000380a20200000001091050000052041201000000480a200000000380a200000000000610300000000061000000000002104
  | 6, 14 => 0x4806200000005204120100000520c1201000000000e1050000003806200000005204120100000038062000000000002103000000480220100000314c420100000424c9202000000000e106000000000210300000000c110300000524122020000002806200000000180220100000000121050000000012105000005250c2000000000002106000000000a101000000180220100000304c020100000530412000000002802201000000000610600000000021000000001802200000005404120100000000c11030000041504200
  | 6, 15 => 0x61030000000105103000000480a201000005344020200000000021010000004806200000004150420000000000000100000000006103000000000a103000000000000500000048c92020000040500200000000480620200000018022020000004802200000000480a2020000053041201000000000000f00000018c92020000000002101000000000e10300000001051030000002802200000000000210300000000000100000054041202000000000a10300000540c9200000000000610300000001091020000000000003
  | 6, 16 => 0xc110300000514c020200000540412020000000002103000000000e10300000000000070000000006103000000000e1030000004802201000000000000e000000480620200000000000100000000000000000000000210500000039092020000000006103000000000a100000000000e1060000004802200000000010510300000000021030000000002103000000380220100000415042000000000000012000000000a106000000000e103000000000e1060000000000009000000000000100000001091050000000000010
  | 6, 17 => 0x480e2020000054440200000000000210300000000000100000000000010000000480a202000000010510300000104402010000000105103000000480e20000000424c9202000000280220000189540c130200000000000090000003806201000000380a200000000180220000000000000030000052041201000000000a10400000008c92020000001802201000000380a2010000000000014000000180220200000000c11030000000002106000000001210300000028022020000053041202000000000a1010000000012106
  | 6, 18 => 0xa0000002802201000000000210100000000000070000053041202000000000210300000018022020000000000005000000010510300000028062010000000041100000000000a106000000000e106000000380a2010000004802202000000000e10300000405002000000002806201000000000000e0000032080201000005444020000000018c820100000304c02020000000000008000000000e101000000000000f00000524c02020000052440200000003208020100000018c820100000540412010000000006105
  | 6, 19 => 0xe103000000380620000000000121060000000006104000000010510300000000061030000054041201
  | 7, 0 => 0xc810100000000121030000000080101000000000e1000000000006103000000000e10400000000121060000000002101000000000000400000000061000000000006105000000000e101000000000610300000038022020000000002100000000000000700000001051030000000006102000000000000000000000c110100000000c010500000000c010200000000061050000000002103000000000210600000001051040000000040101000000004110000000530412010000000006103000000000000e0000000000005
  | 7, 1 => 0x1210200000001091020000000006100000000000e1030000000109102000000090920200000540c120200000314c42010000000109106000000000000900000000000000000000002101000000000a1040000000000000000000000e1030000000000001000000000000300000001091020000000000000000000010c10200000000000070000000000001000000000000a00000000000030000000002101000000000000600000000c510100000000021030000052041201000000000000000000000000070000000000006
  | 7, 2 => 0x210000000000000090000001802201000000000210000000530412010000000000000000000480620000000000000010000000006100000000000000100000000000080000000002101000000000000e00000000021020000000000003000000480220100000000000040000000000010000000000000300000520c1201000000001210000000000c11030000000104101000000000000300000000021060000000006102000000008110000000028062000000000006103000000000e101000000000e1000000000000000
  | 7, 3 => 0xa101000000000e1000000000000003000000010510000000000c5100000000000000200000000c5102000000000610200000000021050000000002105000000000000b00000000021060000000000007000000001210100000000000000000000006102000000000e1010000000000012000000000001300000000401010000000012102000000000000200000001051030000003806200000000000e103000000000610100000000000050000000081102000000380a20000000000021050000000000003000000000000a
  | 7, 4 => 0x40102000000000210000000000c510100000000c5101000000000210200000000c01020000000000002000000000000300000000000040000000006105000000000610000000104402020000000006105000000000000b000000000000200000000021020000000000010000000000610600000000000020000001802201000000010910000000000c11020000000000004000000480e20000000000000010000000002100000000001210600000520c120100000038062000000000000002000000000e1000000000000012
  | 7, 5 => 0x61020000000000007000000380620000000000021000000004806200000000000a102000000000000b0000000000006000000010910200000000c010100000000061000000000006102000000000000900000000c1102000000000a101000000000610100000000000070000000012106000000000000b00000000061010000003806201000000001210100000000c4101000000001210300000000000030000000101100000000000000f000000000001000000000061000000001802200000000000000a000000000000e
  | 7, 6 => 0x500000000000030000000000003000000000a1020000000000009000000000000000000000061000000000002102000000000610000000048c92020000000000003000000000a103000000000000f00000000000060000000002101000000000a10300000000121000000000002100000000000210200000000000050000000000003000000180220200000000021000000000012102000000000210100000000c1103000000000000800000000000000000000000004000000000e10000000018022010000000002102
  | 7, 7 => 0x2103000000000a100000000000000700000000000060000000080101000000000000f000000001210100000000000000000000100102000001044020200000048c820100000000c010500000000061030000000006100000000000610000000000021000000000006101000000000000700000000121020000000109105000000000e101000000000a1050000000000005000000000a1050000000080101000000000610100000000c010500000000121050000000012101000000008410100000000851020000000002101
  | 7, 8 => 0x210100000000c41010000000000001000000000a101000000000a10000000000000070000053440201000000000000600000000c81010000000002103000000000e103000000000a10300000000c010100000000021010000000002103000000000a1020000000085100000000280220000000000021030000000002100000000000000000000000c910200000314c420100000000c01010000000012101000000000e100000000000a103000000000000300000000c5101000001044020000000000000030000000000006
  | 7, 9 => 0x4010000000000021000000000006101000000000e10600000000c01010000054041202000000010910500000000021030000000006106000000000000e000000010c1010000000000003000000000e10200000000000000000000109105000000000000e00000000000050000004802200000000000e100000000000a100000000004010100000000000000000000000000000000000a105000000000e100000000000000e0000000000000000000480220100000000c0104000005344020200000000061040000000012100
  | 7, 10 => 0x6000000000000300000000000060000000006100000000000000300000000000050000000002105000000000a102000000000610300000038062000000000012102000000001210100000000021000000000000001000000000000500000000000020000000002102000000000210100000000c910200000000c5102000000000000000000000000050000000100101000000000610300000000021000000052412202000000000210100000000000080000000006102000000000000600000000000020000000012100
  | 7, 11 => 0xe101000000000210100000001001010000000000003000000000e103000000000210600000000000080000000012103000000000610100000000000060000000002100000000000210400000000000090000000006103000000000a10300000000121060000000012101000000000e1060000000000002000005241220200000000c0100000000010c101000000000e103000000000e10000000000000010000000012100000000001210500000000061020000000081100000000000000300000000021060000000000008
  | 7, 12 => 0x2105000000000a10000000000851000000000002100000000000000a000000010c10100000000061020000000108101000000010910200000000021020000000000001000000010c1010000000000006000000000e103000000000610000000000000010000000000007000000000001000000000401010000000002105000000000a10100000000061010000000000004000000010010100000000000000000000085100000000380220000000000021040000000000001000000000000000000000c91020000000000014
  | 7, 13 => 0x610200000000c01020000000085100000000000e101000000010110000000540c120200000000000080000000041100000000280220000000000000070000000002102000000010c10000000000000050000000000007000000000000500000000021000000053101200000000000610100000000841010000000080101000000000a101000000000000f0000000006101000000000a1050000000000012000000000e10100000000021010000000006102000000000e101000000000a10300000000021010000000105100
  | 7, 14 => 0x8410100000000121000000000006100000000380a20000000048022000000000012106000000000210000000000c0101000000000000100000009092020000000105100000000010c101000000000210300000000c8101000000000210100000000000130000000002100000000000000500000000000050000000012101000000000210600000000000030000000002101000000000a10500000000c01050000000006105000000000210000000000061050000000006100000000000210300000028022020000000000003
  | 7, 15 => 0x2106000000000000b000000000610000000000000050000000000004000000000210100000104402010000000000003000000000e100000000000610400000000000050000000000009000000000000200000000061020000000002101000000000a10100000000000040000000000008000000000000300000000000120000000000012000000180220000000038062010000000006101000000000a10600000000c41010000003802202000000000a1000000000002100000000001210200000000000070000000000004
  | 7, 16 => 0xe105000000000e10100000000c5102000000000000d0000053041200000000008510200000000061060000000006100000000000000a00000000021020000000012102000000000000600000000000030000000105103000000000e101000000000610500000000000000000000000006000000380a20200000000000030000000000010000000000a10500000028062010000000000004000000000a106000000004010100000520412010000000012101000000480e200000000000210000000000000080000000002101
  | 7, 17 => 0xb00000000000030000000012103000000000a1010000000002103000000000210300000104402010000000006105000000000000e000000000a100000000000610000000000c9102000000010010000000000c9102000000000000f00000540412020000000000005000000000000e0000000000005000000000a1040000000040100000000000210400000008c9202000000000e1000000000105103000000000610100000000c81010000000105103000000480a202000000000000500000000021010000000000003
  | 7, 18 => 0xa106000000010810100000000000050000000012104000000000e1010000000000008000000000000100000544402000000000000012000000000000f00000000000070000000002101000000000610000000000c4100000000000210000000008c820100000000000030000000006101000000000610000000000000050000000006102000000480e2020000000002103000000000000700000000121010000000000001000000000a106000000000a1000000000000003000000000210200000000000000000010440202
  | 7, 19 => 0xe102000000000000d00000000c1103000000000000a0000000000012000000000610100000000121020000053101200000000000a10200000000000040000000000000000000000e101000000000000d000000004010100000000c510200000000000050000000000004000000000000000000000000060000000002103000000001210300000028022000000000000008000000000a1010000000000008000000000000a0000000000001000000000610000000000021010000000012103000000000a1010000000012100
  | 7, 20 => 0x61000000054041202000000000a104000000001210300000000c110300000000000010000000000006000000000000600000000061030000000006100000000004110200000304c0202000000000a1010000000000006000000000a1060000000012100000000000a1020000000000008000000004110000000000c410200000000841010000000000014000000480220000000000000000000000000003000000008510000000000121000000000000010000000000000500000000000080000000105100000000000a104
  | 7, 21 => 0xc91020000000012100000000000e103000000000000300000000841010000000002103000000380a20100000000121010000000000007000000000000f0000000002100000000000000e00000000c010400000000c010500000000121030000000006105000000000000a00000514c0202000000000000300000000021000000000000009000000000210400000000121040000000041100000000000610100000000000050000000006103000000000e1020000000006100000005404120200000000021020000000006101
  | 7, 22 => 0x210100000001091020000000000004000000000e101000000000a10000000000000000000000000001000000000a1030000002802201000000000000e000000000610200000000000030000040500200000000000000f00000018022020000000000004000000000e103000000000210500000000811020000000006104000000000a1020000000000002000000000a10300000001001010000000006100000000280220000000000121040000000000003000000180220000000304c020100000000c81010000000000009
  | 7, 23 => 0xc4100000000000e1010000000006105000000004110100000314c420100000001091020000000000007000000001210000000000061060000000002100000000000000e0000000006101000000000610000000000000000000000040102000000000000a000000280620200000000c01010000003806200000000480220000000000000020000000000005000000000a105000000000610300000000021020000000040101000000000a104000000000e1040000000000006000000000610500000000121060000000002106
  | 7, 24 => 0x40000000002100000005304120100000000c01010000000104101000000480220100000000021040000000000004000000380620200000000000060000000000009000000001210300000000000090000000006105000000000000400000000000080000000006106000000008510200000000000020000000080101000000000e101000000000a1050000041504200000000000000500000000000070000000006101000000000e105000000010910500000000121000000000109105000000000000b0000000000001
  | 7, 25 => 0xc010100000000061000000000012100000000000000600000000c8101000000000a1020000000006100000000000610100000000000030000000012101000000000610100000000000050000000006101000000000610100000048062020000000109102000000000a101000000000001000000000000040000000006106000000004110200000000000030000053101200000000000e104000000001210200000048062020000000000003000000010c1010000053041202000000000210200000000061010000054440200
  | 7, 26 => 0xc0101000000380a201000000480e20200000000c010100000000061010000000000005000000000000200000000000030000000002106000000000000000000000021040000000006105000000000000400000000121030000000000006000000000e10000000540c12010000000012102000000000210100000000121010000000006106000000000610000000000021000000000109105000000000001300000000c9100000000000e1050000054041201000000000a1020000000000003000000000610100000000c4101
  | 7, 27 => 0x2101000000010910000000000021000000000109102000000000e1040000000000007000000010510200000000000080000052041201000000000000600000000061000000000000009000000000000e0000000105103000000180220000000000061000000002802200000000000e10200000000c0105000000000000100000000c4100000000008510000000000000040000000000006000000000000000000000061020000000006106000000001210100000000000060000000000001000000000e1020000000000006
  | 7, 28 => 0x53041202000000480a202000000010510300000000061000000000002103000000280220200000000061060000000000004000000000610200000000000050000000012103000000380a2010000002806201000000000a105000000000a1060000000006103000000000000300000540c12020000000002102000000000000800000048022000000010440200000000008110000000000061040000001802200000000000e10100000540c1201000000001210300000531012000000000000007000000000e1000000000006102
  | 7, 29 => 0x48062010000000000008000000380220200000000021010000000000010000000380a20100000000c010500000000c510100000000000080000000105104000000000e10300000000841010000000002102000000000000800000000000050000000000007000000000610600000000000120000000012101000000000a10000000000021030000000000012000000004110000000000000030000000081100000000000e106000000000e100000000000000200000000c0104000000000610400000000000030000000000006
  | 7, 30 => 0x380a2020000000040102000000000e106000000000000000000000061010000000000003000000000a104000000000000e0000000002102000000000001200000000061020000000006100000000000e1020000000012100000000000000600000000000040000000006102000000000a101000000000a10300000001091000000000002104000000000000200000544402000000000002100000000180220000000000121030000000041100000000000e1000000000002101000000480e20200000000000040000000000009
  | 7, 31 => 0xa104000000000000e0000000000000000000000e101000000000a1010000000084101000000380a202000000010410000000009092020000000000004000000000000000000000000010000000000012000000000a1060000000000006000000000000100000000021020000000000000000000000e1060000000000004000000000e104000000001210100000000841010000000006105000000000000300000000061050000000002103000000000210600000001091050000000006104000000000a1040000000108101
  | 7, 32 => 0x531012000000000000000000000000e106000000000a1030000000000001000005444020000000304c02010000000000003000000000001300000540412010000000000000000000000000800000000000050000000000000000000000610200000000000050000000000005000000000000f00000000c010000000000061000000000000007000000000e10300000000000060000000000006000000000000b0000000002100000000000610500000000c910000000001091050000000105100000000480a2010000000041102
  | 7, 33 => 0x210600000000021010000000000008000000390920200000000000080000000012101000000004110000000000000030000000109105000000000610200000001091060000000084101000000480a20100000000000070000000000006000000000210000000000c0100000000000000200000000000070000002806201000000000e10100000000121020000004806202000000000a106000000000000b0000000002100000000000a10100000000000010000000012104000000000210100000000061020000000109106
  | 7, 34 => 0xc410100000000000010000000000012000000480e201000000000a105000000000a10200000000c510200000000061010000000000000000000000610100000314c4201000000000a1060000000000003000000000e1060000000002102000000000000600000000000100000000000001000000000000700000000c110200000000021010000000002101000000000e100000001044020000000000c110200000000121000000000000000000000000a105000000000a1000000000000003000000000a1010000000000001
  | 7, 35 => 0xe000000000000500000000061010000000000002000000000e101000000000e1000000000002106000000000e1010000000012103000000000000f0000000002100000000000a10200000001081010000000000000000000000000a00000001091060000000012103000000000000300000000c11030000000000008000000001210000000000c5101000000000e104000000000000b00000000000120000002806201000005404120000000000000050000000041100000000000e10100000018022000000000012105
  | 7, 36 => 0x6102000000000610000000000121020000000104101000000000000300000000021010000000040101000000000e102000000010c100000000380620100000000c4101000000180220200000000121010000004806202000000000000000000000c41000000001802202000000000610300000000121000000000000009000000000e10000000000000090000000000003000000000610500000000000010000000006106000000000210300000000411020000000000010000000000210000000000c11030000000000005
  | 7, 37 => 0x6000000010910600000000000060000000109102000000000a10100000000021040000000000003000000000210200000000121010000000000010000000000a1000000000000006000000000a100000000000a102000000000000e0000002806202000000000e1010000000000008000000000a1040000000000003000000000e100000000000000f0000000012105000000001210000000001091020000000000003000000000000f000000000e1000000000000003000000000a1000000000000005000000000e105
  | 7, 38 => 0x500000000000030000000012105000000000210300000000021060000000000007000000000000100000000401020000000000002000000000e100000000000a10000000000000060000000006104000000000e1020000003806202000000000001200000000121040000000006102000000001210100000000411010000000000005000000000610400000000061000000000105103000000000a1030000003806201000000000000b00000000121000000000000001000000000a10200000038022020000000105103
  | 7, 39 => 0x3000000000610100000104402010000002802202000000000210200000520c1201000000001210000000000000040000000000000000000000000e00000000851020000000000006000000000610400000000000030000000000004000000000e102000000000a100000000380620200000000021000000000006100000000000e105000000000210200000000c51020000000109102000000000610600000000c910200000000000020000053440202000000000e102000000000a10300000000000000000000002100
  | 7, 40 => 0xa10000000000061010000000006106000000004110200000000000000000003802202000000000e1010000001802201000000380a20000000000121040000000000005000000480a20000000000121000000000000006000000000e1000000000002100000000190920200000000000010000000105100000000000610100000000021010000053440201000000000000300000000000030000000109105000000000e101000000000000800000001051030000000000001000000010410000000000401010000000006101
  | 7, 41 => 0x1044020000000000000020000000012106000000000e101000000000610500000314c42010000000002100000000000610000000000c01010000000000006000000280220100000000000060000000000009000000000000a00000000000040000000006101000000480e20000000000021050000000006102000000000a100000000480e2010000000006105000000000e1000000000080101000000001210000000048062010000000000006000000000e1010000000109105000000000000100000000000080000054041200
  | 7, 42 => 0x30000000000003000000480e20100000000c810100000001091020000000000003000000000a1010000000012100000000001210000000000c1102000000000e10100000000061050000000006105000000000610200000000000060000000000005000000000000800000000061060000000006101000000000001000000000c01000000000000010000000000000300000000121020000000000009000000000210100000000121000000000000009000000000e103000000000000100000000000040000000002100
  | 7, 43 => 0x314c42020000000000003000000000000600000000000060000000002101000000000000f00000000000010000000000003000000000a104000000000000f0000000000008000000000610200000000021010000000000005000000000000300000000061030000000040101000000280220100000000121010000000012103000000000a1060000000000012000000000a104000000000000300000000061000000000104100000000010910200000000000050000000000000000000000e10100000000c01010000000000003
  | 7, 44 => 0x1210400000000021020000001802202000000000a100000000000000600000000c810100000000121020000000000001000000010c1010000000000005000000000e1030000000000004000000000a10100000000121020000000000006000000000a10200000048022020000000012106000000001210000000000021030000000012104000000000000100000038022000000000000009000000001210200000000000000000000006100000000000000f0000000006101000000000000a00000000121060000000006105
  | 7, 45 => 0x544402000000000006100000000000a100000000000e10200000000000050000000109105000000010910600000000000050000000000004000000000e100000000000610400000000000030000000006100000000000610200000000000050000054041201000000000000000000000061040000000006101000000001210000000000061050000000006101000000000a100000005250c2000000002802201000000000610000000000121010000000000001000000480e200000000000e10100000000000040000000000002
  | 7, 46 => 0x10c100000000000000300000000121000000000006100000000000a1000000000000012000000000a1060000054041200000000000a1000000000002101000000000000200000000c9100000000000000f000000000001000000000021050000000000003000000380220100000000121060000000000005000000000e1010000000012103000000000001000000000000000000000000013000000000610200000000c110200000000851000000000909202000000000000a000000000a102000000000e1000000000002101
  | 7, 47 => 0x8000000000e10100000000061010000000006105000000001210000000000061030000000012106000000000e1020000000085102000000000e10100000000021000000053440202000000000a1030000000012100000000280620000000000061000000000000005000000000a1030000000000005000000000001200000000c91000000000000004000000000000e00000104402000000000012101000000000210400000000000050000000000003000000480a2000000000006104000000000e1020000000000003
  | 7, 48 => 0xe101000000000210300000000851020000000006101000000000000b00000048062000000000109106000000008010100000524c0202000000000a1020000000012102000005404120100000000c01000000000000008000000001210000000000000090000004806201000000000000500000520412010000000006100000000008410100000000000080000000002102000000001210400000000021020000000006101000000000a106000000000000400000039092020000000002101000000180220200000000c1103
  | 7, 49 => 0xe1020000000006101000000000000100000001091050000000002101000000000a105000000000610100000000061040000000006102000000000000000000000000100000000000009000000000000500000000c01000000000006100000000000610100000000000010000000006102000000000a1040000000002102000005404120000000001051000000000006100000000000e1010000000006101000000000a10100000000000090000003909202000000000000d000000000a103000000000e1060000000000003
  | 7, 50 => 0x53440202000000000000f000000000000300000000000120000000002100000000010910600000000c5100000000000000400000000c410100000000000080000000006106000000000210500000000021020000000012104000000010010000000000411020000000000009000000000000e0000000000005000000000000800000001051020000000041102000000000000b000000001210500000000061050000000040100000000010510000000520412010000000000012000000000a10200000104402010000000000004
  | 7, 51 => 0x210200000000c010100000001001050000000006104000000000000300000000c8101000000000e10100000000000030000000000005000000000001200000000000030000000002103000000000000f0000000006106000000000e102000000000610000000000061020000000006100000000000e102000000008510000000000c01050000000040102000000000a10100000000000000000000012100000005250020200000520c12010000000006103000000000000900000000021000000000002101000000000e102
  | 7, 52 => 0x600000000000090000000012102000000000610000000000121050000000000009000000000000700000000000080000000084101000000000000d0000000000009000000000610200000000000120000000002104000000480a2000000000000009000005250c202000000000e101000000010910500000000000000000000109102000000000000600000000000030000000006100000000000e10100000000000060000000000010000000000000300000000c5100000000000000200000038062000000000012103
  | 7, 53 => 0x30000000040101000000000000800000028062000000000105103000000000610200000000c510200000000000060000000006100000000000a10200000000c11030000000006100000000000a1030000000040101000000000a100000000000000500000000c8101000000000a100000000000a101000000000a104000000000000300000000c110300000000061000000000081102000000380220100000018022010000000000003000000010910200000000c0100000000000610100000000121050000000006105
  | 7, 54 => 0x610100000001001000000000000004000000000a10300000000c510000000000061000000000002104000000000610300000000061060000000006101000000000210000000000121000000000000008000000000a106000000000610000000000000000000000012104000000000e1050000000000003000000000000900000000851000000003802201000000000000700000000000070000000006103000000010010500000000000060000000002101000000000a1050000000002100000000000000600000000c9100
  | 7, 55 => 0x610500000000000000000000000012000000000e10100000304c020100000000021020000003802200000000380a2010000000109102000000001210100000000000020000000000012000000000210600000000061000000000000005000000000000700000000000010000004802201000000000000000000000401010000000000003000000480a20000000048062000000040500200000000010010400000001091020000001909202000000000a10200000001051000000000002101000000000e1020000000000003
  | 7, 56 => 0x40000000000004000000000210100000000000070000000000008000000000e10500000000000030000000000006000000000210000000000061000000000006106000000000000500000000021020000000000006000000000000800000000021020000000000006000000000e1000000000006101000000000e10200000534402010000000002102000000000000500000530412020000000002103000000000e103000000010c10000000304c02020000000002104000001044020000000000061010000000084100
  | 7, 57 => 0x10000000000a103000000000e105000000000e10000000000000010000052412202000000000000f000000090920200000314c42010000000000006000000000210100000000c0104000000000610400000018c92020000010440202000000000001200000000000040000000000003000000000001200000000000030000000002100000000008410100000000c41010000000085102000000000000700000000401010000000006102000000000a1000000004802201000000000e10000000000000020000000000012
  | 7, 58 => 0x480220100000000000010000000006100000003208020100000018c8201000000000000300000000000060000000000005000000000a101000000000000e0000000012102000000000a103000000000000f0000000000004000000000000200000000061020000000000005000000000000700000000000050000000002101000000001210000000520c120100000000021000000000006105000000480e2010000000002101000000001210400000000061020000000000006000000000000500000314c42020000000002106
  | 7, 59 => 0xc4101000000000e10300000000000070000000012104000000000000d0000000000000000000000e101000000000000300000001041010000000002106000000000000f0000000012100000000004110100000540c1202000000000000600000000c91020000000002100000000280620000000000c81010000000000004000000000a1030000000000004000000000000300000000061010000000002101000000004010000000048022020000000000001000000000a10600000000411020000000002101000000000a104
  | 7, 60 => 0x10910600000000000030000000000003000000008510000000000000070000053041200000000000000900000000021000000010440202000000000000700000000000060000000012103000000000000400000048062000000000000014000000000000f00000000000040000000002102000000000a102000000480a200000000000000800000000000050000000002100000000000e1020000002806200000000000000800000000000100000000000008000000000a100000000180220100000001051030000000012101
  | 7, 61 => 0x380a20200000000061020000000080101000000000000100000000000060000000006100000000000e10200000000c4101000000000001000000000061000000000006103000000000610400000000c1102000000480620000000000021010000000012100000000001210300000001001010000000002103000000000000300000314c4202000000000000900000000000020000000012100000000010510000000000401010000000012103000000010510300000000000000000000000003000000000e100
  | 7, 62 => 0x200000000021010000000006101000000000000700000000000060000052440202000000000e103000000010010100000000121000000000012106000000000610300000028062010000000000003000000000210300000000c510200000000061050000000000003000000000210000000000000060000000084101000000000a104000000000e10400000000c8101000000000a100000000000000700000000000120000000000004000000280620000000001091020000000002100000000000e1000000000002105
  | 7, 63 => 0x210200000000000060000000040101000000000e103000000000001000000000000000000000000001000000000a102000000000610100000000061050000000109102000000000a1010000000012104000000008410100000000c910200000000121000000004806200000000000e1010000000000005000000000000000000534402010000000006102000000000000a00000000000020000000002103000000000000300000000061030000000080100000000000e10200000000c010200000000000050000000006106
  | 7, 64 => 0x3000000000e1020000000012101000000010c1000000000002105000000000000200000000000030000000006105000005304120200000000401000000000000011000000000e1050000000000003000000000e10600000001041020000000002102000000000000e00000000000060000000000004000000000210500000001091060000000000000000000000001200000000c01010000000002100000000000000600000001051000000000000005000000000e103000000000000a0000000000003000000000a101
  | 7, 65 => 0x21000000000000001000000000e100000000000000400000000000030000000000004000000001210000000000000020000000101100000000000e104000000000e10300000001051030000000006101000000000000a000000000000a000000000210100000000000030000000109100000000000610300000000000040000000000003000000001210100000000061000000051500202000000000000f0000000000003000000000000400000000061010000004806201000000000610400000000000020000000000006
  | 7, 66 => 0x2103000000000610400000000021000000000012100000000000000d00000000121020000000000007000000000e101000000010910200000000801010000000000001000000000610100000001001010000000000006000000000000b000004050020000000000061000000000000002000000000a106000000000e103000000000e106000000000e1000000000000004000000280220000000000000100000000006106000000000000600000001091060000000000004000000000a10000000000c11030000010440201
  | 7, 67 => 0x12102000000000000600000001091050000000000010000000000000600000001091000000000002102000000000000a00000000000000000000000003000000000000f00000038022000000002806200000000000000400000000000050000000000002000000000e10000000000021010000053041200000000000610200000000121000000000000006000000000e1060000000000001000000000e100000000001210100000000c010500000000061060000000006102000000480220000000000c0104000000000a101
  | 7, 68 => 0x480620000000000000080000000000000000000000610200000000000100000000006106000000000000900000000000010000000012100000000000000800000000061000000041504200000000000e104000000000210200000000c81010000000000000000000000a106000000000000300000000c510100000000c81010000000006101000000001210500000000061000000000012105000000000a1000000000006105000000000e10100000540c12020000000000004000000000000700000530412020000000109102
  | 7, 69 => 0x21030000000000003000000000a101000000000000800000304c02010000053041200000000000e103000000001210200000000061020000000002100000000000a10300000000000080000000012100000000280620200000000c11030000000000003000005404120200000000c1101000000000a102000000010510000000028062020000000000010000000000e1000000054041200000000000210000000000401000000000000001000000008010100000000000030000000002106000000000a1000000000040101
  | 7, 70 => 0x610000000000000090000003806202000000000000700000000000000000000006101000000000000f00000000121050000003802200000000001210100000000000080000004802200000000000e102000000380620200000000061010000000000006000000000210200000304c0201000000000000e00000540c120100000000000030000000000010000000000610200000000121000000000002101000000000000f000000010810100000000061000000000000003000000380220100000000c81010000000000003
  | 7, 71 => 0xf000000000e1030000000002101000000010910200000000000090000000012103000000000e1030000000012105000000000e105000000000e102000000000e105000000000001200000000c510100000000c1103000000000610000000540c1202000000000a10300000000401010000000006101000000000e1040000000002103000000000a10100000000c4101000000000001200000000021000000000002103000000000e10000000000000030000000000010000000000e10100000000c01040000000006104
  | 7, 72 => 0x6000004050020000000000061000000000002103000000000000900000000811020000000105103000000000000000000000000080000053041200000000000e10500000000000070000000109106000000000000200000000000010000000000008000000000000100000000061030000000104100000000000000500000304c0202000005241220200000001091050000000040101000000000000900000000121010000000012102000000000e101000000000610300000000061020000000000000000000000a100
  | 7, 73 => 0xc91020000000006103000000380a20200000000000030000000006100000000000000b0000000000002000000000e101000000000000300000000021040000000006101000000000001000000000c010000000000121000000000002105000000000001200000000000050000000002103000000000a10000000514c020000000000000050000000081100000000000e103000005304120100000000021030000000000003000000000000700000000121000000000000002000000000610600000000121030000000002102
  | 7, 74 => 0x3000000000000900000000061020000000006102000004150420000000000401010000000000006000000000000900000520c12010000000000009000000000000900000000851000000000006106000000000a101000000000000e000000000000f00000001011000000000002101000000000000d0000000100100000000010910000000000000090000000002106000000000a105000000000e100000000000e10100000000000050000000012104000000000610000000000000100000000002103000000000000e
  | 7, 75 => 0x540c1201000000000210100000000061060000000000008000000000e1010000000000005000000000000d0000000012100000000008510200000000000000000004802202000000000610100000000121000000000000005000000000000300000000061020000000000006000000000000200000038022000000000000003000005304120000000000121050000000006102000000000e10300000531012000000000000006000000000e1010000000006101000000000a100000000000610000000038062010000000085102
  | 7, 76 => 0x1000000004010200000000121060000000006102000000380a201000000001210100000018022000000000002102000000480a202000000000000b0000000006102000000000000500000000c81010000000000006000000000001000000000000050000000000003000000008010100000000c01000000000006100000000000e105000000000e106000000000a103000000180220100000000000040000000109106000000000000300000001001050000000002100000000000210100000000021030000000012105
  | 7, 77 => 0x21020000000006102000000480e2020000000000010000000000000a0000000109102000000004110000000000121050000000012106000000004010100000000061050000000000004000000000210200000000061010000000002100000000000000100000000000070000000000004000000000e100000000000000000000000c0101000000000e101000000000000800000000121010000000002100000000000000f0000000000007000000000e10000000000c8101000000000610100000000061040000000000008
  | 7, 78 => 0x21020000000000005000000000000f000000010410100000000c4101000000000001000000000c81000000000012101000000010510300000000000030000000000008000000000e104000000000000300000000c8101000000000e101000000000001200000000000030000000000003000000000a1050000000000000000000000e10400000001051040000000040100000000380a201000000000000800000000061010000000000008000000000e10200000038062020000000000003000000000210300000000c0100
  | 7, 79 => 0xc010000000000021030000000006100000000000e10000000000000080000054440200000000000a10400000000000050000053041201000004150420000000000000110000000002103000000000e1060000000012106000000000610000000000000000000000002105000000000210100000000c11030000000002105000000000000200000000000020000003909202000000004110100000000811020000053440201000000008010100000000801010000000000003000000008510200000000000080000000000006
  | 7, 80 => 0xa1010000000000004000000000a10200000000c8101000000000e1030000000105100000000380220100000405002000000000040101000000000000b000000000a101000000000e1030000002806202000000000e1000000000105103000000000a10100000000000020000000000002000000000000000000530412000000000000003000000000000000000000021000000000002103000000000000400000000121000000000000003000000000a10000000001051030000000000005000000000e1040000000000003
  | 7, 81 => 0xc01000000000002100000000000a1020000000002100000000004110200000000021030000000081100000000000610100000000c010000000038062020000000002105000000000e10600000520412010000000012102000000000000000000000000120000054041201000000000001000000000c8101000000000000200000000c51020000000002100000000000a1050000000109102000000000610000000000061040000000084101000000000000e000000000000900000000061010000000002102000000000a102
  | 7, 82 => 0x100100000000000610000000000021050000000105102000000000210000000000061000000040500200000000000000100000000121030000000105103000000000000400000000000100000000000005000004150420000000000061000000000000007000000000e1050000000000003000000000000e000000000a10400000000121030000000006105000000000000f0000000012106000000000a10100000000121020000000081100000000000e1020000000041101000000000e102000000480a2010000000002103
  | 7, 83 => 0x1091060000000105104000000000000f0000000000003000000001210200000000061010000000000010000000000e10100000000121000000000000012000000000a1000000000000004000000000210100000000000040000000002102000005404120200000000021020000000000003000000000610000000000c4100000000000e105000000000e105000000000a10500000540c12010000054041201000000000e10200000000c8101000000010c1020000000006101000000000e106000000000a1010000000012101
  | 7, 84 => 0xa1000000004806202000000000a1040000000000002000000000a10300000000000040000000000005000000001210000000000000020000000012105000000000e103000000000000b00000000121050000000081100000000001210300000000061020000000002103000000000e100000000000610100000000000030000000012101000000000000300000000000050000000000009000004150420000000000000030000000000009000000000000b0000000000003000000000210300000028062010000000000005
  | 7, 85 => 0x61010000000012100000000000a10600000000000070000000000009000000000000000000000000070000000002101000000000210000000000000020000000000003000000000e10000000000000060000000000008000000001210500000000061010000000041101000000000e1040000000000000000000000e105000000000a101000000280620100000104402020000000000004000000000000900000520c12010000000000004000000000e10000000000061020000000104101000000000e1020000000000003
  | 7, 86 => 0xc01000000000012102000000000000000000000000020000000002103000000000210200000000061030000000000003000000000210400000000c9100000000000000a0000000012102000000000a100000000480a2010000000002100000005310120000000000000080000000002101000000000000000000000c010500000000061050000000000004000000008010100000038062010000001909202000000000a102000000000210500000000000030000000109102000000190920200000000000120000000006106
  | 7, 87 => 0xa10200000000021010000000002100000000000e10300000000c410200000000121010000002802202000000000a106000000000a104000000000a10100000000121000000000108101000000380220000000000801010000000000002000000000a1020000000000001000000380a200000000000e1000000000006100000000000e101000000000610400000000121000000000000007000000000210500000000c01010000000000006000000000e10200000000c11010000000002103000000000a1010000001802201
  | 7, 88 => 0x2105000000000210600000000c810100000001041010000000000006000000000a10100000000061020000000000010000000000e1020000000000006000000480e20000000000061050000000000002000000010510300000314c42020000000002103000000000000b0000010440201000000000610000000000000000000000000004000000000610200000000021010000000000000000000480a2010000000006102000000000a101000000000a10200000000061020000000002106000000000a1020000000006101
  | 7, 89 => 0x6000000000210400000000021010000000000003000005344020100000001091000000000006101000000480e2010000000006104000000000000700000000411020000000000003000000480220200000000021010000000006103000000000001000000000021010000000041100000000000a1010000000012104000000001210500000000121060000000000002000000000610200000000000060000000105103000000000e102000000000e1000000003802202000000000000600000104402000000000040101
  | 7, 90 => 0x4000000000610000000000c910200000000c81010000000081102000000000e1030000000105103000000480a20200000000c11020000000000008000000000000300000000021000000000000003000000390920200000000000070000000000001000000000e1010000000002100000000000610100000000000080000000000004000000000000b0000000000004000000000000b00000000061010000000000003000000000000700000000411020000000000004000000000000000000000021000000000104102
  | 7, 91 => 0x30000000000001000000000000800000000000040000000000003000000480e20200000000000040000000002100000000001210000000000000040000000002100000000480e20100000000000040000000006102000000000e10400000000000040000000000010000000000000000000000021020000000002106000000000a1030000000000009000000000000000000000000030000000002101000000000a100000000000e106000000000e10100000000021020000000101100000000000e1040000000012100
  | 7, 92 => 0xe000000000000300000028022010000000041102000000480e202000000000a101000000000e1020000000000003000000000210200000000061010000000000005000000000e1000000000002104000000001210600000000061000000000006105000000000000800000000021020000000000003000000000610400000000121000000000000012000000000a102000000000000a00000000000100000041504200000000000210500000000000000000000000007000000000000300000000000000000000002100
  | 7, 93 => 0xc11020000000002101000000000a105000000001210000000000121010000000000012000000000000300000000061060000000000009000000000e100000000000000000000001081010000000000002000000000e10200000000000060000000000009000000001210100000000021040000000081100000000001210100000000000010000000002100000000000210200000000121040000000000000000000380620100000000021060000000109100000000000e100000000000210500000001051000000000002102
  | 7, 94 => 0x50000000002100000000000000400000000121010000000002100000000000610100000000021030000000002102000000000a10100000000c81010000000006100000000000e1000000000006101000000000a10100000000121060000000109100000000000000100000000000070000003806201000000008010100000000061010000000000007000000000000500000000061000000000000000000000000a100000000000000300000524402000000000000006000000000610100000000061020000000000003
  | 7, 95 => 0x18022020000000006106000000000610400000001091050000000012101000000000a10300000000c0100000000000e1010000000002101000000000210600000000c5100000000000e1030000000000007000000000210500000524c02000000000006102000000380620000000530412010000000006102000000000000800000000061060000000002104000000000e1000000000006104000000000000e00000304c0202000000010510300000000000030000000080101000000001210000000000000000000000000010
  | 7, 96 => 0x1210000000000121020000000000000000000480620100000000021050000053440201000000000000000000000061010000000041102000000000a105000000000e103000000008010100000000c51020000000000004000000000000900000000411010000000040100000000000e102000000000000300000000000020000000006102000000000a105000000000e1060000000006103000000000610200000510c120100000540412000000000012105000000001210500000000c81010000000012102000000000a101
  | 7, 97 => 0x6101000000000000300000000000030000000006100000000010910200000000000060000000000013000000000e10500000000021040000000006106000005344020200000000121030000000000003000000000a100000000000000100000019092020000000006101000000000610000000000000070000000000012000000000610200000000000090000000105100000000000000300000000000060000000002101000000000000300000314c4202000000000210000000000c01020000000006103000000000e102
  | 7, 98 => 0xa101000000001210000000000c1101000000000000000000000000060000000012102000000480620200000314c420100000000021000000000000001000000480a20000000000121050000000006100000000480620100000304c0202000000000a1010000000000000000000000e100000000000610000000000411020000000109105000000008510000000000021020000000000007000000280220100000000000060000000000006000000000e1030000004802202000000008410100000520412010000000000006
  | 7, 99 => 0x6104000000380220100000000c5102000000000610100000028022010000000000003000000000000800000000000050000000000009000000000a10000000000121000000000000003000000000a10100000000000100000010440201000000000000900000000000070000000002101000000000000900000000000030000000006102000000000610600000000000060000000012102000000000a1020000000006100000000480a200000000380a2000000000006102000000000000f000000000610100000540c1201
  | 7, 100 => 0x4000000000000300000000411020000002802200000000000210500000000021060000000002100000000004110000000000000090000000000006000000000000800000000121010000000000009000000000610000000000000050000000000005000000000000200000000000080000000000005000000000e102000000000210100000314c42020000000006102000000000a1060000000000005000000480e2000000000000007000000000e101000000000000e000000010910500000000000120000000085100
  | 7, 101 => 0xc4101000000000a1030000002802202000000000000000000000121010000000000005000000001210000000000061000000004802200000000000e1050000053440202000000004010100000001001020000000006100000000380a200000000000000000000000000020000000006105000000000000d00000000021020000000002100000000000000b000000001210000000000021010000003802201000000000e100000000480220200000000000060000000000003000000000e10000000000000030000000000002
  | 7, 102 => 0xc8101000000000000100000000c110300000000000050000000002103000000000210400000000c0101000000000000000000038022010000000109106000000480e20000000000000050000000012101000000000e10200000000000060000000100100000000000000100000000000050000052412202000000000a100000000000000a00000000000010000000000005000000000a103000000000e101000000000210600000000061010000000000007000000000e1060000054440200000000000a101000000000a100
  | 7, 103 => 0x12100000000000e10100000000000060000000000009000000000610200000000c410100000000000030000000006102000000010810100000000061000000000012100000000001210000000304c02010000000000005000000010910200000000021040000003802202
  | 8, 0 => 0x3000000000000800000000061000000000000001000000004110200000000000000000000041101000000000e1020000000000004000000000000b000000000000300000000000060000000000001000000000000500000000000060000000000009000000000000e0000000000000000000000000300000000000130000000104101000000004110100000000000020000000084101000000000000100000000c41020000000000002000000000000300000000c51020000000081100000000008510000000000c4102
  | 8, 1 => 0x20000000000012000000000210100000000121020000000000001000000000e102000000000000500000000000060000000000005000000000000300000000c010100000000000010000000000004000000000000600000000000010000000000000000000000a10200000000811000000000080101000000000e1000000000000009000000010c100000000000000500000000061010000000002102000000000000e00000000c810100000000000000000000000004000000000000000000000021000000000000005
  | 8, 2 => 0x3000000000000100000000000120000000000006000000000000200000000000000000000000005000000000a101000000000000e00000000000040000000000002000000000000b00000000000040000000040101000000000000000000000061000000000002100000000000000000000000000050000000000002000000000000300000000000060000000000001000000008110000000000000060000000000000000000000000300000001041010000000000000000000000000400000000000010000000000000
  | 8, 3 => 0x500000000c4102000000000000400000000c410100000000c1101000000000610200000000811000000000000012000000000000500000000411000000000000005000000000000300000000000040000000000000000000000000100000000c5101000000010c1010000000000000000000000000000000000c410100000000000020000000002100000000008510200000000000010000000000004000000000000300000000c410000000000000050000000000004000000000000500000000000020000000000000
  | 8, 4 => 0x1300000000021000000000000001000000000e1020000000000009000000000e1010000000000008000000010910000000000021020000000000003000000000000200000000000020000000000000000000010810100000000000010000000000002000000000a10100000000000000000000012102000000000610000000000c81010000000104102000000000e1010000000081102000000000000e000000000610000000000c5102000000000000000000000000050000000000005000000010110000000000c5101
  | 8, 5 => 0x40000000000000000000000e10100000000000050000000000005000000000a10200000000851020000000000005000000000000700000000411000000000000002000000000000000000001001010000000000013000000000000f000000000e10100000000121020000000000004000000000210200000000000000000000040102000000000000500000000000060000000000003000000000000500000000c5102000000000e102000000000000500000000000060000000006100000000000a10100000000c4100
  | 8, 6 => 0x600000000000030000000000001000000010910200000001001000000000000001000000010810100000000c410000000000c91020000000006100000000000000100000000c01010000000000008000000000000100000001001020000000040100000000000000400000000c0100000000000e10200000000000000000000040102000000000000400000000000060000000080101000000000000300000000c010200000000000050000000000004000000000e10200000000000050000000000005
  | 8, 7 => 0x500000000000030000000000002000000000610100000000000040000000000000000000000000b00000000c4100000000010c102000000004110100000000000050000000000005000000000000200000000c11010000000000006000000000000b000000000000100000001051000000000041100000000000000f000000000000000000000000080000000104100000000000000500000000000000000000000002000000000610200000001041010000000006102000000000000100000000121010000000081102
  | 8, 8 => 0x300000000000050000000002100000000000000f000000000000000000000000030000000006101000000000000300000000021010000000000002000000000000000000000000020000000006102000000000000400000000000050000000000001000000004110000000000061010000000000000000000000000b000000000000b0000000012100000000000210200000000021010000000000009000000000000100000000000010000000000003000000000000f000000000000600000000811020000000000000
  | 8, 9 => 0x9000000000000300000000000010000000000006000000000000200000000000000000000000005000000000000100000000000010000000000007000000000000000000000000010000000000001000000001210000000001051000000000080101000000004010100000000000030000000012101000000010410000000000000000000000100102000000000000100000000c410000000000021020000000002102000000000000500000000000010000000002101000000000a10000000000000000000000000004
  | 8, 10 => 0x300000000000020000000000005000000000000300000000411020000000000008000000000e100000000000001300000000000040000000085102000000010010200000000c11020000000000003000000010c102000000000000100000000000060000000000000000000000000400000000c0101000000000000e00000000121000000000000002000000000000600000000401020000000000012000000000000300000000401010000000000005000000004110000000000801010000000006102
  | 8, 11 => 0x30000000000001000000000610000000000000090000000000000000000001210000000001091020000000000001000000000000000000000000060000000000001000000010c102000000000000000000000c81010000000000008000000000000e0000000105100000000000a10000000000000020000000000009000000010410000000000000000000000000000000000000610200000000c9102000000000000000000000021010000000000001000000000000500000000000000000000000008000000010c100
  | 8, 12 => 0x6101000000000000700000000000120000000000000000000000210000000000c810100000000000050000000000002000000000000200000001041000000000000004000000000000500000000000020000000000003000000000000400000000c91020000000000000000000000000600000001051000000000000002000000000001300000001001010000000108101000000010410000000000000000000000012100000000000000200000000000060000000000001000000000000100000000c81010000000000005
  | 8, 13 => 0xa100000000000610000000001051000000000085100000000000000300000001041020000000000003000000000000200000001041000000000000000000000000000200000000000000000000000004000000000001200000000000080000000040100000000000000100000000000030000000012100000000004110200000000c010200000000021010000000000005000000010c101000000000a1000000000000002000000001210000000000000010000000000003000000004110000000000000050000000000001
  | 8, 14 => 0xc1102000000000e102000000000000100000000c11010000000006101000000000210200000000000000000000012101000000000000400000000000050000000002100000000001210000000000000040000000000005000000000000900000000c1101000000010010100000000c51020000000041102000000001210000000000c41020000000000003000000000000600000000000020000000000003000000000000600000000000010000000000005000000000a101000000000000300000000000050000000000003
  | 8, 15 => 0x121000000000085100000000000000f0000000006100000000000000000000000000010000000000000000000000000000000000c910200000001041010000000000004000000000000300000000000040000000000001000000000000800000000061000000000040100000000000a100000000010510000000000000020000000000008000000000000600000000000020000000000003000000010c101000000010c100000000000000400000000000030000000084101000000000000300000000000010000000000000
  | 8, 16 => 0x400000000000010000000000000000000000000300000000c51020000000000012000000010010200000000c410200000000801010000000000002000000000000500000000000030000000000003000000000000b000000000000400000000000050000000000000000000000610000000000000010000000002100000000000000f000000000e1020000000000001000000000000200000000000030000000000005000000000000700000000000120000000085100000000000a10200000000411010000000000002
  | 8, 17 => 0x610000000000c51020000000000003000000000001300000000c4102000000000000500000000000020000000000001000000000000600000000c010200000000000060000000000008000000000e10200000000c0101000000010410100000000000060000000000000000000010010000000000c510100000000000020000000085100000000008410100000000000000000000080101000000000000100000000000030000000081100000000010c1000000000000004000000000210000000000c01010000000040100
  | 8, 18 => 0x10c100000000000000b0000000000003000000010910000000000000050000000000002000000000000f0000000002100000000000e10200000000000040000000000001000000000610200000000021000000000000002000000000610200000000000020000000000000000000000000000000000021010000000085100000000000000b000000010110000000001041020000000000004000000000000300000000000060000000104101000000000000000000000000090000000041101000000000000f0000000040100
  | 8, 19 => 0xe10200000000061010000000085100000000000000400000000000030000000000000000000010c10000000000000010000000109100000000000000500000000401000000000000000000000000a10200000000c5101000000000000f0000000000003000000000000500000000c4101000000000000000000001001010000000000006000000000000000000000000030000000000000000000000210200000000c11010000000081100000000000000100000000000080000000000004000000000e1020000000000003
  | 8, 20 => 0x30000000000001000000000a1010000000000002000000000610200000000121020000000100100000000000000300000001091000000000000001000000000000200000000c0100000000000a101000000000000100000000000000000000040101000000010c1010000000085102000000000000100000000000000000000000005000000000e101000000010110000000000000000000000006100000000000000500000000c11020000000040102000000000610100000000000030000000000001000000010c102
  | 8, 21 => 0x70000000109100000000000e10100000000000030000000000005000000010810100000000c01000000000000002000000000000200000000000120000000000001000000000610200000000c010100000000411020000000002102000000000000400000001011000000000000007000000000000200000000000030000000002101000000000000300000000c5101000000000000300000000c41010000000000005000000000e1010000000000008000000000000000000001091020000000000001000000010c100
  | 8, 22 => 0x10110000000000811020000000109100000000004110000000000000050000000000002000000004110100000000000060000000000000000000000000500000000000000000000000001000000000210200000000000020000000100100000000000000500000000000000000000108101000000000e10100000000000030000000000005000000010110000000000401020000000000001000000000000400000000c410000000000c010000000000000030000000000006000000000000200000000841010000000000005
  | 8, 23 => 0x210100000000000020000000000002000000000e10000000000000060000000101100000000000000300000000c0100000000000000100000000000030000000000000000000000e10100000000000010000000000000000000000000300000000851020000000000000000000000000400000000000020000000000005000000000000600000000000000000000040102000000000e1010000000006101000000000000e000000000000500000000000000000000000005000000000000400000000061010000000000000
  | 8, 24 => 0x100000000000020000000012102000000010010000000000c91020000000012101000000000000400000000401010000000000009000000000000500000000000010000000000000000000000000500000000c010000000000000060000000000003000000000000000000001091020000000000001000000000000b0000000109100000000001210100000000c110200000000000010000000000002000000000000200000000000020000000002102000000010010000000000000060000000000004
  | 8, 25 => 0x30000000104100000000000000900000000c510100000000c010000000000c4101000000000210100000000000010000000012100000000010c1020000000041101000000000000800000000000000000000000013000000000000000000000000050000000006102000000000000200000000000000000000000000000000000000500000000841010000000000000000000000000400000000000020000000000004000000000610100000001001020000000000008000000000000b00000000000060000000000001
  | 8, 26 => 0x2101000000000000300000000121000000000000004000000000000000000000811020000000000004000000000000400000000000010000000000001000000000a1000000000012100000000000000000000000000000000000000003000000000e10100000000c010200000000c110200000000401010000000000006000000000000300000000000050000000000001000000000000200000000000020000000000005000000000000300000000c81010000000100100000000000000200000000000000000000105100
  | 8, 27 => 0x210200000000c91020000000002101000000000e1000000000012100000000000000200000000000030000000000001000000000e10100000000000050000000000002000000000000300000000000000000000002100000000000000f0000000000012000000000000000000000c11020000000000006000000000210100000000000030000000000007000000000000300000000000020000000000000000000000e10000000000000010000000000001000000010410200000000000030000000000003
  | 8, 28 => 0x900000000c510100000000000010000000000003000000000000300000000000060000000108101000000010010200000000c410100000000c010200000000061010000000000005000000010010100000000c1101000000000000400000000000030000000000002000000000000300000000000030000000000000000000000000300000000c410000000001001010000000000009000000004110200000000000040000000000001000000000000700000000c8101000000000000000000000000010000000000004
  | 8, 29 => 0x8000000000000200000000c810100000000000020000000000000000000000000000000000c0102000000000000b0000000000003000000010c102000000000610000000000000120000000081100000000010c101000000000e10100000000061010000000000005000000000000e000000000000100000000000020000000000012000000000610200000001041020000000000005000000000610100000000000010000000000000000000000e1000000000000004000000010c101000000000000b000000000000e
  | 8, 30 => 0x500000000c0101000000004010000000000000020000000084101000000000000000000000000050000000000004000000004010100000000c410100000000000020000000080101000000000000000000000000020000000002100000000000e10100000000c11010000000000000000000000000000000000000030000000000008000000000210000000000000050000000000005000000000000e0000000000002000000000210100000000000030000000104102000000000000600000000000060000000000001
  | 8, 31 => 0x3000000000000500000000000000000000000001000000000000600000000841010000000000001
  | 9, 0 => 0x20000000000001000000000000000000000000010000000000001000000000000100000000000020000000000002000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000200000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31_32 roots_31_32 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_55_8 roots_55_8 8 s ws hint
  | 3 => checkCutEntry dom_62_1 roots_62_1 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 6 => checkCutEntry dom_47_16 roots_47_16 7 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 8 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 9 => checkCutEntry dom_61_2 roots_61_2 6 s ws hint
  | 10 => checkCutEntry dom_23_32 roots_23_32 5 s ws hint
  | 11 => checkCutEntry dom_39_16 roots_39_16 5 s ws hint
  | 12 => checkCutEntry dom_27_32 roots_27_32 5 s ws hint
  | 13 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 14 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 15 => checkCutEntry dom_45_18 roots_45_18 5 s ws hint
  | 16 => checkCutEntry dom_57_2 roots_57_2 5 s ws hint
  | 17 => checkCutEntry dom_58_1 roots_58_1 5 s ws hint
  | 18 => checkCutEntry dom_60_1 roots_60_1 5 s ws hint
  | 19 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 20 => checkCutEntry dom_15_48 roots_15_48 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15_48 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := z5_0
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 132 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 132 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) z6_128)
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 507 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 507 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 244 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 240 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 244 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 12]⟩], 16⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

theorem wit_sz : wit.size ≤ 11 := by decide

set_option maxRecDepth 40000 in
theorem wit_ev : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by decide +kernel

set_option maxRecDepth 40000 in
theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.L_meta_88305_aux

theorem PEqualNP.Outside.L_meta_88305 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 3940608192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  exact ⟨PEqualNP.Outside.L_meta_88305_aux.wit, PEqualNP.Outside.L_meta_88305_aux.wit_mono, le_trans PEqualNP.Outside.L_meta_88305_aux.wit_sz (PEqualNP.Outside.L_meta_88305_aux.lower s hs), PEqualNP.Outside.L_meta_88305_aux.wit_ev⟩
