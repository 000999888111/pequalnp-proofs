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

namespace PEqualNP.Outside.V_meta_78612__k10_aux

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

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xeaeaeaeaa0a0a0a0aaaaaaaa80808080eaeaeaeaa0a0a0a0aaaaaaaa80808080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xeaa0eaa0eaa0eaa0c080c080c080c080eaa0eaa0eaa0eaa0c080c080c080c080
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xeeaaeeaaaa00aa00aaaaaaaa00000000eeaaeeaaaa00aa00aaaaaaaa00000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555000055550000555500005555
def goal_62 : Nat := 0xccc0ccc0c000c000c000c000c000c000ccc0ccc0c000c000c000c000c000c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xeaaaeaaac080c080eaaaeaaac080c080eaaaeaaac080c080eaaaeaaac080c080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeeeaeeeaeaa0eaa0eaaaeaaac080c080eeeaeeeaeaa0eaa0eaaaeaaac080c080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S55_pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 35), (5, 7), (5, 37), (5, 69), (6, 7), (32, 33), (34, 35), (36, 37), (38, 39), (38, 102), (65, 69), (65, 97), (67, 71), (67, 99), (68, 69), (70, 71), (70, 102), (96, 97), (98, 99), (98, 102), (100, 101), (100, 102)]
def S55_r1sG : List Nat := [1, 3, 3, 5, 5, 5, 6, 32, 34, 36, 38, 38, 65, 65, 67, 67, 68, 70, 70, 96, 98, 98, 100, 100]
def S55_r2sG : List Nat := [33, 7, 35, 7, 37, 69, 7, 33, 35, 37, 39, 102, 69, 97, 71, 99, 69, 71, 102, 97, 99, 102, 101, 102]
def S55_mpG : Nat := 0xffffff
def S55_pool6G : List Nat := []
def S55_xsM : List Nat := roots_55.map (· &&& dom_55)
def S55_goalM : Nat := goal_55 &&& dom_55
def S55_NN : Nat → Nat
  | 2 => 5
  | 3 => 80
  | 4 => 271
  | 5 => 227
  | 6 => 24
  | 7 => 1
  | _ => 0
def S55_HT : Nat → Nat → Nat
  | 2, 0 => 0x888e0ab25be51ee72944fa6309af841f094c0661
  | 3, 0 => 0xa26cc9d99fb471b69bdaf898996bbc0b9481f3d9936f58a491d53346912b6ae48fdaa7608234bd4d7d8675347d5740657aa125157715b7e87231c1cd6b567c0e6b2a2a0468b2f168688d4e2f66eda079664ba5f764bfdf14641269b35ee12cbd5cc093e65c0cc6af576277a4532d7521470c1b7846997dab4300754b426a4f6d40d1ab013d3607703d1725fa3ae66f19391ca04b37761260375dbe0e3755d8d13608f2313302f4b2305ec4eb2e7f1f852d8eb15f2c5653fd2b6fbd622b4d5f542948869a21574313213efffb20b6310b1a9b1f2b1a1bf26619e75a97170392d71342a2660d1d124d0cd3fa380c8d0d4a032214270287bc2302762825024cfb5f
  | 3, 1 => 0xff79acebfc735bb1efd0f42aee9ae8dde67dcec7dbd0420dd954ea6cd4a76742c11ce6bebc675e67ba519562b986b8ffb18f0827aeaded58abe3d496a6743d2b
  | 4, 0 => 0x26f94625263776e925d5a6a1241cf5d323f7268123a5a848235831cc22e9b0d0215328642113d4af1f5842fb1ed62f171d6663111b5d45e01b5d43bd1a262f6a19eb4f9d18d1638d18a9fc7e1644d16d161df90916069bf415d6507115ac38181572837b145b73a0142a290213adb7fe1342249d127d0c2d11b347b4115b8e4b105302b20f31dcca0e9000790e5590cc0e382ebe0d74bcbc0d4d05330d05c48a0ce949950cd3fa380ad9487e0abeea7208f4993808e9ea86084660d1069a579f067bccb9061ca21605cd0ca005a7829d0560762f053baeb0041fb46f0390d86c037ea267030f8e430309f37b02a14654021a6ea000faefc400f44c7300a5371e
  | 4, 1 => 0x4a83422f4a820f174983b4c54944ce854941345348819d0b47da05bb46edb276463ae319457b480e4579947545325780443d8435434dbb664314ee19422ab93d41f73e3b41bd9b8340b50fea402f5084400975643fe7e6fe3edf50f63ed5380b3e5cfb8f3de1d3e53d9e78823d8193153d6eaeb83d3831d33d0377e53be8908a3b5f26593b5237a2396da96238941df9379d9af53741212b35ff5eac339778bf3383887333154eb332dc9eac3236b20031c07a3c308b18233011132a2f7b01752ce30d1b2c9e04162c5653fd2b62aa5c2b5bccb82afb38da2ac8f7fc2a93892b29af3ab228dbf7db28d27e2a289dd26e283ab98027c7fe7227c640d426fd2400
  | 4, 2 => 0x8da9628d8cfa4f1d8ceb07ac8c173b598a68d07a89ef8b8d88604f3187e96c508783e2d78757c39882ad748d81f1df61800a1daa7f6dade87d5740657b1de4877ac7f057785244a2781ed431776c07597673325d74f408fd746df65871a1e76d713af1e07033f4326fc9614f6e674f796e4b72346d85c51d6cd087886a684a876a6751d066e5145765ed0ea7641876db62ae9e046044ca86601fb1c15e9dd3ca5e9b55b15d032ddd5ca7e35b59b5a05b58a9dc7f57a150e65707269656f1663b56ca39f7559b3da5556fa9cb5471c4e6546b0e11532d752152a48e095245b7df520cc03a50284e784ea0231e4dca1aed4db8472a4c89fce44ba0ffae4b7a78ab
  | 4, 3 => 0xde7a657edc0903b9dbd0420ddb9b629cda8552eed809f4c7d53fb24cd3491266d31bfc44d134e6c3cce05121c53a1ae2c5345a71c419aac1c3923568c25816b2c2163e8bc11ce6bebf0fed51be58bdd5be253741bc675e67bb91da4abb6a1fd4ba95f5e1b9079a7cb723797ab65d3bdfb542b9e3b379557eb22cf5d2b1a1b5f0b0285343aeeb00b0aec61532ae241dd7ad776d7baa7b9790a930d3d2a845b9eca5d2c5bda5199573a4a068f7a43b17c3a2e58119a2a23c7ca0703fe39d1e3c5c9d1a06be9d06796f9bdaf89899f2dc3d98bd33fa9743f8e296079d1395241f5b949ba5e39337b79192aa9c0d924dea8691d8f7f4907c502d8ffbca0b8fd62473
  | 4, 4 => 0xfff2642bff79acebfc16d370fbc57b9bf894223ef730edd6f089bbffedd276ece9fcd741e99c23d7e86c47bfe654ff20e18da9a7e128a4c9e057d620
  | 5, 0 => 0x30f27f862ea2ef942e021a2a2d16bb562cc7c5662cc08dd32c7e4bc02c5653fd2b4daccc2ac406372a7db87628dbf7db28c099af28ba6de72792c4292659ef7125c8eb1922d1e6c01f5842fb1f4ee6571ef8ed7d1ec95c3d1e9716a31e1c10d81d6a58171d6663111d38bc741c48e8d81aad4c2e1a7f63ca19ec06ef1987021119535a0118314ebb16d8c2c616ac81b015d6507115af979e15a0b82915044b4314b8d9a91377b02a12312e1a1068520f105302b20d9e0f940d4d05330d2c1d7f0cd8a6900c73a1b20bfa3ee80b01b0b20a7470740a34259e09d2555609c56267084660d106e65f85054fd7190354f1b002f7f19002a53b5a020eac8e008aaf35
  | 5, 1 => 0x669d348b65dd21d3645fdb2c6411d0b36406cc5f63c107a46327554462361f44601fb1c15f840c4e5f1a933c5ec8cea05e95d4315c5299775c0405905bb68f145ac5fe5e5a3bd1e558de1c6758a9dc7f57a150e657348c5f564c5efc5613f4e5555a4eee54ea7c2653bba328525f3b19518273d2512fc0d550cd363d4dca1aed4c9e254d4bf7c16e4b598b5a4af9294a4a86041d4a71c6c849b9eb93480c5b084800f50047903a12470af6c9470aa0de46d81a6e46a842c94579947545325780429db64a4080c4cd3f86cfe83ef8b4e73e24cc703e05dfe53de1d3e53d6eaeb83c7e11b73c730c6739b3f723396da96238f3712d336ab42c32dc9eac32dc4b78
  | 5, 2 => 0xb3264d9fb31348f5afd28f5fad6b5fbaad2f2be1ab551a93a9994f28a71a89f1a668e170a5199573a1d7a051a1b132e5a12340ce9f66ce899f43719f9ec63e989b6fc95f9ab022399a92361899f2dc3d985ad60497dfa57b94d23e6f949ba5e3934905df92e7af6590918f478d2d82878b02eb5189408b2687dd35c18757c398870dda6786b63c6184c544618471a1e57eb93cd27eb6305a7e3ab59a7d3287817cb9e2af7b87cc6a7b40a79779a3fdb57839ba5c75029c9f7446edd273d02e5c73cc99f4737a5a5673210d9e729e95cf71a1e76d7136ad98701ea6456ffbf83d6e4b72346d85c51d6b808b676b2f4fbd6ae009106a2034f467d95ebd67a5c024
  | 5, 3 => 0xfff2642bf9a8e6cdf9269f13f411db17f0e5f84aef618f2bee4b2e2ce9fcd741e925ee85e6b51cbde49f49fde0ae5e50da35fd99d82ce068d5bc0ea0d47bd0bbd09ae848cbd32446cb9614d9c9cfda06c7173368c40830e3c28ef5cbc25816b2c2163e8bc116f04bbf8c1fe6bed17515bebfaec0bd9e71bab7d54690b6535d35b57fb259b47c1ac3b36825c6
  | 6, 0 => 0xe925ee85e6b51cbdda35fd99d47bd0bbc40830e3c28ef5cbab551a9373cc99f46a2034f4669d348b5c5299775ac5fe5e57a150e6518273d246a842c925c8eb191d6a58171a7f63ca105302b20cd8a6900c73a1b209c562670354f1b0008aaf35
  | 7, 0 => 0x57a150e6
  | _, _ => 0
def S55_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000a00000000000c0008000c0008000aa000000aa000000f000f00080008000ee000000ee000000ff000000ff000000e000e00080008000aa00aa00aa00aa
  | 0, 1 => 0xff00ff0000000000e000e000c000c000f000f00000000000c000c000c000c000f000f000c000c000f000f000f000f000ee000000aa000000aa00aa00880088
  | 0, 2 => 0xcc00cc0000000000cc00c000cc00c000aa00a000aa00a000cc00cc00c000c000f000a000f000a000fa000000fa000000cc00cc00cc00cc00a000a000a000a0
  | 0, 3 => 0xee00ee0088008800ee00ee0000000000e000e000e000e0008800880088008800ff00ff00aa00aa00aa00aa0000000000f500f50000000000f0000000f00000
  | 0, 4 => 0xcc000000cc000000aa008800aa008800cc00cc0088008800ff000000aa000000e000e00000000000ff00ff0088008800f000f000a000a000ee00ee00cc00cc
  | 0, 5 => 0xfa00f000aa000000cc008000cc008000ff00a000ff00a000cc00cc0080008000fa00fa0000000000ea00ea00c000c000ff008000ff008000c800c800c000c0
  | 0, 6 => 0xc800c000c800c000e000c000e000c000ff00aa0000000000cc008800cc008800ff00aa00ff00aa00fa00a000fa00a000ff00ff00aa000000ea000000ea0000
  | 0, 7 => 0xc0000000c0000000ea00ea00ea00ea008000800080008000cc00cc00cc00c000aa00a800aa00a800f000a000a000a000ea00c000ea00c000fa00f000000000
  | 0, 8 => 0xf000f000f000c000aa00aa00aa008800f000f000a0008000fc00f00000000000ff00f000ff000000ff00000000000000c000c00000000000ff00c000ff00c0
  | 0, 9 => 0xfa00f000fa00f000fa00fa00fa00fa00ee00ee00ee00ee00c000f000c000c000ff00ff00cc00cc00e000e000a000a000ee00ee00aa00aa00cc000000000000
  | 0, 10 => 0xf000f000e000e000f500f500f500f5005500550055005500ff00ff000f000f00ff00cc00ff00cc00ff00f000ff00f000ff00ff00f000f000fc00fc00000000
  | 0, 11 => 0xff00ff0011001100f000f000f000a000ff00ee0000000000ff00ff00ff000000c000c00080008000fe000000fe000000cc00cc00c800c800ff000000ee0000
  | 0, 12 => 0xee00cc00cc00cc00ff00aa00ff000000a000a00000000000ec00ec00cc00cc00f800f800f800f8007700770000000000ff001100ff001100f100f100f100f1
  | 0, 13 => 0xec00ec0000000000ff00fa0000000000ff000500ff000500ff00ff0005000500c800c800c800c800ee00aa00ee00aa00fa00fa00aa00aa00fa00f000f000f0
  | 0, 14 => 0xee00cc00ee00cc005000f0005000f0004400cc004400cc00f000f500f000f500ff00ff0000005500fa00aa00fa00aa00ff00ff00a0000000ec00ec00ec00ec
  | 0, 15 => 0xff00ff00cc00cc00ff00cc00f000f000ff00f000cc000000cc00cc003000300030003000c000c000cc00cc00f000f000ff00ff00f000f000a00000
  | 1, 0 => 0xf0000000000000003f003f003f003f000f000f00ff00ff00c800c80088008800cc00cc00cf00cf00ff00fc00ff00fc00fc00fc00fc00fc00aa00aa00a000a0
  | 1, 1 => 0xff00f000f000f000f000c000f000c0000000f0000000f0000000ff000000ff00ff00f000000000000f000f000f000f00cf00cf00cf00cf00fc00fc00cc00cc
  | 1, 2 => 0xff00ff000a000a00f000f000f300f300ee00aa0000000000ff00ff00ff00cc00aa00aa00aa000000ee00ee00ee00cc00fc00fc00f000f000ff00ff00c000c0
  | 1, 3 => 0xcc00ff00cc00cc00c000f000c000f000cc00cc000000cc00c8008800c8008800ff00ff0000000f00aa00af00aa00af00cf00cc00cf00cc00ff00ff000c000c
  | 1, 4 => 0xff00ff00ee00ee005500000055000000ff005500ff00550050005000500050005500550000000000ff00ff00550055003300330033003300c000cc00c000cc
  | 1, 5 => 0xaa00000000000000ff008800ff008800fa00fa00f000f000880088000000000055005500ff00ff000000000055005500ff00ff00ff00aa00ff00ff00fa00fa
  | 1, 6 => 0xbb00bb00bb00bb005500ff005500ff000000550000005500a0000000a0000000ff00ff00a000a0005f005f005f005f00ff00fa00ff00fa0005000500050005
  | 1, 7 => 0xa800a800a800a8003300000033000000ff000000ff00ff0000000000f000f000f300f300f300f30000000000cc00cc00ff00ff003300330000000000aa00aa
  | 1, 8 => 0xff00cc00cc00cc00ff00cc0000000000000000000000ff00f000f000f0000000000000000f000f00ff000000f0000000ff00ff00ff00f000ff00ff00fc00fc
  | 1, 9 => 0xa000a000a000a00af00af00af00af00ff00cc00ff00000033003300ff00ff000000000033003300ff000000cc0000003300ff003300ff00fc00f000fc00f0
  | 1, 10 => 0xaa000000aa00aa00ff00aa00ff000f00ff000f00ff00fc00cc00fc00cc0000000f0000000f000f0000000f000000ff000f00ff000f000f000f00000000
  | 1, 11 => 0xf000ff00f000ff000000cc000000cc00ff00ff000000ff
  | _, _ => 0
def S55_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x7060530b09003020100304030030a09083
  | 3, 0, 0 => 0xf18161540f2d0c054290d0c0040f1306054400d3f004020d2c004020d0c154020d0600402230c004020b250040f020c154120d11104020d39004020a1e2640221200041b020e004
  | 3, 0, 1 => 0x1b020e1a40f0237154020d2a0040f300c1040247170040204250040f3a110540a1e031c40f130c054311311054020d2e00402380c00402440c004020d0c004350a340544b024a004
  | 3, 0, 2 => 0x20d36004020a17464290d11004020a4908402451100402190c004220a03004023837004020427004330d0c0540d300c004020b170040f0b030044b0a09004240d0c0040f3211054
  | 3, 0, 3 => 0x22f11104020b480040f020e004020a1f0040f180c154020d3c0042b121110402040c004020e230040f30111040204170040f1311054020d280040f021d264240a11084020706004
  | 3, 0, 4 => 0xf12111040f1211154020b4100443420c004022b111540f18111540f020c3b4120d0c004020d16004020d140040f1334054020b49004020d3e3d4020d161540f031d1c40f024c004
  | 4, 0, 0 => 0x20a1e0c005420a11009350f0a03001c5020d0c006550f02215b0050f290a0c0050f2d020c00553020a1e0050f02130600502690a116550f020a59005020a0d6b0050f020a670050f4f121100533350a110550f031d11005
  | 4, 0, 1 => 0xf020a0c005020d870c005020a201700531024f1100535020a340050f020a6a1c531020a11005120a0d1100552020d11155000f020c154020a781100502210d110050f0218111550f82020c00502500a110050f43020c005
  | 4, 0, 2 => 0xf02110c1550f02130c00522020a4d1c50f02880c0055f020a110050f8f020c0050f020b1100502910d110050f02200e0050f020a2e0050f020a8300543020d0c0051b240a111a50f0a09110050f020a113b50f024f0c005
  | 4, 0, 3 => 0x43420a1100551020d0c005020d11001550f020d1400531240a110050f020c008d502880d0c005020b0d11005020d0c008650f020a2a00552020d110050f020c05105020a0d0c005000d0c008c40f020a491c50f023a11005
  | 4, 0, 4 => 0x2690a111a50f02121110500020d0c0040f8b020c0050f020a1146502420b1100502690d0c0051b020a200051b020a11085020d11001050f020d1600502880a410050f020a007550f0260110050f020a119a50f240a0c005
  | 4, 0, 5 => 0xf0a300c005020d0c00055020d110c00531020a770050f02500c0050f020a9c0050f020a7e005020a4d1e1c50f020a920050f025e1100522020a110050f021d001c54b0f0a030050f020a640050f5a0a11005020d0c001a5
  | 4, 0, 6 => 0xf1311000550f024f370050f020a370050f0204110050f330a0c05566420a110054b02211100533020d0c005528b18110054b020a17005020a0d64005020a11006250f020a4d1c55c420a0c00531330a110550281500c005
  | 4, 0, 7 => 0x90020a17005020a0d4d1c58b020a160050f02790c0050f024f11105020d0c008c50f020c007b50f020a4d2650f024f1115500020c0085454020a110050f020a11155020a0b170050f020b4d0050f020a8400598020a11005
  | 4, 0, 8 => 0xf020a7a0050f026911105020411001c5024e2b111050f020a7c00500020b170040f52180c005020a0d11155020a25001a5020a0d840050f0a030c005020a1e110050f020a990050f290a11005020a23110055c240a11005
  | 4, 0, 9 => 0xf4e1211105020d4d0c00502440a11005020d8e1100502690d11105020b11170050f0213110050f020a2800573020a1100531420a110050f0221250050f2d0a110550f024f110050f020a110056c020a110056e020a11005
  | 4, 0, 10 => 0xf024e0c1055d020a110050f53021d0050f020a3c0050f0a34000550f0268110059b020a110050f530a270055c020d0c0050f02630c0050f027d110050f0a13110550f240a1100551020d1100552020d160058f020d11005
  | 4, 0, 11 => 0xf02119e005430a87110050f020a0e0050a1e03110054b020a4800535020a0c0050f334f11055022b0a6b0050f5218111550f330a110550f0a3011005020a6f11005020d0c005550f0a6a11055000f1311054020d0c41005
  | 4, 0, 12 => 0xf0213340050f029611005000f020e0040f521811005020d0c007f5024e0d0c00554020a890050f020a9f0050f020a340050f02560c0050f020a161552b120a1100522020a250050f6d0a11005020a0d770050f331311055
  | 4, 0, 13 => 0xf02700c005020d0c008a5020d1100805022b1100105020a0d140050f02131105502420d0c0050f020a9d00597020a110050f020a1600552022b110054b020a49005022f0a110051b0221111a50f18110015502190a11005
  | 4, 0, 14 => 0xf024e1110500020d160040f024e111550f02721110571020a1100500020d1400494020a1700500020d0c5540f521211005020a071100522020a270050f02210c005020a0d890050f025711005020a0d160050f027411005
  | 4, 0, 15 => 0x20d170c0050f720a11055000f1811154020b0d0c0054b020a4100552020d0c0054b020d0c0050f020aa00050f2d1811005020a0d200050f0a1811155020a9511005020a17000850f1211001050f0211007650f021d11005
  | 4, 1, 0 => 0xf120a11005000f12111044b020b170050f0247110050f020c006550f024a110050f120a111050f181105105022b0a110054b020a1e0050f610a110050f580a11005020d0c00105020d180c0050f4f1811005
  | 5, 0, 0 => 0xf020a11001060f020a18110060f020a1100c560f020a113f0060f02c20a11006510f020a0c0060f020a11001560f020a11170060002500a110050f020a0b110060f020a0c008660f52020a110065c1b020a110060f020a116b0060f020a4d001c64b0f020a11006
  | 5, 0, 1 => 0xf020a1100be6d80f020a11006020a0d11170060f020a1100ba6000f020b110054b02420a11006c00f020a1100600020a0c007f50f020a1100d360f020a0c001a60fc6020a1100652020a0d11006000f020a0c0054b020a0d110060031020a11005900f020a11006
  | 5, 0, 2 => 0x1b0f020a110060f33020a0c0060052020d110050f020a0c000560f020ac411006c10f020a11006b90f020a110060f020a11009360f020a110c00600020a0d0c0050f020a1100bf631020a1100056a80f020a110060f53020a11006020a0d1100106020a0d1811006
  | 5, 0, 3 => 0xf020a11006560fbd020a110064b0f020a4d0060f02120a110060f020a1100d76a90f020a110060f020a0c008c60000020d0c0040fc7020a110060f020a89008a6020a0d110c00600020d11001050fcd020a110060f020a1100a4653020a0d110060f02c80a11006
  | 5, 0, 4 => 0xf020a1100a360fae020a11006000f020a008650f43020a110060f40020a0c006020a0d1100656004b020a17005000f020a4d1c50f2d020a110061b0f240a11006000f0289008a500020d110c0050f35020a110060f020a1100bc60022020a110051b020a0d11006
  | 5, 0, 5 => 0xf020a11008660f330a1100056000a11008c7f54b020a11170060f020a4d111c6000f0200a18a50f024f0a110060f020a1100af6000f020a55a15020a0d87110060f020a1100b860f020a1100b060f020a1100cb6000f0a11008c50054020a11005000f020a11155
  | 5, 0, 6 => 0xf020a11001a60f02d40a110060f020a27001c6000f024f11005000f020a110050f020a11051060f020a11480060f02690a110060f020a1100a66024e2b0a11006000a0d11008c50f020a1100d26510f020a110060f020a13110060f52020a1600600020a1e11005
  | 5, 0, 7 => 0xf020a11000560fb1020a110060f020a1100ab60f020a1100d960f020a0c005560f8b020a1100602690a0d110060f020a6a11006000f0213110050f020a1100d560f020a0c410060f020a1100d0651020a0d1100600020a11007f50f020a11008d602880a0d11006
  | 5, 0, 8 => 0xf020a11008c60f020a1100c36000f020a007b50f33021311006000f530a270050f020a1100ac60f020a49110060f02500a11006000f240a110050051020d110050f020a1100aa60f02bb0a110060f4e120a110060f33020a11006020a0d11001a60f024f1100056
  | 5, 0, 9 => 0xf52020d110060f024e11001061b0f020a250060f020a11d60060f530a11270060f020a0c00a16940f020a110060f52024e110060f020a0c007f60f020a1100b460f024e0a0c0060f020a17001c6000f0211558a5310f020a110060281500a11006a20f020a11006
  | 5, 0, 10 => 0xf02240a110060f02ad0a11006220f020a11006000f5218110050f0281110c0060f020a11b7006a70f020a11006000f020a340050f020a1100c960f020a0c008a60f020d11001060f02420a0c0060f520a18110060f020a1100b560f020a1100086000f330a11055
  | 5, 0, 11 => 0xf024e0a11106b30f020a1100622020a11001c60f020a1100b66540f020a110060f020a11005565c020a0d110060f33020a340060f020a1141006000f020a16005000f020c008a50f020a270c0060f020d110c006000f020a0c555020a0d4d110060f53020a27006
  | 5, 0, 12 => 0xf02da0a110060f520218110060f020a11007f60f024e0a11006000f021d11005000f024e111050fa5020a110060f53020a170060f02720a110064b0f020b1100600020a00a17f50fd1020a110060f420a11000560f020a1e110060f33020a110560f020a1d11006
  | 5, 0, 13 => 0xf020a1100cc60f52020a111560f02ca0a110060f0a18110005600022b0a11005000f0211008a5000f020a115550f020a11ce0060f020a1100b260f020a11008a6000f11008a8c5000f0a11558c50f02420a110060f021811001061b0f0221110060f02560a11006
  | 5, 0, 14 => 0xf120a110050f02910a110060f020a1100cf6
  | 6, 0, 0 => 0xf33020a110060f020a110005600020a11007f50f020a11001a6000f020a11005510f020a11006000f0a11008c51b0f020a110060f020a110c0060f53020a11006000f020a0c0050f020a11001060f020a18110060f020a11170060f52020a110064b0f020a11006
  | 6, 0, 1 => 0xf0211008a5000f020a115550f020a11008a60f02420a110060f020a11007f60f024e0a110060f020a11005560f020a11008c6
  | 7, 0, 0 => 0xf020a11005
  | _, _, _ => 0
def S55_stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 52
  | 7 => 44
  | _ => 0
def S55_wireAt (i : Nat) : Nat := sprW (fld (S55_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S55_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireAt (fld ids 8 0) :: S55_stateWires n (ids >>> 8)
def S55_S (s j : Nat) : List Nat :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWires (packed &&& 15) (packed >>> 4)

def S55_wireSAt (i : Nat) : Nat := if i < 219 then S55_wireAt i else 0
def S55_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S55_wireSAt i; (w, projBit S55_r1sG w, projBit S55_r2sG w)
theorem S55_wireDAt_eq (i : Nat) :
    S55_wireDAt i = (let w := if i < 219 then S55_wireAt i else 0; (w, projBit S55_r1sG w, projBit S55_r2sG w)) := rfl
def S55_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S55_wireDAt (fld ids 8 0) :: S55_stateWiresD n (ids >>> 8)
def S55_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireSAt (fld ids 8 0) :: S55_stateWiresS n (ids >>> 8)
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
def S55_idxH (s h : Nat) : Nat := bsr (S55_htAt s) h 10 0 (S55_NN s)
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

def S55_symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem S55_symsG_ok : S55_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms S55_goalM == S55_goalM)) = true := by decide +kernel
def S55_ori (zs : List Nat) : List Nat := pickMin 0 zs S55_symsG zs (hk 0 zs)
theorem S55_ori_ok {u ys} (h : RunD dom_55 S55_goalM u ys) : RunD dom_55 S55_goalM u (S55_ori ys) :=
  pickMin_runD 0 ys h S55_symsG ys (hk 0 ys) S55_symsG_ok h

def S55_Z (s : Nat) := bar dom_55 S55_goalM S55_pairsG S55_r1sG S55_r2sG S55_mpG S55_SD S55_SS S55_NN S55_htAt S55_idxH S55_ori 0 S55_pool6G S55_cutHitH s
private theorem S55_z0 : ∀ i, 0 ≤ i → i < 0 → S55_Z 0 i = true := by omega
private theorem S55_z1 : ∀ i, 0 ≤ i → i < 0 → S55_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z2 : ∀ i, 0 ≤ i → i < 5 → S55_Z 2 i = true := span_ok (by decide +kernel : span (S55_Z 2) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z3_0 : ∀ i, 0 ≤ i → i < 64 → S55_Z 3 i = true := span_ok (by decide +kernel : span (S55_Z 3) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z3_64 : ∀ i, 64 ≤ i → i < 80 → S55_Z 3 i = true := span_ok (by decide +kernel : span (S55_Z 3) 16 64 = true)
private theorem S55_z3 : ∀ i, 0 ≤ i → i < 80 → S55_Z 3 i = true := (range_split S55_z3_0 S55_z3_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4_0 : ∀ i, 0 ≤ i → i < 64 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4_64 : ∀ i, 64 ≤ i → i < 128 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4_128 : ∀ i, 128 ≤ i → i < 192 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4_192 : ∀ i, 192 ≤ i → i < 256 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4_256 : ∀ i, 256 ≤ i → i < 271 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 15 256 = true)
private theorem S55_z4 : ∀ i, 0 ≤ i → i < 271 → S55_Z 4 i = true := (range_split (range_split S55_z4_0 S55_z4_64) (range_split S55_z4_128 (range_split S55_z4_192 S55_z4_256)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5_0 : ∀ i, 0 ≤ i → i < 64 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5_64 : ∀ i, 64 ≤ i → i < 128 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5_128 : ∀ i, 128 ≤ i → i < 192 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5_192 : ∀ i, 192 ≤ i → i < 227 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 35 192 = true)
private theorem S55_z5 : ∀ i, 0 ≤ i → i < 227 → S55_Z 5 i = true := (range_split (range_split S55_z5_0 S55_z5_64) (range_split S55_z5_128 S55_z5_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z6 : ∀ i, 0 ≤ i → i < 24 → S55_Z 6 i = true := span_ok (by decide +kernel : span (S55_Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z7 : ∀ i, 0 ≤ i → i < 1 → S55_Z 7 i = true := span_ok (by decide +kernel : span (S55_Z 7) 1 0 = true)
theorem S55_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S55_NN s, S55_Z s i = true := by
  interval_cases s
  · exact fun i hi => S55_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z7 i (Nat.zero_le i) hi
def S55_RootG (s : Nat) : Bool :=
  scr dom_55 S55_goalM s S55_pool6G S55_xsM || S55_cutHit s (S55_ori S55_xsM) || found S55_SS S55_NN S55_idx s (S55_ori S55_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S55_rootChecked : span S55_RootG 4 4 = true := by decide +kernel

theorem S55_proper_failG : ∀ zs ∈ S55_xsM.sublists, zs ≠ S55_xsM → unorientedCov S55_pairsG zs = false := by decide +kernel

theorem S55_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 S55_goalM s S55_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S55_rootChecked s hmin (by omega)
  unfold S55_RootG at hr
  rw [scr_no S55_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S55_cutHit_sound hcut (S55_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S55_SD_eq (by decide +kernel) S55_ori_ok S55_cutHitH_sound S55_checked s hs _ hf.1 (Run.perm hf.2 (S55_ori_ok h))

theorem S55_noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S55_noCircuit

def S47_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 69), (6, 7), (6, 14), (9, 73), (10, 14), (11, 15), (11, 75), (12, 14), (13, 15), (13, 77), (65, 69), (65, 73), (67, 71), (67, 75), (68, 69), (70, 71), (70, 78), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78)]
def S47_r1sG : List Nat := [3, 5, 5, 6, 6, 9, 10, 11, 11, 12, 13, 13, 65, 65, 67, 67, 68, 70, 70, 72, 74, 74, 76, 76]
def S47_r2sG : List Nat := [7, 7, 69, 7, 14, 73, 14, 15, 75, 14, 15, 77, 69, 73, 71, 75, 69, 71, 78, 73, 75, 78, 77, 78]
def S47_mpG : Nat := 0xffffff
def S47_pool6G : List Nat := []
def S47_xsM : List Nat := roots_47.map (· &&& dom_47)
def S47_goalM : Nat := goal_47 &&& dom_47
def S47_NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def S47_HT : Nat → Nat → Nat
  | 4, 0 => 0xdeb393a58d990af8
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def S47_dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa
  | _, _ => 0
def S47_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a22ac6885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def S47_stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def S47_wireAt (i : Nat) : Nat := sprW (fld (S47_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S47_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S47_wireAt (fld ids 3 0) :: S47_stateWires n (ids >>> 3)
def S47_S (s j : Nat) : List Nat :=
  let packed := fld (S47_stateB s (j / 256) (j / 16 % 16)) (S47_stateW s) (j % 16)
  S47_stateWires (packed &&& 15) (packed >>> 4)

def S47_wireSAt (i : Nat) : Nat := if i < 6 then S47_wireAt i else 0
def S47_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S47_wireSAt i; (w, projBit S47_r1sG w, projBit S47_r2sG w)
theorem S47_wireDAt_eq (i : Nat) :
    S47_wireDAt i = (let w := if i < 6 then S47_wireAt i else 0; (w, projBit S47_r1sG w, projBit S47_r2sG w)) := rfl
def S47_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S47_wireDAt (fld ids 3 0) :: S47_stateWiresD n (ids >>> 3)
def S47_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S47_wireSAt (fld ids 3 0) :: S47_stateWiresS n (ids >>> 3)
def S47_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S47_stateB s (j / 256) (j / 16 % 16)) (S47_stateW s) (j % 16)
  S47_stateWiresD (packed &&& 15) (packed >>> 4)
def S47_SS (s j : Nat) : List Nat :=
  let packed := fld (S47_stateB s (j / 256) (j / 16 % 16)) (S47_stateW s) (j % 16)
  S47_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S47_stateWiresD_eq (n ids : Nat) :
    S47_stateWiresD n ids = (S47_stateWiresS n ids).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S47_stateWiresD, S47_stateWiresS, S47_wireSAt, S47_wireDAt_eq, ih]
theorem S47_SD_eq (s j : Nat) :
    S47_SD s j = (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w)) :=
  S47_stateWiresD_eq _ _

def S47_htAt (s i : Nat) : Nat := fld (S47_HT s (i / 64)) 32 (i % 64)
def S47_idxH (s h : Nat) : Nat := bsr (S47_htAt s) h 3 0 (S47_NN s)
def S47_idx (s : Nat) (zs : List Nat) : Nat := S47_idxH s (hk 0 zs)
def S47_CN : Nat → Nat
  | _ => 0
def S47_CH : Nat → Nat → Nat
  | _, _ => 0
def S47_CV : Nat → Nat → Nat
  | _, _ => 0
def S47_chAt (s i : Nat) : Nat := fld (S47_CH s (i / 64)) 32 (i % 64)
def S47_cidxH (s h : Nat) : Nat := bsr (S47_chAt s) h 1 0 (S47_CN s)
def S47_cidx (s : Nat) (zs : List Nat) : Nat := S47_cidxH s (hk 0 zs)
def S47_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S47_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S47_cidxH s h
  decide (i < S47_CN s) && (S47_chAt s i == h) && S47_checkCutByIdx s ws (fld (S47_CV s (i / 32)) 52 (i % 32))

def S47_cutHit (s : Nat) (ws : List Nat) : Bool := S47_cutHitH s (hk 0 ws) ws

theorem S47_cutHitH_sound {u ys} (h : S47_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S47_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S47_cutHit_sound {u ys} (h : S47_cutHit u ys = true) : ¬ RunD dom_47 S47_goalM u ys := S47_cutHitH_sound h

def S47_symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem S47_symsG_ok : S47_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms S47_goalM == S47_goalM)) = true := by decide +kernel
def S47_ori (zs : List Nat) : List Nat := pickMin 0 zs S47_symsG zs (hk 0 zs)
theorem S47_ori_ok {u ys} (h : RunD dom_47 S47_goalM u ys) : RunD dom_47 S47_goalM u (S47_ori ys) :=
  pickMin_runD 0 ys h S47_symsG ys (hk 0 ys) S47_symsG_ok h

def S47_Z (s : Nat) := bar dom_47 S47_goalM S47_pairsG S47_r1sG S47_r2sG S47_mpG S47_SD S47_SS S47_NN S47_htAt S47_idxH S47_ori 0 S47_pool6G S47_cutHitH s
private theorem S47_z0 : ∀ i, 0 ≤ i → i < 0 → S47_Z 0 i = true := by omega
private theorem S47_z1 : ∀ i, 0 ≤ i → i < 0 → S47_Z 1 i = true := by omega
private theorem S47_z2 : ∀ i, 0 ≤ i → i < 0 → S47_Z 2 i = true := by omega
private theorem S47_z3 : ∀ i, 0 ≤ i → i < 0 → S47_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z4 : ∀ i, 0 ≤ i → i < 2 → S47_Z 4 i = true := span_ok (by decide +kernel : span (S47_Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z5 : ∀ i, 0 ≤ i → i < 1 → S47_Z 5 i = true := span_ok (by decide +kernel : span (S47_Z 5) 1 0 = true)
theorem S47_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S47_NN s, S47_Z s i = true := by
  interval_cases s
  · exact fun i hi => S47_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z5 i (Nat.zero_le i) hi
def S47_RootG (s : Nat) : Bool :=
  scr dom_47 S47_goalM s S47_pool6G S47_xsM || S47_cutHit s (S47_ori S47_xsM) || found S47_SS S47_NN S47_idx s (S47_ori S47_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_rootChecked : span S47_RootG 2 4 = true := by decide +kernel

theorem S47_proper_failG : ∀ zs ∈ S47_xsM.sublists, zs ≠ S47_xsM → unorientedCov S47_pairsG zs = false := by decide +kernel

theorem S47_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 S47_goalM s S47_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S47_rootChecked s hmin (by omega)
  unfold S47_RootG at hr
  rw [scr_no S47_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S47_cutHit_sound hcut (S47_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S47_SD_eq (by decide +kernel) S47_ori_ok S47_cutHitH_sound S47_checked s hs _ hf.1 (Run.perm hf.2 (S47_ori_ok h))

theorem S47_noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S47_xsM ∧ ws.Perm zs := by
    refine ⟨S47_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S47_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S47_xsM
  · subst heq; exact S47_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S47_pairsG (by decide +kernel) hrun'
    have hbad := S47_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S47_noCircuit

def S59_pairsG : List (Nat × Nat) := [(1, 33), (3, 35), (9, 41), (9, 73), (11, 43), (11, 75), (32, 33), (34, 35), (40, 41), (42, 43), (42, 106), (65, 73), (65, 97), (67, 75), (67, 99), (72, 73), (74, 75), (74, 106), (96, 97), (98, 99), (98, 106), (104, 105), (104, 106)]
def S59_r1sG : List Nat := [1, 3, 9, 9, 11, 11, 32, 34, 40, 42, 42, 65, 65, 67, 67, 72, 74, 74, 96, 98, 98, 104, 104]
def S59_r2sG : List Nat := [33, 35, 41, 73, 43, 75, 33, 35, 41, 43, 106, 73, 97, 75, 99, 73, 75, 106, 97, 99, 106, 105, 106]
def S59_mpG : Nat := 0x7fffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 6
  | 5 => 1
  | _ => 0
def S59_HT : Nat → Nat → Nat
  | 2, 0 => 0xfae775c16b6af114
  | 3, 0 => 0xe80ad27c88359ee955dbddba524e055e4c7fbd3043958cd3165fc3d9
  | 4, 0 => 0xd9cde658a3e64ccd88359ee967f80b484aa4a973253454fc
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def S59_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000e000e000e000e000c0c0c0c0c0c0c0c0f000f00000000000e0e00000e0e00000f0f00000f0f00000e000e00000000000a0a0a0a0a0a0a0a
  | 0, 1 => 0xc0c0c0c000000000c000c00000000000c0c00000c0c00000c000c000c000c000e0e0e0e0e0e0e0e0f000f000f000f00
  | _, _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x43032103
  | 3, 0, 0 => 0x24c042450424a0424b04783047260424904
  | 4, 0, 0 => 0x728505728b05024504728905724505728d05
  | 5, 0, 0 => 0x728505
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def S59_wireAt (i : Nat) : Nat := sprW (fld (S59_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S59_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireAt (fld ids 4 0) :: S59_stateWires n (ids >>> 4)
def S59_S (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWires (packed &&& 15) (packed >>> 4)

def S59_wireSAt (i : Nat) : Nat := if i < 14 then S59_wireAt i else 0
def S59_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S59_wireSAt i; (w, projBit S59_r1sG w, projBit S59_r2sG w)
theorem S59_wireDAt_eq (i : Nat) :
    S59_wireDAt i = (let w := if i < 14 then S59_wireAt i else 0; (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl
def S59_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S59_wireDAt (fld ids 4 0) :: S59_stateWiresD n (ids >>> 4)
def S59_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireSAt (fld ids 4 0) :: S59_stateWiresS n (ids >>> 4)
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
def S59_idxH (s h : Nat) : Nat := bsr (S59_htAt s) h 4 0 (S59_NN s)
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | _, _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) 32 (i % 64)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) h 1 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem S59_cutHit_sound {u ys} (h : S59_cutHit u ys = true) : ¬ RunD dom_59 S59_goalM u ys := S59_cutHitH_sound h

def S59_symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem S59_symsG_ok : S59_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms S59_goalM == S59_goalM)) = true := by decide +kernel
def S59_ori (zs : List Nat) : List Nat := pickMin 0 zs S59_symsG zs (hk 0 zs)
theorem S59_ori_ok {u ys} (h : RunD dom_59 S59_goalM u ys) : RunD dom_59 S59_goalM u (S59_ori ys) :=
  pickMin_runD 0 ys h S59_symsG ys (hk 0 ys) S59_symsG_ok h

def S59_Z (s : Nat) := bar dom_59 S59_goalM S59_pairsG S59_r1sG S59_r2sG S59_mpG S59_SD S59_SS S59_NN S59_htAt S59_idxH S59_ori 0 S59_pool6G S59_cutHitH s
private theorem S59_z0 : ∀ i, 0 ≤ i → i < 0 → S59_Z 0 i = true := by omega
private theorem S59_z1 : ∀ i, 0 ≤ i → i < 0 → S59_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 2 → S59_Z 2 i = true := span_ok (by decide +kernel : span (S59_Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 7 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 6 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 1 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 2 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 6 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S59_noCircuit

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

def S31_pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 35), (5, 7), (5, 37), (6, 7), (6, 14), (9, 41), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (32, 33), (34, 35), (36, 37), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def S31_r1sG : List Nat := [1, 3, 3, 5, 5, 6, 6, 9, 10, 11, 11, 12, 13, 13, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44]
def S31_r2sG : List Nat := [33, 7, 35, 7, 37, 7, 14, 41, 14, 15, 43, 14, 15, 45, 33, 35, 37, 39, 46, 41, 43, 46, 45, 46]
def S31_mpG : Nat := 0xffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S31_HT : Nat → Nat → Nat
  | 3, 0 => 0xeb874629
  | 4, 0 => 0x3b576e79
  | _, _ => 0
def S31_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000ffff000000000000ff00ff0000000000c0c0c0c000000000aaaaaaaa
  | _, _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6884
  | 4, 0, 0 => 0x35605
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 3 => 16
  | 4 => 19
  | _ => 0
def S31_wireAt (i : Nat) : Nat := sprW (fld (S31_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S31_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireAt (fld ids 3 0) :: S31_stateWires n (ids >>> 3)
def S31_S (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWires (packed &&& 15) (packed >>> 4)

def S31_wireSAt (i : Nat) : Nat := if i < 6 then S31_wireAt i else 0
def S31_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S31_wireSAt i; (w, projBit S31_r1sG w, projBit S31_r2sG w)
theorem S31_wireDAt_eq (i : Nat) :
    S31_wireDAt i = (let w := if i < 6 then S31_wireAt i else 0; (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl
def S31_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S31_wireDAt (fld ids 3 0) :: S31_stateWiresD n (ids >>> 3)
def S31_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireSAt (fld ids 3 0) :: S31_stateWiresS n (ids >>> 3)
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
def S31_idxH (s h : Nat) : Nat := bsr (S31_htAt s) h 2 0 (S31_NN s)
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | _, _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) 32 (i % 64)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) h 1 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

def S31_symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 1 → S31_Z 3 i = true := span_ok (by decide +kernel : span (S31_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 1 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 1 0 = true)
theorem S31_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S31_NN s, S31_Z s i = true := by
  interval_cases s
  · exact fun i hi => S31_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z4 i (Nat.zero_le i) hi
def S31_RootG (s : Nat) : Bool :=
  scr dom_31 S31_goalM s S31_pool6G S31_xsM || S31_cutHit s (S31_ori S31_xsM) || found S31_SS S31_NN S31_idx s (S31_ori S31_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S31_rootChecked : span S31_RootG 1 4 = true := by decide +kernel

theorem S31_proper_failG : ∀ zs ∈ S31_xsM.sublists, zs ≠ S31_xsM → unorientedCov S31_pairsG zs = false := by decide +kernel

theorem S31_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_31 S31_goalM s S31_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S31_rootChecked s hmin (by omega)
  unfold S31_RootG at hr
  rw [scr_no S31_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S31_cutHit_sound hcut (S31_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S31_SD_eq (by decide +kernel) S31_ori_ok S31_cutHitH_sound S31_checked s hs _ hf.1 (Run.perm hf.2 (S31_ori_ok h))

theorem S31_noCircuit : Lower dom_31 roots_31 goal_31 5 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 5 := S31_noCircuit

def S63_pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 35), (5, 7), (5, 37), (5, 69), (6, 7), (6, 14), (9, 41), (9, 73), (10, 14), (11, 15), (11, 43), (11, 75), (12, 14), (13, 15), (13, 45), (13, 77), (32, 33), (34, 35), (36, 37), (38, 39), (38, 46), (38, 102), (40, 41), (42, 43), (42, 46), (42, 106), (44, 45), (44, 46), (65, 69), (65, 73), (65, 97), (67, 71), (67, 75), (67, 99), (68, 69), (70, 71), (70, 78), (70, 102), (72, 73), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (96, 97), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [1, 3, 3, 5, 5, 5, 6, 6, 9, 9, 10, 11, 11, 11, 12, 13, 13, 13, 32, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 65, 65, 65, 67, 67, 67, 68, 70, 70, 70, 72, 74, 74, 74, 76, 76, 96, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def S63_r2sG : List Nat := [33, 7, 35, 7, 37, 69, 7, 14, 41, 73, 14, 15, 43, 75, 14, 15, 45, 77, 33, 35, 37, 39, 46, 102, 41, 43, 46, 106, 45, 46, 69, 73, 97, 71, 75, 99, 69, 71, 78, 102, 73, 75, 78, 106, 77, 78, 97, 99, 102, 106, 101, 102, 105, 106, 109, 110]
def S63_mpG : Nat := 0xffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 4 => 16
  | 5 => 473
  | 6 => 1181
  | 7 => 564
  | 8 => 30
  | 9 => 1
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | 4, 0 => 0xd6331b2cbe28ca4fbce56e8eb2d69a95a8e468d09f2ac4d89c19dfd38c61b6cb6b730a8c54fb14c041be15ff3d26cf65354df1a71570472c0c3e68e70b6f6524
  | 5, 0 => 0x260fd93525eb3fcc249d6b3823d77fe523abbe4823a23e89235966d8228ee9072197c05e1fef57aa1f70723f1f2320d51e93bde91e8058591cae61fe1bb173cf1b8d70381b0d94f81af7c40b1ac736ae1a54c3dd19f002ca197f075619456ef316fef57316429b1e158eef321522743d1452d8ca141e3af01411fe0b1392e671124b979f11b7cc1010e57c0f1022f8cd0fc010ae0f9ae98c0f0376620f0332ef0f017a210f007cff0da60dc40cf0433c0bd9e2980b48b519098b84e1096d2e8d096c5fb408853084075a414806ab7ab306aa92860675350906241bf804c6d3d203ba5260037f591f033b09de02fbcd3c02d618b401fde1fe017e1bbf0014cc34
  | 5, 1 => 0x4b547a3f4af711774a2d3a944933087f483dee85480b669d47936cdb4777b6f645f0fc5745dc822545704d93456b0f2743c7303e4269dbc042400ab642223f1540cd3a0d40a04471404727433f9ccc1d3efaa6913eee43363ec2c8313ddaf1f93cf5d4a23c8d23ad3c84b62b3c0e257b3b3d276538ab6203389de3dc3838c6e737df31b637056e113683531c363f0b223621db21361a86c83519e6af34651a1633c9991632675a5e3109bafb308db0922f8b548d2e79e1882dfeefa42d8687ba2d7459c82cd98b792ca30d982c2d87fc2b51ba872a65b09e2a54622829f3842329c6bcf728cb26f727f5319b27780edf277778c3275a82e126e9c45a26c9690a
  | 5, 2 => 0x6dbe93646d926a5e6d87a2246d77d4b46d33e5be6d1fd88a6cbada0a6caccf5a6c605bd76c3f03e56c0d02f26c03d6b969f3ed1369a0a91468168e686812683d6710357766beeb0666bed0fa669b71d765d57115651aa1a3640a5566634054c262d0f8c56237ccca622ec3a661b0709e617c0bff60d9974c60287e785f404e4b5e50774d5dbb15505cbb386d59f6e02059dcee6257f7d89757e80036571ff354570a0d2955bdd4be559136575512dfc554c1651e547bc27d5453838b5449e68653e06dbe534bfb4852b944bb51403626502f65364fcdbd674f8431e84ec5af014e3e6d554e37f52c4e1303714e0bc4ab4d1d10134cbc43a34c869dd24bbf57f3
  | 5, 3 => 0x8da9bff58d8cf56c8d6d40948cf7bad78c238c508a954dec898102628857548e8843159686b4e7fd8578f86d856375cf85541e86853c170b84d069c6843617e383df3aac8351897682ea2bb382df7efd8272de918256a4a981aab51e811b4ac480be6fab809ad5d580352bae7ffdc4327eecd74c7e5073687e322e137daffe997d42c6e37ca098337c8154db7bc407fe7b9d3dc87b9b2e167b3e3eb77b1e2cec7a8f369479b8c7e57976ab1c7824062277c9b5777697d19e74785e7374330771739aa5d5738a035d7382cc49731efa6e72ee7bea729cba9771e7e85971af16cb7089dbb5707d75927070fbc17030cadf6f12035b6ec02e2d6e284d266dc4d58d
  | 5, 4 => 0xab22607caa58eb72aa2cd254a9f69340a9c16705a9b6bcc2a862b6bda7e6d6c2a7a55b23a7847a46a70b6a47a6e60d86a5d92187a591629ea5420e92a50b689ba45f4c25a3abe77ba20e4defa18ae628a17d767ea127fcd2a09c8b5fa08e665e9fe373809fdcab549fb05d299f83388b9f76f88b9f286e719e9760ed9e420b669e3055fc9d8720509d35b88c9c58a3929bacaf9e9b4aaac79b3ff55b9ac23df99a95e66e9a2259fe99d48aec99640c3098ff7d189884625397b0361f96eb679096b6cda3966d153594f55c4094277bde938c689a92be376091f21a6191df87b7915264c190fdcd4690b4c6ab901a3ca88f6ae82e8e8ba68f8e2849a88e0e9f0b
  | 5, 5 => 0xcf3dad3eced0865bce90e02dce538ec7ce239bf5cdac6926ccf50b9ccc273f97cb693604cb5f3bf4cb216abec9d9eb2fc9753074c95d42e4c8d31845c8722c1cc86cfb16c71d961cc6fb25d1c6e859fdc5ff7832c524d4cec38da9fac195c1dcc0a28d29bf4e8724be688950bdf74bcdbd8217f2bd7fff7dbd5b1c3cbd404339bcf5e8dcbcb1c0acbca2446cbc42eda9bc19f720bbcc07edbbb34387bbaf4bf2b9f8e7ceb9613cb9b8f3555fb885c623b75e7fd6b6d08778b6820c4ab3a8ee87b38959a8b2b27daab2590174b1e1eaa6b04f2877b04ae222afda173faf95bacbaf6a473baf14ca68aef24d79ad2e779bad22f234ac669aa5ac16a478abe12ca7
  | 5, 6 => 0xf39bb0b6f1779119f1767386f098f7f9efc112b6ef1fb356eee7d4f6ee6d9ac7ee5bc42fee5b9e85eda89fa7ed51c65bed26e9f2ecda0cddeccbcd22ec3c4a63eb09a77aeaf76d1ceab06a14ea2e2ea1e973bd88e935fdfbe90c8092e8f3b8fee8bb504ce878caa3e766ce63e722fcd2e62cc3a3e555c485e524719de52091d3e3fb6966e3f0d969e2ec43b9e250fe43e1355073df9ad0dbdf32f982df13141adea697ffddb0a983dc087208dbd9a212db1860a7dab82172d9fc6bc1d9e15ce1d9d5a7a8d8a41a8ad710662bd6802b2fd5b671fcd56a878bd4753a8cd45c7ea4d448c0cbd4065989d3bf3c75d3844563d19cc104d16db6e4d081910dd00dc7bd
  | 5, 7 => 0xffb40720ffac63dfff7afcc8ff5abcaefdb96a52fd262da4fd0953d9fce00ea5fc3fc17efba704bcfb420f4efaeb2c6afae4a04ff9b3447bf88e5fc5f7d24f8ef7ae8723f69f9da2f69a3ccef60fce18f5f1112cf5cf2b5bf52d222af4f743e6f3b55378
  | 6, 0 => 0x1072f855102905bb0fe06a850f94778e0f7755760f71baa30f1ac8a80f0463fb0efed72e0efba0af0e6c2b710e5bbdc90e478ae10d29d5770d1d529e0cb6939a0c5945f60c1f02150c0e908d0be8586c0b82bf600b2a1b7b0a8fd4f00a2a0a0009aa56de0964b73b095ff760092e5e200919abb30917cd68090295a908fdf63d0830fc4207a6589f072c559906d0618706919ada0610aeba05efb47505da074305d5d04005ba407a050dd50304e9c22d04d253f30466d47c03b2f47803ab4ae503a32bd60357d901034908f602f6a8040290d5630287c42f0271360f024321f20232bd2a01d1085a019d8acb0167b62500ecc34f00bc658000398bea00009519
  | 6, 1 => 0x1f59837e1f1dd3fa1def83c61ded40cf1dc8cdcc1da936e71d8b597a1d73c5b51d4f03f01c7a56041c707dac1c64e7851c5ab7901c3f46781c1ff23a1c1169451c08b69d1bff83e21bf11aa21bee78a01ba2b3281b85c8341ad1cb891a5946b21a4649bf1a20ef3f1a1b8bba19ceff6019b583f01996612a196263ae18fa168a18e8483218e599ae18b5029718a7b9131858e3c4184eb778184783b517e26eb917ad7913176ddc1917500d49172b971c172a1add160c2a0716086d571584cf1215747012156de492148fd50c1470774f13a9097c13967636137c76121312dc8e13062e3612c012cc122f6b1c1205425811f7ed3111660abc1138db0710e9a093
  | 6, 2 => 0x2c9ebfe62c659db12c41480a2c2d87fc2c0f72bd2bc4685f2bbe27f12af51f372ae993172ac839752aac74862a82c5162a360f122a31a2052a2ac6dd2a26d10429cfd330298ba9982947a3e128c41013286eeca928611bee27df70d7279080862776297a2767f71d274b5dc12704fa6726ee811a26a5321b268ce4be26346faf2624da0725876bb025800bd425527a4e252681ef248c939a248ba0ae24558a5324458586243c203724359c6c23f9cc9523b0977223ae61e6238fa7632386cba923665c5e231c575822ffbe2c22fd19d122c2c019224bc32f2216ddb921b111e421a5235b211db13120d8ad8620a38aa5204fbe8a1fd3fb1c1fc3be8a1fc245e4
  | 6, 3 => 0x38061c8b3802e94637c1035737b06d7e3792f1ee373f4d5b371fe74736dc76e8366a457236404c123623692d3606beb435ddfeba35babf7b35ad27a9350c646034ff19f13483f5c734624ef934427a283413edfc33ceffd133bb047133a2fa0d33a130a3339a4b5633622b53336186aa330eb8d532e622ca32e2329a32dfa63f328ff1ab32039d5c31f2deaa31e64bf831a9fe163198d11f3156a4863108fc3d30fc6b2a30933f793052084c302ba209302a0d0a2fbe27ba2fb895b22f6821fb2f341a572f237ac22f0dc9ee2f05462b2ee415c22ed6f8ad2ed39c582ec7793b2eba3bcd2eaf02ff2e58dbac2e4afea72dcc81012d3736862cf047fa2ce23311
  | 6, 4 => 0x44385bf6442d08cc44258c6344120a0d439f98b8431e91e6431b832e430a70334300a05c426967eb423499c941d0e864417a21c2410f17fd4108e4c140f5e2aa40c04aef4072ff164057c6d73fa897c93fa205083f3bab043f220c0d3f1d5a2d3efaa6913ef0f41a3e6a57443e660b503e35a7763dc828943db6355b3d7d07093d74a7e53d73ce193d2a6f3a3cfe4c653cfdef483cacb5713c9226ab3c6199e43c3b959c3c0299c73bddebe23b6261de3b5a69003b46b7f23b2629843b256c7d3b064b353aa426fc3a77fec439ee477039cc545639a2ce7039668727390e6d3238e2f54d38b74929388d7668386e68953853c03e38449e26383dfaeb381b0600
  | 6, 5 => 0x5206aea15204e2c051f75ec851b132bc50f956dd50e423c050df226950b96f5e5096c674505948c850512c1750114aa64fe59f4f4f93fafc4f8eedc64f38ca094f11ff794eabfc1f4e53e1a64e3922714de213514de1c0cd4d6f5a0e4d5d5c034cb836774c7d26954c7523504c65da244c0050654bbb9cff4b7082d34b16f3ad4b05a8554abc430b4a9030b2494f687d490aa330490a621248ce269b489f352b4891825e48805dc047621b9f475f297447538fd94748834046c3c47846a6d8f446875f0a464dc7e24632d46546016fc345fef78d45f9b6d145f7fa2745e712d945aca1be4544ac13450c816945069b8e44ea375e44662cd54454de9b444ba156
  | 6, 6 => 0x5f0485095ee444df5eae5fd85e985a945e5057135e2947e25d93a9c55d2943e05cb67b205cac6d915caae6c25c7eb63a5c5eb6495c5d0b625c3355645bade38a5ba695335b584e8d5b13b6d15aeb8a075a19e9715a0ae8155a066c895a037c6b59fcb75259e48d435998d71059944a9f598ca2fa596f14125967d2c658c45e9c58c02ff258b0c64e587eac3d5802081057fc5af957e3760b57bb5b1c57a6280c57427a53573377ec570cb48c56ba69d65691bf0056078fed55dbcb0555a9e777559a4bca5561f954550a1a1b54fcf59654e8c6da54de4a4e54ccee34549c36e25464e1ac544ff7f3541eb5a052f3a85b52dd87365279f522523dbcba522ba69b
  | 6, 7 => 0x6d03e4616cfdfd426c12d0176bbe6fb96b77862f6b131df96ab598f16aad85646a6ec8da6a67e0056a52c93a6a46039969f3110a69ed6f7e69dbbcd169b6a16469b363c869a33311695b5d746892eed5688c90d66856dd92682b9112682226a0681170d06785611167547209673230e8670967ab66ec9c9f66d9080266c23f4c66b7e48d66835f696676c86965d790aa65c484d86542081b64eb60d1641a792063a37586633854b663016bd562f163f862d5465962d092bf627ef144624e19ee6220edc461df57dd61b3f05161abeb3e6172a971615e05716122c11661221f6a6106776e609b50ac607294116022249f5fef7c745f9a899f5f6614685f243766
  | 6, 8 => 0x7c4f1df87bb816bb7b9f39e67b99748e7b69d73b7ae957697ad1a1f77a86a7017a0beded79f0cce079c408f779850322792d092478d3a2bb78bbecfa78a500207897bba578360b76773358b5770d96bc77033fc276facd9076eb55db765db7cc763158357549286875034ab574db0c7a74cbc1bb74c3248674b337ae73a2ed457397f032730ee07d72b38f7972669c45720c52cb7204ca6471ba90f2717e1580716c320a714cd55f70f57e2e70a41af2704caf9f704614ac7018ef436fe329586fa7bd856fa080ca6f9b05916f98cef16f91448b6f53ae526f1876dd6f16a6376ef3a11f6dd4aa3b6dbbb2cd6d682f466d2d61226d231bd56d1c59076d0a401b
  | 6, 9 => 0x8719a0fa86a9d2318698d1188685af7a8638fc42860d3ced85a052478593ffeb84fae4c884eb77c684ea3a1884ade48e847e5e2a8479229a8414497483eb648a83d27e8883cd6da08352d0d0834ffb40832991bc82ebf9dc82ba377282b60b9a827cb659826cfe1c8221f92181adc1e881a6c690819d91ca815741828147a46b813197c1812f0301810cbad680f09a5d80e4249d80b4a02d80929c358045d69980328e47800699b17f9d81587f98e1957f7d5c317f5709597f4a72d67f47608c7f41cb2a7eadf1a17ea5718f7e8850fd7e4d72837e29d9467de9bf9a7de97b757dc04d5a7da6f4657d7405997d45d74a7d4474667d2d76bd7d0a66bb7c74b841
  | 6, 10 => 0x96b9c0fe96801a0a967ae5ac95f8f5c295f0526c95cd547e94f6c92494d37f4c9488f7e694562fc79405bbff93fda08493eddade938c689a9387671492b232c692204558921caa709201cc5991d6e9cf91b95fac918bdd49918218de9180407e9163980a9134665f905eebd190472caf903dfbcf8fc16be08fb8708e8f661f508f173dc08df619528d1932d88d0605f08ccb17448c910b328c4ccfa68c3a5bf58bf2f36e8be770b48bd2d9038b3ace648ac3048d8a95de728a6ffbe08a1dbba589f8c669898c4b74895ccc3a88dcc82788ad9bcb88a020b58895a1de8878e647884fc62a883ba56f87fb787f87f5406c87eddb5f878c40bd8785e3c18732dbba
  | 6, 11 => 0xa3a600d3a340dfe6a2aa9ee1a29acd80a2734e7da26ae58fa24cdeafa22cbb53a218d693a1cd8a9fa1b4322ca191b987a180c4bca0fdf0c0a0e0cdbba0975f33a038d8e1a02714c29ffeb9a29fd6619a9f87fb589f764cfa9f7065c49f570b419f1341d89ee8b6a49e3f999b9e255eab9dff8c239df30c8f9d7b0b559d70f3f39d2ea3919cadab899c9832349c26a2ef9c1b0adb9bd4ceee9bac7bfb9b8d5f559b8b22689b4f50169b2ca00f9ac388729a55490a9a4385b19a31f0289a0e4dd799d1d10a99ad0c3499a25ec69958c4bf993df39a9923b07d98c760cd98c1f86398bb2b35987efe9e9877019d98753d9897e94e8697b8b62496f8e57796cee875
  | 6, 12 => 0xb24d3dcbb245d698b1d944a6b1ceaf96b1ab6315b1896794b16e9bb0b16b6b0ab15a9790b0e8a317b0d0019eb0bc4069b0480edfaff43cc6af66512baf3de031af092fddaf0321aaaf01e8caaedcdd92aed99372ae147da4ade5fe96ade3a12dad6034fdad4ed806acfe2777acb38099ac684509ac1ab2cfabe7dcb7aaad06e0aa7d7284aa53114daa3f904baa04050aa9e19d0aa9c75bc2a9a05b04a9466db5a9388d68a89e4d69a89b5406a88e2675a83853e9a8303cc1a7dab947a7949caca7934f5da735b5f3a703a029a6ec5081a6cb0a84a654229ca5fa983da5eb7caba5c2b9dda59f5c89a4fc2372a4ab1e31a4a96e0da47d6d9ba469cc14a3c9fe2c
  | 6, 13 => 0xbf5dc695bf20ad74bf14b4d2bef7ca43bec56a25bea5ae9abe5cdb19be59d4fcbe368878be0471aabdfd6682bdf92c5cbd431d38bcfbebaebcc384adbbfe3f10bbeaacb6bb6e812ebb687e9abb4ab70dbb308cffbab7fd1bba45d8b2ba2f7a38b9e5b227b9e450afb9bb52aeb99b871cb99562ddb87c9f18b8213fd4b815c2d9b7a1bf08b7702b44b75ec5e9b722bf15b702cfa3b6f49d6db663dbfcb64838e0b5d09f10b5b3bcf0b55d4b7ab54a4467b54625beb529a6fbb5197659b5119d0eb4f81f97b4a44f5eb495df6db48c5e83b4871a89b3d6a2a0b3ae2a45b3a31f2ab39c3338b3466610b302ff0cb2e07feeb2b36c85b27c5007b27bbb6db25df8ab
  | 6, 14 => 0xce16c52bcdd4ac67cdad83c2cda6cea6cd841daecd5d2d78cd17a2b9ccbdbc00cc073e49cbc4e2c9cb97c596cb1a9a85cb1a5ec2cae0fc51cab25d83ca7b2f22ca6a8519ca69d308ca442503c95dc1bdc8eb8c92c8d5ee79c8c6b769c85a6c17c8509069c7fb5cd3c79bea4ec7610a74c6ff5b14c68f4e73c60803d9c5d02579c5ab2375c5781509c529bb97c4fd05a2c4e3a7ccc4b7a208c4b1fb44c4aca905c4a616e0c48bd224c472e068c451629cc4008b8fc3ccfb40c3a323c6c3963e99c30861c5c23f2621c1c8dca8c1a7e774c19526bcc1654d27c13f803bc134e24ac1100c0bc0eb56bcc0a28d29c07413edc037e561c00f89d5bfd845e9bf746bd2
  | 6, 15 => 0xdb7e710edb6169acdb1dc837dac13ec4dab02276da9c0a8dda73dd54da60be2bd9bb9447d9ba4b79d9a8c153d9405a5ad8c3e5d3d899c6e2d7e4acf4d7d86c73d793a466d72c07f4d7228ec5d6e6c1b6d6e041c1d6b2ede5d64c40fad638914bd5c1288cd5bc5864d59918ffd5826dd5d5434865d5419c37d512d491d508b66ad4e75e12d4be8510d4b440b3d4302ee6d40215a9d3e0ac08d3bf6c1bd39db284d3312196d2f0b0dcd2ecf287d221a092d21711f1d1bbeac4d1bb412cd1b86869d10a929ed0dc4314d0ca7fd5d0691e49d0570a11d046be94d0140f60cff1cf73cfeea613cf4b4bcdcefdd593cec6447ccea7de16cea5b18dce94908ece65b390
  | 6, 16 => 0xe9938c6ee8f88384e8dc24e5e8cc1367e844879ae8379e47e818230de7f6c180e77219c9e6a0abc8e69d57c3e6809c26e61ec216e5b88a40e4d9e280e4c9ecdce4864fd3e473c298e428b83ae422b678e3df5281e3d8d4aee3860355e37b1021e359dccde3198abbe2ca45f6e271c026e24c91bde207a8e8e1fa3882e1e8b29fe1e40f12e1a5957fe151f44ae1505681e0a8a2f7e04cbc59e01369a8e004c4d9e0043d42dfc51480dfb7cafcdfb15d2bdf6889a1df67b9b0df39ee52df0535dfde4587f7de2aa606de25bf59dde5d303ddde01f7ddbc4a40ddb8fba9ddb2cbeddd54a7d6dd238aaadd04b1f8dcb9da2edc957b17dc27ce5ddbefe56bdbee5ae6
  | 6, 17 => 0xf911afb4f8f96f5cf883879bf8760525f84c2fd3f80a5324f7bb60adf77eef98f73a769ef70af663f6e09871f6aa0a3af6a904e8f6a4d934f692f1b1f65bffd9f61539e9f4dbcc22f4cbf0acf4a63c97f440783df4375650f41d88e8f3aff01af3993c93f358e93df349443af314af98f2d30f9df2bdd68df284be26f1e87c3df1cab528f1b5a1e9f18d2de4f17b2cbbf15bb7f7f0b615e7f09356daf038df61f02141daefcd9ffaeeee3513eedaf613eecbe2abeeb408beee788198ee61f54dee32b891ee219eeaede49018eda41b84ed735e44ed710855ecc28b85ec72554fec427309eb72a822eb69929aeb35a072eadfdabbea552f40ea361090e99e5639
  | 6, 18 => 0xffeecf0dffeb162cffdc72e5ffc3794fff889b57ff798f39ff5e7c32fede0884feacc3e5fe59e7bdfe305462fdf29485fda269fdfcb635e9fc5b7a13fc324405fc151aa3fbaabeadfb85bbbbfaca024dfabd60bcfaa23547fa896ad7f9c7b715f9c2fdaef9a796d0f9a42cc8f99408d0f96cfdf4
  | 7, 0 => 0x17c5515b177ea1cc1762f548175489f71748008b16fcf62d16e06d6c163b0c6c1504ae421456a034141501b713a6c4f4135336fc12fdb824129b58c811fb9b0511d6fcd111bbfe8811a703101138db071111076c110ef92e10b5c03810a86dc310a32a83102f2ef80fe34c8d0f8e18210f1ccb8c0e35a79f0d22c07c0cadaf8f0c5d9d770c4349d80bf4285e0ab9dad90a31d4fa099489520917cd680911d74608ee85590856e82b084ab2930841238b083ef509079614d705887f6b05052e5e049617bf03bbfe8f03b2d4cc03679b17031afc87031a80c402fad6d10210c75b020fe53101be8721008773a60071c7a9005b25a7004ef00f0032cb4f00238726
  | 7, 1 => 0x36647ac73613cc43354e703035053a2632d6a72c32cfe6913297b742323075f23207c25c30ca9b993008e6782f9b83bd2f99c3b52f8b3da02f4adfff2f21d4522ed5c9a72e43133b2d4955ee2c9e463a2c6846c32be890ab2be614882bc4685f2b629e192b405cec29a2c9bd2901e06b284205bb282ead80281ca7d227c16f892697e8a626592eff2633e43025f33ecb25a06037250a8f2924c60fe223973c152328682321e00d6a2141b64320ea1eee20881d511f5a6e161f2faccf1ead13091e11c3ee1d8849071cfe01c51cb3daa01bdbf9a21ba4410a1b8d09c81a4657bc1a26899419b5836f196a791118ee5c6a18c304951850054318210b9e181f3814
  | 7, 2 => 0x4c75b25f4c36993b4be972db4b9e687d4b6feba84b1be1334a9106df4a63a8244a461ae84a18f75c4a0f365649d1a27a49b47f7549331d91492308e0491947da48aa772348294e40481d8a0247d27fa4479a41cc46cda6694690c1e24634c66045e9bc0245c4f61744fa0ee944ca9309442f8a7143e151e443d58eb94391bc72435799ec42d719ef4215bd7d4063a198402d8bbc3f8f8aef3f0b31163ef1f27e3e7addf63d9f10e23d226d743c7116693bc878be3bb6c6f53bb1aca63b0eb7703a53c35839f1ba6739d1b93a39698aa839377bff388884e237bc6ed737a735ab378b2a383788608737556c273736f9a6370a61c936b1472f36a3a7fd368bf29c
  | 7, 3 => 0x6f5bff936f3349a86f12e2cf6d06cb8a6cca85bd6caa52d46c921eed6be42ce96b83491c6b35c94b6b2672546a7ab3c86a4bcee66a242046697e96106955aed368b0cc426826258e6755e5316739299266e82bef6620b9a7652e3e1f64c6bce963d8d4bd63cc115662d8cb9861beef9461847d176117845d6109b91360be40c15e4edd165d8be2c85d3dd03a5d0b7a765cf0f3c85c9b51aa5c1b83955b2595195add09145a9d7bcf59f29c9759a7923958f2debd589d98e7585ba9a357fb54d956176659556171de54b3f8fb52a522de5238b42d51ff4f2451bc16db513b914c51379c4a506d2f9c4fbf57694fabe7e74f4e93f74ee7ca0c4ca9df194c79ca81
  | 7, 4 => 0x8cfd1bf38c8835318c73a10c8b96d0138a8f990f8931331a88b153de87a195fe8758e35c87486f788734e8a186f5978b864e4d4d8643acb085a2b23e8551c242851b637085078a8f84daec9484aa63cb8436045083f0064783bd7a228365f29583453e5182fa4b2180bf22f17f46fa5b7f1a86fd7ec354807e7a39bc7dedb8257d656b327d51efda7d50016c7c3e38447bf2181e7b8b6d157ac02b0d7a60b0277a32fc937a1c09a379053a8778f3c0ed7897bba57869153f77acca0577716025776d4a3d75fb925b7594bef97436d5ab72ad2b977216a8ac71d07ca07154bb157139d88371387e7a70ed741c709e28d4706a5a186fe168016f767a316f5d1fae
  | 7, 5 => 0xadd9d3a8adaf1361ad7f3eaaad7123f4ac92888dabbaf2ffaaa21efaaa9d04aba992c7fba98d6ad2a964ad3ea8349c16a806c3f0a7de80e0a7870ed9a6403555a5fabf58a58b8280a5086cbfa4e85830a4e7c4d3a4bd6261a3104300a2bbab0ba225af67a205f57ca1ca6833a1058be49ea8cd5b9e950c369d8bd2d19d4e84559d08d79e9c0ed9a89bf613d39bce82d49b899e3f9b0645af9aafc0649a7099869a3ac6af995f5a8e98a5e6a09898c2cb988e21c297bdb56697724255972737f795b6cab894c77cc794bcbbec944377a4936993799163980a90db68bb906b3c48902031ea8fb859eb8f5c73f68e5fe9698e3c128f8e2b6c4e8dcab6438db1c47c
  | 7, 6 => 0xccf92b43ccdd20b9c949d476c8d116d2c89fd233c871cfb4c835d5dcc7f4178bc7d59901c78588a0c6ea5468c663182bc619e221c5476c58c530c395c506c693c5052eddc458fe97c429cbf5c206d7acc1eb7bb3c1d2cc09c1bbcd4ec0b02bb8c0582376c03ef3cebfca937bbf6e874ebf654925bf5887a1bd7972b1bcfd38a6bb7abd19bb652286bb627d67bb4be8ebba4cef42ba1e3b92ba076a05b97c5ee4b90d3a35b8f47ec0b8d61784b8a62e67b855edc9b6b50832b66c4cb1b5d0eae6b5b0760bb5765e35b3e566eeb35d1922b2d18eb4b2c1f90cb2565e3eb24c2792b19cc54cb0f874f0afdea4aeafccb39daf8e9f3baf6e9e0eaeb8934bae6a6c65
  | 7, 7 => 0xe9b5bdfbe831896de7fa000ae7b38d80e7126db9e61c15d7e600b12be5e1375de5821cd2e5673058e4afc7a3e48016fee422b678e3d096f1e3ae92f3e1f8e74fe1202df0e0b42e25e01fd6dce00b67acdffc7207df72b4c1df171427decb6a83dd568e63dd0625d6dcfe1ad6dcb31078db55272adaa1a24fd9660bcdd91aa5d1d9064381d88aef6bd885eb6dd856cff9d72ffdb8d7271de4d6186889d5d306d4d544326cd4a6646dd4179aa1d3f0aeded3ebc1ead3e6491ed37445c4d2e580e3d28dd89cd28431ded27a8b24d1b86869d17ee560d145e89dd0c279edd0ab2c9bd09ce78fcfec104acf8f816bcf78d5c1cf44770dcd85be64cd3a351bcd1c9ce0
  | 7, 8 => 0xfede37fbfeb0f725fdfe2851fd9a4923fc988953fbb7d641fb13c062fa72af9dfa44832dfa0d6b18f9b4a13ff9a8de2af99664d4f84dd18df803cf42f802fa3bf7471e5bf6efe83ff68cee03f625d425f5d92105f50d1376f406bb75f3f1910ef3a686b0f3399440f2c1052af28940baf21e610ef203166ef1b9005df1b1807ff15bb7f7f0d84188f0a78b93f03ad29cf01746c1ef0dc6d7ee4d03acedaeac85ed8e5d74ed55185ded2193a8eca043f3ec3b5971ec3a6e4eec37a8a4eadf3822ea9f0c51ea361d2eea2214bde9e2c3ac
  | 8, 0 => 0xfca45aa7ee17d85bebaa5577e50ac2afc853e5fac224757bb1606fc2b0028674ad042f43acb924e5a54a46d9a3f1d6579ce3352698d72b3f96692c988d034d13825c72ab796ac1ab6bd4974164cd913457a7aa6b552177dd4ec968ed4d5615d9459ad3662e54f183204bc7c71c7fdeee1a971b4c0bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ff00ff00ff00ff00eeeeeeee00000000ffffffff00000000eeee0000eeee0000ee00ee00ee00ee00e0e0e0e0e0e0e0e08888888888888888
  | 0, 1 => 0xcccccccc00000000ffecffec00000000cc80cc80cc80cc80ffff0000ffff0000ee00ee00cc00cc00e0e0e0e0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaa
  | 0, 2 => 0xf0f0f0a0f0f0f0a0ccccccccccccccccffffaaaa00000000cccccc88cccccc88aaaa0000aaaa0000ffa0ffa000000000cccccccccc80cc80ffa0ffa0cc80cc80
  | 0, 3 => 0xf0f0f0f000000000ccccccccc0c0c0c0aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888f0f0f0f0f0a0f0a0ffff0000aaaa0000cccccccccc88cc88aaaaaaaa00000000
  | 0, 4 => 0xff11ff11ff11ff11f1f1f1f1f1f1f1f1eeeeeeeeeeeeeeee9999999999999999c4c4c4c4c0c0c0c04444444444444444f4f4f4f4f4f4f4f4c0c0c0c0c0c0c0c0
  | 0, 5 => 0xffffeeee00000000f0f0e0e0f0f0e0e0ffffeeeeffffeeeefefefefe00000000fefe0000fefe0000fefefefefefefefeffffffff11111111ffff1111ffff1111
  | 0, 6 => 0xffffffffffff0000ffff000000000000fffffffff0f0f0f0fffff0f0fffff0f0f0f00000f0f00000ffff0000eeee0000f0f0f0f0e0e0e0e0ffffffffeeeeeeee
  | 0, 7 => 0xffffccccffffcccceeeee0e0eeeee0e0eeeeeeeec0c0c0c0ffffffffc0c0c0c0fcfcfcfcfcfcfcfccccccccc88888888cccc8888cccc8888c8c8c8c8c8c8c8c8
  | 0, 8 => 0xffee0000ffee0000ffffffff01010101ffff0101ffff0101ff01ff01ff01ff01eeeeeeeeccccccccffffffffccccccccaaaaaaaa88888888cccc0000cccc0000
  | 0, 9 => 0xff00ff00ff11ff11f0f0f0f0f1f1f1f1f0e0f0e0f0e0f0e0ffffffff00001111ff00ff11ff00ff11f0f0f1f1f0f0f1f1eeeecccceeeeccccffeeffee00000000
  | 0, 10 => 0xffffffff88888888ffff8888ffff8888f8f8f8f8f8f8f8f8eeeeeeeeeeee0000eeeeeeeee0e0e0e0ccccc0c0ccccc0c0eeee0000aaaa0000ffff0000ffff1111
  | 0, 11 => 0xfafa0000fafa0000ccccc8c8ccccc8c8a5a5a5a5a5a5a5a5fafafafafafafafaa0a0a0a0a0a0a0a0eeeeeeeeeaeaeaeaf8f88888f8f88888eeeeeaeaeeeeeaea
  | 0, 12 => 0xffffffffc8c8c8c8ffffc8c8ffffc8c8ffff0000fafa0000fffffffffafafafafafafafa00000000ccccccccc8c8c8c8fffffafa00000000fffffafafffffafa
  | 0, 13 => 0xccccccccccccc8c8ffffffff00000505ff00ff05ff00ff05cccccdcdcccccdcdaaaaa0a0aaaaa0a0fafafafac8c8c8c8fafac8c8fafac8c8fcfcf0f0fcfcf0f0
  | 0, 14 => 0xffecffecffecffecffa0ffa0ffa0ffa0f3f3f3f3f3f3f3f3ccccc8c8c8c8c8c8fafafafafafa0000ffff0000ffff0505ff00ff00ff05ff05cccccccccdcdcdcd
  | 0, 15 => 0xececa0a0ececa0a0cccccccc80808080cccc8080cccc8080ffffffffffa0ffa0ffffffa000000000ffffffa0ffffffa0ffa00000ffa00000cccccc80cccccc80
  | 1, 0 => 0xffffffff00005555aaaa5555aaaa5555ffffaaaaf0f0a0a0f0f0a0a0f0f0a0a0ffffaaaacccc8888ffffaaaaffffaaaaffffa0a0a0a0a0a0ececececa0a0a0a0
  | 1, 1 => 0xccccc8c8c0c0c0c0f0f0e0e0c0c0c0c0ffffffff00004444fcfcf8f8fcfcf8f8ffffc0c0ffffc0c0fcfca8a8fcfca8a8ffffffaaffffffaaffffffffffffaaaa
  | 1, 2 => 0xc8c8c0c0c8c8c0c0eeeecccce0e0c0c0f0f0f0f0e0e0c0c0ffffffffeeeecccceeeecccc00000000fefefcfcfefefcfce0e0c0c0e0e0c0c0ffff3333ffff3333
  | 1, 3 => 0xffeeffccffeeffcccc88cc00cc88cc00ffaaff00ffaaff00fffffffffafaf0f0fafaf0f000000000ccccccccc8c8c0c0fafaf0f0c8c8c0c0fafaf0f0fafaf0f0
  | 1, 4 => 0xffffffffffaaff00ffaaff0000000000ffaaff00f0a0f000fffafff000000000fffafff0fffafff0f0a0f000f0a0f000ccc8ccc0ccc8ccc0ffaaff00cc88cc00
  | 1, 5 => 0xeeeecccceaeac0c0fafaf0f0eaeac0c0eeeeccccaaaa0000eaeac0c0eaeac0c0ffff0000fffffffff0f0f0f0a0a00000cccccccc88880000ffffffffaaaa0000
  | 1, 6 => 0xffff0000ffff5555aaaaaaaa55555555ffffffffffaaffaaf0f0f0f0a0a0a0a0fffff0f0aaaaa0a0ffffccccaaaa8888ffffffffaaaaaaaafafaf0f0aaaa0000
  | 1, 7 => 0xeeee0000cccc0000fefefefefcfcfcfcffffffff33333333ff11ff11ff33ff33f1f1f1f1f3f3f3f3ffff0000ffff4444fcfcfcfcf8f8f8f8fcfcfcfca8a8a8a8
  | 1, 8 => 0xfafaaaaaf0f00000eeeeeaeaccccc0c0eeeeeeeeaaaaaaaaeaeaeaeac0c0c0c0ccccc8c8ccccc0c0eeeee0e0ccccc0c0f0f0e0e0f0f0c0c0ffffeeeeffffcccc
  | 1, 9 => 0xfffffffffcfcfcfcfcfcfcfc00000000fffffcfcfffffcfcfcfc0000fcfc0000c3c3c3c3c3c3c3c3a8a8a8a8a8a8a8a8ff33ff30ff33ff30ff30ff30ff30ff30
  | 1, 10 => 0xaaaa8888aaaa8888fcfcfcfcfcfcf0f0eeeeaaaa00000000ff00ff00ff3fff3fffffffffffffc0c0eeeeaaaaeeeeaaaaff00ff00ff03ff03fcfcfcfcfcfc0000
  | 1, 11 => 0xff00ff00ff00ff33f0f0f0f0f0f0f3f3aaaaaaaaaaaabbbbffffffffffffccccffffcccc00000000f0f0f0f0f0f0c0c0cccc3333cccc3333f0f0c0c0f0f0c0c0
  | 1, 12 => 0xff00ff00ff33ff33f0f0f0f0f3f3f3f3cccccccc33333333ffff0000cccc0000ff00ff00cc00cc0033333333ccccccccffffccccffffc0c0ffffffff11115555
  | 1, 13 => 0xffffffff88888080ff88ff80ff88ff80eeeeeaea000000008888808088888080ffaaffa0ffaaffa0ffffffffccccc0c0ffff1111ffff5555cccccccccccc0000
  | 1, 14 => 0xfffffffffffff0f0fffff0f000000000ccccccccccccc0c0cccccfcfcccccfcff0f00f0ff0f00f0ffffffff000000000aaaaaaa0aaaaaaa0ccccc0c000000000
  | 1, 15 => 0xff00ff00f000f000cccc0000c0c00000eeee0000eaea00008888888880808080aaaaaaaaa0a0a0a0ff00ff00ff00ff0fcccccccccccccfcfaaaaaaaaaaaaafaf
  | 2, 0 => 0xf0f0f0f0f0f00000eeeeeeeeeeeeccccaaaaaaaaaaaa0000ff00ff00ff0cff0ccccccccccfcfcfcff0f0f0f00f0f0f0fffff0000f0f00000ff00ff00ff0fff0f
  | 2, 1 => 0xffff4444ffff444400000000ffffffff0000ffff0000ffff555555555555555533333333333333330f0f0f0f0f0f0f0fcccccfcfcfcfcfcfffff00000000ffff
  | 2, 2 => 0x5555555544444444555544445555444454545454545454545555555500000000ffff5555ffff0000f5f5f5f5f0f0f0f0ddddddddccccccccffffffff44444444
  | 2, 3 => 0xfffffffffefefefefffffefefffffefe0101010101010101bbbbbbbbbbbbbbbb1111111111111111555555555555000055555555505050505555505055555050
  | 2, 4 => 0xe0e0e0e0e0e0e0effffeeeeffff0000fefefefef0f0f0f011111111ffffffff0000000011111111ffffffffffffeeee0000111100001111ffeeffeeffeeffee
  | 2, 5 => 0xffffeeeeeeeeeeeeffffcccccccccccc0000cccc0000cccc0000eeee0000eeeefefefefeeeeeeeeefcfcfcfcccccccccfefeeeeefefeeeeefcfcccccfcfccccc
  | 2, 6 => 0x77777777ffffffffffff88880000777700007777fffffffff8f8f8f8fffff8f8fffff8f8070707070707070700000000cccccccc00000000eeeeeeee
  | 2, 7 => 0xfefefafafefefafa37373737373737373232323232323232fbfbfbfbfbfbfbfb0505050505050505ffff888888888888f8f8f8f888888888eaeaeaeaeaeaeaea
  | 2, 8 => 0x5050505fffffffffffffafa0000050500000505ffffffff05050505ffff0505ffff05050404040404040404cdcdcdcdcdcdcdcdfefefefefafafafa
  | 2, 9 => 0x1313131313131313ecececececececec00000000fafafafafffffafafafafafafffff0f0f0f0f0f00000fafa0000fafafffffafaffff0000fefefefecccccccc
  | 2, 10 => 0x5f5f5f5fffffffffa0a0a0a0ffffffffffffa0a000005f5f00005f5fffffa0a0ffffa0a0005f005f005f005fffffffffececececffffececffffecec
  | 2, 11 => 0xffffeeeeffffaaaaffffffffcccc88883333777733337777ffffeaeaffffeaea3333222233332222ffffbbbbffffbbbb0000555500005555b3b3b3b3b3b3b3b3
  | 2, 12 => 0x5555cccccccccccc8888f0f0f5f5f0f0f5f50000444400004444ccccddddccccddddfffffafaffffaaaafffff0f0ffff00000f0f0a0a0f0f0a0a
  | 2, 13 => 0x5050f0f05050f0f111133331111333300000000ffffaaaa00005555ffffffffffffaaaaffff0000fffffafaf0f0f0f0ffffeeeeccccccccffffaaaaaaaaaaaa
  | 2, 14 => 0xffffffffeaeaeaea3333333322222222ffffffffbbbbbbbb0000000055555555aaaa0000ffffffffbbbb3333bbbb3333000000005555ffff005500ff005500ff
  | 2, 15 => 0xffff0000aaaafffffffffafaaaaafffffffff0f000000f0f0f0f0a0a0a0affffccccffff88883333333377777777ffffffffeeeeaaaaffffffffcccc0000
  | 3, 0 => 0x50505050f0f0f0ffafafafaf0f0f0f0c8c8c8c8c0c0c0c01111111133333333f0f0f0f0f5f5f5f50000000044444444ccccccccdddddddd0000ffff00000000
  | 3, 1 => 0x333300003333000030303030303030302222222222222222eeeeaaaacccc0000bbbbbbbb33333333000055550000ffffcccc8888cccc0000fffffafafffff0f0
  | 3, 2 => 0xfffffffff3f3f3f3fffff3f3fffff3f3333333333030303033333030333330303333333300000000ffffffff33330000ff33ff00ff33ff00f3f3f0f0f3f3f0f0
  | 3, 3 => 0xffff3333333333333333333333330000f3f3f3f333333333f3f33333f3f33333ffff3333ffff0000f3f3f3f3f0f0f0f0bbbbbbbbaaaaaaaaffffffffffff3333
  | 3, 4 => 0xfefefefeaaaaaaaa0000000003030303fffffffffffffcfc0000030300000303ffffffff03030303ffff0303ffff0303abababababababab0303030303030303
  | 3, 5 => 0xfcfcfcfcf0f0f0f0000000003f3f3f3f00003f3f00003f3f151515151515151500000000fcfcfcfcfffffcfcfcfcfcfc0000fcfc0000fcfcfffffcfcffff0000
  | 3, 6 => 0xaaaabbbbaaaabbbbfffffcfcffffccccffffccccf0f0c0c00f0f0c0c0f0f0c0c0000333300003333f0f0f0f0ffffffffccccccccffffffffffffc0c0c0c0c0c0
  | 3, 7 => 0x3030f0f03030f0f111155551111555500000000ffffccccfffffcfcf0f0f0f0ffffeeeeaaaaaaaa0000000000003333ffffffff00003333f0f0f3f3f0f0f3f3
  | 3, 8 => 0xfffff0f0ccccc0c00f0f0f0f0c0c0c0c000000003333333333333333fffffffffcfcf0f0cccc0000ffffccccffff0000000000003333fffffffffffffcfcf0f0
  | 3, 9 => 0xfffffcfcfffff0f0030303030f0f0f0f1111111155555555ffff0000ffff3333aaaaaaaabbbbbbbb0000ffff0000ccccffffffffffccffccfffffffffcfccccc
  | 3, 10 => 0xcfcfcfcfccccccccafafafafaaaaaaaaffffffff0c0c0c0cffff0c0cffff0c0caeaeaeaeaeaeaeaececececececececefcfcccccf0f00000000033330000ffff
  | 3, 11 => 0xffffffff00000f0f00000c0c00000c0caaaaafafaaaaafaf00000f0f00000f0ffffffff0fffffff033333f3f33333f3f0f0f0f0f0f0f0000ffff0f0fffff0000
  | 3, 12 => 0xccccccccc0c0000003033333030333330505555505055555c8c88888c8c8888800000000fffff0f0fffffcfcccccccccfffffafaaaaaaaaa0000000000000f0f
  | 3, 13 => 0xffff0000ffff0f0f000000000c0c0c0caaaaaaaaafafafaf0000ffff0000f0f0000000000f0f0f0ffffffffffff0fff0333333333f3f3f3f000000000f0fffff
  | 3, 14 => 0xffffffff0000ccccf0f0fcfcf0f0fcfcaaaaeeeeaaaaeeee00000f0f0000ffffccccc0c0cccc000003030303333333330505050555555555c8c8c8c888888888
  | 3, 15 => 0xccccccccccccffffaaaaaaaaaaaaffff000000000000ffff333333333333ffffeeeeeeeeeeeeaaaaf0f0fffff0f0f0f0ccccffffccccccccaaaaffffaaaaaaaa
  | 4, 0 => 0xaaaaaaaa00000f0f0f0f0f0fccccc0c0c0c0c0c000003333333333330000555555555555cccc888888888888f0f0f0f0f0f0ffff000000000000cccc
  | 4, 1 => 0xffff0000ffffccccf0f0f0f0fcfcfcfcaaaaaaaaeeeeeeee88888888cccccccc00000000ffff000000000000f0f0f0f0ff00ff00ffaaffaaaaaaaaaaffffffff
  | 4, 2 => 0xf0f0f0f000000000f0f00000f0f00000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a55550000555500005050505050505050cccc0000ccccccccc0c0c0c0cccccccc
  | 4, 3 => 0xf0f00000f0f00000aaaa0000aaaafafafafaaaaaaaaafafaaaaafafaaaaa
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c0500c0200140c0400703c0850680606c1606140c014020280850180500c0a021406014030040050540601c1404d40c0180903c1c50540605c1604d4060240500c085010030080100140c038070340850680601c1906140c0140b0280850300607c1e07540c04807044085
  | 5, 0, 0 => 0xdc0c0181f0780862500c018072a408619c0c0180703c0860dc36018090580860106501807058fb60100c018071481d60680601c050580860100c0184e0580860100c018b418808601034018333d008622415018070581360102809c070580860100c0185c1785b60100c09c070940061900c018630585b62700c0181f058086
  | 5, 0, 1 => 0x1080c0185c03c5b60302701c050580860100c018d00800860d4650181f0580860f00c018073140860540c018010580860d40c0181f09400601034018f30580862340c018070580860d40c018b0058086010060ac3b08008603006024250140861080c0181f0780861080c0180739408601028018070940060300500801058086
  | 5, 0, 2 => 0x100c018090202260100c018c110c08601006098030580860100c39ce60580860100c37c070580860d80601c540580860100c274072840860a00601c0505808600004018f30580850300710c0502c0860182c01c030580860100601c030e00860100c274090580861840c018070586b60100c018bb0580860103401859058086
  | 5, 0, 3 => 0xdd08018070580860f01a018070580860100c018da3a00860c00c0180703c41601032018090580860d40c4001f05808601072018070580860100c01807160ec62c40c018071881860100c0180931408601032018070584162c43f01807100186010820182e0581360d00c01805080086010650185c0585b62c40c01807058b66
  | 5, 0, 4 => 0x10e4018070581c60101a0181b05808601034018c70580860100600c01058086030061a80703c0861080c018072000860540601c160e413610804018030040861080c1d80703c08601060018330586b60300601cc50801860300618c070780862700c0189b0580861080c018e603c08601082018070781360100709403008006
  | 5, 0, 5 => 0x1300c018070580860100c018071bc08601c0500c020580860100c018922440860100c344070580860101a0180905808618434018330580860100c0183b32c0860102d018070e41360100c39c09058086010e1018071000861900c0181f058fb60103f0182e1000862a00c0180707808601807314510581860100c018be028086
  | 5, 0, 6 => 0x1101018070581d60100c320750580860100c0182a004006030060b03b0800861080c0180903c08615c0c018070780860100c018090581c6010820183b0801360000c018050280850dc0c0180903c0860100c018980780860100c018b8080086010060ac070940060100c018090944160100c018010e8086010ba01807058086
  | 5, 0, 7 => 0x100c1b4070580860182b01c050580860c00c0180701400600004018073640850100c01809094006010060c4030580860103f018030040860540c0182e0580860540c018170580860680601cb40581860000c01807058b652a00c0183b0800860100c018072bc0862c40c018310581860dc36018010580860107a1e407058086
  | 5, 0, 8 => 0x3dd010181f0580860a40c0180709400601082018071781360bc82018070581360100c018073d41d60540c018070780861840c018071780860300613405058086010060ac5c0585b60100c294070580861080601c5103c0860100c01807258086010061a4071000860a40c09c0705808629c0c29807058086010e1018073f8086
  | 5, 0, 9 => 0x100c0189512408633c0c018ce0800860300607c1e020fb61180c018070580860680618c0705808603006024050580860300601ced14808603006094050040062a00c018950580861080c018090140860100c01807058dd60100c280070580860102d0180700c0060100c018310e80861f00c048070580860a42801807058086
  | 5, 0, 10 => 0x1807014510580860540c0183b0800862c40c018070781860100c3ac071480860100c0189225c0860dc36018073d4086010060b8030580860f00c018070140863c80c018071480860bc3f01807100086108820180703c1361ec0c1d807058086010061240300408603006094050280860100c01807168fc60103201801058086
  | 5, 0, 11 => 0x100c0180910c08601066018071000860100c018070781d60100c01899058086030060b0070940061940618c070580860101a018071880860300601c051480860100601c030780860103f018da1000860100c09c260580861840617c070580860100c018071680060bc0c018010580860d8061cc070580860100c0180708c086
  | 5, 0, 12 => 0x10280182605808601034018333d40860100c018072680860300601cc403c0860103f018071001c60100c018260940060d4820181f0581360101a018010580860100c040070580860dc36018070581d60304801801058086000040300632c08501045018070580860100c018071d008622c150180705808634c3601807058086
  | 5, 0, 13 => 0x100c09c010580860300610c050040860300601c050e00860102d01807100d760540c0180717808601056018071480861840c0185c0585b601032018310580861080c0180103c0860000c019020580853800c018070580862c434018330581861080c0189803c0860540c018070500860100c018093a00860100c018d6080086
  | 5, 0, 14 => 0x3a80c0180703c086010060ec030800860100c0183b2b00860d43f0181f1000860dc360180707808603006098050580863dc36019070580860103f018071f40860d40c0181f1240863dc0c0181f078086030060b05c0585b6010650180718808601034018330581d60100c0180723c0860300610c0a03c0862c40c0183b080186
  | 5, 0, 15 => 0x300601cd50800860101a018310580860100c1d8071e00860100c1c4070580860fc0601c051000862201a018070581860100c0188417808621c82018070581361080c38c0903c0862c4320180705818637036018073a00860100c018010e40860d40c0181f1880860100c0184a0580860102801801058086018070940500c006
  | 5, 1, 0 => 0xbc0601c030580861080c0183103c0860300610c050280860103f018071fc08603006014010580860100c0182a0e05b60100c12c070580860100c0185c1885b61080c018050040860100c27c0727808611c0601c050580860100c274070780860103f0185c1005b60100c0182108008603007094050080060540601c84058136
  | 5, 1, 1 => 0xd40c3fc1f0780861200601c030580862cc0c018070581860100601cfd0780860100c0185c1486b60100c3b807148086010cd018d81000860100c018680e00860dc81018070580860100c10c0b028086030a4274070580860dc360183b0800860100c018bf02808601007124030080860d40c0181f40c0863a80c018073c0086
  | 5, 1, 2 => 0x1080c018072a4086010600188405813601003008010580862a00c018072680860bc0c0182e05808633c0c0181f0780860100c01807160006010cd018cc0800860182c0ac070580862500c0180703c0860100c018310940062d41a01807058186010060ac070e008601050018070580860000c01807394085010060cc520206b6
  | 5, 1, 3 => 0x1082018090581360102701c030580860680601c160e81863bc0c018071480861900c018b40581860180710c0500c0860100c2f00710c0861080c018072b40861080601c0303c0860100c0188a0800860100c2743b0800860103f1d8071000860100c4000740c086010060242500c0860101a018070640860d40c01902058086
  | 5, 1, 4 => 0x2a0ab018070580862a00c018090580861b80c018070580860101a018070780860100c0185c0585d60bc0c01807058d76010060cc3e0580860100c01898268086030060c4050580860100c0183b25c0860fc0c018050040860100c1d8750580860d40c0181f3d40862c465018070581862700c018aa058086030060140a058086
  | 5, 1, 5 => 0x100c1d80704408601034018331780861840c018071480860100c324070580860103f018091000860010801807058085010c0018072fc0860100c0182e0940060100c018091240860100c3e8070580860300e1d8070580860d40c0181f0581d60d40607c030580860dc36018da058086010060ac010580860300710c05008086
  | 5, 1, 6 => 0x1080c018ce0800860100c110070580860dc36018070940062c4b7018070581860dc0c018ce08008601065018070780860100c018073e40860100c0182a080ca601807014030580860100c2f0070580861080601c0500c0862201501807058136370e40180703c0860dc36018070581c60a40c018260580860100c0182e0e4086
  | 5, 1, 7 => 0x1807014030580063700c0180903c0860a40c01801058086030060240f0204160100c018920800860540c0180723c0860180701403080086108340183303c086030060b8050580861080c2740703c08618482018070581360100c018071c00860100c018de0580860300601c3d0140860101a0183b0800860100c018b9080086
  | 5, 1, 8 => 0x40300601c2450100c400070780860100c018073180860100c01807058f86220360180705905601034018330940060108b018073480860100c0180730808633c0c0180903c0860540c018090580860300601c050780860103f018073640860108501807058136030060b0070e00862f40c0180710c0861080c018071f8086
  | 5, 1, 9 => 0x1032018070940060108b018070e408600004030060585d50300618c071880860100c01807148f160c00c018070e81860100c41007058086010343ac33058086010820180705886600004018070588650fc0601c0500c0860100c1dc070340860d40c2741f058086108320180703c0860dc360185c0585b60109001807124086
  | 5, 1, 10 => 0x3d80c018070581d62c40c01809058186030060ec050800860100c019073d40861080c39c0703c0860100c0183e0800860000c018090140850100c0188c0800860540c01807148086030060b0010580860100613403058086010e901807058086370db018071000862500c0180724c0860d0060cc050580860100c018ae058086
  | 5, 1, 11 => 0x100617c071780860dc361d807058086010600185f0585b6010060240305808601006094030040061080c018da03c0860100c018da0581c601083018070581360bc0c018070940060000c01807020e250100c018071b00860100c018551480861081a0180703c0860f00c018070e80860100c350070580860100c01807424086
  | 5, 1, 12 => 0xa40601c030580860100c13c07058086010340183310c0860100c28ca20580860100c09402004006010cd018331480863dcf6018330580860103f0180110008636c0c018070581c60300607c530580860100c018070f4086018070144900c0861080c0180703c1c60100c0180730c0862c80c018070581860c80601c05058086
  | 5, 1, 13 => 0xdc36018074180862c40c018071481860180500c010580860540c0188e0580860100c018070942460100c018bb10c0860100c018090e80860d41a0181f0580860104701801058086
  | 6, 0, 0 => 0xdc040300601c52021c040309d01c162780870100c0180705a10021c043840c018070780870100c018070580853dc000300601d0c42d0e633c040300601c1e021c040300601c1e020fc70100c0180715016021c00010060ec200210d60100c0180705808769c042080c018070780870100c0180716016021c000540c018070210b60101a0185c01c16021c04030060c425058087
  | 6, 0, 1 => 0x100c0192501c16021c420300601c3303c0870100c018010580f021c570300601c1603c0870101a0180705808429c420100c01807148087000040300601c0865587c0100c1d8070580870100c01807148081adc04030066bc160800870100c01807058084d5c04030061701616d0e70540c0180705839021c04030062601603c0870115a0300601c16021c000100c018430210a6
  | 6, 0, 2 => 0x100c01807058087c5c040300601c167900870100c0180707808001c040300601c16021bf7010820180707c1604dc640100c018071880870100c0d87601c16021c046d80c018070580870100c0180714808771c0403006170630585b70100c0180710c0842dc04030060ec070940071080c0185c01c0f021cb10101a018070580870d40c0181f058083edc040300601c16021a97
  | 6, 0, 3 => 0x103f0300601d4e021c040300601c160211d70000601c030580843983c03036018070580872d4040680601c16021c420300601c0f0210a70100c0180705808819c370d80601c16020007108040180709403021c040fc0c018090580870d4040300601cf5021c040307601c160210b70102d0300601c39021c042cc0c018070580870100c01807058085c5c040b40c01807094007
  | 6, 0, 4 => 0x100c0180707840021dd50100c01807058087108042080601c1604dc040300601c250591c70100c01807058087d1c040300601c1662c087010650185c01c16021ca80300601c1f0580870d4b10300601c16061c000300601db10213160100c0192901c16021c006480c018070210b6108b10300601c0f021c040300601c16021ab70100601c2500c16021c040300601c33094007
  | 6, 0, 5 => 0x30060ec0701416021c040300601c581480870100c0180709400429c350100601c0305808701082030060ec20021c04030061705f0585b70000c01807094050018040300601c1e020187000b10300601c1842d8040300601c3e0580875ac150300601c16021c04030062300705808721c0c0180705808565c040300601c160218770c0040300600416021c000100c019d20210a6
  | 6, 0, 6 => 0xd40c0181f058087adc04030060b825058087000040180700c164318040300601c1e0201370000c01807314160618040300601c167f80870115f0300601c16021c040300601c1f124087011cc0300601c16021c040680601c160e80870a4040300601c16021c350100c018070581d719004030062d016021c040300601c52021da733c04030060ec20021d260300601c05058087
  | 6, 0, 7 => 0x11e20300601c16021c420300601c0f0210d70100c0180500416021c04030061d4160218e729c040309d01c16021c040300601c250e80870100601c2500c20021c040d0060cc16020007000040180700c0842d8040fc0601c1f1000870b40c0180701416021c040307601c160210e72c4041940601c16021c040300601c16021e57108a80300601c16021ddf0100c01807058087
  | 6, 0, 8 => 0x108040300601c49021c042080601c160801370100c0183b08008001c000300601c1e0210e60100c0187507c16021c040300601c16021d97030061700701416021c352c40c0181f0580870a40c018070580846dc04030062601f0580875dc040300601c16021c0c018070cc05058087010f60300601c52021c0401807094030580070100c0d80602416021c0422c8201807058087
  | 6, 0, 9 => 0x420180703c084358420103f018071000870100c0180731016021c04030060a8070940070100c0180300416021c040300601d8c0580870000401807100086cd8040300601c25078087010340300601c5e021c040d00c0185c1480870100c01807058087a5c040300601c160219e70103f0300601c52021c0403006520070580870100c018090580842dcb10101a01807058187
  | 6, 0, 10 => 0x40d0060cc520218000100c0181f078086010340183305808061c040300601c160216070300601c0505808429c040300601c250010d7544040300601c16021c00018160210a4350e60000c01807058085b58040300601c160216e70dc360180709416021c000300601c4303c0860100c01807148083b1c42030e40180703c0870100c0180705808529c427080c0180703c087
  | 6, 0, 11 => 0x103f0180709403021c04030060ec40080087000040300601c5e0218000100600c010580860100c0180707808431c350100c018070780870bc820300601c16021cb10300601c050580870100c0180705808455c000bc0c018070580862a00c0180705820021c370100c018010580870100c0180705862021c040310001c16021eb7108040300626016021c3715c0c01807058087
  | 6, 0, 12 => 0x100c0180705a11021c000100c39c07058086000040300601c1e4318370d80601c160210c70103f2400601c16021c350300607c160210d70100c0183b08008061c044e80c018070580870dc350d80601c16021c04030060ec0710c0870100c018be01c43021c045a80c018070580870000403006058085bd8042080c01807178087108040300600416021cf70d40c0181f058087
  | 6, 0, 13 => 0x403006148084298000dc36018070590c60100c0180712420021c300100c018310580870100c0189201c49021c0403006024160210e7370040300636816021c045240c018070580870100c01807058a9021c040300610c0a0580870100c0198301c16021c0458482018070580870100c01807078fe021c0422c0c018071480870100c01807094084b5c000100601c250010d6
  | 6, 0, 14 => 0x40180842d0a4358040300601cad0580870003401833058084398040180700c1603c0870103f0180710020021c0422c0601c16100087108340300601c0f021c040319101c160210b700004018164310a4358000309d01c160210e6011ef0300601c16021c000dc36018070210b60100c39c0705808715cdc0100c0180709408700004030c801c0842d804030060ec20020137
  | 6, 0, 15 => 0x370040300601c16071c0443c0c018070580871080c0180703c08105c040300601c16021e67190b10300601c16061c040300601c16021de72c4a80680601c16021cb1010b7018070580870100c018070cc43021cea0100c018070580870100c01807058085fdc0c4800601c05058087000350181f058084358040d0060cc25058087011aa0300601c16021c0c0182a01c05058087
  | 6, 1, 0 => 0xdc150300601c16021c420100c38c090580873700c018070580f021c00030060ec200210e60100c0180705972021c000100c018090940860d40c0181f0581e021cdc36c0c01807058087010600300601c52021c0403006260160800870100c0180760416021c0403006248980580870100c0182a1701616dc040300601c520210b7370420300601c0f021c0c01807014160210d7
  | 6, 1, 1 => 0x10340183305808431c420540c018070580870000401807058085fd8040d00c018070940070000c01807058084c18422080c0180703c0870100c0180740c16021c350100c274070580870100c0180744416021c04030064fc07058087010060ac3b01c16021c04030061701616d0d70103f018071000835dc04030060ec250800870100c019b205820021ca80300601c16021717
  | 6, 1, 2 => 0x5e00c018070580f021c0001034018330590c60100c0186817016021c042080601c840581371080c0180703c08715c040300601dff0580870000601c0505808435804030063400705808700042030060240f0218040a00c01807058087000040302701c16021804030761e4070580870100c0180710c08429c000300601c4301408633c420300601c0f021c302c40c01807058187
  | 6, 1, 3 => 0x11610180705840021c601840c018070580870dc36018070580816dc04030066bc0707808701090018070580863dc300100601c030580870100c0180712493021c040300601c160213770100c0183b08008431c00010061701616d0d6011c70300601c16021c0001034018330210b60119f0300601c16021c00010820181604d0a6000040309d01c0842d80403006098160211b7
  | 6, 1, 4 => 0x100601c2512403021c040300601c520210e70103f0300601c2535dc370300601c1602114700004030060ec204318040300601c160213e7000040a00601c160218420300601cc503c087011260300601c16021c04030062f807058087010060ac5c01c16021c370d80601d07058087011430300601c16021c040300601c167580870100c0192801c25021c040c80601c25058087
  | 6, 1, 5 => 0x100601c0500c16021c3c2c40c018070580870103f0300600416021c040300601c5a078087011d40300601c16021c043d80c0181608008710804030060c416021c002a00c018160210a60dc0c018070583a021c04030062609b058087010602080601c1604dc040300601c1e03c0871080c0180703c08001c370d80601c16021fd701082018070581342dc040d00c3ac07058087
  | 6, 1, 6 => 0x100c0185901c16021c2f0300601c250580872a00c018070580842dcea0100c018071480870100c0180705808459c040300601c430210d733c350300607c16021c370100c018073d40870d00c0180701416021c000f00c0180703c0860100c01807059f3021c352080c0181f0580870540c0180705820021c0403101018070780870100c018070580878dc040300601c16021427
  | 6, 1, 7 => 0x40fc06100084298040300601c163d40870dcb10300601c16061c372f40c018070580870100601c1f00c16021c040300601c160215b74d8040300601c16021c420300601c0f1000870100c0185505820021c04030061cc07058087190040300601c1e021c040182500c010580870000403006124084298040300601c160219470c0040300601c3a021c04030067d807058087
  | 6, 1, 8 => 0x100c018071240842dc000680601c160210e60100c018ce05820021c040300601db1080087000040180710c084358350100c0181f078087010820180705813439dc80100c01807058087108b10300601c16061c040300667007058087108bd0300601c16021c040300601c16021f270100c1d80705808435c001080c01807014086250040300601c16021c0403006004160211b7
  | 6, 1, 9 => 0xdc040300601c16075c04030a3274070580877dc040300601c16021c040182a0ac070580870100c274070580f021c040300601c530580870103f018071000842dc04030771d8070580870000c82407058084398420300601c0f0201370d40c0181f05808001c040680601c250580870100c01807058086f9cd30100c018070580870100c0185c0585b4edc820300601c05058087
  | 6, 1, 10 => 0x10341580601c16021c0403036018010580870fc150300601c16021cb10100c01809058087011620300601c16021c040300667407058087108040180700c16021c0403025008010580870100c0180709440001c000107601c160210d6000040310001c160218042dc0c018070580870100c0180705989021c000100c01807021846510040300601c16021c040d0060cc1603c087
  | 6, 1, 11 => 0x2a00c01807058a9021c0c01807314050580870100c018070587d021d340100c018070580870100c0183b03c20021c350101a018070580870100c0183b01c52021c042080601c1604d5970100c01807124085b9c000100c0180903c0860100c018070587e021d680540c018070580870100c018980580842dca80300601c160210e70000401807058135658040300601c16814087
  | 6, 1, 12 => 0xdc3601807058e8021c0021c0c018070580860300601c0f08008061c0c0180709443014087000040680601c1643189c0100c018070580870100c0180705808591c000100c01816021c660000c0180701420021800010b7018070580860d40c0181f05840021c043340c018071480870100c01807058086e9c420300601c2503c0873dcf60300601c16021c0403006004160210b7
  | 6, 1, 13 => 0x100601c0300416021da50100c01807058087108040300601c3a021c040300601d410580870103f0180710008439d5e0100c01807058087010b20300601c16021c040300601c167b40870100c0180712408439d790100c018070580870100c0180758c16021cb10300601c1608018721c820300601c16021c000101a018070210b6010340300601c43021c040302701c25058087
  | 6, 1, 14 => 0x100c0180705958021c040300601c160216770000c01807058084918040180700c160800870540c0180721016021c040300601c160216f70100c018072b016021c040300631c070580870100c0180905808435c000300601c250010e61080c0180703c08431c040300601c16021d070d4420300601c0f021c350300607c160201370100c27407058085c1c040300617007148087
  | 6, 1, 15 => 0x100c0180705808811c0403006170161005b7010820183b01c1604dc00030060590c4290e60dc0c0180731416021c040d00c018073d00870dc040300601c1e021cb10300601cb40581870100c0180709439021c0403006260160210e7000420300601c0f431804030062e0070580870001503006058084298f70100c01907058087010280180709416021c0c0180701416100087
  | 6, 2, 0 => 0x540c018070580842dcb10100c018071480870102d2080601c1604dc04030e401809058087220042080601c1604dc350300607c250580870000401809058084358040d00c018250800870100c01807059f0021c0c0182c0ec07058087370040300601ce8021c04030060ec070e00870100c0180105808439c420100c018070780870000c0180842d0a4398000100c018e6058086
  | 6, 2, 1 => 0xc01807058085b18000100c018073d00860000c019b2058088298000100c018074718d61840c0185c01c16021cb10fc0c018070581870100c018071fc16021c0452c0c018160800870d4041940601c16021c0483c0c018070580870100c018e605808715d7d2c40c018070580870d4040300601c25001c600540c018070580870dc420d80601c16021cdc010e401807058087
  | 6, 2, 2 => 0x300601c2501416021c046f00c01807058087011690300601c16021c350300607c160210c7030060b05c01c16021dc90100c018090580870119b0300601c16021c420300601c250140870c0040c80601c16021c370d80601c160210570100c018070e820021c040300601c160219570000c01807058085cd8046c00c018070580870100c2740707c16021ca8030060ec07058087
  | 6, 2, 3 => 0x100c019c301c16021c040d00c0185c0586b7011cf0300601c16021c042080601c1604d0a7000350300607c0842d804030060ec071240873dc040300601c52021c00030061701616d0e6000350300607c164318000100c019900210b60101a018070580f021c420300601c0903c08700004030064310b4299460100c018070580870100c01807058087b9c041580601c16100087
  | 6, 2, 4 => 0x100601c030580846dcb10300618c070580870dc360180705820021c4201034018330580870103401833058081adc041800c018840580870100c0194001c16021c3c0100c01807078087108040309d01c16021d6a0540c018070580870100c01807058084f5d750100c0180705808701034030064e016021cb10300601c160617470103f0183b01c40021c420300601c0f0205b7
  | 6, 2, 5 => 0x370040300602416021db90100c018070580870100c018070580855dd920300601c160210b7000b1030060581842980403006024160204170102d0fc0601c40021c942a00c018070580870100c0183b08008681c350300601c050580870000403007058085c18043343f018071000870100c0180710c40021c42030066bc0703c087011880300601c16021c000100c01868080086
  | 6, 2, 6 => 0x403006094010018000100601c520210d60100c0183b1d416021c000300601c050590c62a00c0180705808429c040300601c168080870000c01807058085c58640101a018070580870100c01807058086f5c040fc0c0182e058087010340183305808771c04030060ec980580870dc04030060ec20021c0420815018070581370000c01807354160218040300601c16021ae7
  | 6, 2, 7 => 0x10070940300816021ccf0100c018090580872c40c018070581842dc000100600c160210a60103f0185c01c40021c150300601c16021597010820300602416021c040300601c16021827108040300601c08089c350100c400070580870300601c2501420021c000300601c050210b65ac0c018070580f021c040307601c1610008710804030060ec20021c043840c01807058087
  | 6, 2, 8 => 0x30060a82c01c16021c04030060a8070e0087108040300601cc5021c043340c018160800870100c0185c01c62021c300101a018070580870100c0180905808715c000100c0181616d3b60100c01807059b7021c0444c0c018070580870102d0300600416021c000100c0185c16d0b6011c20180705840021c940100c018071240870dc0454c0601c16021c0c0180709405058007
  | 6, 2, 9 => 0x2c4040fc0601c40021c040307604807058087108040c80601c16021c000300601c430210e6011330300601c16021c040fc0601c400210a70100c2740705820021c040180700c160210b733c0c018ce01c16021c040300601c2503c0070100c01807058085f1c044bc0c018070580870103f0300601c1e021c040300601c16021ce70100c0180712408429c00010060cc16021dc6
  | 6, 2, 10 => 0x10340300603c20021cb10301a018070581870000c1d807058084398640100c01807058fb7011e10300601c16021cb10100c018071880870100c0180705a0d021c301080c0180703c087010340300601c52021c0403006260160210a7010600300601c161adc0403006024160200070100c01807058086b5c002f40c01807021936000290300601c1602189c2a00c01807058087
  | 6, 2, 11 => 0xd40c4040607c16021cb10100c018010580870101a0180707c16021c6401065018070580870300601c430580f021c350100c0180710c0870540c0183b01c16021d100100c01807058087660040300601c16021c040300601c1625c0870100c0180705808551c3f0300601c250140870100c0193c01c16021c0003006014010580860100c0180708008089c000100c01807021da6
  | 6, 2, 12 => 0x100c0180710cbf021c0403006024161000870000403006078084298040fc0601cd81000870100c018070580848dc002c41a01807058186010343d8060cc16021c047600c01807058087010340183305852021c2d0540c018070580870100c0181f0581e021c880540c018070580870100c0180731420021c040300601c160215d70100c0183b33020021c000100c019af080086
  | 6, 2, 13 => 0x1680300601c160618610d00c01807058087000370d8060580842980452c0c018078140870100c0180905808061c420100c39c070580870100c0180705808719c040182b01c250580870100c0d80601c1e021c640d40c0181f0580870100c018070585e021c300100c01807094007010820300601c52021c040180700c160210e70100c0180731416001c040300601c49244087
  | 6, 2, 14 => 0x115c0300601c16021c0403006024160201370100c0186901c16021c000100c01816021276108040680601c16021dc00100c01807058087000040307601c0842d8040300601c1e0210b70dc040300636816021c04030061701603c5b70100c0180740c087adc150300617007058087011b50300601c16021c0401807314510580870111e0300601c16021c9c0100c01898058087
  | 6, 2, 15 => 0x100c0180105808435c040300601c1e021e970100c0180709405001c040fc0c018070202270100c0183b08008329c0403006358070580870dc36018070580842dc040300601c160220c7108040300601c25105c04030c801c160210b70103f030060ec20021c040312001801058087108040300636816021c042ac0601c16020137000ab018070580882d804030060a801058087
  | 6, 3, 0 => 0x103f54c0601c16021c0003006024160210e62c4150300601c16021c000300601c160617460dcdb0300601c16021c420100c018090940870dc420300601c0f021c0c01807348d50580870dc040300601c16071c612080c018070580870100c0180714808001c000100c0180762c086000610300601c160218150300601c160210a70100c01898058085bdc040300669c07058087
  | 6, 3, 1 => 0xc00c0180701416021c04030060ecce080087000040309d0580842980476c0c018071480870100c0180709403001c001080c01807021c460000c0182c01c160218353d80c01807058087108db0300601c16021c040300601c1f0940070100c018b001c16021c0403006024250580870100c1d8070580d021c420100c018070581c719004030061701616dc040300639807058087
  | 6, 3, 2 => 0x403006098160218000300601c1682207600004030061d4086398040fc0601c40021b37011a80300601c16021c040680601c160800871080c018090580f021c040300601c160213270100c0180707808439c040300601c16021cd7011bb0300601c16021c0c0180710c050580870dcb10300601c16415c042140c018070580872c40c0183b01c16061c0001006004160210d6
  | 6, 3, 3 => 0x100c0180734820021c040300601c167d40870100c01807058085b5c041e80c1d807058087108040300601c25001c040183b01c030580870100c0180710c08611c040309d29807058087010600d0060cc16021c000100601c2500c0060100c0180714808061c040d0060cc160210b70100c0180905808431c040309d01c160210b7220b10300601c16061c370100c01807094007
  | 6, 3, 4 => 0x100c0180705985021c000100c018090210b60100c0180734816001c0403006594070580870dc0c0180703c20021c3c0100c01807094087010810300601c16021cb10300601c330581870a40c0180709416021c000100c018090590c6000040300601c0046d8000100c01c16021526011500300601c16021c04030360183b0800870100c01807058087f1cb10100c01831058087
  | 6, 3, 5 => 0x100c0180705808461c0c01825014010580870100c019fa01c16021c040d00c018750580870100c0180720016021c420300601c0f0800870100c1d8070580f021c04030060ec200210b70101a018072d016021c370d40c0181f058087370040fc0601c40021c000100c01807021e960d40c018ce01c16021cf701101018070580870bc3f0300601c16021c040b40601c03058087
  | 6, 3, 6 => 0xc01807148084398b10300601c160610a70f00c018070580f021c000100c018071880860001501807058084358040185c01c030580870100c0180705808801c040300601c1674c0870108b0d80601c16021c040300601c160212c719c040300601c16021c0c01807014030580870100c0191201c16021c000100c018070216e60d4420300607c16021c040300601dfb058087
  | 6, 3, 7 => 0x100c01807058085d9c040fc0c018da0580872a00c018072a816021c370300601c05058087010340183305808439d1f0100c018070580870100c0180709401001c00018070210b4350e60100c0180710038021c040300601c1e020fb70100c2740705808439c880100c018070590570100c0180709452021c00018070590c4350e60100c0182101c16021c000100c01820021a06
  | 6, 3, 8 => 0x100c019b801c16021c370100c0185c0585b70100c018070e420021c000100c018430280860100c019d101c16021c420300601c05058087011960300601c16021c042080c018010580870100601c0305808429c000100601c160212c60000601c0500c160218041980c018070580870100c0180709420001c042400601c160201370102d030060b816021c040300601c16021177
  | 6, 3, 9 => 0x100c01a0e01c16021c04030061a0071480870100c01807058086b1c040300601c520210c70000422c0601c400218000100c644070210b60d4040300601c52021c420100c0185c0585b70100c0183b01c1e021cf70100c018073d40870103f0180710008001c04030060ec200210e70100c0180705808781c040300601c167e00870114b0300617016021cb10100601c03058087
  | 6, 3, 10 => 0x4018074310b4358002080601c1604d0e60100c0180716816021c420100c0180903c087010830300601c16021c040300601c160211970d0150300601c16021c040300601c160218470101a01807058085d1c000100c018071490c60dc360183b01c16021c040300601c16021307010345ac0601c16021d690540c018070580871083f0300601c0f021c040fc0c018070581c7
  | 6, 3, 11 => 0x300601c0500416021c040300617007078087010060a80700c16021c000100c0180740c086030060b00709416021c040d00c018550580870100c0180709438021c0422c0c018070940870000406806058084298041800c018071780870100c018090580f021cb10300601c160610d7220370d80601c16021c000100c018075c80860100c0180705999021c000d40c0181f078086
  | 6, 3, 12 => 0x100c01807078087adc040fc0c018070e40870dc360185c01c16021c04030062601625c0870100c09c070580846dc040fc0601c400201875e0b10300601c16021c0c01807014160800873dc040300601c16075c040fc0c018070940072c40c018070583a061c043340633007058087011200180700c16021c040b40c01807058d770100c018077e416021c040300601d38058007
  | 6, 3, 13 => 0x420300603c084298370100c0180710c087000042400601c0863d97e0100c018070580870100c01807058087b1c040300601dd70580870d40c0186301c16021c040d0061705f0580870d4042080601c1604dc000300601c0f021c560100c0182609416021c002c40601c160610d6010340300614820021c040680601c160210b70100c0180705808485c820540c01807058087
  | 6, 3, 14 => 0x100c0180705808469c420100c0180710c0870dc360180705808429c040300601c250011b70f0040300601c0f021cb10100c018070780870100c0199a01c16021c300100c018070584170d43f0300607c16021c040300622807058087010340300605838021c040300601c160217a70100c2743b01c16021c040300600416100087554040300601c16021c040309d01ca2058087
  | 6, 3, 15 => 0x30064940701416021c000fc0601c400210e6010340300601cf5021c352a00c018070580870100601c510580f021c420300601c0f0210b70c0040300602416021c040300601c16021277108040300639816021c370100c1d8070580870dcb10d80601c16021c000300601c490210e60100c0180705808729c04334340183305808701028018070580846dc00010820180704d0b6
  | 6, 4, 0 => 0x100c0180705808535c000100c018250010a6010cd030060ec20021c420100c018073a00870100c01807058086d1c04030066bc0f080087224150300601c16021c04030061a807058087010c00300601c43021c04030064ac070580870003601807058087f58040fc0601c251000870100c018070580880dc420100c1d80705808768c040300601c16021c042080601c160e4137
  | 6, 4, 1 => 0x3dc040300601c1e021c040320901c160210e70100c018070591c635d7d0300601c1603c087000040300601c086518040300601c0f1480870100c0d80601c25001c0003006260160210e60dd560300601c16021c040680601c160210e72c4340300601c16061c005ac3601807058086000a80300601c0842d9220100c018070580870100c01807059dd021c3f0300601c05058087
  | 6, 4, 2 => 0x18070940500c16021c040fc0601c400210c70d4040fc0601c40021c0403006094010580870100c018070940042dc040300601c1e0210d70100c0180705808629c040300601c1672c0870100c018073d008771c000100c018073d40860000c01801058084398425580c018070580870103f030061701616dc350100c018071240870100c018073d016021c420100c01825004087
  | 6, 4, 3 => 0x100c0182601c16021c372c41a018070580870100c019900580842dc350100c01898058087010600185f01c16021c373d80c018070580872c4040d0060cc16021c370100c01807418087000040fc0601c4043180c01807014160211b70d4040300601c62021c040d00c018070581d70000403006338200218040300601c430800873dc370d80601c16021c040309d01c160210a7
  | 6, 4, 4 => 0x100c0186805820021c043340c018d80580870000c01805058084298b10100c0183b08008700004030062600842d8040300601c1679c087000040300601e050218040300601ce808008721c040300601c16021c046880c018070580870100c0180701420021c3515c0c018070580870000401807078084358350300607c160210b70100c0180705808705d970100c01807058087
  | 6, 4, 5 => 0x114c0300601c16021c040300601c166840870100c0180705808691c040300601c16021e87108040300602416021c000300607c16021eb67a8040300601c1e021c000100c018010210b60100c0180703c38021c04030060a807058ca70dc040300602416021c000100c018010590c601082018070580f04dc0403006170160e05b7030070940500816021c044b80c01807094087
  | 6, 4, 6 => 0x10b701807058085d1c040309f274070580870103f0300601c43021c150300601c25058087010c00300601c16021c370300633807058087010340300661816021c0403006804070580870300601c050580842dc040300601c523c00873dc040d0060cc16021c04030360185c0585b7108040300601d4e021c0403006094010580070b42f0300601c16021c040300601c250010e7
  | 6, 4, 7 => 0x1082030060b816021c350100c0180740c0870100c1d80705808549c040d00c018070780871900c0186301c16021c04030064e4070580870100c0182a0ec20021c041800c0185c0585b7000820540601c1604d804068060ec070580870100c0185c0585b42dc04030062e4070580872c4040c80601c16021c4203006338070580870100c0180705966021ca80300601c1603c087
  | 6, 4, 8 => 0x2c40c0180705840061c0403006248070580870100c0180710c0a021c350540c018070580872c40c0180705808601c040fc0c018073a00870100c0183b08008435c04030064a8070940870100c018070580851dc880101a018070580870103f0307601c16021c040300601c25021317000040180700c2002180403006170071780870103f018071000816dc045ec0c01807058087
  | 6, 4, 9 => 0xdc0dc36018070580871080c0183b01c0f021c04030061d4160205b70103f0180703c40021c040fc0c018250040870d404030ff01c1e021c000540c018070590c62f40c0180705808061cbd0300601c160219370103f36c0601c40021c040300601c160214570100c0180705808699c040300601c4903c087
  | 7, 0, 0 => 0x2c4040300601c160210e8010340fc0c018070580880100c018070580842d0d8000000dc36018070580860dc040300601c16020188108040300601c161000880100c01807094050580882c4040301a018070580880100c01807058084290e80103f0300601c16021b380100c0180707c16020138000000100c01807078086010343d80c01807058088010340300601c161480880100c0185c18c07058088001560100c01807058087
  | 7, 0, 1 => 0x10cd030060ec07058088000040d00c0185c0580870100c019af01c1603c08800004018070580842d0d70100c0180709403058088108040300601c16020138000b10101a018070580870100c018070580f0205b80100c0180707c25058088000043d80c01807058087000040300601c161480870100c0180705820020008370040fc0c018070580880000c0180707c160210e7108040300601c160201880000001006058084290d6
  | 7, 0, 2 => 0x1034018330580860100c01807058084350e80100c01807058400800880000401807094030580870100c018070580842d8d8000000100c274070580862f4040300601c160210b80100c0180707c160210c8000420300601c160210e7000040300601c0842d8e70000403006154070580870dc040300601c250580880100c0185c17c07058088000370300601c160210e7000045a00c018070580870103f2080c01807058088
  | 7, 0, 3 => 0x422c0c0180705808700004030060580842a147000000100c0183b0800860103f0300601c160200080dc040300601c160210c80dc350100c01807058088000040300601c160217470000454c0c01807058087000040300601c1f0210b70000403006338070580870100c0180705820020188000040300601c1f0590c7000040300601c160211b70100c0183b17007058088000040d00c018160210a7108040300601c25058088
  | 7, 0, 4 => 0x420100c018070210b7000040300601d1c0210b70000c019b201c160210e7000420100c018070590c72c404030060ec07058088000370100c018070210b7000042080c018160210a7000370100c018070590c7010820300601c84058088108040300601c160210c80d4420100c01807058088010600d00c018070580880000401807058084350e7010340300601c160210b80100c0180705820020138000040300601c160e0087
  | 7, 0, 5 => 0x401807058084361a7010340300601c160210e80000403006058080010a70100c0182a0ec07058088000040300601c490580872c40403006170070580880017d0100c018070580872c4040300601c330580880103f0300601c16020188010602080c01807058088010820300601c160210b8000041800c018070580870100c0180709416080088220b10100c018070580880000c01807058200210e70100c0180709401058088
  | 7, 0, 6 => 0x108040300601c160205b80003f0300601c160210e70dc040300601d07058088000040300601c200210b70dc040300601c160205b80100c01807058080010b8108040300601c09058088000350100c018070780872c4040300601c160210a8000040300601c160810c700004030061d4070210b70100c0183b01c160210d80100c01807058200210c8000045840c018070580870100c0d80601c16020008000040fc0601c16100087
  | 7, 0, 7 => 0x40300601c16021c4700004030060580804d0a70100c01807058400210b8108040300601c1603c088000000101a01807058086000040300618c070580870dc040300601c1603c0880100c0185c01c160210d80000403006058080610a70000452c0c01807058087000040183b01c160210d70103f0300601c250580880000403006058400210a70dc040300601c16021fd8010820300601c160210e80100c0182a17007058088
  | 7, 0, 8 => 0x40fc0c018070590c70100c01807058080010e8000a80100c01807058087000044b80c01807058087000040185c01c160210d70100c01807058084290d80100c01807058080610b8010820300601c160215980100c018070580842d938000372c40c018070580870103f0300601c160210c80100c01807094160211b80d4040fc0c01807058088000040300601c16021597000040300661807058087000040300686407058087
  | 7, 0, 9 => 0x100c01807058400210e80000c018070580842d0e7000b10100601c160210d70100c0d80601c25058088010cd0d00c018070580880000401807058084290d70000c0d80601c160210e72c4040300601c160e80880000403006094160210a701034030060ec070580880000003006058084290e6010900300601c160210b80100c018070580804d0b8000001080c0180703c086000040fc0c018070210b72c4040300601c160210d8
  | 7, 0, 10 => 0x40300601db1058087000043340c018070580870100c0d80601c160210c80d404030360180705808833c04030060ec0705808801034030061700705808801082030060ec070580880000403006058084310a7000350100c018160210a700004030064a807058087000000100c01807094006000040300601c160213170100c01807094160210b80c0420100c01807058088000040300601c160221770100c018070580f080088
  | 7, 0, 11 => 0x103f0300601c160205b8000040300601c160221570100c01807058084310b80d4040300601c160210b8000000d40c0181f0580860000403036018070590c7000000100c0180842d0a60dc040300601c163a0088000570100c018070580870102d2080c01807058088220042080c018070580880100c018070580804d0e80000c018070580843a0b7000000100c018164310a6000040b40c01807058087000880100c01807058087
  | 7, 0, 12 => 0x10820300601c160210a80000c018070580f020187000000300601c050580860103f0300601c1603c0880100c01807094160210e8000040300601c16021eb7108040300601c1f0580880103f36c0c018070580880100c0183b01c16020008000040300601c0842d8f70108203006170070580882c4040d00c018070580880dc040300601c1f058088000040300601c164310b70100c0185c01c160213b80000403036018070210b7
  | 7, 0, 13 => 0x40300601c0842d0e70dc040300601c160210580100c0d80601c160205b80100c0183b01c16020188000040300601c164310e7000041580c01807058087010820540c01807058088000040540c018070580873dc040d00c018070580880100c0183b01c161000880100c01807058084310e80d4040300601c160210e80100c018070cc160200082c4042080c018070580880dc420100c01807058088000000100c0185c0585b6
  | 7, 0, 14 => 0x40300601c160e80870000c0183b01c160210e70000c01807058084393170100c018070580f0210b80dc040300601c16080088000040300601c160211470000401807058084352d70100c018070cc16020188000040d00601c160210d70100c0185c01c16100088000f70100c0180705808700004030060a80705808700004030060580f0210a70100c0183b01c160201380100c018070580816d0b80100c01807058080010a8
  | 7, 0, 15 => 0x103f0300601c1f0580880000c018070580843a0770100c018070580816d0e80102d0300601c25058088000042080601c160210d72c4040300601c161000880100c01807058080610a8000047080c018070580870100c018070580843a0a80000c018076c4160210e7000040300601c16820087000000100c0180710c0860d4040300601c16020fb80100c01807058400210a80100c0183b01c25058088108040300601c16080088
  | 7, 1, 0 => 0x40300601c16021b370dc040fc0c0180705808800004030060ec070210b700004030060ec070590c70100c0185c01c25058088000b10100c01807058187000bd0100c018070580870000c0185c01c160210e70100c018070cc250580880100c0183b01c160210c80d404030060ec070580880100c018070580804d0a80100c01807058080010d80000c018070cc160210e7000000100c1d807058086000040300601c16078087
  | 7, 1, 1 => 0x403006170070590c70d4040300601c16021eb8000040300601c330210b70100c01807058080610d8000040300601c330590c72c4040300601c25058088000040300601c160212d7010342080c01807058088000b10300601c160210e70d40403006170070580880100c01807094160210a80100c018070cc160210c80000c0180709405058087108040fc0c018070580880000c01807058084290e70000401807058080010d7
  | 7, 1, 2 => 0x40300601c0842d0a7010340300601c16020008000370100c018160210a7000000100c01809058086001780100c018070580870100c0180707c160210b8000040300601c164310a7000cf0100c018070580870000401807058080610d70d4b10100c018070580880100c01807058084310a8000040300601c160213b70100c018070580842d8e80000403006170070210b7000042ac0c01807058087000dc0100c01807058087
  | 7, 1, 3 => 0x108040300601c160210b80100c0183b01c1603c0880100c018070591c0210b8000040300601cc50580870dc040300601c160210b81080403036018070580880100c01807094160210d8000b10100c018070210b70000c01807058084350e7000420100c018160210a7000040300601c160202270103f0300601c1608008800004030060ec16080087000b10100c018070590c70100c0182a01c25058088000040300601c16021c57
  | 7, 1, 4 => 0x100c0185c01c1603c088000040300601c0842d0d7000040300601c164311470100c018070cc1603c088000040300601c164310d7000040d00c01807148087010340300601c160201880100c01807058084310d80d4040300601c160210d80000401807094160210d700004030064a0070580870000001807058084350e60103f0300601c16020d783dc350100c018070580880003701036018070580870000c0180705a080210e7
  | 7, 1, 5 => 0x40300601c164321270100c018070580f0210a8000340300601c160210e7000000100601c0842d0d60100c01807058200210b8108040300601c160210e80d4040300601c16078088000000100601c164310d6000040180705808435807000000100c01807148086000040300601c160219370dc040300601c160210e80100c0187501c160210b80100c0d80601c160800880000401807058084310d7000350100601c160210d7
  | 7, 1, 6 => 0x40300601cd20580870100c018070580816d0d8010340300601c160210c8000040fc0c018160210a7000820300601c160210e70d4040d00c01807058088000420100c01807094087000040300601c40080087000040300601c0842d8d70100c0180705840020008000bd0100c018070210b7000ab0300601c160210e71900403006170070580882c4040300601c1603c088000042400c01807058087010340300601c25058088
  | 7, 1, 7 => 0x100c01807058400201880d4042080c0180705808800004030061a0070580870c0b10100c0180705808800004018070580816d0d70100c018070580f0210d8000420300601c1603c0870103f0300601c160210b80100c01807058200210e80000c0d80601c16020187000040d00c018070210b7000370300601c1603c087000040d00c018070590c7000000108201807058136190b10100c01807058088010820300601c25058088
  | 7, 1, 8 => 0x403036018160210a7000040300601c160e4087000040300601c25058007220370100c01807058088011c20300601c1603c08800004018070580f0210d7000042080c018070210b710804030060ec07058088000040300601c25080087000042080c018070590c70dc04030060ec07058088000040300601c160218070000c01807058080010e7000002a00c0180705808633c350100c018070580880100c0183b01c16021a08
  | 7, 1, 9 => 0x1080403006170070580880100c0d80601c160210b80000c01807058080610e72c4040300601c1f0580880100c0180709416100088000040d00c01816080087108040300601c3305808800004030060580842d0a70dc0403006170070580880000c01807058400210e7000000103f018071000860103f0300601c160210e80d4040300601c16020008000000100c01807124086010820300601c160e4088000040300601c16430227
  | 7, 1, 10 => 0x40300601c161010c7108b10100c018070580880d4040300601c160201880100c01807058400210c80dcb10100c01807058088108040300601c160210a80d4040300601c16100088000040fc0c01807094087010340300601c1603c088000000100c01801058086000040300601d380580870000c018070580804d0e70dc040300601c160210a80100c018070580842d8f8000000100c01898058086000040300601c080010b7
  | 7, 1, 11 => 0x401807058084361b7000040300601c0804d0b7010820300601c1603c088000040300601c080610b7000040300601c0842d9370100c0180707c160210d80d4040300601c16020138000045ac0c018070580870000c01807094160210e70000403006058084290e70000436c0c01807058087000040300601c400210b7000420100c0180703c087000040300601c16021fd70100c0183b3300705808800004030066bc07058087
  | 7, 1, 12 => 0x300601c164310e60100c018073141603c088010cd0fc0c01807058088000820540c01807058087108040300601c160210d8000640100c01807058087000000540c018070580860100c0183b01c16020ca80d4040300601c250580880103f030060ec070580880000c01807058084310e7000040180707c160210d7000350300601c160210e7000042400c018070210b70100c018070580842d0e83dc370100c01807058088
  | 7, 1, 13 => 0x10804030e4018070580880100c0183b33807058088000420100601c160210d70d4040300601c160210c8000300100c018070580870100c01807058400205b8000370100601c160210d7000350100c0181f058087000040300601c250210b7000040300601c0f0800870100c018070580843a0b80100c018070580f020008000000300601c0842d0e6000040300601c250590c70102d0fc0c018070580882c4040300601c16080088
  | 7, 1, 14 => 0xc018070580843a0a70100c0d8060ec07058088000040300601c163a00870100c01807058200210d8000000100c018074310b60103f0300601c160210a8000040300601c0505808700004030060ec160210a70100c018070580f10008800004030060580842a177000040300601c084310b7000350100c018070210b7000350100c018070590c72c4040300601cb4058088000040300601c430580870103f0300617007058088
  | 7, 1, 15 => 0x10340300601c16021dc8370370100c018070580880000403006170160210a7000002c40c018070581860000401807058200210d7108040d00c01807058088010820300601c1f058088010340300601c160206b80100c0185c01c160e008800004030060580842a1570000c018070580816d0e70100c0183b01c160210b80000403006094010580870100c018070580f0201380dc040d00c018070580882c4040fc0c01807058088
  | 7, 2, 0 => 0x33c420100c01807058088108042080c018070580880106003006170070580880100c0185c01c160210b8000040300601c16470087000000100601c030580862c4040300601c160217480dc042080c018070580880100c018070cc160210b80103f0300601cd80580880100c018070941603c0880000c018070580f0210e7370420100c01807058088000040300601c16021a07108040300601c160204180100c0d80617007058088
  | 7, 2, 1 => 0x40300686007058087000040300601d4e0580870100c018070580842d0a80100c018070580f0210c80d4040300601c1603c08800004030060580842a1672c40403036018070580880100c0183b01c160210e8000040300601c0816d0b7108040300601c16021c580100c0180705808439318000040300601c16021dc7000420100c01809058087000b10100c018160210a70100c0180707c160200080100c0d80601c160210a8
  | 7, 2, 2 => 0x190350100c018070580880100c0185c01c160210e80c0040300601c2505808800004030066c8070580870100c018070cc160210e80100c0180707c16100088108040300601c1602000800004030061d4070580870100c018070580843a078000040300601c0f0210b70000403006260070580870d40403101018070580880dc040300601c16020008000040300601c1603d0c72c4040300601c160210b8000040fc0601c160210d7
  | 7, 2, 3 => 0x3c0100c01807058087000040300601c164321370000403006058084290d7010820300601c16080088
  | 8, 0, 0 => 0x100c0180705840021c040300601c16020007010820300601c16021c040d00c018070580870000401807058084358040300601c160210d72c4040300601c16021c040300601c160210a70100c0185c01c16021c040300601c330580870100c0183b01c16021c040300601c160210e70100c018070580842dc0403036018070580870000403006058084298040fc0c01807058087
  | 8, 0, 1 => 0x100c0180705820021c420100c018070580870dc040300601c16021c040300601c1f0580870100c018070580f021c040300601c160205b7000040300601c0842d8000100c018070590c60100c0180705808431c350100c018070580870100c0180709416021c000300601c160210e60100c018070580804dc040300601c16020187
  | 9, 0, 0 => 0x100c01807058086
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def S63_wireAt (i : Nat) : Nat := sprW (fld (S63_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S63_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireAt (fld ids 10 0) :: S63_stateWires n (ids >>> 10)
def S63_S (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWires (packed &&& 15) (packed >>> 4)

def S63_wireSAt (i : Nat) : Nat := if i < 540 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 540 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S63_wireDAt (fld ids 10 0) :: S63_stateWiresD n (ids >>> 10)
def S63_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireSAt (fld ids 10 0) :: S63_stateWiresS n (ids >>> 10)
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
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 12 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 4 => 35
  | 5 => 622
  | 6 => 1711
  | 7 => 784
  | 8 => 13
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 4, 0 => 0xfead18fffc13a453f78e65e7ec1d5122e90c8092e870fd71e3c7196ae1eee685d5c59161d596f404d2664634cbb6ce2fc2a39fa0bc4ac38ab99e8870b7f2dac6affb3abfaa23b942a531f9a8a50415ef9e52c51794c694db91e236ab877935dc7b48bc7960e84c475eed4685587c9200558578583cf5d4a23254ef97255bce07237204931b91c16a07e37108
  | 5, 0 => 0x19ceb82e19b68db019ae636419a077351968af4f18fa5c2a18af35c3184783b517c69ff9178d17f91762f548171a3a05162758d21600e42c16007dd815dc6d7415b20db1156ecadb1549e78314d515c414c88d8414581e301413cba313dc690e11d6fcd1110ef92e1026c4a30fee459f0fca4e140f6bedcf0f4020810f0919720db6f1c00b421ee90b0557200adda3660a79089009e9d541098762d3096b77d6094da47e091b22a808b4f73308981ca908320d4207866b8f06c1e1b6068bce060617121905993681054deebc0521192104b6e2c1049538f80423f94003b5a74503679b17033c2d4602e84707021e868901ce69ed01bf797100bc2c230071c7a9
  | 5, 1 => 0x32d6a72c31f9655f31df3abf31d24fdb310f2b7630fbfc853084da22303dd9792eb6dd772ddcaf0d2da9cddf2d2e6b852d217fff2c88faa12c41480a2c1a0c1b2c0ca2022bd2d92d2b48c9a52ac938b22ac839752a8f4d2c29cfd3302901f34a28691fd527d02baf27b93807275e9692270ba7002704fa67268bfd1f260a5e5c259b68d5256541742519619f24e9f5d024b2adf32493182e2396dd2322d062c122c178bf22a39c6021c542c1208649b72067deac1f8120f71f14a6021ea837421e8a63331e33a4251e2ce4871dd4182c1d4d60181d46863e1d17c0c51d0472d21ca042381c8478891c337f281ba2b3281b97c4461b91c16a1b6071761a0ae8f2
  | 5, 2 => 0x4bf0c6cf4bd317b34b6feba84add7cfe4acf7d8b4a8a749749f6e14d49ba36ae499fde2548e162fc48c641dd4873ffc647787ca647259db046a33fe04619915445f7fa2745a033fc44fa0ee944a33ab6441668ed43c8d36f4382b2d4430de34242ad7edb4222d260421ad3434208f93b403746d04015bfd34008ac523fef29d73f4a37483ef396863ed3e6683ec74c8f3e6fea7b3e2fdaa23dc828943d874a653d51fe6e3d0a0a8c3cb10e1b3bb6c6f53b7ee8953b33fe853a4f4ac53a049e0c39cd5f1239a2ce703880066f370eca9e369d8762366cc6d1361fb9c134cf709034c2e43e34bfe89334b7282b34841b4133e5b5e833d5e1413389d2e9334d6520
  | 5, 3 => 0x6a6b711b69b04db1698830376987027469795e7e673a0c296633752c6632ecc1647ec8186368c2076335de5062e9b9a562769a4a61df57dd61d5819861c305fd6132f28f6106776e60fbda7760dec10b60b9c33a60ab644d609b50ac6074a6005f498b905e154fed5da8abe25d69e75e5d31b8bb5cac6d915c3ad16e5baab0e15b71395a5b1f6bd658e4ef1357fb54d95645229a5641447c56275532561c1dfb55b662af551bab0954c8e6d354b3f8fb53d81d7f53a221ae532d9598528d69635279f52251fd986251a8f3d9518efeda51859ea05109746c50e648494fc106314eca68724ec19f9d4e9ec68e4e6ff88b4e173fda4d0fc6de4cb00a1c4c7d2695
  | 5, 4 => 0x7eab083f7e9bc32f7e91a94b7e17df957e0a73e37db2f0387cad2ef17c5437f57c2b6ba17c21f23f7c1f16317c0c11c07b93a7ba7b82fe217b2bf5ac7a8895fe7a0075cb79c4937279a06a257948610a79044b9678d0b6e277c3673677a99cab7780313376528d9c762ca3cd76139969759708847582558774bcb751743ff206743d985e7421ab33741936e973a376c7736f9bbe732c4dfa7324d315730ee07d7307b4a172ddb54672d2983772ba59cd714d508070cd6c9870bb15527047df3d6fff9f406ff42b386fa63a306f8f6b816f885cc36f767a316eeab90f6dfc872b6d1481686d0a401b6b8e184f6b895c6d6b7e66d06b2617106aecf2486a7ab3c8
  | 5, 5 => 0x94b85aad945604a79401099393c2c0ab93a9adfd9398269692b48a9d92b0e1549221f6fb912e998b90e2404b907c793f8ff0d70f8fb8708e8f80de8d8f2f0c4d8effdde78eaaf6a98e6a879e8e427dee8d8c22808d43bb3b8c8b3e5e8c5fb01f8c120d488ba11bb18b05c96d8a7d196f8a6a2f0c8a20595d8a027cfe89659b0d88caf185884b89ce882bfdde880e675287bdfd4187b7c2c4870e47a086e2eb9d86a507448642d32a84c7579a84b6f7d984aa63cb8476a163840b8b3983d27e888364acf18323c4e882eb3d758237e01682329cea822c7fd6820cee9d8200c46f8166842f81574182812fe026804194d37f7e64757f47608c7eb09d8c7eaff16c
  | 5, 6 => 0xb1651bcdb10e2a65b0e8a317b0c72255affec6f0af8b6a3daf839463af6e9e0eaf092fddaef84cf2ae7731a1adb519fcad2c1124acf820aeac67052bac01752cab430c21aa46774aaa2712dea9a05b04a9532367a92cafd0a8b76d1fa8aa7965a7de80e0a76c4513a7574a97a6e7c305a6bb0ee2a5f4dc96a4a96e0da477a0c7a3daf886a1640f41a15bf580a1561695a143c3dea0a8ff68a073fe74a0153f1e9fdee70d9f375a359dfc68009dcf50779dcba76f9d9634e39d94febe9d2ea3919ca33a2a9ca274db9bc264279b17fb969a3972bc99b5e40b995f5a8e9923b07d981ce2999818618198059fa497f5b63d97daa79c96cee8759648a49f94bdb675
  | 5, 7 => 0xd0c279edcffc5d83cdf2d2d0cda6cea6cd01c56accc31c15cc85ae5ecbbfb69acb886668cb6d8ae0caaef334ca94beeeca7b2f22ca70c6f1c94e5034c8def8dbc87e80dcc85abb15c78e49cbc758efcec735abb4c7130cbec7065be7c6d53558c66bc065c660184ec4e3a7ccc4d2474fc4caecb5c3e9e907c33a6323c284a02bc2318584c1ea0690c150b19bc113a980c10a3f37c061ebffc03ef3cebfd7573fbd9aa7b4bd7972b1bceab822bc6bcc23bc27c771bbd8c01abb68b45abb4ab70db8d61784b74c7016b72b8295b72177bbb6ceb195b6b50832b699357cb652af20b5f2d977b5bd9bc5b490cff4b43b8d37b3c322cdb3bc8b2db272742fb1978ce8
  | 5, 8 => 0xed55185ded45d5b0ecc28b85ec7bcab0ec5dabf0eba64985eb5dc986eaa0507ce9c7db35e9b9f975e96e2da3e7b38d80e6b6f07fe61ec216e5faa3cde4b63109e4a4fc9be47e52a9e4565eb3e444d48de3ca3fb3e3198abbe3138a55e2eb6536e2a7c993e2a3a16ae20b56c5e1c90d4be1ad500be1950f83e1162113dfb15d2bde58eeadddcedaa4dd02febadc1cd26fda36a1a8d963036cd95f7f0cd9335ab6d8f68877d893b7dbd87fddded837ca2dd7eb45f7d7cf4c00d7b889f8d71cc1f1d70be977d7069853d6e73d61d6d9bb6ed6802137d66947f6d6498ea5d5724910d544b935d426ee83d4024411d3f425c2d33bf40dd32a8c5dd2beb6a8d1a32b43
  | 5, 9 => 0xfffd7737ffdb2b8bff7f6cf1ff2163a6fd9bf31bfd40d072fc6b0d6dfc0b9bdefbb60817faba0720fa8b29bef9f58271f9e931fbf9a796d0f8b70d13f8a6943cf81bc138f8092f34f7d066e4f7a874b9f771c3ecf7474a22f73a769ef69f14e6f677120df66a31e6f5cc60def58d77d1f4f02151f4b503cdf44bd043f4010f7af39496bef367a85ef2a2f972f28ca627f225cd34f1f1c906f126efe5f077533af0262b68f0019c36effd5c75eeaa4566ee7c5eaaed8a629e
  | 6, 0 => 0x8bafd3c08a7114e087d2f610856e82b0854aef1084bf822084ab29307ee845b07df1b580799c3ca07140c600658b28d063acdc6062e9ac30626d023061b280105940e87056c7ab2051b3fd10515448205058bb305053a2904f41d4104dd871204c65a9204c5bf6d04607c13045d899303fa393303ead5ab03bedd5303b8fe8d0399c8950391081a0386dbf80355a6e40330fcb50327783a03044e650297bb980257c0c6024fc36502221797020a185d01e3319501da43ad01b3f72f01a2664f015f91e90158fb1601401e41011a2bcc00fce51a00fc745e00ecb1b200e73c4a00df842200955a150071c7a900605827005e672d002387260007b7e70001487f
  | 6, 1 => 0x12b0247d12ae550a126de687125cf3a71237862b122252281204e7aa11e95386119c54ff119843bf1193bc4f11806b39117f925d116b946e1155fdd11138232f10cf069610acc08e1026e0970fe625c20fe34c8d0fda18e10fce5d900fa43adf0f9698cf0f6732c40f6251260f61f9b00f5a6a1f0f34ee7f0ef5aabb0e1f36c40e048db50dd9a5a20dccff2b0d3c6dec0d22c07c0d02eaa60cec025a0cbe154f0ca7c2970ca109120c76dd640c7364380c6d6f3e0c49f28b0c1ccd1b0bba5cae0bb7c1130bb0573b0b97502a0b6ce4800b0557200ac70dc60a59b8b30a23917509e2b6440999323009542d1b091336aa090ca85308d1c95408cd06b008bc3e42
  | 6, 2 => 0x1a222a5419dcd80c19d29c4a19b26f561989fb2b197d94771960d89f194ffa4019309b1818f2c37118f108f318d2d06618c5e2ab18beda1b18a45bf71886b2931862e609185235001838ab9d181f38141812855517f2b81a17ca114117c5515b17b7a1aa17afdbb8179baa5d178d17f91769211c16ebd4a216e19c0f16e06d6c16a72f00169eae20169e3298164effb0163db431163b0c6c162f4910162bc1a31616e14815fb0a9515f958fe15b2d90e15a6d7291598caa115492c84152caffd1523dfb514ef7bb914dbf84914a952b8149d3106149631dd1456a0341454292d13f075ce13d2229b13953a06135336fc131e146c12cceb4d12c9ebdf12b75d48
  | 6, 3 => 0x233e9218231de49e2319e8cc22c9a57322c94e7822c8cd2322a39c602299ead8227e8fc7227ba74d2247586c2227d099218a5a8321655ee921606a3321502b5f213f525520faaafe20f8d97a20ea1eee20e8bd4c20e02c9620d77b7120a91ea720786cbd207344092067deac2058910a204bc7c7202edc641ff484211fea4c421fccec981f6312551f2f55f01f2512821f074f2a1ee25fff1ed5d86a1e7bcbf31e59d3ec1e52cccf1dc6ffdd1d910c981d90be311d82ee691d16b20d1ced72a41ccc9ccf1cabc2121c9f7f9e1c86eb061c7fdeee1c470ea81c2fa4101c23c8a41bb22af91b9c96531b90fc8a1b77ce591b3b35251b05b1d21ad842271a971b4c
  | 6, 4 => 0x2d8fc1b32c8baa252c89de342c5d7d862bf46cc32be6b6442bcfa11f2bc1c2e62bba002e2b9dc8a42b5e82b92b5cd1452b43e8e72b35a6df2b2f87942afeb6992aedd1b82ae4ef822adae4a82accef862a917f322a8490972a65ee432a21e10a29efe86329c62ce129c04c5f29acdf9c2942603a292794bb287fa03e2841782f282ead802825b48227f819ea27eed30927d9491727c56bdc27bd43f92791bebd277d8b3f2751d376274135b527292d4d26f879f426ed2239264cd4a22611a19726020cca25fd5f3025e34c6725d9cfb225b475fe25a060372585e47b257d8ca425512e9c24dc78bf24c60fe22482d1d024695dff23e6598023e3324e23802b62
  | 6, 5 => 0x3690f1ab368df272368bf29c366df95b36647ac7361fb9c135c08d5d3595dc383580dfe6357c4f753573c45a3567826734f2c47c34f2bbd834cf7090348710ff3478b54d3466b86d3403763033e5831533cc95a833c50f4b33b19d0c33aac96833a86746336f35d33358f73f334f7fec33314c903303945332ec648032d6a72c32cfe69132a61dc932a4ceb132692b3632460968322fbdc4322b69113228c25231f2971d31b0ffbd3111d1df30d5288630ca9b992fe7252d2fd6872c2fc7b4702fbb37062fa9edb82fa677802f82a7f42f8028822f0c89392ea7e2f12ea0ef4b2e9073c82e54f1832e5331b42e4120dc2e3c7b152e2134a22e1309a92e0730ba
  | 6, 6 => 0x3fb3151e3faafb733fa1a8703f89be1b3f63061f3f44a7083f261c903f128b473ef92e303ee473c33e75fc013e75a1773e7370103e4d5e2c3e34abed3e0ff8913e079a8b3dfe16893dfb30da3de5b22c3d3048e03d299d873d08573f3cf955763cd95eef3cd73cb83caca4423c7cf27f3c351b353c29d5943c2889423bb8587f3b917ad93b7ee8953b7cca463b660bdb3aeac1b33ac931923a9c0e093a19fc4539fb073039d1b93a39bfdaf2399e8d8e39956982398c0cca3979711239698aa839663cd639434d66393959ae3919609238eb39b238bec3703882b80e388091643847fe5037dd98863786f5df3735211f370459fd36c6809936b1472f36a3a7fd
  | 6, 7 => 0x489b0012489a80f8486ec4f5483debcb48294e4047d94f9547caaf9547b943f547658fff46faa63546d8e09d4670734a464dfbdc46199154460b4adb4604da4345effd6545ecc9ac45d4feaa45c4f61745b7a06d459cbce7459ad366456e4fb64548185d454480ad4513f5fa44f8aa8644f66f7544ca9309449a3bb0448b7def447c872444746a794465efc143d58eb943ba994543a1188343862624438081a64374292443563c5a43316ddf4312468842f5265242bd7e6542b595fe42a94ff24286955a422473c141f6a1e041b9e6ce41aa0ead415b9e0c412fb8f54106451640c52a5740bbda0440b6b087405c0fb3403373cd40217e443fcaf3fe3fb3ad5c
  | 6, 8 => 0x53d1ada453276e05532339a8530aa44152407f6c5217748a520d4889520c591f51ff4f2451f3136b51ce62f151ccea7a51ae4c39518efeda50faf0dd50f5d99050d0969650c99b405099f575502b0e9c4fff92554ffddf4c4fb439704ef08eec4ecef3084ec968ed4e5358234e2f20b44d57011c4d5615d94d2a574b4d1fe8854d10c3ab4ce015604cc241514cbda4a64ca9892c4ca7f7804c980c6e4c3dca1d4c36993b4c185ce84c08eb2c4bfb7f024b7665af4b5e4d3f4b57cc004b3da8a64aa3da7b4a87f8cd4a54fce24a474e3c4a461ae849f0497349b6db574999cf714943cf4a492308e0491947da4908d5b348fc721948deb30248bb25e348aa7723
  | 6, 9 => 0x5f2cd5755f22689a5eccf95e5e9e62515e7452405dc395445d7436585d3f297b5d399a325d095b005c9b51aa5c3945fc5c2ed8435c22d4025be781645b5f48c55b31c3655b2cda405b2ad8455b2595195b08afd25aed82ba5aeb88a25aba89e55a9ac16f5a08fd2359e47d8859e414ff59e0f6b959d7bafe5977521d58f1adf658f143555892cd70588917ae5884950d588439325865577957c5aaaa57b3310457a7aa6b5798e9a557732e07575cf008571b196f57083d0256f658ee56ee865356b03dfe56ad4d855611998555c7049455c2f0dc5587db4a55302d3f552177dd550f83515500301854f7da1a54b3f8fb5490c67a548fab09542f12b153f7e04c
  | 6, 10 => 0x69420e9868e2276768b0cc4268a59612681cc6256819c65168073a3967d442a167bd8fb9679bf1d16784c287677ab7ad670bd99766c0e46f6693469c6684f02a6672e6056672051a6620b9a765c84df3654eec3865335723652bf8a4652652a664de368864d5e6b564cd913464bfc9d4645a2fc16416062964023ae563ff593a63f89e4e63df8a5163cdc57f639aeeef6352220163392fbb6335de506322889c631b140462e092b862d8cb98629014f36288fc1e6284a239620add9961e9316a61e12b9361cd647e61beef94618b1b6a60dec10b60b92f1b60b873ed60b843196050c1df6049b5eb603f96d060358bf65fcd57355fbd89ec5f7da3b35f51f268
  | 6, 11 => 0x72e10e2d72c52a3672b5b0f172b3e9357285209a7275f3f7722bc3d47227ef8b71d07ca07125092f70d2920270b8314370b4274070aa165270a2969e70985c00706c68ad7068f117703bbd117030a9f270300e7c6fe2db956f72a9d66f5d1fae6f59cd216f20b1116f03f9dd6e7d1bf46e6cd5596e45affe6e116e076d52959f6d39e8d46d27917f6d1a4e3c6c8c52196c5b81eb6c56fa3c6c54ef556c24a0ac6c24a00b6c11fca06bf7323c6be42ce96bdbd4ac6bd887426bd497416b70a2446b6b172f6b2672546a7ab3c86a56e31e6a2823696a260c1f6a1e53726a14785769f87e5769ebfeaa69ab82fd6996320a699436cc698eeabf6946768369424ca4
  | 6, 12 => 0x7db9fbfd7db0e7417da94c1d7d847c1e7d70c0917d1d27917d07266a7cd182cc7cc667937caea1477c5b11af7c1ace197bee9d4e7be490d87bdf17837baf9e217b7552507b5e2fb87b52ca767b405d3a7b17dc577b1343157afa24957af014fb7ac02b0d7a49aa557a483b1979eb499f796ac1ab79200b2078ff6db378b2db5f788de57978860b4577fe4c7977e0126277acf7e077a99cab77a6fd3177a65541779d6088776d4a3d7716ccbb76e6159876b8242d764305fb76177cac7609eca075c8645c75ae8c487563a05e755d7bce754f70667541659e7528de927528246a74ac76f0744b17f6742d2b0173fe4f5a73e10b9f7394987873240e3572e90b2b
  | 6, 13 => 0x8539838c8515969c84ff35fa84b32bc984aa63cb849b00e884734305843604508434c7408417ecf084107da38403340c83bc7aa283b904c383b7ad4e83b3d93f837d420d8365f295834df58f8337de7882d9978382cce83f82a499dc828cfafb8274091c825c72ab825c05138236ea3c82136dd081fe2ec981f8ffee81eb5ad881c95339819887068192fb28817954298166842f8114eca080d4275780c6e3e980bca9ca80b9561d80b5820e80a8edac808d17a9807f65918051a40f7fc15de27fb667f57f46fa5b7f1f08ae7f1d70f57f17e54b7ef9b8fe7edc7b667e8c11557e7a39bc7e4e0aaf7e226acc7e1fa71c7e0fced57e07944b7dedb8257dccd550
  | 6, 14 => 0x8eb515258ea6a1288e5e76728e2058cd8e07e04e8ddd7bd38db8d7fb8db2cb6c8da1d88c8d9182028d31130a8d034d138cf62e6e8cbbba9e8c67d20a8c673a638c2e85788b96d0138b8f18978b568d798b48b1358b2895688b0313598af32b288adc576f8ad6431c8a3ebf9d8a24116d89d05f9d8969045b894382ad8933fcef89325b8089116b9888a5e235886e731c886c7a20885d3c15883f0c6a881ed6b387fedbc487babce4877e775b876998d78768dff88734e8a186f816ad86e97c4e86e7214186b68c6d86b3ee4d86aa618086786ffe866d4eef864999a786321267861f095385f764bf85e8bd4685b776da85afc44a857a999985677cb88551c242
  | 6, 15 => 0x979d07df9793ed4a973904409736ca22972b4ca89717426f96ebe0ff96d548e6969e84de96692c98962c8dba9625594c96185edc95fd68ef95eac38395e8064a957f661f9571ea479568724c9564740f94ec43e394daa91494a9bf8b94a1fad494728ec6946acadf944a08f59436ad4293f9e77c93c2c0ab93c079e593ba98ed93b351a593736fa3935a3cdb9339339992dfb0e192d5ab1392a19a6b9260a4e1925d4d739254b74f922a503291f7139291be8455918ef465918197fc916da2e4914c1fdb910f17c0910c9af39077e13f90463c5c903f390f8fbd75ce8f91f3ba8f5c73f68f2e4c468f23d7648f1a078a8f0140248ee3426b8ed8a6598eb75231
  | 6, 16 => 0xa07df073a065805f9fecc9369fe6700b9fe2be5c9f5b05759f59d50a9f3e141a9f25c34f9ef32dae9e69e6e29e5558889e3db7b99e127c769de8b91e9de50c509dd7890c9d9e5c869d99ffdb9d94febe9d8bd2d19d79f5369d7823789d232df89d1a78749cf0b14e9ce335269cd1a58d9cb29c229cb20b979c7cf0c89c2839b59c1e8f9a9c14887e9c090cd49bebc8b99baef2699ba15ac69b6036129b1425459ac91ae79ab11fa59a9f3d559a9cbca59a902d2e9a8837fd9a81db269a304c609a271f759a1c15379a05c27599dcb12099d6786399c6e77a998a49af9975ce8d995f5a8e9916b60d98fa439498d72b3f98a5e6a0988aa0f398813bbe9811d7f2
  | 6, 17 => 0xae160039adea4be6adc1c274ad7f3eaaad33df48ad0ea1dcad042f43acfb247facf1fc10acbfc222acb924e5ac5963f5ac40febfac2853edac092345ab9deb0aab8bd2c4ab82f81bab3ad2d2ab38a514aa9db5ecaa24213ba99b8f51a99a0c53a9981dcda98d0f90a9882daea9650199a9139499a8ef3fc6a8a3f079a88d4fdba8349c16a7fc7190a7e785c3a77ce664a772db8aa6df9ceea6c61a77a629a7bfa605ce54a5fabf58a5cbd69ba5a40a08a58d21bca54a46d9a4fb0f77a4be8d9ca49744c6a49542c6a452da6ca435b776a3f1d657a3efd1f5a38dda9aa2c4b0d7a1642c18a133e58ca1231b44a0f01970a0e07fb6a098cd97a08563fba07e83bf
  | 6, 18 => 0xb7634bfcb72cc9efb725fb4ab6b50832b69eeb57b63ce48fb5e16023b5d486bbb59d5e5ab587bb07b57db02db5765e35b5368884b52b54a1b51f832db51d0646b516723eb4dc0b85b4d5029cb4b72b27b4418ea3b42986f2b3e76cc4b3cdc8cbb3cbbb7db35301f0b2cbb281b22dd31ab1e07e57b19cc54cb1973b50b17996a8b1740864b1681593b1606fc2b12be8bbb1292c97b11ec990b0e45fdab0e30d23b0da5500b0bda171b07b3b26b0648c8ab056e7fbb056086bb0346b7db03151bfb029f418b007c4a0b0028674affd0481afe8bdc3afd2581fafccb39daf84754baf6e9e0eaf51047caec35088aeb945aeae93be78ae92914aae6202f7ae487938
  | 6, 19 => 0xc072d5f5c03ef3cec038a7bdbff8bbf2bfe43310bfca937bbf5f7c51bf34c05cbf03ced3beedcdcebecbff57be94dbc8be92e379be6f612dbe67aa02be4bb5fdbe3e35d0be370ae6be35c87fbddca1bfbdcb7a3fbdb74816bd7972b1bd27e410bd032032bc9b6b51bc2872acbc13f06abc13014ebbe19781bbc43027bbb68cc2bba597a5bb954c90bb7b9959bb6aa190bb52cbcfbb1d12d2bb149749bb0b66f2bb05f922badad4dcbac8effbba1e3b92b9d1bd1db9d12158b9cc0600b9ca34bcb9bbba68b9b7367eb99def44b9743d3eb944aa07b8e34050b8e26cb5b8e1ac1fb8d73391b8c0b954b858377bb843314ab831e879b8038724b7d05a07b7aaf6ae
  | 6, 20 => 0xca2df0a9ca25ee7cc9fb6802c980b47fc95dead9c9581da2c9163b95c908514fc8fc7f67c8fa632dc8e823b1c8d66f8cc8d0c243c8a512ebc89d70d9c87e765cc853e5fac82b43c0c7f4178bc7e9e316c7bafd0dc791379ec746954bc736272ac70bed6cc6ea5468c6df451ec6d53558c6b92f96c69efb75c5fe2836c58a5748c5685517c5476c58c53f620fc520aa36c50faeb1c506c693c4d3a66bc4aa2ee0c475c780c4714677c4543bcac4275413c419bccac3beb994c3a461a9c336dbccc332979cc30584a6c2fe28dac2fa9a15c2e1e265c2b330b0c28f18a9c251d116c22fd0b2c224757bc1ccff35c1985a6bc1661fa7c160a437c1074f88c082f330
  | 6, 21 => 0xd373a572d35260b8d31ab8b1d2beb6a8d2bea892d27c1b1ad231b929d2318c4ed1fd1463d1888949d1594506d145e89dd123f4fcd11edf2fd0c7bd19d0c279edd0c1a111d0bc2562d0232dfdd014f4e0cfb1e6f3cf60dbbacf358be8ce9a3147ce7966b3ce60ca70ce4f005ece4c1e4fce2ffa5cce281091ce25af42ce1ef248cdf2d2d0cdf001ebcd88705ecd812612cd5f6427cd46bedcccd28dc2ccb05985ccae619acca4f163cc9fbaeccc878eedcc615953cc1121d6cbdbbcb2cbd58cfacbce1301cbc2438acbbb9d0ecbb7b09bcba4e1b0cba1e420cb7ccd8dcb6fe9a9cb646b94cb41489acb023dd0caeb4f05ca94beeeca8697feca4f0e4cca463f70
  | 6, 22 => 0xde0aa053de02ca8ddd9fc6aadd6a52addd302b10dd2d04e3dd2a4a18dcfe8ad8dcdd104edcd81953dccc375edcbe6b1edcbba717dca65754dc9247a5dc5f42d1dc1cd26fdbf21a06dbdfc998dbbba4c5db9ce402db6012dedb5e9dc7db0c4922dad9f928dab6a73bdaae5727da98cadcda343902da1d4bdad9d0bfb3d9660bcdd964aa7ad95cbb9bd9372bddd8f623a8d8aa571ed893b7dbd88d56dcd81f5b4fd7fa1539d7b1665fd7af9aded79fb587d768624ed753a6ccd72ffdb8d6d021b4d6b857d0d6aa7c03d673b34cd64bbc18d60b4c08d5e69abfd5bd12ead58a065bd50cef41d4ea19c1d42cbb57d426ee83d3898764d381aef9d376d747d374cf45
  | 6, 23 => 0xe83320fde7c4a316e786399be7501f6ae71cb748e6e9c5fee6e2ea56e6da2657e6894667e6874266e64e1250e62ba42be5ea5558e5d88ea1e5c5e65fe5c52256e5726a47e56360b3e55955d9e5510a77e54013f1e50ac2afe4eed1ffe4e7499ee4d31505e4c5da06e3f16f62e3da479ae3adf414e3747ad0e35627dae3437176e3374d6de30b8310e30a778be2fceb98e28b1831e2736b55e252b346e24cca69e21f9a44e20b19c3e1b55d34e15d355be0d8ce83e0354365e01fd6dcdff04dc0dfc1d5d6dfb19b9ddf829165df80db0cdf6ce7eddf48954cdf3b8ec1df39e18fdf171427df00d57cdecdf9c5de8ca444de7dd7b2de71ddecde35ab42de26b59e
  | 6, 24 => 0xefc51111ef811937ef5a2d30ef4b879eef341089ef101442eeb4e456ee92b5deee7c5eaaee7b4d13ee66129dee4e875eee4c4226ee4b06d9ee20a882ee17d85beddcf9e1edbab513ed8e5d74ed55185ded3a455ced037698ecfde8fcecdff646eccfdd16ecb4d194ec90cb0bec58b205ec3f2ae4ec2cea49ec1574f6ebed6f5aebdc9ee2ebaa5577eb9b459beb932410eb919484eb86191aeb7e0779eb707e3ceb4e61b7eb41dc37eb3af3c2eb2598d7eae55e30eabbe912eab450a9ea77ce8fea72c28cea361d2ee94c5742e93a7c29e931a423e9311b76e9171dc5e8f3e148e8c63acce8a97bfce8a72d18e8a53449e865be8ce84ea24be84e90d5e8463fa6
  | 6, 25 => 0xf8800ffff86971d1f85e58fcf83d389ef81bc138f803cf42f772f97ef73c572df722043bf69c0f09f67ff3c1f64c9e48f6267cf8f610637df605b46ff60193eaf5d92105f5be5826f5bd2a40f59c7146f54ad241f528c038f50e9041f50d1376f4f95a4df4760633f45f40f2f444eec2f4424e84f43c1f6df42793c2f405b8a0f400eea1f3ea8dfff3be78a0f38ab7a0f3600198f3481180f34630f1f32e458bf2f9d224f2a090c3f24adfa8f23814f9f1ed6160f1df40dbf1d13f8ef1c43e76f1bb41f6f1b57ab1f1b1807ff18e8484f1712081f1494039f12d85daf1265f6ff0b4bd8df07534ebf03505c8f0337091f02c8f5af026324af0144d69efcd53ba
  | 6, 26 => 0xffe83a43ffe0823bffe01c5cffc8a5efff3e858dff33c7b9ff2edce7fede37fbfec638d6febff95bfeb24bb7fea3031afe4fa7a7fe3763fdfe073336fdfe4e1afdfb0b5efddcfb0efdc0465cfdad3246fdac6838fd583457fd16aaa5fd03990efca45aa7fc913c65fc7169f5fc602501fb8b58e6fb7d0c40fb75e36dfb6bd893fb254537fb084bc9fac9505ffab96cf3faa8dec7fa72af9dfa20a633f9a8de2af94af579f931db2df91e0ab5f90a2c43f8f1e141f8dfa657f8d6d1cc
  | 7, 0 => 0x185a101d183d84261823a1bd1814dfa817d83d3217d5617b179082671723c42e1700baa215b3520a14eb5317148e274414841c6a1380803912a563a21285dc4b1228ea0f118a651010ebeb26105d63650ff9b4950ff69c160fbfbb940e76f61f0e554d310e301a2d0d7069880d2a36ae0d1742e50c76dd640c7364380b21e4020acff6c40a9110570a89645809e0560f0944478408a0a0b608826cc10800a9ae07fa3a2607c77d280727066e07185a9806fac62f06edf20006b439d605b0f1af05a507840584159005390b3205232a4a04a94a9804607c130439016703ead5ab03c6096902d7ef6202d3cdcc02c5ae53014eac5b00fc745e00acfde0004d9b3e
  | 7, 1 => 0x2f46088b2eda5a252e54f1832dc3f0d12d88960c2ca3738b2c8baa252bf8247a2be177f42bcfa11f2b809e582b72ada12b68a7102b5e82b92ae6f6e22a9bf69729e1136328b0c5792841782f27f6fb5d2766a3ba2751d3762734720a27292d4d270eafea266339d925c8b3fb25be3c9624f8a5132496e50c242388ec230afcd322845c9b2262f29d224204df21442fbb2111098720d3cc4720ba697c20734409204bc7c71ff5a8cf1ff18ce91fbf14791f90e2991f3f13fa1dd84e381d75cd6a1d5650581d1c82df1c5e76ed1c0ee0231b92c58e1b8015711b42de9d1b2b0ccc1ab8fa971aa45bc81a3d29ae1a221b5f1a194ad51a0c655f1955c71419309b18
  | 7, 2 => 0x455a535545523ebe44d34623442a3bc444034ea0438081a6433787f4432afd47432759d742808eda4272e58d41fbb7b841b9e6ce41954ff9417aab5b411d112e411811e740e178723fefe83d3f2b7e0d3f0395f23ef92e303e91feef3e4839753da91bbc3d8aa8fc3d624bf33cd2ee573cbd7f663c351b353c29d5943b93a7be3b5f9b433b489d603b2fb04f3b0869f33aeac1b33aab645639515518382f707437fc8fe537cc0b2537c428eb3760476035cb04c2349f360f344858b533f40c8e33f085fe33d9bf5433a458d033579fe13352127232f77e9732ee9c5a32ee290f32814ed231b9b356318689aa31828757311b8a4e3114268f30bd22de3080a62b
  | 7, 3 => 0x55b8e085554e6a31553430dc553226d1552440f4552177dd551bab0954fcfda8541f3e4853d1ada453588211530d77b352d7169e52adfe4e5292c4115252cda05208fe5d51ed51d9519ce74a5193f54651889df951261cea50b3edf6508f486f508e11c750766a3a50154ae5500962404fb5f2c14f1df9b84f1d4a8a4eda5bcd4eb81e434e4c04554e46c3b94e144f0d4d8243cb4d2fc0334d25b5594ca7f7804c6159624c55ef5e4c4df27c4bd8c5124ba5f99f4b9e99a74b5e4d3f4b3212574b276fc64ae29c4a4aa3da7b4a46292549c3c060498c789d485a0872480f588747d1e41946f94c4546d7b1434697bea84658a1fa45c5989345b12fd545645e2f
  | 7, 4 => 0x6627fbfa65c37fb06591f0d865721eee655320ee65407157652bf8a46522187b6508169064cd91346437a76063e2df97636d40b96344734f62da60b362b949e86273c7bd625c1321625a17a56258be426228bd5f61e9316a61562fa260734f7f604899275fa682e45f6d6c005efd329d5e4ca7005e2738125e0732795d9938845d57eb305ced4f2e5cdbd98a5cd1ceb05c8c93235c40c8025bef9ff45b550c985b4c05a05b2ea9d55b2644555ab9df535a66df775a6631d15a08fd2359fa84fe59de1cab59616ed158832a0f583052a457e68d0457e5484657e0ace957c5aaaa57b4c290574581d056fc2dcd56f8fdb856e35e755656d94255e5f7f455e2e3cc
  | 7, 5 => 0x7cf30c817cbee2737ca750d67c29f6b77ba8b2ff7ba70d547b0cd27d7a7367267a6abb017a6714017a39cdf27a1c0e737a0006cc79d0399d7986643078e3b47978cbae1478a8b68f77940df576f7481c7557aef87542534e74ffc53b746fb1a5743125b673b6edf4739a3b2a7380095b732b423773245b627317019972f900bf72be1e77722bc3d47188136071790a0170da77fc70b831437065f8156f8024fc6f4e5e9b6f18517b6eed1be06ea838c86e93cc4d6e6cd5596db2c1ee6d81db286d5098dc6d2add816c54ef556ad6ebab6a4619e469af616d69611db268d2c6d068a20ad96878c8496851781f68381a8e678cc6406774471566d0083c663a0ffd
  | 7, 6 => 0x91be64bb919be29a91913c4690e573959036e6108fc2821f8fb62fa98f91f3ba8f875a398f52f4678ef3590b8e7774ee8e6d6a148e5d05eb8e4a3e328e1407258e0535538df93b8f8be5b6af8bd2ec008b7707998b5f157d8b33d3228aecba908a8fd3848a81b1ac8a71241a8a0f6c2789325b80875148388716934686f816ad86e0b0a986d4d7d086c3b036869d0c928658c4b2861f095385fa4839851ba7b7851195698472b202841ebbd08345557f82a72e9681eb5ad88166842f80f477dc80d73faa80a8edac80a2d7a580741893806e4bbf804a422b80241d6e7fe8f91c7fe6e1fa7fb667f57ea564857e4e0aaf7e3b59cc7dc37e747d70c0917d51dc92
  | 7, 7 => 0xa4c76d3ba473f423a3f94722a38770d5a2f8ad75a2d6cd4aa2257428a17e5cc8a119edf1a0d77ad3a0d4638f9fa26a329f69f52c9e1ab9b39e0c0bde9dd923a29d83de9e9d59b45a9d588f2f9cdab4169c7dfb1f9c001ead9bfabf169b96604b9b0db4ad9afdac109ac2aa4f9a7a5b299a6fbb979a47398e9a30311c9a0a806d99f7c89199cd19bb99c6e77a99ad7c9f9943fbbc9938acb9992861a498659bb797e247c1975f1b1496d678d89679fc859663b1b095df692995d4f1c494f17d7c94e772a294b9105e94a59d20946c2b2993f5b309939fb9a19353cc439333c0a293324a0c930327d39285b16a922c668d920b2eab91fea84591fb5bc191f93003
  | 7, 8 => 0xb799e721b772f1adb6e3e474b65d6b64b5c5e686b4f34c52b4c8f1dcb4bb0b98b453dc36b41fa4ceb37d6581b3278dd0b2eebc3ab2d293b5b2c1bb80b26da76db213f321b20c13e1b1e5dd8fb1cf1177b1bcb467b1b0cb74b0fa5459b0e70fbdb0aae7f5b0346b7db02dfae5b02790b8afc3644faf7859f1af44eff1aeecf633aedb4042aebee079adfa1dbfada15e2aad8f0ce5ad77b649ad042f43acaebcb4ac4698c0ab0f5769aaa9c567aa90b5b4aa45ab56a9a3e1e8a98d0f90a96eb818a9693497a93f11e6a92693c7a87ffe0aa83c1b3ba810cecaa8097be5a7d07e08a7611cf1a7494f3aa6d11bd2a6b10b63a666ca06a5d5fc26a5127799a4e029af
  | 7, 9 => 0xcb987a80cb94bb10cb7f376bcb77eb28cb57d374cb131b06caeb4f05caaef334ca073f65c9d29163c9d0e61cc96e4c42c9359ea3c893ec51c880e03ac838a6dec7ac024fc7732d84c732c35fc7098bdcc6a01a95c6729015c5f22536c5e06c6bc5c33eadc58dba48c4e3aa87c474d653c4547d8ec4275413c406b2bec31a63f7c30584a6c2d431bcc2bf08d7c281e713c27a5eb2c1c8b2afc127598dc0fdb6a0c0eb6e1ac0d8a9dec0c6f7d0c0622e50bfb0fbecbf46f5debf34c05cbe94dbc8be41125fbe35c87fbda2251fbd4d7781bce469febcbaede9bb9f4f58bafd67c1ba32bdd1ba28b2f7ba28466cb9f0f164b8ece39cb8c5b65db8a0f827b86aa1a3
  | 7, 10 => 0xe3c489fde3b89dcde3b0f058e38b207ae364f421e34af87be30b8310e2bf6959e2974920e28b1831e25509ffe212a704e1b985dae196beb4e0a645b3e0684220e0669cf0e0354365dfc48d0adf64be9bdeb35f72ddad7bf3dda12672dd58e168dd190b05dd0f002bdc4560cbdc215dc5dbe58e54db3f7d4cdadc58f8d9b3dae1d9951c8bd98114e4d8f623a8d89ab972d8015d6ad7a752bdd65f10d2d5bb6041d5a66f8fd5379ffdd4ced099d4a94451d482e567d42a4be1d39536d5d3144819d2e60cf7d2df8146d231b929d1ef7768d1eaa7f8d1d99dc7d0e7f1edd05f4e55d014f4e0d006b3c6cf11627ccdc13e5fcd799622ccb05985cc263f2bcbe3f658
  | 7, 11 => 0xf9f58c4ef9c1467df931db2df882393af86b4b7df815dd1af7474a22f73ca3f5f6e1774af636c076f5debaa7f598e477f5631b73f51dbbbbf4d8d728f4b2a2fdf4a89823f4424e84f408d5b8f3aa68a7f35d09aff3481180f2e06376f2955918f1da7ff7f18f7599f157118cf0f641c7f0d70d67f0d6b2ddf0c6f6c7f0c077c0f0b5a18cefda713def1ece18eee912e5ee698a83eddcf9e1edc2208fed771631ebef2634eba45ecceb86191aeb267b0ceaade011ea20978de9de054be9ce0a8ae936dbe8e8c8270be871bc35e86f7098e7c9f7bbe78dd3d7e6a3e32ee686acf6e677a7fee64e1250e63722e6e62620b1e6083825e5bd353ae5833360e4b5364f
  | 7, 12 => 0xffe6ebf3ff638fb3fea9eba2fdfbfd39fde9c511fdca2d26fc7b69bffc71bca4fc60950afbb29ff4fb75caabfb0a6be0faf43e6dfac9505ffa640fbcfa30e118
  | 8, 0 => 0xd9e66a7cc742b862c63cd4e38425b93b8166842f7ef30aa07974cc856f70099939b575da36d61ca92c92a79027bad6fd0ff5fcaa
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 4, 0 => 0x18c2048030074041521054000010851109300000000010c10300190214843000010851109300000005304120241180544c54007219131504400000000010c10300000300402030000054041202000000010810200000000841040000040040203000000010c103001902148430000188304c0300000005404120200000540412020018851500300001884150430042180544c94007210554041400001884150430042184544c9400000005404120272105540414000010851109300000c8500c93000018841504300000000010c103
  | 4, 1 => 0x7218540104400000000010c1037210553041400
  | 5, 0 => 0x300000000000000010c5010d300000005210520000000540c120000000000000030000052041200000000010c10300000000000040000000000001000000010010300000000000030000000100101000000010410200000524c0200000005310120000000000000010019105841300000000008410100000000401030000000100103000000004010300000000000000000000104102000004350c2000000000000000000005200620000000314c420000000540c1200000000000000100000511012000000051109200
  | 5, 1 => 0x18c5448130000184544c930000000544c0200000000010c103000000000000400191520403000000010440200000000010010300000405002000008451508300000002148420000000000841010000000000000000000000000000000000c410200000000841040000000000002000000000000200000000841010019131504300000000008410100104501053000000000000000000000000000400000324c820000000000c0100000005408520000000000000000000000000001000004150420000000510c92000000000000002
  | 5, 2 => 0x4001885444130000180544c93000018905841300000000000000000000000000030000054041202000000000000200000530412020000000000001000000000000400000000000010018c5444130000190524413000000051081200000000008410400190104843000000000084101000000010410200000515002000000000000001000000000000400000530412000000000000003000000010410200000000000030000000000004001814110030000000000000000018841504300000000008410100000540c1200
  | 5, 3 => 0x531012000000000000002000000010c1030018853441300000000000000000000405002000000051109200000004004020300000314c4200000000000000200000521052000000054041200001045448430000000001001010018453481300000000000000200000510c92000018553080300000000010010300188415043000019053441300000000000000300000000841010000000000002000005404120000000000c010300000524c02000018c544413000000053041200001045150030000000000401030000000000002
  | 5, 4 => 0x10410200000000841040019053481300000000000000400000000000030000051500200000000010010300184058c0300000000000000100000000000040000000100101000004150420000180544c530000000000000000000000000001000004350c200000005310120000041521053000000053041202000005110920000000530412000000000000001000005204120000188544c530000000000000030000000000000000005001220000000000000040010552041300000000000000400000510c92000000000100101
  | 5, 5 => 0x10440200000000000000100000425082000000000000000000000008410100189540c03000018953006300000005110920000000544c02000000000104102000000000000400000324c8200000000010c103000002148420000000540c12000018c544813000018d058413000000000000001000001004120000000000000000000000000001000000000000100000000c4102000005110120000000415042000018851500300000000000000300000304c0200000000010c103000000010010300000000000000000000000004
  | 5, 6 => 0x324c820000000000000030000020480200000000010c10300000000c4102000000000000000188415043000000000000001000000000000000000530412020000054041200000000000000300000000c0103000000010010300000000411020010554041300001885444130000000540c92000010c544c0300000c552041300001855408030000000514c020000000001041020000000000001000000010c1030000000100101000000000000100000000c41020000000000001000004350c2000019121104300
  | 5, 7 => 0x40018c54441300000000000000200000000000030000000000002000005404120200000000841000000000084101001905344130000000000c410200000530412000000053101200000000000000300191058c130000000314c420000000000841010000000100101001901048430000105530413000000000000001000000008410100000214842000018d059013000000000000003000000000000200000000000000000054085200000000000000400185058c9300001045210530000184524023000000054041200
  | 5, 8 => 0x300000000000010000000000000000000000000100000000841040000000084104001884150430000185058c930000000000000040010851109300000000000000400000000000020000000000004000000000000300000000000040000000000002000000000000300000000c4102000005110120000000000000040018c1048430000000000801000019153040300001885344130000000510c92000018905905300000000000000300000000000000000000000000000000000000400000540c12000000051500200
  | 5, 9 => 0xc4102000c553041300000000000000400188544c53000000000000003001855010d3000018851500300001855000a300000000000000000000540812000000053101200000000000000200000304c0200000004250820000000001001030000000000004000000008410200000000841040000000000002000004350c200000000000000200000520c120000000000000010018c52441300000005404120200000511092000018c5448130000000001001030000000104102000005110920000000104402000000000040103
  | 5, 10 => 0x104102000005150020000000001041020000020480200000002048020000000324c8200000000010410200000001001010000051109200000000010c10300180544c530000000000000010000052105200000005404120000000000000040000000040103000000000000100000544c02000018841441300000000010c1030000000100101000000000000100000425082000000000100101000000000000000190504c4300000000000000400000510c12000000000000002001893108430000000104402000004150105300
  | 5, 11 => 0x42508200000000010c10300000000000000018c505043000000000000004000005444020000000000000040000000000001000000000000300000524c02000000000104102000000008410100000000c010300191058413000000000000001000000010010300184544813000000000000000000005404120000000104402000000000041102000002148420000000314c4200000000000000100000510c9200000005210520000000500c9200001884150430000000514c0200000005404120200000001001030000000000002
  | 5, 12 => 0x1001010000000000001001850590930000000000c01030000020480200001905344130000000000c410200000000841010000054041202000000000000000000540412000000000000003000000000000400000214842000010854484300001814310030000000000c410200000000000000019010505300001915308030000000540c1200001885150030000000510c9200000000010c1030000000100101000005404120000000001041020000000000001000000000000200189410843000018c544413000000053006200
  | 5, 13 => 0x10850109300001885150030000000000c0103000000000000300000000000020000000000004001884144130000000544c02000018905841300000005404120200000000000030000000100103000000010c1030000000000001000004350c20000000324c82000000000000001001845250c30000000000000040019052441300000000004010300000000000040000053101200000000000000100000304c02000018c52441300000000010c103000000000000400000000000040018841504300001905348130000000540c1200
  | 5, 14 => 0x180544c93000000041504200000004250820000000324842000000053041200000000000000000000520412000000000084101000000000000100000524c0200000000000000200000510c120000000540412020018d058413000000040500200001845448130000000314c420000000000000030018c10484300000000008410100184544c930000000514c0200000000008410400189059053000000054041202000000000000300000540c920000190214843000000051500200000000000000100000000000000000041504200
  | 5, 15 => 0x540c120000000510c92000000052105200001850590930000000000000040000000000000000000010c10300000000000040000000000004000000010010100000000000000000054041200000000010410200108511093000000000000000000003004020300190058c0300001055404130000000000000040000000084104000005204120000000000000040000000000000000845148030000184534813000018d520403000018d210c43000000000000004000000000000000000000c010300000000000020000000000004
  | 5, 16 => 0xc410200188544c530000000000841040018854441300000000010010300190524413000018d54080300000000010410200000510812000018851500300000005408120000000000c410200000000c010300000000841010000000000000000004350c200000000010c103000000010410200190104843000000000000001000000010010100000000c010300000000401030000000084101001913250830000000511092000000000000000000000000000100000540852000000000000001000c4514c03000000042508200
  | 5, 17 => 0x530412000000000100101001845250c300000000000000400000000c0103000000000000000184544813000000000000003000000004110200000000841040000000000001000004050020000000000401030008454085300000c5540413000000041504200000000000000200180544c53000000000000003000000010c103001905140e30000184544c93000018854441300000005308120000000510c9200001840590030000191530063000010851109300000000000000100000304c020000000511092000018d4010c300
  | 5, 18 => 0x544c02000000000000004001885344130000000001001030000000000001001085110930000000000000020000000000000000000010010100000000c41020000000000000000000010c1030000000000001000000004010300185540c0300000000004010300000530412000000000000001000000010c103000000010c103000000000000000000314c42000000020480200000000010010300000304c02000000000000003000000000000300000520412000000000000003000004050020000180544c93000018c52441300
  | 5, 19 => 0x514c02000000053041202001045150030000189530403000000000104102001085110930000000000841010000000000001000000000000200000000401030000052105200000005204120000000521012000018c10484300
  | 6, 0 => 0x841000000000000004000000000000200000524c02000000051109200000002048020000000310c52000000000000000000000000000100000524c020000000000000020000000012100000000000000300000505082000000000000001000000000000400000000000020000054481200000005348520000000000000010000000000002000005308520000000540812000000000000003000004250820000000000000020000051109200000000000000200000304c0200000005448020000000000000010000051012200
  | 6, 1 => 0x10000000000002000005210520000000540c9200000005150c200000000000000300000510c920000000544c0200000000000000300000000000000000000000003000000000000000000000000010000051508200000004350c20000000520412000000000000004000002148420000000524c020000000520412000000000104102000005110920000000000000040000000000003000005150020000000000c010300000521012000000000000001000005041220000000500c520000000425082000000000000002
  | 6, 2 => 0x4000000000000300000000000040000000000002000005050c200000005404120000000000000040000000041102000000000000000000000000010000050085200000005140e200000000000000400000000c41000000000000002000000000000400000000c5100000000000000100000000000030000000080100000000010c1030000050406200000000000000300000540412000000000000002000005448520000000324c820000000000000010000000000000000000000000100000300c12000000000000000
  | 6, 3 => 0x50109200000001004120000000000000030000054006200000000000000100000000000010000000000001000000010410000000000000030000000000003000000010c1030000000000002000000000000400000314c42000000051002200000005150020000000000000010000000000001000002008120000000524402000000000000003000000000000200000000000020000000000000000000000000200000411052000000000000000000000000000300000514c020000000000000030000005881200
  | 6, 4 => 0x200000540c12000000000000001000000000000100000000000010000053480200000000000000000000000000010000000000003000000000000400000524c02000000000000002000005150020000000540c12000000000100103000000000000100000000000010000021484200000005400e200000000000000100000000c410200000324c8200000005408520000000000000010000000000002000000000000300000000c910000000058412000000000000002000000000000100000000000020000000000001
  | 6, 5 => 0x21484200000000000000000000000121000000000000001000000000000100000000000000000000000001000000008510000000520c120000000000c01030000041441200000000000000200000000841010000052041200000000010010300000000000040000054440200000000000000000000000000030000051081200000000000000200000524c02000000054480200000005348420000000521052000000000000004000000000000200000000000020000000000004000005204120000000000411020000005901200
  | 6, 6 => 0x100000000000020000000000001000004210920000000000000040000000000003000000000000100000000000010000000000003000000004010300000000000040000000000002000000000000400000059012000000000000002000002048020000000000000040000000000003000000010010100000000c1100000000010c1000000053101200000000000000200000000000030000051500200000000000000100000000000000000000000004000000000000300000000000000000000000004000000000a100
  | 6, 7 => 0x2000000000000300000000000010000051500200000000010c103000000008410100000000000010000000109100000000008110000000320c9200000000010d1000000054041200000000000000400000544c4200000000000000200000000000030000000000002000000000000300000000000010000053481200000000000000200000531012000000000000001000000010410200000544412000000053006200000000000000100000000000020000000006100000000000000300000000c01030000051500200
  | 6, 8 => 0x535082000000000000003000000000000200000510c920000000000000010000000080100000000000000100000000000040000021041200000000584020000000000061000000053012200000000000000300000544c5200000001004120000000000000010000000000002000005408520000000000021000000000000002000000590920000000514c0200000005210520000000000000010000000000001000000000000000000544c820000000000000030000000000000000000000000300000000000020000000000001
  | 6, 9 => 0x4050020000000000c01000000040500200000000000000100000000000010000000000002000005310120000000000000000000051109200000000000000100000524022000000000101100000000000000400000000000000000000000000000005210520000000000000010000053101200000000000000100000000000030000000000002000000000000100000000000000000000000002000000000000300000100412000000041504200000000000000100000540c1200000002008120000000000000030000005908200
  | 6, 10 => 0x540812000000000000002000000000000100000000000030000000000001000000000000100000530412000000000000002000000000000400000540c120000000535042000000052406200000005250c2000000000000002000005210520000000001041020000000000003000002148420000000000000010000040500200000000000000100000000000040000000000004000000000000400000000401030000000012100000000010810000000000000030000000000003000000000000200000000c01030000041105200
  | 6, 11 => 0x3144120000000544c9200000005050820000000304c020000000059042000000052041200000000000000200000531012000000000000001000000000000100000000000010000000000003000000010d1000000000000003000000000000200000000000020000000084101000000000000400000000000040000000000002000000000000100000415042000000000000002000000000000200000000000020000000000001000000000000300000000000010000053041200000001044020000000001091000000053101200
  | 6, 12 => 0x421092000000000000003000000000000200000000000020000005880200000000000000000000000000010000052105200000000010010300000544c020000000000000010000000000001000000000000200000038122000000042508200000005150c200000000000000400000415042000000000000003000005204120000000104402000000000000003000000000e100000000000000300000001001010000000000003000000000000100000000000020000000000003000000000000200000058c12000000052500200
  | 6, 13 => 0x300000000000030000051101200000000000e10000000000000000000054041200000000000000300000000000010000050109200000000000000100000415042000000000100103000000010c103000000000000100000001041000000000000001000000000000100000544c020000000000000010000000000002000000000000100000000000020000010440200000005210520000000000000020000000000003000000000000300000000000010000052040200000005000e20000000000000040000052441200
  | 6, 14 => 0x200000000000020000000000004000005400a20000000510c920000000000000030000000000004000005304020000000000000020000053508200000000000000200000511092000000051500200000005404120000000000000020000000100103000001044020000000000000030000000000002000005308120000000000000010000000000000000000010410200000000000010000000000001000000000000300000000000020000000000001000004050020000000000c4102000000000000200000510c9200
  | 6, 15 => 0x300000415042000000000000001000004350c200000005348520000000000000010000000000001000001044020000000314c4200000000180e20000000514c82000000000000004000005110920000000000000010000000000002000002048020000000000000030000000084100000005304120000000515082000000000000003000000080e200000000008510000000000c5100000005110920000000514c02000000000000002000000000000200000000000040000051012200000000000000100000510c9200
  | 6, 16 => 0x544412000000000000004000005404120000000000000040000000000001000005001220000000510c92000000000000004000005100a200000000000000100000524c0200000000000000100000058c5200000000590c2000000000000004000005050c20000000540c420000000000000010000000000004000000010c1030000054440200000004250820000000000000010000000000000000004350c200000005344120000000544c120000000000000020000042508200000000000000200000000000020000051412200
  | 6, 17 => 0x58c02000000000000004000000000000100000304c02000000054041200000000000000200000000000020000000000003000000590920000000000000030000000000001000000000000300000510c92000000000000001000000000000400000000000040000000000000000000000000300000000000020000000000003000000000000200000540c12000000000000003000000000000100000510c9200000000008110000000000000010000042508200000000000000400000000c8100000000004010300000000c9100
  | 6, 18 => 0x300000000000010000000000002000000000000100000515002000000000000002000005140a20000000324c820000000001011000000000000001000005404120000000000000000000054485200000000000000000000000841010000000000002000000000000300000324c820000000000c1100000000000000200000544c020000000204802000000000000004000000000a100000000000000300000000c51000000054041200000005404120000000540c5200000000000000000000534402000000000000004
  | 6, 19 => 0x200000000000010000000101100000000010c103000000000000100000000000030000021484200000000000000300000514c02000000053440200000002148420000000530412000000000000002000004350c200000000000000200000000000000000000084100000000000000300000540c1200000000000000100000000000030000000108100000002048020000000544c0200000005300a200000000000000400000000000020000000000000000000000000100000514122000000051109200
  | 6, 20 => 0x105100000000000a10000000524c0200000000000000100000000000000000000000001000005304120000000000000020000050484200000000000000400000544c9200000000000000400000515002000000054484200000000000000000000520c520000000514c020000000000000020000052441200000000010d1000000000000001000000000000000000000401000000000000000000000010010300000000000010000031084200000000008410100000210852000000000000004000000000000300000540c1200
  | 6, 21 => 0x2000005110120000000524c0200000000000000200000000000020000051500200000000000000400000544c02000000000000004000000008010000000000000020000000000004000005404120000000520412000000000000003000000000000200000000000010000054002200000000010c100000000008410100000514c020000000058c8200000000008010000000544c02000000000000001000000000e100000000000000200000000c4102000000010410200000314c42000000000080100
  | 6, 22 => 0x51500200000000000000100000000c4102000000010010000000214842000000000000004000005310520000000514c0200000000010010300000000401030000000000000000005350420000000001001010000000000000000000000e100000000000000300000520412000000050412200000005150020000000324c82000000000000002000000000000000000000c4100000000000000400000000000010000000000003000000000000000000514802000000000006100000000000000100000000000020000000000003
  | 6, 23 => 0x20000000000001000000000000300000521052000000000084100000000000000100000500062000000000000002000005440620000000314c42000000000000001000005040e20000000000000010000052041200000000000000100000000c0100000000000000300000534122000000000000001000000010010300000000000010000021484200000000000000100000511092000000000000002000001048420000000514c02000000000000002000005200220000000314c420000000000411020000000000000
  | 6, 24 => 0x520412000000000000004000000000000100000000000030000053101200000000000000100000000121000000000000001000000001210000000058c520000000540c12000000000000000000004210920000000405002000000000000003000004310d20000000524c02000000052041200000000000000200000000851000000053500200000000000000300000059042000000000000002000000000000100000001051000000000041102000005400a2000000000000001000000010c103000000000000000000524c0200
  | 6, 25 => 0x8122000000000000004000000010c10300000104402000000050105200000000000000200000000000010000000000003000000008410100000000000020000000000001000000000000100000540c120000000530412000000000000003000000010410200000000000030000000000001000000000000100000510c92000000050484200000000000000300000000000030000000000001000005100e20000000000000010000000000002000005310120000000000c9100000000000000200000000411000000053101200
  | 6, 26 => 0x300000000c5100000004150420000000000000000000000000000000000000000000000000401030000000000003000000000000000000000021000000000000003000005340220000000415042000000000000002000000010010300000000000040000053084200000000588120000000000000030000000000000000000181220000000000c0100000000008110000000000811000000053412200000005000a200000000000000300000000000030000053041200000000000000200000544c52000000000000001
  | 6, 27 => 0x300000000061000000041105200000000000000200000521052000000000000000000000000000200000544c42000000051081200000000000000300000511092000000000000001000005250c20000000000000000000000002100000000000000300000000000030000054485200000000000000200000000000030000053441200000000000000400000000000010000000000004000004250820000000000c1100000000000000400000521052000000000000001000000000000200000000000000000000000003
  | 6, 28 => 0x5440a20000000540c12000000000000003000000000000100000544c820000000000000000000000000003000000000000100000314c420000000001011000000053484200000005210520000000510c9200000005100220000000058c42000000000000002000000000000300000059052000000000000002000004310d20000000000000020000000000001000000000000100000540c12000000054402200000000000000300000415042000000000000000000000000000300000544c820000000000000030000005905200
  | 6, 29 => 0x310c52000000000000002000000000000300000544c02000000040500200000005340620000000000000010000052041200000000000000200000534412000000000000003000000004010000000000000030000000000001000005210520000000510c12000000000000002000005050420000000000000040000053101200000005444020000000008062000000000000002000000000000300000000000030000010440200000000000000200000000000030000010440200000000000000100000000000010000005841200
  | 6, 30 => 0x54041200000000000000300000510c920000000405002000000000000001000000010c103000000010c100000000000000400000000000010000041084200000004350c20000000000000030000000000001000005244120000000510c9200000004250820000000324842000000000000002000000000a100000004250820000000000000020000000000002000005440e20000000514c82000000000000002000000000000100000304c02000000051109200000000008510000000000000010000000000002
  | 6, 31 => 0x40000000000001000000000000200000001041020000000000004000000010510000000510c9200000000010c10300000000c810000000000c41000000000006100000000010c10300000000000030000005841200000000000000400000304c020000000000000000000000100103000000010c103000000000000400000000000010000000000002000000010d100000000000000400000544c92000000000000001000000008410100000415042000000000000002000000000000100000000000010000000000003
  | 6, 32 => 0x510c92000000000000002000000010410000000000000030000000000002000000000000400000000000010000000000003000000000000200000510c120000000524c420000000000841000000054041200000005150020000000514c0200000000010c103000005110d2000000000000001000000000000000000000000010000000000001000005040a200000005404120000000544c920000000510c92000000000000003000005050420000000001001000000054006200000000000000000000530412000000000081100
  | 6, 33 => 0x3000005310920000000304c020000000000000020000000000001000000000000400000540c1200000000000000100000000000000000000000000000000000a100000005350020000000504c820000000000000030000000000001000000000000100000204802000000020480200000000000000000000000000020000053406200000001044020000000544c020000000000000040000000000001000000000000300000000c0100000002048020000000000c0103000000010010100000000000010000000000001
  | 6, 34 => 0x4110d2000000000000004000000000000100000544c0200000000000000100000314c420000000511092000000000000004000000000000400000504c42000000000000003000005304120000000000000010000000041100000005448120000000514c02000000000000001000004050020000000000000030000000012100000000001210000000425082000000021085200000005304120000000000000040000000000002000000000000100000001011000000000000001000000000000100000000000010000000000003
  | 6, 35 => 0xe10000000000c0103000000000000200000524c420000000540412000000000000002000000000210000000544c020000000000000020000000000000000000010910000000504c42000000000041100000000000000100000000000020000051109200000000000000400000524c02000000000000002000000000000300000304c020000000530412000000000000004000005241220000000540c9200000000590020000000421092000000000000001000000000000300000000c410200000000000020000000000001
  | 6, 36 => 0x4000000000610000000059092000000000000000000000000000100000314c420000000000000010000000000001000000000000100000204802000000000000001000005150020000000000000040000000080100000000280e200000000000000200000000c91000000000002100000000000000200000000000040000000100103000005400e200000000000000200000544c0200000005150020000000514c02000000000000001000004350c200000000000000400000000841010000052041200
  | 6, 37 => 0xc01000000052406200000000000000100000514c02000000000000000000000000000000000511092000000000000004000005310520000000524c0200000000000000100000510c1200000000000000100000000000040000000000002000000000e1000000000000003000000008410100000300c120000000000c510000000514c020000000001001010000000000002000000000000200000000000010000000000001000000000000100000544c02000000051500200000001048420000000000000020000000000000
  | 6, 38 => 0x100000314c420000000000851000000000000001000000000000100000000000000000053481200000000000000300000524c020000000100412000000053041200000003248420000000000c4102000000000000000000000000010000000084100000000000000300000000c0100000000000000000000514c02000000000000001000000000000300000000000020000000000000000004350c200000005110920000000000000040000000000002000005100e200000000000000000000000411020000000000001
  | 6, 39 => 0x2000005204120000000524c02000000000000000000000010c1030000050484200000000010d10000000521052000000053441200000000000000300000540c12000000052012200000000000000100000000000010000000000001000000000000200000000000030000000000003000005404020000000000841010000052041200000002148420000000524c0200000000000000100000324c8200000000000000200000544c0200000000000000000000000c1100000000000000300000544c5200000004350c200
  | 6, 40 => 0x2000000590d2000000000084101000005348420000000320c9200000005250420000000000000010000000081100000000000000100000000000010000040101200000005340a20000000000000020000053480200000000000000100000000c81000000000000002000005210d20000000520412000000051500200000005244020000000000c91000000021484200000000000000300000000000010000000080100000000010510000000000000000000053101200000000000000100000000000010000000000001
  | 6, 41 => 0x100000324c82000000000000002000005210520000000000c01000000000000000000000000000300000524c02000000000000002000004350c2000000000000001000000590d20000000540c1200000005110920000000304c0200000000000000100000001041000000000000004000005350020000000000000010000000104102000005310120000000324c820000000544c5200000000000000400000540c5200000000000000300000000000020000050105200000000000000400000000000020000000000003
  | 6, 42 => 0x521052000000000000001000000010110000000000000010000000000001000000000000300000214842000000053109200000005448520000000000000010000000000003000000000000300000001041020000000100101000000004010300000000c4102000000008510000000000000030000000000001000000000000100000000c110000000000000020000000000001000000000000100000000000040000000000002000000000a10000000000000010000054041200000005210520000000000000040000041504200
  | 6, 43 => 0x100000000000030000000000002000000000000100000210c9200000000000000100000000000010000000000002000000000000300000000000000000000104102000005448120000000401012000000000000004000000000000300000540c120000000000000020000000000001000005448520000000530022000000021484200000000000000100000058c9200000000590520000000540c1200000000000000300000540c120000000058c12000000000000001000000000000300000000000030000000000004
  | 6, 44 => 0x2000000000000300000000000030000000000001000000010010100000000000020000054484200000000000000200000000c010300000001001010000000040103000005244120000000000000040000000000003000005444120000000000000040000000000002000000000000200000540c9200000000004010000000000000020000000000001000004050020000000535082000000000041100000000000000300000001041020000051109200000001044020000000540c120000000000000030000000000001
  | 6, 45 => 0x3000005310120000000000000010000000000001000000000000400000000000010000052105200000000000000100000000000040000000000003000000010910000000324c8200000000000000100000525042000000041105200000000010c1030000000000002000000000000100000000000000000000040103000000000000400000000000040000053041200000000000000300000001041020000000041102000000000e1000000000000003000000000000100000000c410200000000000040000051500200
  | 6, 46 => 0x5240e20000000511012000000053481200000005200e2000000054085200000000000000300000544c120000000001001000000041504200000000000e100000000000000300000000000030000052006200000005110d2000000000000000000004050020000000000c41000000054484200000000000000100000000c5100000000000000300000510c9200000000000000200000540412000000000041100000000000000300000000000000000000000002000000000000300000510c92000000054441200
  | 6, 47 => 0x10c103000000000000000000000000030000000000003000005400220000000544c02000000041504200000000000000400000000000040000000000004000005304120000000000c01000000000000003000000000000300000000000030000000100101000000000000000000530412000000000000001000000000000300000405002000000000108100000000000000100000314c420000000544812000000000000002000000000000100000000000010000054406200000000000000300000001091000000054041200
  | 6, 48 => 0x40103000000010d100000000000000300000000000020000000000002000005140220000000000000030000000000004000001044020000000000000010000000000004000005310120000000000000030000000000002000000000000200000000000030000040500200000000588520000000000000020000054441200000000000000200000000000030000000000003000000008110000000000000000000000000003000000000000400000000000040000000000004000000000000200000028122000000053101200
  | 6, 49 => 0x40000000000002000000000000400000000c91000000000000001000005108120000000000000000000000041100000000000000300000511092000000000000004000005250c200000000000a10000000000000010000000000004000000010510000000500c920000000304c0200000005040620000000530412000000000012100000000000000100000000000030000000000002000000000000200000304c02000000000000004000001050520000000001001010000000000004000000000000300000514c0200
  | 6, 50 => 0x61000000041105200000000000000400000000000000000000000000000005010d200000000010c10300000000000030000005885200000000008410100000000000020000000000002000000000000000000510c920000000000000030000042508200000005100a200000000000000200000058c92000000000000004000004350c20000000000000040000000041102000004150420000000000000040000000041102000000010c10000000001001010000000000003000001044020000000530412000000000000004
  | 6, 51 => 0x511092000000000000003000000000000400000000c1100000000000000200000524c020000000000000030000000000003000000010c103000004250820000000000000020000000002100000000000000000000000000000000000000002000000010910000000504c82000000000100103000000180a200000000000000100000544c020000000000000020000000105100000005148020000000000000020000000000001000000080a20000000544c02000000054084200000000010c10300000525002000000041504200
  | 6, 52 => 0x51109200000000000000400000000c41020000000104102000000000000100000314c42000000000000004000000000000400000000c4102000000008410000000514c02000000054081200000000010c10300000514c02000000000000001000004350c200000000000000100000000000020000054041200000005204120000000000000010000000006100000005241220000000000000010000052406200000000000210000000058842000000000000002000005150020000000000c010300000525002000000021085200
  | 6, 53 => 0x200000324c82000000054041200000000000000300000000000030000000000001000000000000400000544842000000000000001000004350c20000000314c42000000000000002000002048020000000000000030000000000002
  | 7, 0 => 0x1000000000a100000000010c100000000000610000000000c5100000000000a1000000000002100000000008010000000000c9100000000008010000000000000010000000081100000000008010000000000000010000000081100000000000e10000000000c8100000000000210000000001091000000000000004000000000000000000000000020000000081100000000000000300000000c51000000000000002000000010110000000000c8100000000000000300000000000010000000000001000000000a100
  | 7, 1 => 0x610000000000c8100000000000a1000000000000004000000010c100000000000000100000000000020000000000003000000000e10000000000000010000000084100000000010c10000000000000010000000000001000000000a1000000000104100000000000e100000000000000200000000c11000000000000002000000000e1000000000101100000000000610000000000c510000000000061000000000104100000000000a1000000000104100000000010110000000000000030000000000001000000000e100
  | 7, 2 => 0x200000000000020000000000000000000000e100000000000000200000001041000000000000001000000000000100000000061000000000081100000000000000200000000c91000000000000001000000010c10000000000061000000000000001000000000a100000000000e1000000000012100000000010810000000000401000000000000003000000000e100000000004110000000000000020000000080100000000000e10000000000000030000000012100000000010c10000000000000020000000000002
  | 7, 3 => 0x300000000c91000000000012100000000000000200000000c110000000000c91000000000000001000000000000400000000121000000000000001000000000000200000000c01000000000000004000000000000300000001081000000000000002000000010810000000000c1100000000000000200000000000020000000100100000000000000300000000000010000000000001000000008510000000000121000000000000002000000000000200000000c410000000000c9100000000000e1000000000006100
  | 7, 4 => 0xc8100000000010910000000000000040000000000002000000000000200000000c110000000000811000000000040100000000000000100000000c110000000000000010000000105100000000000000200000000000000000000101100000000010510000000000000040000000041100000000008510000000000401000000000000001000000000000200000000000030000000105100000000001210000000000c9100000000010d1000000000000001000000000000100000000121000000000000001000000010d100
  | 7, 5 => 0x1000000004010000000000c8100000000010d1000000000100100000000000000100000000c0100000000000a1000000000085100000000008410000000000401000000000000003000000000000100000000c41000000000084100000000000000100000001011000000000000002000000000610000000001001000000000000001000000000000300000000021000000000000000000000008510000000001081000000000000002000000008110000000000c4100000000000000200000000000030000000002100
  | 7, 6 => 0xc41000000000000001000000010010000000000000030000000000002000000000a100000000000000200000000000030000000000002000000008110000000000c810000000000c41000000000000001000000004110000000000000010000000000002000000000000000000000c81000000000000001000000001210000000000000010000000000000000000008510000000000c0100000000000000300000000000000000000081100000000010510000000000000000000000000004000000010110000000000c8100
  | 7, 7 => 0x1001000000000000001000000010110000000000c01000000000084100000000000a100000000000000000000000000030000000000001000000000000100000000021000000000109100000000000e100000000000a100000000000000000000000c010000000000000020000000000002000000008410000000000c510000000000811000000000100100000000008010000000000c410000000000c5100000000004110000000000c810000000000000000000000101100000000001210000000000000030000000000000
  | 7, 8 => 0x20000000000002000000000e100000000000000100000000061000000000012100000000000a100000000000000200000000000010000000002100000000000000100000000411000000000101100000000000000300000000000010000000000003000000000e10000000000121000000000000001000000000210000000000000020000000109100000000000a1000000000000002000000000610000000000c5100000000000000300000000000020000000104100000000000210000000000c51000000000000003
  | 7, 9 => 0x6100000000000000100000000c4100000000000210000000000021000000000000001000000000000100000000061000000000109100000000000e10000000000c5100000000000e10000000000000040000000000003000000008510000000000411000000000002100000000010c100000000000e100000000000000100000001091000000000000002000000010c100000000000a10000000000000020000000000001000000000a1000000000000001000000010d100000000000000100000001011000000000041100
  | 7, 10 => 0x411000000000000003000000010910000000000c91000000000006100000000000000100000000c1100000000000000200000000000010000000000003000000010d1000000000104100000000000e100000000000000200000000121000000000000002000000008010000000000121000000000000001000000000000000000000000030000000006100000000000e100000000000000100000000c0100000000008010000000000021000000000000003000000000e10000000000c910000000000061000000000000003
  | 7, 11 => 0x2000000010c100000000010510000000000c9100000000000000200000000021000000000040100000000008010000000000c11000000000000003000000010d1000000000000002000000000000100000000000010000000006100000000000000000000000061000000000000002000000008010000000000c910000000000000000000000000004000000010c1000000000000002000000001210000000001051000000000108100000000010410000000000121000000000000003000000000a1000000000000001
  | 7, 12 => 0x10010000000000121000000000000001000000004110000000000000020000000000003000000000000200000000c1100000000004010000000000c410000000000c010000000000000030000000000001000000000000300000000000000000000040100000000000000100000000000030000000104100000000000000200000001091000000000000001000000000000400000000c110000000000000000000000000001000000000210000000000000030000000000002000000010410000000000000030000000000004
  | 7, 13 => 0x3000000000a100000000000000400000001001000000000108100000000004010000000000121000000000000001000000000000200000000c1100000000010510000000000c4100000000000000100000000c110000000000000000000000000002000000008510000000000000030000000000002000000000000200000000851000000000108100000000008410000000000c010000000000401000000000000002000000008510000000000c91000000000000002000000000000100000000801000000000000001
  | 7, 14 => 0xa1000000000000003000000000000200000000841000000000105100000000000000100000000c4100000000000000300000000000020000000000001000000010d100000000000a10000000001001000000000000002000000000000200000000c0100000000000000100000000000010000000081100000000010510000000000c410000000000811000000000041100000000000000100000000c81000000000000002000000000000200000000c810000000000c9100000000010d10000000000121000000000000004
  | 7, 15 => 0x1091000000000000003000000010d10000000001051000000000084100000000004110000000000000000000000012100000000010d1000000000000001000000000610000000000c01000000000006100000000008510000000000021000000000000001000000010110000000001081000000000041100000000010910000000001011000000000012100000000000000100000001001000000000002100000000000a1000000000109100000000010810000000000c010000000000c510000000000000020000000000003
  | 7, 16 => 0x6100000000000e1000000000000003000000000a10000000000021000000000000000000000000210000000000000000000000000003000000010c100000000000e10000000000021000000000109100000000000e1000000000000003000000000610000000000000020000000000002000000000a100000000000000300000000000010000000002100000000004110000000000841000000000000004000000008110000000000000010000000012100000000010510000000000c810000000000021000000000000003
  | 7, 17 => 0x1000000000000200000000c51000000000104100000000000e10000000000841000000000002100000000000000300000000000030000000006100000000000000100000001081000000000000001000000000000300000000021000000000000002000000008410000000000c5100000000000000100000000000010000000000003000000000e10000000000000020000000000003000000000e1000000000000002000000008010000000001011000000000002100000000010910000000000000030000000006100
  | 7, 18 => 0x2000000010c100000000000a100000000000000100000000c4100000000000000100000000c51000000000000003000000000a100000000000000200000000000030000000104100000000008010000000000c91000000000000002000000000000200000000c9100000000000000300000000c0100000000000e100000000001210000000000000030000000000003000000000000100000000801000000000000002000000008410000000000401000000000000001000000000000200000000000030000000108100
  | 7, 19 => 0x1041000000000000000000000000000300000000061000000000000000000000010410000000000000010000000000000000000000000200000000000030000000000000000000000000400000001001000000000000002000000000000300000000c1100000000010c100000000000000300000000c110000000000801000000000006100000000000000100000000000010000000104100000000000a100000000004010000000000801000000000000003000000000e100000000000000200000000c51000000000000003
  | 7, 20 => 0x3000000001210000000000000010000000006100000000010910000000000000010000000000000000000000610000000000000030000000104100000000010c10000000000121000000000000001000000008510000000000841000000000108100000000000a10000000000401000000000000001000000010c10000000000c91000000000040100000000000000300000000000020000000000001000000000a1000000000000001000000000000300000000000010000000000001000000000a1000000000000001
  | 7, 21 => 0x12100000000010d100000000000a1000000000108100000000000210000000000c1100000000000000100000000c0100000000010810000000000000020000000000000000000010c10000000000c010000000000c510000000001001000000000105100000000000210000000000000020000000000004000000000000300000001001000000000100100000000000000300000000811000000000108100000000000000200000000c4100000000010510000000000c810000000000c410000000000c1100000000010d100
  | 7, 22 => 0x10000000000001000000000000100000000c4100000000010d10000000000000030000000000003000000000000200000000851000000000105100000000000000300000000411000000000084100000000004110000000000000020000000012100000000010d100000000001210000000000061000000000000001000000010810000000000000010000000012100000000000000200000000000010000000000001000000010110000000001051000000000000003000000000000100000000401000000000000003
  | 7, 23 => 0x8110000000000c5100000000000000200000000c81000000000000000000000001210000000000000000000000006100000000000000100000000061000000000002100000000000000400000000c010000000000811000000000002100000000008410000000000000020000000000002000000010d10000000000c8100000000000e10000000000000030000000002100000000010910000000000021000000000109100000000010010000000000000020000000105100000000000000300000000851000000000000003
  | 7, 24 => 0x10000000084100000000000e1000000000101100000000008510000000000411000000000000004000000001210000000000000010000000000003000000000a100000000008510000000000000020000000000002000000000e1000000000084100
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 12 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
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
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 16 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 16 0 = true)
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
private theorem S63_z5_448 : ∀ i, 448 ≤ i → i < 473 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 25 448 = true)
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 473 → S63_Z 5 i = true := (range_split (range_split (range_split S63_z5_0 S63_z5_64) (range_split S63_z5_128 S63_z5_192)) (range_split (range_split S63_z5_256 S63_z5_320) (range_split S63_z5_384 S63_z5_448)))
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
private theorem S63_z6_704 : ∀ i, 704 ≤ i → i < 768 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_768 : ∀ i, 768 ≤ i → i < 832 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_832 : ∀ i, 832 ≤ i → i < 896 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_896 : ∀ i, 896 ≤ i → i < 960 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_960 : ∀ i, 960 ≤ i → i < 1024 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_1024 : ∀ i, 1024 ≤ i → i < 1088 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_1088 : ∀ i, 1088 ≤ i → i < 1152 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_1152 : ∀ i, 1152 ≤ i → i < 1181 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 29 1152 = true)
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 1181 → S63_Z 6 i = true := (range_split (range_split (range_split (range_split S63_z6_0 S63_z6_64) (range_split S63_z6_128 S63_z6_192)) (range_split (range_split S63_z6_256 S63_z6_320) (range_split S63_z6_384 (range_split S63_z6_448 S63_z6_512)))) (range_split (range_split (range_split S63_z6_576 S63_z6_640) (range_split S63_z6_704 (range_split S63_z6_768 S63_z6_832))) (range_split (range_split S63_z6_896 S63_z6_960) (range_split S63_z6_1024 (range_split S63_z6_1088 S63_z6_1152)))))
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
private theorem S63_z7_256 : ∀ i, 256 ≤ i → i < 320 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_320 : ∀ i, 320 ≤ i → i < 384 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_384 : ∀ i, 384 ≤ i → i < 448 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_448 : ∀ i, 448 ≤ i → i < 512 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_512 : ∀ i, 512 ≤ i → i < 564 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 52 512 = true)
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 564 → S63_Z 7 i = true := (range_split (range_split (range_split S63_z7_0 S63_z7_64) (range_split S63_z7_128 S63_z7_192)) (range_split (range_split S63_z7_256 S63_z7_320) (range_split S63_z7_384 (range_split S63_z7_448 S63_z7_512))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 30 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 30 0 = true)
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
def goalR : Nat := 0xeeeaeaa0eaaac080eeeaeaa0eaaac080eeeaeaa0eaaac080eeeaeaa0eaaac080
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_78612__k10_aux

theorem PEqualNP.Outside.V_meta_78612__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78612__k10_aux.upper, PEqualNP.Outside.V_meta_78612__k10_aux.lower⟩

