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

namespace PEqualNP.Outside.V_meta_79019__k10_aux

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

def dom_23 : Nat := 0xff000000ff
def goal_23 : Nat := 0xe8e8e8e888888888e8e8e8e888888888e8e8e8e888888888e8e8e8e888888888
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_29 : Nat := 0x333300003333
def goal_29 : Nat := 0xfaa0faa000000000faa0faa000000000faa0faa000000000faa0faa000000000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xfae8fae888888888fae8fae888888888fae8fae888888888fae8fae888888888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f0000000000000f0f
def goal_43 : Nat := 0xee88ee88ee88ee888888888888888888ee88ee88ee88ee888888888888888888
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xee88ee88ee88ee88aa88aa8888888888ee88ee88ee88ee88aa88aa8888888888
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333000033330000333300003333
def goal_61 : Nat := 0xfaa0faa0aaa0aaa0faa0faa000000000faa0faa0aaa0aaa0faa0faa000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_39 : Nat := 0xff00000000000000ff
def goal_39 : Nat := 0xe8e8e8e8e8e8e8e88888888888888888e8e8e8e8e8e8e8e88888888888888888
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xeee8eee8eee8eee88888888888888888eee8eee8eee8eee88888888888888888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e888888888e8e8e8e8e8e8e8e8e8e8e8e888888888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555000055550000555500005555
def goal_62 : Nat := 0xfcc0fcc0ccc0ccc0f0c0f0c000000000fcc0fcc0ccc0ccc0f0c0f0c000000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xfee8fee8eee8eee8fae8fae888888888fee8fee8eee8eee8fae8fae888888888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S23_pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 38), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def S23_r1sG : List Nat := [1, 2, 5, 5, 6, 6, 33, 33, 34, 34, 36, 36]
def S23_r2sG : List Nat := [3, 3, 7, 37, 7, 38, 35, 37, 35, 38, 37, 38]
def S23_mpG : Nat := 0xfff
def S23_pool6G : List Nat := []
def S23_xsM : List Nat := roots_23.map (· &&& dom_23)
def S23_goalM : Nat := goal_23 &&& dom_23
def S23_NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def S23_HT : Nat → Nat → Nat
  | 2, 0 => 0xdf005136
  | 3, 0 => 0xdf005136bac9b47c76e5fe7b
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def S23_dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f000f00000000000f000000000000000cc00cc0000000000aa00aa
  | _, _ => 0
def S23_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0x88368848c84
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def S23_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S23_wireAt (i : Nat) : Nat := sprW (fld (S23_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S23_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S23_wireAt (fld ids 3 0) :: S23_stateWires n (ids >>> 3)
def S23_S (s j : Nat) : List Nat :=
  let packed := fld (S23_stateB s (j / 256) (j / 16 % 16)) (S23_stateW s) (j % 16)
  S23_stateWires (packed &&& 15) (packed >>> 4)

def S23_wireSAt (i : Nat) : Nat := if i < 5 then S23_wireAt i else 0
def S23_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S23_wireSAt i; (w, projBit S23_r1sG w, projBit S23_r2sG w)
theorem S23_wireDAt_eq (i : Nat) :
    S23_wireDAt i = (let w := if i < 5 then S23_wireAt i else 0; (w, projBit S23_r1sG w, projBit S23_r2sG w)) := rfl
def S23_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S23_wireDAt (fld ids 3 0) :: S23_stateWiresD n (ids >>> 3)
def S23_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S23_wireSAt (fld ids 3 0) :: S23_stateWiresS n (ids >>> 3)
def S23_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S23_stateB s (j / 256) (j / 16 % 16)) (S23_stateW s) (j % 16)
  S23_stateWiresD (packed &&& 15) (packed >>> 4)
def S23_SS (s j : Nat) : List Nat :=
  let packed := fld (S23_stateB s (j / 256) (j / 16 % 16)) (S23_stateW s) (j % 16)
  S23_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S23_stateWiresD_eq (n ids : Nat) :
    S23_stateWiresD n ids = (S23_stateWiresS n ids).map (fun w => (w, projBit S23_r1sG w, projBit S23_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S23_stateWiresD, S23_stateWiresS, S23_wireSAt, S23_wireDAt_eq, ih]
theorem S23_SD_eq (s j : Nat) :
    S23_SD s j = (S23_SS s j).map (fun w => (w, projBit S23_r1sG w, projBit S23_r2sG w)) :=
  S23_stateWiresD_eq _ _

def S23_htAt (s i : Nat) : Nat := fld (S23_HT s (i / 64)) 32 (i % 64)
def S23_idxH (s h : Nat) : Nat := bsr (S23_htAt s) h 3 0 (S23_NN s)
def S23_idx (s : Nat) (zs : List Nat) : Nat := S23_idxH s (hk 0 zs)
def S23_CN : Nat → Nat
  | _ => 0
def S23_CH : Nat → Nat → Nat
  | _, _ => 0
def S23_CV : Nat → Nat → Nat
  | _, _ => 0
def S23_chAt (s i : Nat) : Nat := fld (S23_CH s (i / 64)) 32 (i % 64)
def S23_cidxH (s h : Nat) : Nat := bsr (S23_chAt s) h 1 0 (S23_CN s)
def S23_cidx (s : Nat) (zs : List Nat) : Nat := S23_cidxH s (hk 0 zs)
def S23_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S23_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S23_cidxH s h
  decide (i < S23_CN s) && (S23_chAt s i == h) && S23_checkCutByIdx s ws (fld (S23_CV s (i / 32)) 52 (i % 32))

def S23_cutHit (s : Nat) (ws : List Nat) : Bool := S23_cutHitH s (hk 0 ws) ws

theorem S23_cutHitH_sound {u ys} (h : S23_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 S23_goalM u ys := by
  unfold S23_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S23_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S23_cutHit_sound {u ys} (h : S23_cutHit u ys = true) : ¬ RunD dom_23 S23_goalM u ys := S23_cutHitH_sound h

def S23_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem S23_symsG_ok : S23_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms S23_goalM == S23_goalM)) = true := by decide +kernel
def S23_ori (zs : List Nat) : List Nat := pickMin 0 zs S23_symsG zs (hk 0 zs)
theorem S23_ori_ok {u ys} (h : RunD dom_23 S23_goalM u ys) : RunD dom_23 S23_goalM u (S23_ori ys) :=
  pickMin_runD 0 ys h S23_symsG ys (hk 0 ys) S23_symsG_ok h

def S23_Z (s : Nat) := bar dom_23 S23_goalM S23_pairsG S23_r1sG S23_r2sG S23_mpG S23_SD S23_SS S23_NN S23_htAt S23_idxH S23_ori 0 S23_pool6G S23_cutHitH s
private theorem S23_z0 : ∀ i, 0 ≤ i → i < 0 → S23_Z 0 i = true := by omega
private theorem S23_z1 : ∀ i, 0 ≤ i → i < 0 → S23_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S23_z2 : ∀ i, 0 ≤ i → i < 1 → S23_Z 2 i = true := span_ok (by decide +kernel : span (S23_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S23_z3 : ∀ i, 0 ≤ i → i < 3 → S23_Z 3 i = true := span_ok (by decide +kernel : span (S23_Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S23_z4 : ∀ i, 0 ≤ i → i < 1 → S23_Z 4 i = true := span_ok (by decide +kernel : span (S23_Z 4) 1 0 = true)
theorem S23_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S23_NN s, S23_Z s i = true := by
  interval_cases s
  · exact fun i hi => S23_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S23_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S23_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S23_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S23_z4 i (Nat.zero_le i) hi
def S23_RootG (s : Nat) : Bool :=
  scr dom_23 S23_goalM s S23_pool6G S23_xsM || S23_cutHit s (S23_ori S23_xsM) || found S23_SS S23_NN S23_idx s (S23_ori S23_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S23_rootChecked : span S23_RootG 2 3 = true := by decide +kernel

theorem S23_proper_failG : ∀ zs ∈ S23_xsM.sublists, zs ≠ S23_xsM → unorientedCov S23_pairsG zs = false := by decide +kernel

theorem S23_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 S23_goalM s S23_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S23_rootChecked s hmin (by omega)
  unfold S23_RootG at hr
  rw [scr_no S23_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S23_cutHit_sound hcut (S23_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S23_SD_eq (by decide +kernel) S23_ori_ok S23_cutHitH_sound S23_checked s hs _ hf.1 (Run.perm hf.2 (S23_ori_ok h))

theorem S23_noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S23_xsM ∧ ws.Perm zs := by
    refine ⟨S23_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S23_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S23_xsM
  · subst heq; exact S23_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S23_pairsG (by decide +kernel) hrun'
    have hbad := S23_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S23_noCircuit

def S29_pairsG : List (Nat × Nat) := [(5, 37), (9, 41), (12, 44), (13, 45), (33, 37), (33, 41), (36, 37), (36, 44), (40, 41), (40, 44)]
def S29_r1sG : List Nat := [5, 9, 12, 13, 33, 33, 36, 36, 40, 40]
def S29_r2sG : List Nat := [37, 41, 44, 45, 37, 41, 37, 44, 41, 44]
def S29_mpG : Nat := 0x3ff
def S29_pool6G : List Nat := []
def S29_xsM : List Nat := roots_29.map (· &&& dom_29)
def S29_goalM : Nat := goal_29 &&& dom_29
def S29_NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def S29_HT : Nat → Nat → Nat
  | 2, 0 => 0x3295214f
  | 3, 0 => 0x90d2d7503816cd20
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def S29_dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000330033000000000030303030000000003300000000000000303000000000000022222222
  | _, _ => 0
def S29_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0xb184a984
  | 4, 0, 0 => 0xb184
  | _, _, _ => 0
def S29_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S29_wireAt (i : Nat) : Nat := sprW (fld (S29_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S29_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S29_wireAt (fld ids 3 0) :: S29_stateWires n (ids >>> 3)
def S29_S (s j : Nat) : List Nat :=
  let packed := fld (S29_stateB s (j / 256) (j / 16 % 16)) (S29_stateW s) (j % 16)
  S29_stateWires (packed &&& 15) (packed >>> 4)

def S29_wireSAt (i : Nat) : Nat := if i < 6 then S29_wireAt i else 0
def S29_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S29_wireSAt i; (w, projBit S29_r1sG w, projBit S29_r2sG w)
theorem S29_wireDAt_eq (i : Nat) :
    S29_wireDAt i = (let w := if i < 6 then S29_wireAt i else 0; (w, projBit S29_r1sG w, projBit S29_r2sG w)) := rfl
def S29_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S29_wireDAt (fld ids 3 0) :: S29_stateWiresD n (ids >>> 3)
def S29_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S29_wireSAt (fld ids 3 0) :: S29_stateWiresS n (ids >>> 3)
def S29_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S29_stateB s (j / 256) (j / 16 % 16)) (S29_stateW s) (j % 16)
  S29_stateWiresD (packed &&& 15) (packed >>> 4)
def S29_SS (s j : Nat) : List Nat :=
  let packed := fld (S29_stateB s (j / 256) (j / 16 % 16)) (S29_stateW s) (j % 16)
  S29_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S29_stateWiresD_eq (n ids : Nat) :
    S29_stateWiresD n ids = (S29_stateWiresS n ids).map (fun w => (w, projBit S29_r1sG w, projBit S29_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S29_stateWiresD, S29_stateWiresS, S29_wireSAt, S29_wireDAt_eq, ih]
theorem S29_SD_eq (s j : Nat) :
    S29_SD s j = (S29_SS s j).map (fun w => (w, projBit S29_r1sG w, projBit S29_r2sG w)) :=
  S29_stateWiresD_eq _ _

def S29_htAt (s i : Nat) : Nat := fld (S29_HT s (i / 64)) 32 (i % 64)
def S29_idxH (s h : Nat) : Nat := bsr (S29_htAt s) h 3 0 (S29_NN s)
def S29_idx (s : Nat) (zs : List Nat) : Nat := S29_idxH s (hk 0 zs)
def S29_CN : Nat → Nat
  | _ => 0
def S29_CH : Nat → Nat → Nat
  | _, _ => 0
def S29_CV : Nat → Nat → Nat
  | _, _ => 0
def S29_chAt (s i : Nat) : Nat := fld (S29_CH s (i / 64)) 32 (i % 64)
def S29_cidxH (s h : Nat) : Nat := bsr (S29_chAt s) h 1 0 (S29_CN s)
def S29_cidx (s : Nat) (zs : List Nat) : Nat := S29_cidxH s (hk 0 zs)
def S29_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S29_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S29_cidxH s h
  decide (i < S29_CN s) && (S29_chAt s i == h) && S29_checkCutByIdx s ws (fld (S29_CV s (i / 32)) 52 (i % 32))

def S29_cutHit (s : Nat) (ws : List Nat) : Bool := S29_cutHitH s (hk 0 ws) ws

theorem S29_cutHitH_sound {u ys} (h : S29_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 S29_goalM u ys := by
  unfold S29_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S29_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S29_cutHit_sound {u ys} (h : S29_cutHit u ys = true) : ¬ RunD dom_29 S29_goalM u ys := S29_cutHitH_sound h

def S29_symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem S29_symsG_ok : S29_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms S29_goalM == S29_goalM)) = true := by decide +kernel
def S29_ori (zs : List Nat) : List Nat := pickMin 0 zs S29_symsG zs (hk 0 zs)
theorem S29_ori_ok {u ys} (h : RunD dom_29 S29_goalM u ys) : RunD dom_29 S29_goalM u (S29_ori ys) :=
  pickMin_runD 0 ys h S29_symsG ys (hk 0 ys) S29_symsG_ok h

def S29_Z (s : Nat) := bar dom_29 S29_goalM S29_pairsG S29_r1sG S29_r2sG S29_mpG S29_SD S29_SS S29_NN S29_htAt S29_idxH S29_ori 0 S29_pool6G S29_cutHitH s
private theorem S29_z0 : ∀ i, 0 ≤ i → i < 0 → S29_Z 0 i = true := by omega
private theorem S29_z1 : ∀ i, 0 ≤ i → i < 0 → S29_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S29_z2 : ∀ i, 0 ≤ i → i < 1 → S29_Z 2 i = true := span_ok (by decide +kernel : span (S29_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S29_z3 : ∀ i, 0 ≤ i → i < 2 → S29_Z 3 i = true := span_ok (by decide +kernel : span (S29_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S29_z4 : ∀ i, 0 ≤ i → i < 1 → S29_Z 4 i = true := span_ok (by decide +kernel : span (S29_Z 4) 1 0 = true)
theorem S29_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S29_NN s, S29_Z s i = true := by
  interval_cases s
  · exact fun i hi => S29_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S29_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S29_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S29_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S29_z4 i (Nat.zero_le i) hi
def S29_RootG (s : Nat) : Bool :=
  scr dom_29 S29_goalM s S29_pool6G S29_xsM || S29_cutHit s (S29_ori S29_xsM) || found S29_SS S29_NN S29_idx s (S29_ori S29_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S29_rootChecked : span S29_RootG 2 3 = true := by decide +kernel

theorem S29_proper_failG : ∀ zs ∈ S29_xsM.sublists, zs ≠ S29_xsM → unorientedCov S29_pairsG zs = false := by decide +kernel

theorem S29_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 S29_goalM s S29_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S29_rootChecked s hmin (by omega)
  unfold S29_RootG at hr
  rw [scr_no S29_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S29_cutHit_sound hcut (S29_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S29_SD_eq (by decide +kernel) S29_ori_ok S29_cutHitH_sound S29_checked s hs _ hf.1 (Run.perm hf.2 (S29_ori_ok h))

theorem S29_noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S29_xsM ∧ ws.Perm zs := by
    refine ⟨S29_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S29_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S29_xsM
  · subst heq; exact S29_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S29_pairsG (by decide +kernel) hrun'
    have hbad := S29_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S29_noCircuit

def S31_pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 38), (9, 11), (9, 41), (10, 11), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46)]
def S31_r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 12, 13, 13, 14, 14, 33, 33, 33, 34, 34, 36, 36, 36, 40, 40, 42, 42]
def S31_r2sG : List Nat := [3, 3, 7, 37, 7, 38, 11, 41, 11, 44, 15, 45, 15, 46, 35, 37, 41, 35, 38, 37, 38, 44, 41, 44, 43, 46]
def S31_mpG : Nat := 0x3ffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 4 => 9
  | 5 => 13
  | 6 => 1
  | _ => 0
def S31_HT : Nat → Nat → Nat
  | 4, 0 => 0xd4683e24c640d33da99c70688338758a57be753e2f9f757d246b0ba32318092d137fdc2e
  | 5, 0 => 0xef3886a8db303c9fd975ad84d0d157b6cec1e1d5983672417f3856a26bca2ef02c66de4114f99a1c0bf0396e058fe46505616d1d
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def S31_dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa000000000000f0f0f0f000000000aaaaaaaa00000000ffff000000000000ff00ff0000000000fafafafa00000000cccccccc00000000a0a0a0a0
  | 0, 1 => 0xff00ffff00000000f0f0ffff00000000fffff0f000000000f0f0000000000000f0f0a0a000000000ffffaaaa00000000aaaa000000000000ffa0ffa0
  | 0, 2 => 0xffff000000000f0f0f0f0000000055555555
  | _, _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa198295220c12a91e6095483704aa339825520c4102906b09546c0952ad1b0255
  | 5, 0, 0 => 0x41b025520cc1281803304b2520cc12c1804184b1520c46095883304b265106609588333025620cc12a5883304b16010660c15a4198256
  | 6, 0, 0 => 0x4198255
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 29
  | _ => 0
def S31_wireAt (i : Nat) : Nat := sprW (fld (S31_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S31_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireAt (fld ids 5 0) :: S31_stateWires n (ids >>> 5)
def S31_S (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWires (packed &&& 15) (packed >>> 4)

def S31_wireSAt (i : Nat) : Nat := if i < 19 then S31_wireAt i else 0
def S31_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S31_wireSAt i; (w, projBit S31_r1sG w, projBit S31_r2sG w)
theorem S31_wireDAt_eq (i : Nat) :
    S31_wireDAt i = (let w := if i < 19 then S31_wireAt i else 0; (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl
def S31_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S31_wireDAt (fld ids 5 0) :: S31_stateWiresD n (ids >>> 5)
def S31_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireSAt (fld ids 5 0) :: S31_stateWiresS n (ids >>> 5)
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
def S31_idxH (s h : Nat) : Nat := bsr (S31_htAt s) h 5 0 (S31_NN s)
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 21
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | 3, 0 => 0xc9ba60e5
  | 4, 0 => 0xe738b91ec5ac41f6bb9bf1d4b0f9a4b58cfb623c4a8c0fb4463cb7eb42c4c1123b576e792feb7fd12628fcbb246710b7
  | 5, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfd91a4a0dd37ae575cb56f506bcaa8a54a7be4e76a2db35a48151f4be7bde9db27247e48c67219c70578aea253f42ac8c3c6da0a33c08d0233b576e7914de6d04058847cc
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | 3, 0 => 0xc8100
  | 4, 0 => 0xc81000000000000000000000000000000000000c810000000000c810000000000c4101000000000000000000000000010000000000000000000000000100000000c410100000000c8100
  | 5, 0 => 0x100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000
  | _, _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) 32 (i % 64)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) h 6 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

def S31_symsG : List (List (Nat × Nat)) := []
theorem S31_symsG_ok : S31_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms S31_goalM == S31_goalM)) = true := by decide +kernel
def S31_ori (zs : List Nat) : List Nat := pickMin 0 zs S31_symsG zs (hk 0 zs)
theorem S31_ori_ok {u ys} (h : RunD dom_31 S31_goalM u ys) : RunD dom_31 S31_goalM u (S31_ori ys) :=
  pickMin_runD 0 ys h S31_symsG ys (hk 0 ys) S31_symsG_ok h

def S31_Z (s : Nat) := bar dom_31 S31_goalM S31_pairsG S31_r1sG S31_r2sG S31_mpG S31_SD S31_SS S31_NN S31_htAt S31_idxH S31_ori 0 S31_pool6G S31_cutHitH s
private theorem S31_z0 : ∀ i, 0 ≤ i → i < 0 → S31_Z 0 i = true := by omega
private theorem S31_z1 : ∀ i, 0 ≤ i → i < 0 → S31_Z 1 i = true := by omega
private theorem S31_z2 : ∀ i, 0 ≤ i → i < 0 → S31_Z 2 i = true := by omega
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 0 → S31_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 9 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 13 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6 : ∀ i, 0 ≤ i → i < 1 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 1 0 = true)
theorem S31_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S31_NN s, S31_Z s i = true := by
  interval_cases s
  · exact fun i hi => S31_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z6 i (Nat.zero_le i) hi
def S31_RootG (s : Nat) : Bool :=
  scr dom_31 S31_goalM s S31_pool6G S31_xsM || S31_cutHit s (S31_ori S31_xsM) || found S31_SS S31_NN S31_idx s (S31_ori S31_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S31_rootChecked : span S31_RootG 3 4 = true := by decide +kernel

theorem S31_proper_failG : ∀ zs ∈ S31_xsM.sublists, zs ≠ S31_xsM → unorientedCov S31_pairsG zs = false := by decide +kernel

theorem S31_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 S31_goalM s S31_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S31_rootChecked s hmin (by omega)
  unfold S31_RootG at hr
  rw [scr_no S31_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S31_cutHit_sound hcut (S31_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S31_SD_eq (by decide +kernel) S31_ori_ok S31_cutHitH_sound S31_checked s hs _ hf.1 (Run.perm hf.2 (S31_ori_ok h))

theorem S31_noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S31_noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def S59_pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 41), (9, 73), (10, 11), (10, 74), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 106), (65, 67), (65, 73), (66, 67), (66, 74), (72, 73), (72, 74), (97, 99), (97, 105), (98, 99), (98, 106), (104, 105), (104, 106)]
def S59_r1sG : List Nat := [1, 2, 9, 9, 9, 10, 10, 33, 33, 34, 40, 42, 42, 65, 65, 66, 66, 72, 72, 97, 97, 98, 98, 104, 104]
def S59_r2sG : List Nat := [3, 3, 11, 41, 73, 11, 74, 35, 41, 35, 41, 43, 106, 67, 73, 67, 74, 73, 74, 99, 105, 99, 106, 105, 106]
def S59_mpG : Nat := 0x1ffffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 2 => 3
  | 3 => 13
  | 4 => 38
  | 5 => 23
  | 6 => 1
  | _ => 0
def S59_HT : Nat → Nat → Nat
  | 2, 0 => 0xd9b8006c4470e81e225977ba
  | 3, 0 => 0xf8fcf7edeec0b7cfee16c5efd6e587899d256f8996fa76c18eab7f4d88c194c06b2895bc451fbd4f3581e6df22811c5604c726c9
  | 4, 0 => 0xf5d8258aebdd0805eab0d616ea0df6aee71e3e76dd83141dd46fe27ac77d2c43c6d4e797c46457e7c2e7c045bcc0dd2bb0ffada3b0739efdab5959319754382292ea9508901d2c4d8bcfc3bf88d7c3cb830f6b0b7d0b423e6d93d424685c31ed5bb34cf856f0fe5451e4eca34ddaa8ee4cb7543446e39acb4058ff3e3ca72a5e3b6a2c0131847e752fae2b5d280474f10e65a1df0122afd4
  | 5, 0 => 0xff3a6637f413de24f0046a08e7f7a6c3e55dcbbde43a3b2cdac6d604d7ae5c84c1a970c1b5a0fc5baa66b14da210ac649e4f9ba39c087aac77cd6a4b72443a356459349b5da2eb2c5c62930b429d7f573c491d8532c82054260829e9
  | 6, 0 => 0xd9cde658
  | _, _ => 0
def S59_dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808080f000f000a0008000c0c0c0c0c0c0c0c0f000f000f0000000a0a0a0a0a0a0a0a0f000f000f000f000c0c0c0c080808080a0a0a0a0a0a0000
  | 0, 1 => 0xf0f0f0f0a0a0a0a0f000f000a000a000f0f0f0f0f0f00000c080c080c080c080a000a000a000a000f0f0f0f000000000f0f00000f0f00000e000e000e000e00
  | 0, 2 => 0xc0c0c0c000000000f000f000f000c000a0a0a0a0a0a08080f000c000f000c000f0f0f0f0a0a08080f000f00000000000c000c000c000c000a080a080a080a08
  | 0, 3 => 0xf0a0f0a000000000f0a0f0a0f0a0f0a0f0f0f0f080808080f0f08080f0f08080f080f080f080f080e0e0e0e000000000e0e0e0e0e0e0e0e0f0f05050f0f0505
  | 0, 4 => 0xf0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0a0a08080a0a08080f0f0c000f0f0c000f0c0f0c000000000f0c0f0c0f0c0f0c0f0f0a0a0f0f00000a0a0a0a00000000
  | 0, 5 => 0x30303030303030305050505050505050f0f0f000f0f00000f0f0f0f0f000f000f0f0f0f000f000f0f0f000f0f0f000f0f0f0c0c0f0f00000f0f0f0f0c0c0c0c
  | 0, 6 => 0xf0f0f0f000f000f000f000f
  | _, _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x614331010cc20403
  | 3, 0, 0 => 0x3c41434252150429614343c214042821554289450434e143428930b449414344c21434342043428920741055c34
  | 4, 0, 0 => 0x2896c50d4a60214352630850d6d092143534a1050d4a0850e55b094850d4a2426475289085414a25e14b52a10850d4ab4214352890810d4a08414352892050d672821435
  | 4, 0, 1 => 0x2521432d4d092143525f0850d4909a14352a40850d4a094143500a1050d0a24230357490850d4a70214352898910d4aa421435282143014a24e14359824850d682425c35
  | 4, 0, 2 => 0x3421570d4aa8214352624850d4d3c214353c9085816b2421435
  | 5, 0, 0 => 0x2890850ee628909214362890850c762890850f1600d2821435b0a24214362890850e0600a2420ef52890854436289782143600a98214352890850f062890850ef6289882143628909914362890850cb6
  | 5, 0, 1 => 0x90921435a0a24214362890855c360090850f1500a2450f053ca242143600a24216e5
  | 6, 0, 0 => 0xa2421435
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def S59_wireAt (i : Nat) : Nat := sprW (fld (S59_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S59_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireAt (fld ids 6 0) :: S59_stateWires n (ids >>> 6)
def S59_S (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWires (packed &&& 15) (packed >>> 4)

def S59_wireSAt (i : Nat) : Nat := if i < 50 then S59_wireAt i else 0
def S59_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S59_wireSAt i; (w, projBit S59_r1sG w, projBit S59_r2sG w)
theorem S59_wireDAt_eq (i : Nat) :
    S59_wireDAt i = (let w := if i < 50 then S59_wireAt i else 0; (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl
def S59_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S59_wireDAt (fld ids 6 0) :: S59_stateWiresD n (ids >>> 6)
def S59_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireSAt (fld ids 6 0) :: S59_stateWiresS n (ids >>> 6)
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
def S59_idxH (s h : Nat) : Nat := bsr (S59_htAt s) h 7 0 (S59_NN s)
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 14
  | 5 => 13
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | 2, 0 => 0xebab39e5
  | 3, 0 => 0xd66c2d82cdf5c02cc7ee02f1b0ffada346aadb26298a2b71
  | 4, 0 => 0xd9cde658c020f8e8a72900939e9ac19f984322957fcb79877b2272e069980b1d44f92fcf42148312218c7ac31e2dc7e119864a60174fd23c
  | 5, 0 => 0xfc1ffae4f8c14802f0847dc3d9cde658d4c273d8d163c0f6812b723c7de4eecd7ab32558717669b46eb661d94a18e2a836456420
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | 2, 0 => 0xc8100
  | 3, 0 => 0xc8100000000000000000000000c810000000000c810000000000c810000000000c8100
  | 4, 0 => 0xc81000000000000000000000000000000000000c8100000000000000000000000c81000000000000000000000000000000000000c810000000000c810000000000000000000000000000
  | _, _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) 32 (i % 64)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) h 5 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem S59_cutHit_sound {u ys} (h : S59_cutHit u ys = true) : ¬ RunD dom_59 S59_goalM u ys := S59_cutHitH_sound h

def S59_symsG : List (List (Nat × Nat)) := []
theorem S59_symsG_ok : S59_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms S59_goalM == S59_goalM)) = true := by decide +kernel
def S59_ori (zs : List Nat) : List Nat := pickMin 0 zs S59_symsG zs (hk 0 zs)
theorem S59_ori_ok {u ys} (h : RunD dom_59 S59_goalM u ys) : RunD dom_59 S59_goalM u (S59_ori ys) :=
  pickMin_runD 0 ys h S59_symsG ys (hk 0 ys) S59_symsG_ok h

def S59_Z (s : Nat) := bar dom_59 S59_goalM S59_pairsG S59_r1sG S59_r2sG S59_mpG S59_SD S59_SS S59_NN S59_htAt S59_idxH S59_ori 0 S59_pool6G S59_cutHitH s
private theorem S59_z0 : ∀ i, 0 ≤ i → i < 0 → S59_Z 0 i = true := by omega
private theorem S59_z1 : ∀ i, 0 ≤ i → i < 0 → S59_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 3 → S59_Z 2 i = true := span_ok (by decide +kernel : span (S59_Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 13 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 38 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 38 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 23 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6 : ∀ i, 0 ≤ i → i < 1 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z6 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 3 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S59_noCircuit

def S61_pairsG : List (Nat × Nat) := [(5, 37), (5, 69), (9, 41), (9, 73), (12, 44), (13, 45), (13, 77), (33, 37), (33, 41), (36, 37), (36, 44), (40, 41), (40, 44), (65, 69), (65, 73), (68, 69), (72, 73), (76, 77), (76, 108), (97, 101), (97, 105), (100, 101), (100, 108), (104, 105), (104, 108)]
def S61_r1sG : List Nat := [5, 5, 9, 9, 12, 13, 13, 33, 33, 36, 36, 40, 40, 65, 65, 68, 72, 76, 76, 97, 97, 100, 100, 104, 104]
def S61_r2sG : List Nat := [37, 69, 41, 73, 44, 45, 77, 37, 41, 37, 44, 41, 44, 69, 73, 69, 73, 77, 108, 101, 105, 101, 108, 105, 108]
def S61_mpG : Nat := 0x1ffffff
def S61_pool6G : List Nat := []
def S61_xsM : List Nat := roots_61.map (· &&& dom_61)
def S61_goalM : Nat := goal_61 &&& dom_61
def S61_NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 19
  | 5 => 15
  | 6 => 1
  | _ => 0
def S61_HT : Nat → Nat → Nat
  | 2, 0 => 0xadfe4749
  | 3, 0 => 0xcc18b05fc5413a56b2992bc3a952523c8e76d04d6f6e9069001882a2
  | 4, 0 => 0xe0910ba6d858dbfba22faa328ffeacd589cadb4087049e6a811da99780e6160f78e172856d82152e69a6b22a55266efe52f2d9c74fe7196d442ad056235c701522de80f81b74baeb14324011
  | 5, 0 => 0xcfd71bcac40cdba29d83b52574434ece719ef5c56f2d88bc639ff3525ff2c8615959fb894758fe583955ed7f38aec3f736d5ae9325001bc8248bb051
  | 6, 0 => 0xce061594
  | _, _ => 0
def S61_dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222222222223333333300000000333300003333000032003200320032002020202020202020330022003300220030303030303030302222222222220000
  | 0, 1 => 0x33003300330000003030303030300000330000003300000030003000300030002220222022202220333322223333222233003300330033003333333333330000
  | 0, 2 => 0x33303330333033303333333322220000222200002222000032303230323032303322000033220000332233223322332222002200220022003333333311111111
  | 0, 3 => 0x333300003333030303030303030300330033003300331111111111111111333333333030000033333300333333003330000033300000
  | _, _ => 0
def S61_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8203
  | 3, 0, 0 => 0x2bdc743158b43148345242044082744b42042a5c04
  | 4, 0, 0 => 0xd15213aa14909d4ca486ab02a4275315215a80a90810c54d0ea5484e0534d213a9b2d09d509684eb62a4275316418a9b0909d5054840a62dd875
  | 4, 0, 1 => 0x20a971d4c5204ea6288275
  | 5, 0, 0 => 0xc5ba4276315213f98ca2a4276018a13f14c5484f16018a90ed4c54b4276315213ed8082a4275315213d58c54858763164909d8c5484fd6019213f94d92a4276
  | 6, 0, 0 => 0x62a4275
  | _, _, _ => 0
def S61_stateW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 29
  | _ => 0
def S61_wireAt (i : Nat) : Nat := sprW (fld (S61_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S61_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S61_wireAt (fld ids 5 0) :: S61_stateWires n (ids >>> 5)
def S61_S (s j : Nat) : List Nat :=
  let packed := fld (S61_stateB s (j / 256) (j / 16 % 16)) (S61_stateW s) (j % 16)
  S61_stateWires (packed &&& 15) (packed >>> 4)

def S61_wireSAt (i : Nat) : Nat := if i < 31 then S61_wireAt i else 0
def S61_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S61_wireSAt i; (w, projBit S61_r1sG w, projBit S61_r2sG w)
theorem S61_wireDAt_eq (i : Nat) :
    S61_wireDAt i = (let w := if i < 31 then S61_wireAt i else 0; (w, projBit S61_r1sG w, projBit S61_r2sG w)) := rfl
def S61_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S61_wireDAt (fld ids 5 0) :: S61_stateWiresD n (ids >>> 5)
def S61_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S61_wireSAt (fld ids 5 0) :: S61_stateWiresS n (ids >>> 5)
def S61_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S61_stateB s (j / 256) (j / 16 % 16)) (S61_stateW s) (j % 16)
  S61_stateWiresD (packed &&& 15) (packed >>> 4)
def S61_SS (s j : Nat) : List Nat :=
  let packed := fld (S61_stateB s (j / 256) (j / 16 % 16)) (S61_stateW s) (j % 16)
  S61_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S61_stateWiresD_eq (n ids : Nat) :
    S61_stateWiresD n ids = (S61_stateWiresS n ids).map (fun w => (w, projBit S61_r1sG w, projBit S61_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S61_stateWiresD, S61_stateWiresS, S61_wireSAt, S61_wireDAt_eq, ih]
theorem S61_SD_eq (s j : Nat) :
    S61_SD s j = (S61_SS s j).map (fun w => (w, projBit S61_r1sG w, projBit S61_r2sG w)) :=
  S61_stateWiresD_eq _ _

def S61_htAt (s i : Nat) : Nat := fld (S61_HT s (i / 64)) 32 (i % 64)
def S61_idxH (s h : Nat) : Nat := bsr (S61_htAt s) h 6 0 (S61_NN s)
def S61_idx (s : Nat) (zs : List Nat) : Nat := S61_idxH s (hk 0 zs)
def S61_CN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | _ => 0
def S61_CH : Nat → Nat → Nat
  | 3, 0 => 0x78e1728563d46f0825ef2e6a
  | 4, 0 => 0xf243d1c4dcd03812ce0615946438471d38eed4f926eeb378
  | 5, 0 => 0xd1f153a7ce061594c17a9ddfbab1f136778d631d70995dfa6b81f16454428ef3402a49050bfd57fa
  | _, _ => 0
def S61_CV : Nat → Nat → Nat
  | 3, 0 => 0xc0100000000000000000000000c0100
  | 4, 0 => 0xc01000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def S61_chAt (s i : Nat) : Nat := fld (S61_CH s (i / 64)) 32 (i % 64)
def S61_cidxH (s h : Nat) : Nat := bsr (S61_chAt s) h 5 0 (S61_CN s)
def S61_cidx (s : Nat) (zs : List Nat) : Nat := S61_cidxH s (hk 0 zs)
def S61_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def S61_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S61_cidxH s h
  decide (i < S61_CN s) && (S61_chAt s i == h) && S61_checkCutByIdx s ws (fld (S61_CV s (i / 32)) 52 (i % 32))

def S61_cutHit (s : Nat) (ws : List Nat) : Bool := S61_cutHitH s (hk 0 ws) ws

theorem S61_cutHitH_sound {u ys} (h : S61_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 S61_goalM u ys := by
  unfold S61_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S61_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem S61_cutHit_sound {u ys} (h : S61_cutHit u ys = true) : ¬ RunD dom_61 S61_goalM u ys := S61_cutHitH_sound h

def S61_symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem S61_symsG_ok : S61_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms S61_goalM == S61_goalM)) = true := by decide +kernel
def S61_ori (zs : List Nat) : List Nat := pickMin 0 zs S61_symsG zs (hk 0 zs)
theorem S61_ori_ok {u ys} (h : RunD dom_61 S61_goalM u ys) : RunD dom_61 S61_goalM u (S61_ori ys) :=
  pickMin_runD 0 ys h S61_symsG ys (hk 0 ys) S61_symsG_ok h

def S61_Z (s : Nat) := bar dom_61 S61_goalM S61_pairsG S61_r1sG S61_r2sG S61_mpG S61_SD S61_SS S61_NN S61_htAt S61_idxH S61_ori 0 S61_pool6G S61_cutHitH s
private theorem S61_z0 : ∀ i, 0 ≤ i → i < 0 → S61_Z 0 i = true := by omega
private theorem S61_z1 : ∀ i, 0 ≤ i → i < 0 → S61_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z2 : ∀ i, 0 ≤ i → i < 1 → S61_Z 2 i = true := span_ok (by decide +kernel : span (S61_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z3 : ∀ i, 0 ≤ i → i < 7 → S61_Z 3 i = true := span_ok (by decide +kernel : span (S61_Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z4 : ∀ i, 0 ≤ i → i < 19 → S61_Z 4 i = true := span_ok (by decide +kernel : span (S61_Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z5 : ∀ i, 0 ≤ i → i < 15 → S61_Z 5 i = true := span_ok (by decide +kernel : span (S61_Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z6 : ∀ i, 0 ≤ i → i < 1 → S61_Z 6 i = true := span_ok (by decide +kernel : span (S61_Z 6) 1 0 = true)
theorem S61_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S61_NN s, S61_Z s i = true := by
  interval_cases s
  · exact fun i hi => S61_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S61_z6 i (Nat.zero_le i) hi
def S61_RootG (s : Nat) : Bool :=
  scr dom_61 S61_goalM s S61_pool6G S61_xsM || S61_cutHit s (S61_ori S61_xsM) || found S61_SS S61_NN S61_idx s (S61_ori S61_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S61_rootChecked : span S61_RootG 3 4 = true := by decide +kernel

theorem S61_proper_failG : ∀ zs ∈ S61_xsM.sublists, zs ≠ S61_xsM → unorientedCov S61_pairsG zs = false := by decide +kernel

theorem S61_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 S61_goalM s S61_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S61_rootChecked s hmin (by omega)
  unfold S61_RootG at hr
  rw [scr_no S61_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S61_cutHit_sound hcut (S61_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S61_SD_eq (by decide +kernel) S61_ori_ok S61_cutHitH_sound S61_checked s hs _ hf.1 (Run.perm hf.2 (S61_ori_ok h))

theorem S61_noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S61_xsM ∧ ws.Perm zs := by
    refine ⟨S61_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S61_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S61_xsM
  · subst heq; exact S61_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S61_pairsG (by decide +kernel) hrun'
    have hbad := S61_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S61_noCircuit

def isoMv_39 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000ff00, 65, 73)] (by decide +kernel) (by decide +kernel) low_39

def isoMv_55 : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def S62_pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (10, 74), (12, 44), (14, 46), (14, 78), (34, 38), (36, 38), (36, 44), (40, 44), (42, 46), (42, 106), (66, 70), (66, 74), (68, 70), (72, 74), (76, 78), (76, 108), (98, 102), (98, 106), (100, 102), (100, 108), (104, 106), (104, 108)]
def S62_r1sG : List Nat := [6, 6, 10, 12, 14, 14, 34, 36, 36, 40, 42, 42, 66, 66, 68, 72, 76, 76, 98, 98, 100, 100, 104, 104]
def S62_r2sG : List Nat := [38, 70, 74, 44, 46, 78, 38, 38, 44, 44, 46, 106, 70, 74, 70, 74, 78, 108, 102, 106, 102, 108, 106, 108]
def S62_mpG : Nat := 0xffffff
def S62_pool6G : List Nat := []
def S62_xsM : List Nat := roots_62.map (· &&& dom_62)
def S62_goalM : Nat := goal_62 &&& dom_62
def S62_NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def S62_HT : Nat → Nat → Nat
  | 4, 0 => 0xf4e039d67599a686
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def S62_dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444440000000055555555000000005555000055550000550055005500550050505050505050504444444444444444
  | _, _ => 0
def S62_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x23442b4455
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def S62_stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def S62_wireAt (i : Nat) : Nat := sprW (fld (S62_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S62_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S62_wireAt (fld ids 3 0) :: S62_stateWires n (ids >>> 3)
def S62_S (s j : Nat) : List Nat :=
  let packed := fld (S62_stateB s (j / 256) (j / 16 % 16)) (S62_stateW s) (j % 16)
  S62_stateWires (packed &&& 15) (packed >>> 4)

def S62_wireSAt (i : Nat) : Nat := if i < 6 then S62_wireAt i else 0
def S62_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S62_wireSAt i; (w, projBit S62_r1sG w, projBit S62_r2sG w)
theorem S62_wireDAt_eq (i : Nat) :
    S62_wireDAt i = (let w := if i < 6 then S62_wireAt i else 0; (w, projBit S62_r1sG w, projBit S62_r2sG w)) := rfl
def S62_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S62_wireDAt (fld ids 3 0) :: S62_stateWiresD n (ids >>> 3)
def S62_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S62_wireSAt (fld ids 3 0) :: S62_stateWiresS n (ids >>> 3)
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
def S62_idxH (s h : Nat) : Nat := bsr (S62_htAt s) h 3 0 (S62_NN s)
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

def S62_symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem S62_symsG_ok : S62_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms S62_goalM == S62_goalM)) = true := by decide +kernel
def S62_ori (zs : List Nat) : List Nat := pickMin 0 zs S62_symsG zs (hk 0 zs)
theorem S62_ori_ok {u ys} (h : RunD dom_62 S62_goalM u ys) : RunD dom_62 S62_goalM u (S62_ori ys) :=
  pickMin_runD 0 ys h S62_symsG ys (hk 0 ys) S62_symsG_ok h

def S62_Z (s : Nat) := bar dom_62 S62_goalM S62_pairsG S62_r1sG S62_r2sG S62_mpG S62_SD S62_SS S62_NN S62_htAt S62_idxH S62_ori 0 S62_pool6G S62_cutHitH s
private theorem S62_z0 : ∀ i, 0 ≤ i → i < 0 → S62_Z 0 i = true := by omega
private theorem S62_z1 : ∀ i, 0 ≤ i → i < 0 → S62_Z 1 i = true := by omega
private theorem S62_z2 : ∀ i, 0 ≤ i → i < 0 → S62_Z 2 i = true := by omega
private theorem S62_z3 : ∀ i, 0 ≤ i → i < 0 → S62_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S62_z4 : ∀ i, 0 ≤ i → i < 2 → S62_Z 4 i = true := span_ok (by decide +kernel : span (S62_Z 4) 2 0 = true)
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

def S63_pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (5, 69), (6, 7), (6, 38), (6, 70), (9, 11), (9, 41), (9, 73), (10, 11), (10, 74), (12, 44), (13, 15), (13, 45), (13, 77), (14, 15), (14, 46), (14, 78), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46), (42, 106), (65, 67), (65, 69), (65, 73), (66, 67), (66, 70), (66, 74), (68, 69), (68, 70), (72, 73), (72, 74), (76, 77), (76, 78), (76, 108), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (100, 108), (104, 105), (104, 106), (104, 108)]
def S63_r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 13, 13, 13, 14, 14, 14, 33, 33, 33, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 65, 65, 65, 66, 66, 66, 68, 68, 72, 72, 76, 76, 76, 97, 97, 97, 98, 98, 98, 100, 100, 100, 104, 104, 104]
def S63_r2sG : List Nat := [3, 3, 7, 37, 69, 7, 38, 70, 11, 41, 73, 11, 74, 44, 15, 45, 77, 15, 46, 78, 35, 37, 41, 35, 38, 37, 38, 44, 41, 44, 43, 46, 106, 67, 69, 73, 67, 70, 74, 69, 70, 73, 74, 77, 78, 108, 99, 101, 105, 99, 102, 106, 101, 102, 108, 105, 106, 108]
def S63_mpG : Nat := 0x3ffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 5 => 85
  | 6 => 347
  | 7 => 323
  | 8 => 28
  | 9 => 1
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | 5, 0 => 0xc49116eac18fb430bdb8b5dbbcee5f0fbc27d15cb9613cb9b7e2fd1eb17c8d1fa9ae7bbda9026d3ba857b296a7ca2508a17d767e9fe373809d18cf5193026ef891f21a6190b4c6ab908f72a18cf7bad78a9f9ee0853c170b84e7484c84a2c2927ffdc4327bcb0564785801c76f12035b6dd4287f6d9959d2672e9d5359ff27e559f6e020559136575373ce3552027ae051f61c514e78350d4d5f6e2c4bd31cfa4af71177493917a745831fc442938c7b3f37dcfd37df31b63272940f31d24fdb2baa422829f311f827e27fb8235966d8208319b41cb9cbb71b42c5ff1a54c3dd189b7ce3183004ac15ced1af0e1cb96d05580120027d398500c500830008e7e3
  | 5, 1 => 0xf6adbf17f2a8cae9eeefe77beee7d4f6edf107aeeb5dc986e97dad76e6869cbee4d54847e47e52a9dea697ffddcedaa4ddb0a983dae99901d9e3aab1d7392ad5d508bd62c9d9eb2fc9753074c71d961cc6303f80
  | 6, 0 => 0x35f52bdc35bf7231359b9d33350c646034ff19f133c0eaf733a130a333622b53318479d73156a48630d88b523052084c2f6b2cd02eada81f2e9497262da9e5892d93eacb2cdcc5642ae9931729195840286991d4279080862767f71d26ed2239269494212438d199236964d1223b8d3d21a5235b1f56febe1f56d2a01f0213171ef7c63e1e6eae1b1df21df21d82ee691c707dac1c5ab7901c1ff23a1b85c8341a1b8bba19ac16e7195422291524b934148fd50c12fb33dd12eb51db102905bb0e1f36c40d1d529e0b2a1b7b054f5fa304b53d6303d48aec03575415033480930287c42f0232bd2a01fb881901c3e7630158fb1601401e4100abbdc40058fce4
  | 6, 1 => 0x60d6dfb960722b10606507925fef7c745ec4a3115d2943e05ccaffee5c3355645b7ccce25b2ea9d55a863a0159944a9f5967d2c65802081057e3760b56af044256aa2c2856a3bebb54bbe822540f8eb253b1b0f5527b24c3523dbcba5234163151f9078c519f880f50713c97505948c8502debc04f5a5d574de213514dc1dd344bf13d6b4b7665af4a2a991349d1b39748cc5c2347c500e646faa63546a163074646d00a459cbce744ea375e3f8555103f3bab043f1d5a2d3ef0f41a3e9d046d3e7e0cf23de5b0b93cfdef483c9226ab3c50bdaa3be8051c3bb8587f3b256c7d398c0cca392b5da3388d766838061c8b36eb9d2736b1472f3623692d3606beb4
  | 6, 2 => 0x9545beb09496cf8a94728ec691d6e9cf918197fc8fb8708e8e8880568d9182028b2895688aa3e24389f8c669884fc62a878a3a6787084eec86908ac685eaacae85e682e985025c0b848cf12884173c4e82d9978382ba3772812f0301812bfee38045d6997f17e54b7edc7b667e8c11557db9fbfd7cf2ab2c7be319937a791dab792d092478d3a2bb78bad86e785684de775cef20755d7bce74c8fc9872a6c883714a882471435de170cfd427709d4db76f9b05916f91448b6eb810676d1c59076d0934b26ca4af856bbe6fb96b4c3f036a46039969a3331168872e8267b7ef9766835f6966820bf965d790aa64eb60d1641a792063ec71966338154563016bd5
  | 6, 3 => 0xc4008b8fc3eee7b3c39640b3c30861c5c2695b17bfd845e9bfc0f8afbfa434b6bea5ae9abe59d4fcbdf92c5cbcfbebaebbf54489bbc43027ba86e5ffba6de035ba03c5cab9e450afb99b871cb9259389b8498fbfb83049e6b5724107b524460ab5119d0eb4f0f0ddb48c5e83b42adcd3b39c3338b31b282fb305be6fb2ff7016b2ea834fb2952e55b12be8bbb1269eb9b1134602b03151bfacf953c3ac684509ac1ab2cfa99d6ce3a8b24d26a5e08fbaa5c2b9dda3eb60169ffeb9a29fcdc43f9ef5b3409eba17989dff8c239d7b0b559d3f8d9f9b8d5f559b5558df9a7099869a519c959975ce8d993df39a99375e4998a0514997c66ab595fd68ef95f8f5c2
  | 6, 4 => 0xf0f72116f037922aefcd9ffaeee2ad63ee54c045ee441d87ed671130ec542914ec427309eb72a822e9938c6ee93a7c29e8f88384e84e90d5e7c1669ee6a0abc8e6661ab1e4d31505e48e7313e2fceb98e24cca69e14b1489df6889a1df67b9b0df00d57cdee3700add102480dbefe56bdbb23b32db872f29da718acbd8b3e401d89a0fdbd7d86c73d793a466d6357959d5bc5864d51a4ddcd50cef41d3a7bd5ed1bb412cd1b7e2bfd0f9fb97d0232dfdcf5ebd0bcea5b18dce4c1e4fce0468d0cd58708bcc81b9f5cc5c103ecc43ab09cb3b73b2ca8a3f6dca6a8519ca69d308c9cbc335c8e0a378c8d66f8cc8d5ee79c795ec60c5d02579c5182906c4284887
  | 6, 5 => 0xff995511fe3b6bc3fe305462fdf29485fd067bb2fb3d1492fb1d799efabbede6faa23547fa896ad7fa5cb566f99093bbf913ef97f89f147af734d133f5bd2a40f5b2e8e0f45f40f2f3aff01af3832c28f2f9d224f298f035f284be26f25268d3f22abba6f1b5a1e9f18d2de4
  | 7, 0 => 0x3736f9a6370a61c936b1472f34a0028b344858b533a458d031c3be3031b9b356315f9d6e3080a62b3008e6782f8b3da02f21d4522e43133b2d88960c2c92a790270eafea26f8b4e32697e8a625f33ecb25a06037250a8f2924a0efe62496e50c242388ec21e00d6a213d0eb420ea1eee1ff5a8cf1f5a6e161d5650581cb3daa01bdbf9a21ba4410a1b8d09c81b083b931a4657bc19b5836f175a0a351748008b1700baa216e06d6c165624241623d19913b4b59c135336fc0ff69c160f8e18210cadaf8f0c5d9d770c4d54b20a31d4fa0994895208a0a0b6083ef50907185a9806b439d6051e66cb05052e5e03fb30e203c6096902d3cdcc0210c75b01be8721
  | 7, 1 => 0x66b80b8e65081690645c490663e2df9762da60b362d8cb9862b949e861beef945f6d6c005e4ca7005e0732795d9938845d8be2c85c8c93235c40c8025b2ea9d55ae8a90959de1cab589d98e7583052a457e5484657b4c290574581d05656d94253588211530d77b351ff4f2451889df950766a3a4fbf57694fb5f2c14fabe7e74f1df9b84ca9df194b9e99a74a9106df4a4629254a18f75c4a0f365649331d91492308e0491947da48c0ecdb485a087248294e40479a41cc46abf7964690c1e24634c6604215bd7d3e7addf63d226d743cd2ee573b0eb7703aab64563a53c35839f5e36b39d1b93a39b575da3951551839377bff37a735ab3788608737556c27
  | 7, 2 => 0x97724255972737f796d678d894c77cc7946c2b29939fb9a1936993799353cc43926f6f84920b2eab906b3c488fb859eb8f52f4678e5fe9698e5d05eb8e3c128f8e2b6c4e8e0535538d693f878c99db018a19770188b153de87a195fe8758e35c87486f78869d0c928643acb085a2b23e84daec948365f295825c72ab7f46fa5b7ec354807ea564857e8bc68e7dedb8257d656b327d51efda7d0298687b8b6d157a6abb017897bba5776d4a3d75fb925b7436d5ab73b6edf472be1e7772ad2b97718813607168f8447154bb1571387e7a7065f8156dfdab8e6d06cb8a6cca85bd6bd497416a4bcee669af616d69965bb66851781f6826258e6774471566d0083c
  | 7, 3 => 0xc7d59901c7adb1d4c732c35fc5c33eadc5476c58c406b2bec0eb6e1abf6e874ebe4b1d39be41125fbb7abd19b90d3a35b88d3ea8b6e3e474b41fa4ceb35d1922b2c1bb80b2565e3eb0f874f0b0aae7f5b0028674afdea4aeafc3644faf6e9e0eaeecf633aeb8934bae6a6c65adaf1361ad8f0ce5ad7123f4ad1638edaa90b5b4a96eb818a964ad3ea810cecaa8097be5a806c3f0a7de80e0a7b0b167a78f9a9ca7870ed9a666ca06a6403555a5127799a5086cbfa4e85830a4e7c4d3a3f94722a2d6cd4a9f69f52c9ea8cd5b9e0c0bde9d588f2f9d4e84559cdab4169c7dfb1f9c1bd2849c001ead9bf613d39bce82d49b0db4ad9a9053da9a7099869943fbbc
  | 7, 4 => 0xfc988953fc097938fb13c062fb0a6be0f9f58c4ef9c1467df84dbdc2f625d425f51dbbbbf4d8d728f408d5b8f3a74a00f2bef95df1da7ff7f1a046c3f18f7599f132a566f0d84188f0c6f6c7efc9b1d7ef0dc6d7ee4d03aced2193a8eca043f3ebef2634ea361d2ee8c8270be831896de62620b1e61c15d7e51224f2e4e1993be3b89dcde1f8e74fe196beb4dffc7207dcfe1ad6dcb31078db55272ada30ac85d91aa5d1d885eb6dd8735b93d856cff9d72ffdb8d6186889d51a4ddcd4bb51d0d3ebc1ead3e6491ed37445c4d2e60cf7d28dd89cd27a8b24d17ee560d145e89dd0ab2c9bd09ce78fd006b3c6cf9f697ecf8f816bcd1c9ce0ccf9cc15ccdd20b9
  | 7, 5 => 0xfeb0f725fdfbfd39fde9c511
  | 8, 0 => 0xee17d85bebaa5577c63cd4e3b1606fc2b0028674ad042f43acb924e5a54a46d9a3f1d6579ce335268425b93b825c72ab8166842f7ef30aa07974cc85796ac1ab6f7009996bd4974164cd913457a7aa6b4ec968ed459ad36639b575da36d61ca92c92a79027bad6fd1a971b4c0bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0101ffff0101ff00ff00ff00ff00ffffffff00000000ffff0000ffff0000ff01ff01ff01ff01f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0011ffff0011f0f1f0f1f0f1f0f1ffeeffee00000000f0e0f0e0f0e0f0e0eeeeeeee00000000fefefefe00000000fefe0000fefe0000ffffffff01010101
  | 0, 2 => 0xffffffff00001111ff00ff11ff00ff11f0f0f1f1f0f0f1f1ffffeeee00000000ff00ee00ff00ee00f0f0e0e0f0f0e0e0ffee0000ffee0000ffffffff00110011
  | 0, 3 => 0xfffa0000fffa0000ccc8ccc8ccc8ccc8fff0fff000000000fff00000fff00000fafafafafafafafaaaa0aaa0aaa0aaa0fff0fff0fff0fff0fac8fac8fac8fac8
  | 0, 4 => 0xcccccccccdcdcdcdffff0000fafa0000ff00ff00fa00fa00ccccccccc8c8c8c8fffafffa00000000ffffffff00050005ffff0005ffff0005cccdcccdcccdcccd
  | 0, 5 => 0xffff050fffff050ffaf0faf0faf0faf0ffaaffaaffaaffaaaa55aa55aa55aa55fca8fca8fca8fca8aa00aa00aa00aa00ffff0000ffff0505ff00ff00ff05ff05
  | 0, 6 => 0xcccccccccccc8888ff00ff00ff000000f0f0f0f0f0f00000aaaaaaaaaaaa0000ffffffffffff0000ffffaaaaf0f0a0a0ffffaaaaffffaaaaaaaa5555aaaa5555
  | 0, 7 => 0xa8a8a8a8a8a8a8a8ffffffffaaaaaaaaffffccccaaaa8888ff00ff00ff00ff55f0f0f0f0f0f0f5f5ccccccccccccddddff00ff00ff00aa00f0f0f0f0f0f0a0a0
  | 0, 8 => 0xfc00fc00fc00fc00ffffffff00030003ffff0003ffff0003aaabaaabaaabaaabfffcfffc00000000fffc0000fffc0000aaa8aaa8aaa8aaa8fe00fe00fe00fe00
  | 0, 9 => 0xf0f0f0f0f0f0f3f3aaaaaaaaaaaabbbbff00ff00ff00cc00f0f0f0f0f0f0c0c0aaaaaaaaaaaa8888ffffccccffffccccffffccccf0f0c0c0ffccffccffccffcc
  | 0, 10 => 0xff00ff00ff00fffff0f0f0f0f0f0f0ffff00ff00ff00ff0fffff0000ffff000fffffffff0000000fffffffff000f000fffff000fffff000fff00ff00ff00ff33
  | 0, 11 => 0x33333333333333330f0f0f0f0f0f0f0f000055550000555500550055005500550000ffff0000ffff555555555555555500ff00ff00ff00fff0f0f0f0f0f0ffff
  | 0, 12 => 0x5550555055505550555544445555444455445544554455445454545454545454fafa0000fafa0000ffffff00ffffff00ff000000ff00000000000000ffffffff
  | 0, 13 => 0x1111111111111111ffffffff11111111ffff1111ffff1111ff11ff11ff11ff11f1f1f1f1f1f1f1f1eeeeeeeeeeeeeeee55555555555500005555555550505050
  | 0, 14 => 0xffffffeeffffffee0011001100110011ffeeffeeffeeffeefffffffffefefefefffffefefffffefefefefefefefefefefffefffefffefffe0101010101010101
  | 0, 15 => 0xeee0eee0eee0eee00000000011111111eeee0000eeee0000ffffffffffffeeee0000111100001111ffffeeeeffffeeeeee00ee00ee00ee00ffffffffffeeffee
  | 1, 0 => 0xfcfcfcfcfcfcfcfc00000000eeeeeeeeeeeeeeeeeeee00000000eeee0000eeeeffeeeeeeffeeeeeeffccccccffcccccc00ee00ee00ee00eeeeeeeeeee0e0e0e0
  | 1, 1 => 0xffff0505ffff0505ff05ff05ff05ff05cdcdcdcdcdcdcdcdfa00fa00fa00fa00ffffffffccccccccfafac8c8fafac8c8fffafffafffafffafffcfffcfffcfffc
  | 1, 2 => 0xfffffffffafafafafffffffffffffafa0000050500000505fffffffffffafffafffffffafffffffa0005000500050005ffffffff050505050505050505050505
  | 1, 3 => 0xccddccddccddccddffaaffaaf0a0f0a0ffaacc88ffaacc88aa88aa88aa88aa88fafafafafafa00000000fafa0000fafa00fa00fa00fa00fa0000000005050505
  | 1, 4 => 0x1133113311331133ffaaffaaffaa00000000000000550055ffffffffffffffaa0000005500000055ffffffff00550055ffff0055ffff0055f0f5f0f5f0f5f0f5
  | 1, 5 => 0xffffffffffffccccaaaa8888aaaa8888ffccaa88ffccaa88fcfca8a8fcfca8a8ffffffffffffaaaaaaaa0000aaaa0000050f050f050f050ffefcfefcfefcfefc
  | 1, 6 => 0x11113333111133330000000000005555ffffffff00005555ff00ff55ff00ff55f0f0f5f5f0f0f5f5ccccddddccccddddfffffffff0f0f0f0fff0aaa0fff0aaa0
  | 1, 7 => 0xffff0000aaaa00000000ffff0000aaaafff0fff0aaa0aaa0ffccffccaa88aa88fcfcfcfca8a8a8a8000000005555ffffffffffffaaaa0000ffffffffeeeecccc
  | 1, 8 => 0xffff0303ffff0303ff03ff03ff03ff03ababababababababffa8ffa8ffa8ffa8ffff0000ffff5555ff00ff00ff55ff55f0f0f0f0f5f5f5f5ccccccccdddddddd
  | 1, 9 => 0xfc00fc00fc00fc0000000003030303fffffffffffffcfc0000030300000303fffffffffffcfffcfffffffcfffffffc0003000300030003ffffffff03030303
  | 1, 10 => 0x3300000033ffffffff00330033ffff0033ffff0033f0f3f0f3f0f3f0f3aabbaabbaabbaabbffccffccf0c0f0c0faf8faf8faf8faf8fcfcfcfcfcfc0000
  | 1, 11 => 0xff00ff33ff00ff33f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbfff0ccc0fff0ccc0ffffffffaaaa8888ffccffccffcc00000000000000330033ffffffffffffffcc
  | 1, 12 => 0xfffffffffffffff00000000f0000000f000f000f000f000fcccfcccfcccfcccfaaafaaafaaafaaaf0f0f0f0f0f0f00000000000000003333ffffffff00003333
  | 1, 13 => 0xfff0fff0fff0fff0fff000000000fff00000fff000000000000f000fffff0000fff00000fffffffffff0fff0fffffff0fffffff0fffffff000000000
  | 1, 14 => 0xffff0000ffff0f0fff00ff00ff0fff0fcccccccccfcfcfcfaaaaaaaaafafafafaaaaaaaaa0a0a0a00000000000000f0ffffffffffffff0f0ff00ff00ff00f000
  | 1, 15 => 0xaaaaaaaaaaaaffff000000000000ffff0033333300333333005555550055555500000000000000ffffffffffffffff00f0f0f0f0f0f0f00000ff00ff00ff0000
  | 2, 0 => 0xffffffaaffffffaafffffafafffffafaffffffffeeeeeeeeffffffffff00ff00fffff0f0fffff0f055550000555500005500550055005500ccccccccccccffff
  | 2, 1 => 0x33003300330033fffffffffcfcfcfcfffffcfcfffffcfc03030303030303030000000055555555eeeecccceeeecccceecceecceecceeccffffffffffaaffaa
  | 2, 2 => 0xaaaa0000aaaaffaaaaaaffaaaaaa00aa00aa00aa00aa000000000f0f0f0f0000333300003333ffffffffffccffccffffffccffffffcc
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20340c0c0080180a311b00802346028705a020086980a290300802006288740c02008018000502008022c50e8705a020080180a042800802006219080c020080180a040300874006290700c020080180a450300802006028c40c35008d180a04030e06e006028100c0e0080187c041b0d402006
  | 5, 0, 1 => 0x40100c020080180a0403008024e6028105602008a9808430300802416028100c3b0080180a041c8e0020060e8700c1b008018663d030080200603024040b0080187c04030d402346029286c350080180a04030d4024b6028108002008fd82e0403008020060281032180080180a040984802006
  | 5, 0, 2 => 0x28102c0200801822060102c02006028108e020090580a041400802006020740c020090580a040305402006199240c020080180a420300802416028980c02120018a451030080200602810ae350080180a0703008020061f0106c02008d181a110300802006028106c020092d80a1c0306c021a6
  | 5, 0, 3 => 0x20745a020086980a5403008020061187c0c020080180a210300802006028c46c350080180a042a808020060283c0c0200801844040300802006298100c020080180a042b96002006028100c560080183a1c24008020060a0100c120080180c0a0480802006028100c0200911866320300802006
  | 5, 0, 4 => 0x28104a021200180a040300840006080100c020080180a041b16002006028109a020092d80a310300802306028109a4c008018000503008023050281078020080180a041c8086e006028bc0c2e0080180a0416808022c6028100c021380180a040313c020060281006020080180a2f0300802006
  | 5, 0, 5 => 0x81d0306c021a60287c0c020f00188c040300802006028100c4c0092d80a1c0300802416
  | 6, 0, 0 => 0x28111c060100400e05020180401002e9d2e0502018042400381408d2030080200700014c46101000bec05020640c1b00869c00053118404012d301408193a80802007000100c022d17cc0c0502018048500801c0889118180401003814088303008020074b81408250100400e05650100c0200801c0a890318c0401003814c46101004005a7
  | 6, 0, 1 => 0x28106c020080068e33028106c3500801c66b125018040100381408c203008020073d0100c020580400e3e028980c0200801d16b9020180401003814080601005fe0073701408060100400e0502019a80200801c0a8f0306c0401003811104303008020074581462060100554e0502018040100325c087506818040100381408060100400707
  | 6, 0, 2 => 0x140c020080134c05020180401002a5c0a040300802003238140c72318080200702864382d0100400e0003004005e2d98180a040300802005bbabc0a0426808020070281112480100400e04448740c0200801c660502018b001003be80a04033e402007370100c0200800dee33028c46c0200801c0a044f01804010038f80a063180802007
  | 6, 0, 3 => 0x140802008a8b8c05020180401003edc00052881804010030100c720102c02007000140c002f978b6c00028105a01151798000503004b45e2db015ee040300802007000140c0200801dacaf028100c4c00801c0a044481804010d3814080660808020075101408060100400e05020180401003f1c0a51020180401003814a2190300802007
  | 6, 0, 4 => 0x28100c0200801cce05020185c01002a5c00040300802004330140806013d4020074581438060100400e05022f40c0200801c0a04388180401003ae408060100400ba70000802002c96cc0c05508100c0200801c0a04030098001003abc0a0403008024b70281112060107800e0502018040100175c0a040300802005f3810ea060102c02007
  | 6, 0, 5 => 0x151e060100400c050237c0c0200801ca40403008020072b8151e06010040090702810902d0100538e05441080c0200801c000501000be592db0140c63010040090700014083600800bcc0002808025a2c96d80a8f0201804010038cc7c310300802007028100c028000400e0502019a00200801c0a6d0201804010038cc7c04030d402007
  | 6, 0, 6 => 0x281160060100400e05020190e2e00801c0a045e0180401003815aa0403008020070281110470100400e05022245a02008a9d700502018040100381438060100400e572901408060100400e040c874900200801dd40575818040100381408064d808020075581408061a80400eab028100c021b801c0a04030080200333811101d0300802007
  | 6, 0, 7 => 0x20740c020080034e05021200cd100801c0a0453018040100381408060100400e17028105a870100454e0518818040155175c0a043a81818010038000a0601005545d674ba008060100400e000281004012d16580a190e0183601003815860403008020074881408060100400e05031c8120200801c0a0403009000100381408065400802007
  | 6, 0, 8 => 0x2810322d0d80400e050318c046a00801c000403004b45e3030000c630100400606028100cbb0100400e05020180401002d9c66051881804011a38140806540b8020076681408060100400e05020190e1b008fdc0a04030091a010038147a040300802007028100c0200bd000e05020190e0200905c663e020d804010038140806012c802007
  | 6, 0, 9 => 0x1408062d17cbcc96028100c0200801c00050318c04002fb00008060100400ef6000140c6301004b4c05021010e0200801d5605020d8040100381408dc0300802007028106c870100400e0002810ae020080180a0403008020049381408060100400d97029e862060100554eab028c40c0200aa9c00050200802007c300008060017cbc606
  | 6, 0, 10 => 0x2810321b4600400eaf028100c3500801c0a043a81804014e38cc0a4a030d402007029e808130100400e00020180401002e99c005020180401003814088803008024175c2e408060100400e0002008005f2c98180a041286c040100381408400d808020070001004012d164c0ce9020740c0200801c0a043a8b4040115381408360d80802007
  | 6, 0, 11 => 0x28100c02008014ae33588c40c0200801dce05020180401003a5c0a040300802f3702810e4400100400e00370100c02008019e205020d80401003814ee0403008020070001408022d17cb2c050201804010029dc0806390280401003814080601005ba00702a2438060100400e05023110e0200801c0a046d0180401003abc0a310300802007
  | 6, 0, 12 => 0x28100c023f80400e053a8440c0200801c0a49020180401003814e6040300802007028100c0200801d8e0503024046a00801d5605020e404010038000a0601004b45b6028100c0200800ceef102811e00200801c0a040300802003f381494310300802ae74b8140c630100400e05020640c0200905c0a04360180401003a5c0a260300802007
  | 6, 0, 13 => 0x2811128c0100400e190e8700c0200801c0a047b01804010038cd2e04030080200702a2038060100400e0002804005e2c96d80a890f81804010038cc7c040300802347028c808060100400eaf028106c0200801c6605250d804010038f80a1c03008020071981408060100496e05022740c0200801c0a040322804010038140c870d98c02007
  | 6, 0, 14 => 0x28100c0200b4c00e0502018040100211c08060102cfa010038000a04031600200619ac408360100400e0528818040100395d16050318c040100381408570100400fe7029e80c023e80400e050c870900200801c0a04032cc04010038000a041b0d402006370100c023500400e050201804e400801c0a0403008020051bb580a040300802007
  | 6, 0, 15 => 0x28100c0200801e4eab028100c3800801c0a04440b4040100381408066f0080200700014080617000bec053d0100c1200801dd4050e0180401003948081903008020073a01408060100400e0003008005f2d981956050201804011a38000c0200968b6606028100c020080102ed8028100c0200801c001d0e01804010030cc0a7a0300802007
  | 6, 1, 0 => 0x6d92808060100400e0502018300200801c0a04030d402007f381408060100400657028100c0200800ece00028105a021517d8000503008b45f2db00062060100554606578f808060100400e331f1280c0200801c0a042b8180401003814080601004006870014808060100400c05250100c020092dc08190e8b40401003814380601004001a7
  | 6, 1, 1 => 0x2810ea023c80400e00028c40c025517d80a0403008020034b814088203008d4007028100cac0100400e0502018040100171c0a0420008d40100381432060d98c02007028100c0200800f6e05020645a0200869c0a041b008d401003b2c0a04030080200702811dc060100400e053d0100c0200ab9c0a045a018040100381408065000802007
  | 6, 1, 2 => 0x28115a060100400e94028100c0200801c0a0424018040120b815260403008020075201408060100400e0508818046a00801c00b90201804002fb1f00a0403008020070281026023500400e05020180401003f5c0005020d804002fb3200a04030080200700014083601004b4c3302810ae0200801d5605250180401003814083601004005a7
  | 6, 1, 3 => 0x28106c0200801fce0502018049f00801c0a04031c804011fb8103a060100400e57028100c0200b8c00e05020b4040115171c0a0403008020067b814080601004009975a81408060100400e05638100c0200801c0a04031ac04010039e00a040300802007198f97e060100400e0002004005e2c981800050201802007130100c0205804006f7
  | 6, 1, 4 => 0x281032480d80400e050201804010035dc0a6230808d401003810321d0306c020070001408002f978b2c05022200c1b00801c000502004b45e2cb01408062c00802007028700c023500400e05023180c0200801c0a04030ac04010039e8280403008020070001408060080152c000e01804010018180a040300802c500381408060100400cc7
  | 6, 1, 5 => 0x28700c020017d800050e01804012d301408060100400957028100c02008019ce0502018b001003f9c0a1c0300802002d3be80a04030d4020071981462061a80400e0502018040100261d56055f818040100381408061a80400347
  | 7, 0, 0 => 0x29286204030080200802c34080643808020080001408190306c02007028100c02351f4020084581408060100400aa8004100a0403004005e75781494040300802008028105a060d808020080281112060d808020080001408060142402007000000a0600800bc5b60001408060100400e570292808190300802008000f80a0401004005971f01408bf03008020080292808060100401128
  | 7, 0, 1 => 0x1f01408064380802008000cc0a0403008005f700014620403004005e702810ea2d0300802008000cc0a0403008025a745814080601004005a8000cc0a041b0080200719814080601004005a8000000a0200800b25b600014080601004010b784014082d0300802008000140c1b3180802007000149431030080200700014080601004006f71f014082d0300802008198140806011a802008
  | 7, 0, 2 => 0x2811100643808020080001408481680802007000140c0200800b7167028100c72438080200800014080601428020071f01408060d8080200800014081901004005970001606040100400597000145a0601004005b702c18620403008020080001408820300802007000160c040300802007028100c1b4600802008558f80a04030080200800014080600800bc5970022c0a0403008025a7
  | 7, 0, 3 => 0x28100c0235004006f8588149404030080200800014080601004005d702810900601004010f8840f80a040300802008820140806438080200802810322d030080200802c0c082d030080200802811121903008020081981408480300802008000140c8701004005b71981408060100400fe8028100c720d8080200800128080601004006070001462040100400597000000a040100400596
  | 7, 0, 4 => 0x14080600800b45e7000f80a0601004005b700014080635004005e700000080600800bc6068201408060d808020081f014080601004005b8028c4082d030080200800014940403008025a70022c7c040300802007002e40a04030080200700014082d03008020070001408890300802007000140c1b01004005b7028c4080601004005d8000cc7c04030080200702928080601004005a8
  | 7, 0, 5 => 0x80200800b2606028100c1b0100400908029880806011a802008000000a0403000be5e60018808060100400607029e8620403008020085581462040300802008000000a0403004b45e600014f4040300802007002ac0a040300802007000000a063180802006028100c870100400598000161a040300802007870140806438080200802c1c082d0300802008028c408064380802008
  | 7, 0, 6 => 0x281110190300802008004100a0601004005b71f0146204030080200800014080200800b4597002c40a04010040059700014c40403008005f7000162004030080200700014c40403008025a702988080601004005a858814c40403008020080001408060100401137028100c1b01004005980001408023500400597028c408060d808020081f014081903008020081f01606040300802008
  | 7, 0, 7 => 0x140819240080200758814082d030080200800010321d030080200700014320601004005b70001408880300802007003c40a0403008020070001408750300802007000140806390080200700014084803004005e77d0cc0a040300802008004200a040300802007028105a06011a8020081981408060100400348000000a0401000be596000105a060100400607000000a0401004b4596
  | 7, 0, 8 => 0x3a80a0403008020070001408480100400597000100c1b0100400607028100c8701004005a8820146204030080200802810320601004001a8029e80806011a80200800014620601004005b7000000a0601004005b65881408060100400f3800014082d03008005f7750140819030080200800014082d03008025a7000100c870100400607820160604030080200800014080601000545f7
  | 7, 0, 9 => 0x1408060d808005f700014080601004b501702810902d0300802008002bc0a0403008020070001408060d808025a75881408060100401138000cc0a4a03008020071f0140806011a802008028c408190300802008000100c023502c020070001408060100401127198149404030080200800014080643808025a7004440a040300802007028100c02351e402008028100c1b011a802008
  | 7, 0, 10 => 0x78ac40a040300802008028100c872380802008028105a0601004005c8000cd6204030080200702ba408190300802008028100c0235004005b8000f80a0403008005f7000100c0200800b66070022c0a0403004005e702810ea06011a802008000f80a0403008025a7028100c72011a802008000cc0a0403004005e7004380a04030080200700014620403008020070001408060100400907
  | 7, 0, 11 => 0x140c0200800b45b7002c40a0601004005b7000cc0a04010040059700014080601000be5b745814c40403008020080281090060d8080200800014080601004b45b7820140806011a802008000000a04030b80200600015d2040300802007028100c0200800b45b8000140c0235004005b702c1c62040300802008000000c0200800b6606000160e0403008020070292808060100400ae8
  | 7, 0, 12 => 0x28100c61011a802008004100a0403008005f74b81408060d80802008004100a0403008025a7028103206011a80200802c0c0806011a802008752c40a0403008020081f0140848030080200802c400848030080200800010320601004006070040c08060100400607000000a0601000be5b682014080601004005a8000000a0416808022a6000000a0601004b45b60022c0a040100400597
  | 7, 0, 13 => 0x14081903008005f700016060403008005f700014081903008025a7028100c02350040059800016060403008025a7000000a310300802aa6028111048030080200802810ea4803008020084b8f80a04030080200845814082d0300802008028c40806011a80200802810320601004005a802c0c080601004005a800014940403004005e7000c40806010040060719814082d0300802008
  | 7, 0, 14 => 0x14080601004b459700014620403008005f700014620403008025a700014900601004005b7000000a0403008025a61981408064380802008028100c0200800b4598000017204030080200600014080630808005f7872c40a040300802008028100c8701004010c8588146204030080200800014080630808025a7828f80a040300802008000000a041b00802006028100c6101004005a8
  | 7, 0, 15 => 0x100c02350040060700014321c0300802007028c408480300802008000000a0400800bc5960001408060100400fe702928082d030080200800014c40403004005e7000100c020080154607028103248030080200802c0c084803008020084581408060d808020081981408060d808020088881408480300802008000149404010040059700014080601000be597558cc0a040300802008
  | 7, 1, 0 => 0x80601000be606000140806011a8025a7029e89404030080200800014082d03004005e700000080601004b460602c349404030080200845814080601004005b80025c0a040300802007028100c8701004003f8588140806011a80200800014080600800545e7000000a1c0300802006000100c0200800b4607788cc0a040300802008000140806170080200700014080601001545f7
  | 7, 1, 1 => 0x19814081903008020081f0149404030080200802c4094040300802008000000a0403008b45f600014080601000b45f7002c40a0403008005f7002c40a0403008025a700014081916808020070292808060d808020080022c0a0601004005b70001408064386c0200758814080601004005a8004140a040300802007000cc0a0601004005b700014080601004005c7000000a623080802006
  | 7, 1, 2 => 0x14080200800b3147000f80a0403004005e7000140887010040059700014080601004010f7458146204030080200802c1808060d808020081f014080601004010b81981462040300802008029880806438080200800014080601004010c70001090060100400607578cc0a0403008020084581408190300802008458160604030080200802810900601004009c800014082d0100400597
  | 7, 1, 3 => 0x4bac40a0403008020080281032060100400e58828140806011a802008028100c8701004002a800014081b01004005978201494040300802008000140915030080200700014940601004005b70298808060d8080200800014084803008025a7003e80a040300802007000cc0a310300802007000cc0a04030d40200702810900601004005a802811122d03008020085881408480300802008
  | 7, 1, 4 => 0x14080601004b50271f014c4040300802008028105a064380802008
  | 8, 0, 0 => 0x1408060100400c0502018c20200801c0a040c8180401003816060403008020078201408060100400e000281804010016d80a040300802002db8f80a040300802007028100c1b0100400e05020190e0200801c0a04168180401003814080601004002a700014080200800b2c05310100c0200801c00050201802002f301494040300802007
  | 8, 0, 1 => 0x4581408060100400e33028100c0200801c0a042401804010038000a0403008005f600014080601004b4c0502018040100169d62050201804010038140806011a802007000100c0200800c0c05020180401002a9c0a040300802002cb81462040300802007
  | 9, 0, 0 => 0xa040300802006
  | _, _, _ => 0
def S63_stateW : Nat → Nat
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

def S63_wireSAt (i : Nat) : Nat := if i < 279 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 279 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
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
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 10 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 4 => 10
  | 5 => 297
  | 6 => 1312
  | 7 => 940
  | 8 => 15
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 4, 0 => 0xf995b7a5e31f472adb37e4a4c2e294a3765297ed62579483253bf0171e19503810fffedf0a8dd89e
  | 5, 0 => 0x399263803753f63937056e11362bf3bb35ec72cf35b49378359b9d3333c9991633b32f29334817d232ee6dbe3290aa8c317a9229308db092308cc4f32e3c76862d4a95912d01e7752ca1b5952c70f8372c67ea272bbb37a72b4ce33d2b401c0d2a1befc82991b50a28327ca227ebd8c6270ba70025fa47702579d2d722d062c122b420b922860e15207e1fea1fe395351e93bde91e404add1d1e00001c0e61a71bf370e01b9bda5c1ad928a819cc012e18ffdc9d1600e42c1589817d116b1fdc102b8f890e8c01e90e3852850cbf07170c5477950c50083409a165ae0885308406bc837a0423f94003eabbab033c2d4603112fa1024f025e007404010074025f
  | 5, 1 => 0x72a0904271435de170fac3b070b5237270a9c3a76fa171026f8f6b816eeab90f6dbd06006c8222966c4e00b06c440b4769e848bf69a8256e698702746966988d67caf8316700b8a0647ec818640a556663ec3d96633a86db622ec3a660f5bb4560805ac5607f254e5de2888a5a5df6b259c9d830594b4f2c5915885a58d070ce564b3d9f5551aefc551a625d54c1651e54b3f8fb53d81d7f534bfb485276eada524dfaf2514036265138a0e350d2bea34ec5af014cb3a7cb4bf13d6b4bec1b184bdf84784ac25bcd4a21684a4921f52848c0ecdb47aaff3f47259db0465b34ea437bdd1e4312aa06430733a73ea57b503e6712063b7ee8953b3d27653b26aa71
  | 5, 2 => 0xa1e2853a9fb8225f9e9ae7b49d4be1759cb358a89c1310ca9b67bd7f9b2b6d299a9053da984edc8a98499c7f982a9be994a209e0943874f493bca34c9332f438926f6f849255763a915a4cc49130882e905350438fb8708e8ebc3d928eaaf6a98e892ca78e6a879e8d9466f98cf4aa318ccf4a2c8a954dec89efac44887b2815880e675287bdfd4187995c7a875cf3a58721748a859f2b7b8476a16383ab09978346bfc682a51fb98247a7f481ea01e781e9c1ff8166842f80fadc998063adb97fde06d77f2ca31a7eb09d8c7d56ec057c5f37de7bc407fe7a76c6fc79ffd6dc78d3ff54788395437849d7eb76880278762ca3cd74bcb7517470a19972ee7bea
  | 5, 3 => 0xd5b671fcd5b3a5e1d4ec416dd4bb51d0d320ab42d0096078cf9f697ecd39b18dcd274d5acbe82273cbd0c74acb693604c7eeb33fc795ec60c612a974c4e11c66c4a815cec4611217c3a9e567c2d3ffb5c264af44c23217ecc195c1dcc0e9349ebdf74bcdbdaf5f80bd7fff7dbd6751dfbd5d9f84bc1c6f3bbc163ef5bb1d12d2bac2f090b9259389b8be6951b77907e5b76b9297b6f8f03eb68341f4b6820c4ab5a339c6b4e6b477b3574e6ab15bc3efb1292c97b0c10db4b04ae222afe04949af6e9e0eaf0df62caf073894ae7731a1ae1f965dadac4705ad1638edac669aa5aba6b5aba808c69ca7de80e0a76c4513a45f4c25a36b1aaca2ecde4aa2addf48
  | 5, 4 => 0xfef9ab8efe1bd01efd79c7b0fc877e2efaaad256fa383b61fa1a91e5f899fa75f7d31e04f69f9da2f5cc60def4f743e6f40a7ca5f38817a9f34474c9f32b4f84f2fdf762f2a2f972f1834ccff1590028f12c5521f04612fff0019c36edacc1cdec92440ee71c02abe45a06d2e1950f83e0a854d3dff5ff5bdfcff593df47ca6cdb1e52ccdab7391ad981c54fd963036cd8f68877d87fddded691218ad60fc17ed5bc46aa
  | 6, 0 => 0xd02eaa60cf53c120cc850f10cb6939a0c7364380c09f44a0be7ca340bcf8b9a0bc642960bbdee7e0bbb69e40bb7c1130bb0573b0b97502a0b82bf600b7e6ea60a7ef83e0a7c3efd0a55bdcc09eee4d109dd85b90920678b0919abb3090ca853090295a908cd06b008c7eb6508bc3e4207ee845b07df1b580741a806069337630658b28d0644d8a005961f3a057ea83d056c7ab2054f1b7005052e5e04d4252204a6c5fe045d899303f60b6f03ead5ab03bedd530391081a037538f00327783a02e462f2028cc1c80271360f025fa8db023da29301d1085a012df3ec010fde8600f7b43e00cc83ea006d3b21005e672d005da8e10040b773003813a8000df286
  | 6, 1 => 0x19d36b0619c78d1919b583f019b26f561976d409196263ae1960d89f194ff85a19309b181886b293186eeb711858e3c4184783b517ad79131791934f177a241117739bee176ddc19175a0a351700baa216c8c5ea16b35c8e16a72f00168ccb491623d19915f3aea215ce2a521599292e1584d1dc157b9db11579431c15492c8414b07e851495c5541475ba321470774f13b4b59c137c76121312dc8e12fd842412cc64f912b75d4812b0247d128574b3126de687125cf3a71222522811976e2310ba776d105d5aca104a46841016afd60fe625c20fdd035d0f9698cf0f61f9b00ee621650e6559490e478ae10dccff2b0db3bcd40dad45fc0d29d5770d22c07c
  | 6, 2 => 0x28540f65281f4fcb281049c827d9491727c56bdc27bad6fd27ad6ceb274b5dc1270e7bea26f8b4e326ed651f264cd4a22624da0725527a4e2507637724e190be249cf25b248ba0ae24695dff238e6008237063c4231c57582319e8cc22ebd25c2247586c2229e3562227d0992216ddb921688bb321502b5f20fee7ff20ea1eee20844baa1fb88a761f7c51da1f6d1d2f1f55bd851f1dd3fa1ed5d86a1e7bcbf31e4836761da936e71d6f70101cc0ac681c8759fb1c7be0891c5766541c23c8a41c08b69d1bff83e21bed96b31bdbc5a21bb2cdbe1ba8b39b1b799d071b77ce591b3b35251b2e1efe1b1fe5f71aacd1641a971b4c1a222a5419ed2cbd19dd0cfc
  | 6, 3 => 0x33bb047133b0dcb033a74b763384bfce336186aa3343a7fe3311e4463303945332ddd2b532a61dc93279c805327727f6324c9b9e322fbdc4320bb60832039d5c31988c223154b31c313cac14311f632a30fc6b2a3008b2782fbb37062f6821fb2f174fd52f0c89392f05462b2ee415c22ed715732e9b72062e3c7b152e35c86f2dd21f1b2dd1a7ad2db5ac152d9d54c02d88ca432ce233112c9453e82c92a7902c89de342c87adcb2c08483b2bf46cc32bf0c11e2bcfa11f2bbf25062bbe27f12b5e82b92b35a6df2af51f372ac839752aac74862a8573992a65ee432a360f122a21e10a2a1794b92a0ec17f2978dfd5296aad9f292794bb28b2a50328611bee
  | 6, 4 => 0x3d9b92e53d9906ac3d7d07093d74a7e53d4ca1493d08573f3cfe4c653cdf92653cacb5713c29d5943c1bed053bddebe23b917ad93b7ee8953b5a69003b064b353a77fec43a28b34a39ee477039e33ac639bfdaf239b575da398cdf07397597723971887639716c5439515518393eeee0390e6d3238fe76fe38c3c2523898777838809164385f90503853c03e38352bbd38234d75381b06003804a37137fa5e0837eb092b3792f1ee378a7728376775d1374fbde936d61ca936ca724536c68099368bf29c366df95b35ddfeba35cf634f35babf7b35a9ae993580dfe6352671ca34cf7090349a486934957a7934624ef93403763033cc95a833c72be033c50f4b
  | 6, 5 => 0x477ec12e47621b9f475da3594748834046cea12646c3c47846908de246199154460682054604da4346016fc345fef78d45fd7c8f45effd65459ad366456e4fb6453d3a3a450c816944ea012b447c87244465efc143e4df4143aa08274338912a43188d4a4310e9ff43033fbe4300a05c42e66abc42bd7e6542a611a0428f26ec4286955a426967eb423499c9422473c1421eff86421a6af4420d514241d0e86441ceadc3416ca5fc415fcc35410f17fd40cf353140ca19c040b6b0874072ff1640640315405c0fb33fa897c93f5ddcd83f261c903f220c0d3f128b473e9bc4f13e4d5e2c3e358d0d3e0ff8913e0c49483dfe16893de6667c3da8e7bc3d9edce2
  | 6, 6 => 0x556adf5f550f835154ccee34545dc797545db5bf53d1ada4539fe1545346cc94530aa4415292c411527fa13052407f6c5206aea15204e2c050e44fdc50c99b40500962404ff928484ff6d1094fe0447a4f8eedc64f3dd5ca4f1df9b84eda5bcd4ec968ed4eabfc1f4e53e1a64ddc07d64d6f5a0e4cc241514cb836774caf774c4c65da244c63b0fc4c27fd004c185ce84bfb7c854ba28b634b8021e74b1f63894b16f3ad4aff05424afdd4ff4add3ff64ad822664abe612f4ab7a1c74a9248104a87f8cd4a7a73cb4a10b73049e0a70649b6db5749331d91492308e0491947da489f352b48960df84891825e486ef2a7483debcb482f93ac47df07fe47b943f5
  | 6, 7 => 0x625ddfb961e7ab1361beef94616d37d1615e05716122c11660ce534560b843196054e9d6604fad666049b5eb603193eb602d728b5fd254425fcd57355fbc7e8d5f9072b85f8271a55f4a1e555f2cd5755f0485095eccf95e5e5f6cb85e5f012e5e2ee1f95e1db7055e18bc995e089c765e0732795de8bfe85c9b51aa5c8c93235c6f8fe15c5d0b625bcc294e5b891d1a5b2595195aba89e55a9ac16f5a04a64159f0a66259e01a1659d7bafe59913fb95958afbf5948a7595912e6ed58f143555862b4e6585df5bc581a2ab457c5aaaa57a7aa6b57732e0757720920575ab348573377ec56bc13c256ad4d8555de0cd355dbcb0555c2f0dc55a9e777557c4ecc
  | 6, 8 => 0x6f277c5a6eca4bdd6e84ad166e78d0fe6e4b47886debe8ed6dd4aa3b6dbbb2cd6da7269a6d43ef2c6cd093106c62e9936c12d0176c0ff1bb6be42ce96bd497416b95e19e6b785d236b2672546ae249076a6fb5cd6a6ec8da6a52c93a6a28236969f87e5769ed6f7e69ebfeaa69ab82fd6998951768d0009b68b095c06825f18e67f3389867e65a2367bd8fb9679bf1d1678561116784c2876754720967120539667ff550667fe58466512462662a6332660865f565da46cb65c8ca4265652a986533572364de368864cd913464bfc9d464984633646fef75643d9dd264023ae563f50a3063a257b7639baf6663748f1f633a3f8262da60b362bd439a62b949e8
  | 6, 9 => 0x7b5e2fb87ae957697acb8cdf7a86a7017a49aa557a0beded7a088dff7974cc85796ac1ab7905ca9778fb9d5e78dc4e6f78bbecfa78872d6477a99cab7731022477165ca4770f1494770d96bc77033fc276e6159876dcc540768605e6766edcd67609eca075ef633875d67c8975b6438a754928687541659e74cbc1bb74ac76f074a3c2967491dc55745e97ef7436a1ab74138d9173a2ed4573a0956873240e3573011e5772eb32f672e93b2772b5b0f172474bb37204ca6471879d30717819cd716c320a71384a7a7125092f70ed401c70da77fc70d17a1670b8314370a2969e704caf9f704afff3703bbd116f767a316f72a9d66f7009996f59cd216f53ae52
  | 6, 10 => 0x8748490a8732dbba86f84e8d86f0bba8868b81408638fc42861f09538600b91685afc44a8593ffeb850f01f884fe66ec8471a54e8425b93b8403340c835afe2d83575f298352d0d0834ffb40832991bc82d040aa826cfe1c826535c5825c72ab81f8ffee81a9bf2481a6c690819d91ca8166842f8163c7d980e4249d80d12c9b80a8edac80929c358089706b8078f4ee80328e47800cd0a4800699b17fdb454e7f98e1957f2a5a2c7f1f82377f00cc3e7ef30aa07eadf1a17e8850fd7e7a39bc7e36951e7e29d9467e1fa71c7df760df7dedb8257d69e6207d2d76bd7cdd82967cd182cc7c8dd6d27c24d8f37c246e627bdf17837b99748e7b783a357b69d73b
  | 6, 11 => 0x93ae7ee793655e0092dfb0e192d5ab1392ca5255929e9c30929491569287e609926f6f84921caa70918bdd49912d677f910c9af390c7292f90b918a0907d45f29053e3b890463c5c90402c4f9031c35a902d79bc8ffbf5f58fbd75ce8fae4ea68f91f3ba8f661f508f1a078a8f173dc08ebe63c28eb515258e9d210e8e817ea38e5fe9698e5d05eb8e2058cd8e07e04e8df821308db8d7fb8db7f2db8da1d88c8d973d8f8c8f72d08bf2f36e8bb7660e8ba24e1c8b96d0138a7db7da8a7b726d8a73ad00898c4b74897ede278971169189325b8088ad9bcb88a5e235889d8828888e01e98878e647881ed6b387f5406c87ee5b2987babce487a799ac87a2a0a9
  | 6, 12 => 0xa07df073a03bd43ea0027f2b9fecc9369fb8225f9f5bfcdf9f4f65919f25c34f9f1341d89ea1d1e79e0c38689de50c509db26a3f9d8bd2d19d7823789d024e3c9ce335269cd1a58d9cb9cb2e9c9832349c47ec439c32448f9bebc8b99bce82d49b8efb289b8642569b5998d49b58afd69b4f50169b2ca00f9aea02f59ac388729a9053da9a86d7cb9a7fed9a9a62f4b69a4e19e69a419e0d99f1fbbd99dcb12099ca996e99c6e77a99ad7c9f998d3f3398efa10798c8f46d988aa0f398753d98987228ec97ebabc497b87a1097a7df5e9791fca997844bff97390440962733e5962425f895e8064a95562869952ea49094df5a2994a9bf8b93d3b8b593c435ec
  | 6, 13 => 0xacfb247facf1fc10acbfc222acb924e5ac910fa1ac652b5bac5eeabfac092345abe7dcb7ab993f2fab277516aafc780caaa2bf5eaa9db5ecaa9a4f71aa88de09aa7d7284aa2e1246a9fd964ca9e97b2da9e3bb70a9e19d0aa9e01694a9a05b04a88d4fdba876457ea7de80e0a7dab947a786d596a77e2967a77ce664a772db8aa77217eda734306da70a5fa1a703a029a6ec5081a6df9ceea6cb0a84a5fabf58a5e0c257a56fde9aa54a46d9a5248143a51a7669a4e029afa490757ca482d909a3f1d657a35a5d2ca337dd7ba3212c80a2bbd4baa2734e7da24dbcc2a21e368ea20d2db0a1cfd7aaa1c92abaa18481d8a140d328a0d77ad3a0975f33a07e83bf
  | 6, 14 => 0xb87513a8b86164f0b8038724b7a1bf08b76b9297b7172a5ab6bcbeccb69eeb57b6604bd2b653322eb60296c6b5f3c50db5906f5cb5765e35b55d4b7ab52b54a1b529a6fbb5197659b516723eb4fac1acb4d7f53bb4d5029cb4c8f1dcb4b72b27b418d329b3fdcd0eb39815aeb37fdff2b35ca7cdb34ea411b304be23b302ff0cb2e6b4f0b2df7275b254d379b246c978b22dd31ab17996a8b1606fc2b1292c97b1245164b0e45fdab0bbad6db08bdefbb08873afb0648c8ab031909fb0028674afde70aeaf993bb4af963bcdaf92fc43af6e9e0eaf66512baf493ffcaf3de031aedcdd92ae93be78ae0c2769adec207badd21091ad5d7485ad0ea1dcad042f43
  | 6, 15 => 0xc54b3755c4e4cd0fc4aca905c486dffdc4714677c4543bcac41fbc13c3fec353c2bf08d7c28f18a9c2716798c251d116c23f2621c225a0d9c218e156c1c41521c1b8455fc17a70a2c10b71c9c0dbc47ec04e8ae9bff78885bfe2ffbcbfca937bbf746bd2bf5e37eebf20ad74bf14b4d2bef7ca43be741684be370ae6be13f7dcbe0d1a98be093306bdc2103abdb74816bda8eee8bd6751dfbd3389b1bd1ba602bd032032bce93571bc2872acbc13014ebbfe3f10bbfba74ebbb68cc2bb52b63bbb4f43d3bb4ab70dbb1d12d2bb0b66f2bb032de5baf26682babd2778ba45d8b2b9f0f164b9cc0600b98b2c35b97a6b01b8e1ac1fb8b301d1b8839e2bb87f0923
  | 6, 16 => 0xd28dd89cd27d4a44d25e9e8ad233082fd221a092d1fd1463d145e89dd0dc4314d0ca7fd5d09557fad067d621d014f4e0cff10c14cfb1e6f3cfa18b15cefb1d98cec6447cce4862ffce16c52bcdefc06ccd841daecd812612cd6017b7cd5178c9cd46bedccd2befefcd17a2b9ccd28dc2cc706c6ecc4d22d2cc38821acbc2438acbb7b09bcb94bb10cb92cbabcb1a9a85cb1a5ec2cafa285ccaeb4f05ca89f82aca41d2faca25ee7cc9f34011c94ecba1c8eb8c92c8aef9b1c89d70d9c892e9e4c7f4178bc7adb1d4c79bea4ec7545f18c7148f52c7098bdcc6df451ec6995ab1c63e22e3c63cd4e3c6334298c5e2f490c5c33eadc5b5956cc5b59114c58a5748
  | 6, 17 => 0xe02aa80cdffc7207dff04dc0dfc1d5d6dfb7cafcdf79a0c0df66a48edeeab664ded58f39decb3683de2aa606de25bf59de0aa053ddfe008bddb2cbeddd2f043edd0736bedd04b1f8dccc375edcbba717dc978a41dc13ad3ddc0f42f9dbee5ae6db8995e5db6169acdb3c3262db0c4922dac13ec4da30ac85d9b57ebfd9a99a69d95cd14fd95cbb9bd8ff54dcd8d9379dd8c3e5d3d868d9a3d84ba3b7d7e34921d768624ed7506556d745c038d72ffdb8d6e6c1b6d6e4a4d7d6b486ddd6ab4338d691d1f8d5e69abfd5c1288cd558effcd53b3d92d4e75e12d49883b0d477183fd473d25cd3e450d4d3a29534d35260b8d33408bfd3312196d32d60d0d31229bf
  | 6, 18 => 0xee077ccdedf3949bedec2443ede49018edd42a39edbab513eda41b84ed8e5d74ed4ce141ed1ccb30ecdff646ecb4d194ec9e553dec5d20d8ec2bf8e0ebaa5577eb9b459beb86191aeb7e0779eb4e61b7eb3af3c2eaef55d1eae19eceeabe6a14ea50a1ecea239845e9e77dcde91f8985e8a97bfce844879ae818230de7a63073e77219c9e7347ac2e733d936e710108ee6efb18be6e9c5fee6e37e64e6e2ea56e69d57c3e64e1250e6239bc0e5ea5558e5c5e65fe576d556e55ffc4ce4d9e280e473c298e428b83ae3f45ae5e35627dae305d389e2982af0e28579f7e25509ffe24c91bde20b19c3e1f183f8e1b1d38ce17db5a5e0e716b4e0581ab4e04413fa
  | 6, 19 => 0xf9a03f5bf93f187af911afb4f8d6d1ccf89c6236f896f7eef883d0cff87b8377f84dbdc2f84c2fd3f82deae2f81d40a7f81bc138f816c7fff7e52be7f7bb60adf77eef98f75285dbf746a3f8f73c572df69f3d94f69c0f09f692f1b1f65bffd9f613ae04f5d92105f5c17e1ff5af5a2ff57a41c9f54ad241f50e82daf507d260f4d3d093f476d0fcf444eec2f4375650f433a66bf405b8a0f4039ab8f3ed103cf3a74a00f3481180f32b4f84f2236585f1ec89a1f1eb6af4f1c43e76f18e8484f14989fef0e69adef0b615e7f08498ebf02c8f5af026324aefe4884aefc51111ef80da63ef3af109ef153fa9eecbe2abeeb53964ee4b06d9ee219eeaee17d85b
  | 6, 20 => 0xffeecf0dffe0823bffe01c5cffb833a5ff67e417ff3dd293ff20c3b0feaa18a4fe4fa7a7fe435d3afe34925afe308555fde99111fd643983fd490094fd3c6fdafd321284fcb340ccfc625588fc5b7a13fc3c2408fbaabeadfb8b58e6fb85bbbbfb75e36dfb450609fb084bc9faf20a34fa72af9dfa2a4f3dfa1151b7f9a8de2a
  | 7, 0 => 0x10ebeb2610a86dc310a32a83105d6365102f2ef80ff9b4950ff5fcaa0f1ccb8c0e76f61f0e554d310e35a79f0d82831b0d7069880d2a36ae0d1742e50c76dd640c7364380c1909160bb7c1130b21e4020ada019e0acff6c40ab9dad90a9110570a89645809e0560f0944478408ee855908826cc10856e82b084ab2930804450007fa3a260727066e06fac62f06edf2000603e21e05b0f1af05a5078405887f6b0584159005390b32050de74504a94a98049617bf04607c130439016703ead5ab03bbfe8f03b2d4cc0390688f03679b17031afc87031a80c402fad6d102c5ae53029a6db600fc745e00acfde0008773a6005b25a7004ef00f004d9b3e0032cb4f
  | 7, 1 => 0x1f90e2991f7c51da1f6e414b1f3f13fa1f2faccf1ec995251ebcbb301ead13091e11c3ee1dd84e381da2b6a41d8849071d75cd6a1d1c82df1cfe01c51c7fdeee1c5e76ed1b42de9d1ab8fa971a9c2cfa1a971b4c1a3d29ae1a2689941a221b5f1a0c655f19f66f3e1972919a196a79111955c714194ff85a1932c7c519309b1818ee5c6a18c30495185a101d185005431823a1bd18210b9e181f381417d5617b177ea1cc1762f548175489f71723c42e16fcf62d16b35c8e15c45c67158179931504ae4214918c82148e274414841c6a1456a03413a6c4f41380803912fdb82412b531b612a563a2129b58c81228ea0f11fb9b0511d6fcd111bbfe88118a6510
  | 7, 2 => 0x32f77e9732ee290f32cfe6913297b74232814ed2323075f23207c25c318689aa3114268f30bd22de2f9b83bd2f99c3b52f654e4f2f4adfff2ee464ff2eda5a252ed5c9a72e54f1832d4955ee2ca3738b2c6846c32c4e637b2be614882be177f42bcfa11f2b72ada12b629e192b5e82b92b405cec2ac747722a7a0c092a1f2e012a0ec17f29e1136329a2c9bd2901e06b28b0c579284205bb27f6fb5d27c16f8927befb4427bad6fd2734720a266339d926592eff2633e43025475d6e24dfa21323e8697823973c1523286823230afcd322dcf4b622845c9b2262f29d224204df21442fbb2141b64320ba697c20881d51204bc7c7201dbfaa1fc91f531fbf1479
  | 7, 3 => 0x45523ebe44fa0ee94485d2b6442f8a71442a3bc444034ea043e6200b43e151e443aa0827438081a6433787f4432afd47432759d742d719ef4272e58d41fbb7b841b9e6ce41954ff9417aab5b411d112e411811e74063a198402d8bbc3fefe83d3f8f8aef3f2b7e0d3ef92e303ef1f27e3e91feef3e4839753da91bbc3d9f10e23d8cd4ba3cbd7f663c74aae63c29d5943c1c53963bc878be3bb6c6f53bb1aca63b93a7be3b5f9b433b489d6039a9fcf5399551b5388884e2385f8179382f707437fc8fe537cc0b2537c428eb3741fc4b36d61ca93613cc4335053a2634b780b234b158b9349f360f3462a31a33f40c8e33f37b6933d9bf5433579fe133521272
  | 7, 4 => 0x54b3f8fb541f3e4853d1ada452d7169e52adfe4e52a522de5292c4115252cda05238b42d51ed51d951e9a25751bc16db5193f546513b914c51379c4a51261cea508e11c7506d2f9c50154ae5500962404f4e93f74ee7ca0c4eda5bcd4ec968ed4eb81e434e4c04554e46c3b94d5615d94d2fc0334d25b5594c79ca814c75b25f4c6159624c55ef5e4c10b7e34be972db4bd8c5124b9e687d4b6feba84b1be1334ae29c4a4a63a82449d1a27a49c3c06049b47f7548c5b71148bddb68481d8a02480f588747df07fe47d27fa446f94c4546d7b14346cda6694697bea846693d334658a1fa4606820545e9bc0245b12fd5459ad366459a9f6645645e2f455a5355
  | 7, 5 => 0x6755e53166e82bef663a0ffd6620b9a765c37fb065721eee655320ee65407157652e3e1f6522187b64cd91346452a28e6437a76063d8d4bd63cc11566344734f6273c7bd625a17a56228bd5f61e9316a61c0735e61847d1761562fa26117845d60734f7f5f9198ca5efd329d5e4edd165e2738125d57eb305d0b7a765cf0f3c85cdbd98a5cd1ceb05c1b83955bef9ff45b2644555b2595195add09145ab9df535a9d7bcf5a66df775a6631d159fa84fe59f29c9759b6febb59a7923959616ed1588a05c9585ba9a357fb54d957e0ace957a7aa6b57950ca256fc2dcd5617665955e5f7f4554e6a31553430dc553226d1552177dd54fcfda854cc4d5e54c4d1f2
  | 7, 6 => 0x77940df57771602577165ca4770152f676f7481c76703aea75ef633875e6d6c47594bef97557aef87535c84f7380095b732b423773245b627317019972f900bf72de74f772769343726edbc3722f3ea57216a8ac718980e971790a017139d88370ed741c70b83143709e28d4706a5a18705cde3b6fe168016fd9ccdd6f7009996f5d1fae6f5bff936f4e5e9b6f3349a86f18517b6eed1be06eca4bdd6ea838c86e93cc4d6e78d0fe6e6cd5596db2c1ee6d970b306d5098dc6cfc900a6caa52d46c9127b16c54ef556c4e00b06b35c94b6ad6ebab6a80805f6a4619e4697e961069611db26955aed368d2c6d068b0cc4268a20ad96878c849678cc640677e51ef
  | 7, 7 => 0x86e0b0a986c3b0368658c4b2864e4d4d861f095385fa48398551c242851ba7b7851b637085128ddd8511956985078a8f8472b2028425b93b841ebbd083bd7a228345557f83453e5182fa4b218269648f81b23fac8166842f80f2a44a80d73faa80bf22f180a8edac80a2d7a580741893804a422b803abd4a7fe8f91c7fdfdf427f91aa0d7ef30aa07dc37e747d70c0917d50016c7cb250dc7ca750d67c3e38447c3401917c29f6b77bf2181e7bac6d5d7ba70d547b0cd27d7ac02b0d7a7367267a6714017a60b0277a39cdf27a32fc937a1c09a37a0006cc79d0399d798664307974cc85796ac1ab79053a8778f3c0ed78e3b47978a8b68f7869153f77acca05
  | 7, 8 => 0x9a0a806d99f7c89199cd19bb992861a498d72b3f9898c2cb98659bb79791fca9975f1b1496692c989663b1b095cabbe495b6cab895a596cd94f17d7c94e772a294bcbbec94a59d2094483efc93f5b309935742559333c0a29285b16a92355c27922c668d91fea84591fb5bc191be64bb919be29a913d0ea090e5739590db68bb9036e610902031ea8fc2821f8fb62fa98f91f3ba8f875a398f5602f68ef3590b8e7dd9948e7774ee8e6d6a148e44c0e08df93b8f8dcab6438db1c47c8d034d138cfd1bf38c8835318c4a925d8b7707998b5f157d8aecba908a8fd3848a8f990f8a71241a8a0f6c27898b5d518931331a887b2815875148388734e8a186f5978b
  | 7, 9 => 0xae8adb5aadfa1dbfad77b649ad042f43acb924e5acaebcb4ac92888dac4698c0abbaf2ffab043cbaaaa9c567aaa21efaaa9d04abaa45ab56a9a3e1e8a93f11e6a87ffe0aa8349c16a7d07e08a7494f3aa6d11bd2a6b10b63a58b8280a54a46d9a4e029afa4c76d3ba4bd6261a3f1d657a38770d5a310a4afa2f8ad75a225af67a2257428a1ca6833a17e5cc8a119edf1a1058be4a0d77ad3a0d4638fa03bd43ea03b3b769fb1fa999fa26a329f82cae19f5539789e950c369e1ab9b39dd923a29d91cd3d9d83de9e9d59b45a9d2db1119d08d79e9ce335269b96604b9b1eed059b0645af9ac2aa4f9aafc0649a7a5b299a6fbb979a5d28869a47398e9a3ac6af
  | 7, 10 => 0xc0622e50c0582376bfb0fbecbf654925bf5100b8bf46f5debf34c05cbea0ed2ebda2251fbd4d7781bcbaede9bb9f4f58bb4be8ebbb22200bbae5df50ba8dff45ba4cef42ba32bdd1ba28b2f7ba076a05b9c72098b97c5ee4b8f47ec0b8d61784b8a62e67b8a0f827b855edc9b799e721b66c4cb1b65d6b64b64a4f78b5d0eae6b5c5e686b5b0760bb5765e35b54c3dccb4f34c52b4c8f1dcb4bb0b98b485f76bb453dc36b4465a4db3e566eeb2d293b5b2c1f90cb26da76db24c2792b213f321b20c13e1b1e5dd8fb1cf1177b1bcb467b1b0cb74b1606fc2b14a1066b0e70fbdb0713355b02dfae5b02790b8afccb39daf8e9f3baf7859f1af44eff1aebee079
  | 7, 11 => 0xcdb44bc3cd85be64cd79e86fcd799622ccf92b43ccb05985cb94bb10cb7f376bcb77eb28cb57d374cb49e30bcb131b06caeb4f05ca073f65ca01ed6ec9e59001c9d0e61cc949d476c8fc09efc8d116d2c89fd233c8986371c880e03ac871cfb4c853e5fac844ee55c838a6dec835d5dcc7efefe6c7ac024fc78588a0c7732d84c742b862c729a985c6ea5468c6a01a95c6729015c63cd4e3c619e221c5f22536c5e06c6bc5659524c530c395c5052eddc4e3aa87c4cf3ed3c474d653c458fe97c4547d8ec429cbf5c3c95b54c31a63f7c30584a6c2d431bcc224757bc206d7acc1eb7bb3c1df7fefc1d2cc09c1bbcd4ec127598dc0d8a9dec0c6f7d0c0a6abc7
  | 7, 12 => 0xe2974920e28b1831e25db32ae25509ffe2125b22e202400ae1b985dae1202df0e0b42e25e0684220e0669cf0e01fd6dce00b67ace009c8a8df72b4c1df171427decb6a83deae58caddad7bf3dda12672dd58e168dd2a6f77dd190b05dd0f002bdd0625d6dca59f88dc215dc5dbdc0a97dbd6e996db3f7d4cdadc58f8daa1a24fda47ce37d9e66a7cd9b3dae1d98114e4d9064381d89ab972d88aef6bd8015d6ad7a752bdd772f0edd5d306d4d5bb6041d544326cd4ced099d4a94451d42a4be1d3144819d2e6fa5ed2e580e3d1f4b2d2d1ef7768d1eaa7f8d1d99dc7d1c68ba5d19eea05d0e7f1edd0ab28dfd014f4e0cfec104acf78d5c1cf44770dcf11627c
  | 7, 13 => 0xf2236585f21e610ef203166ef1b1807ff0f641c7f0d70d67f0c077c0f03de1f5f01746c1efda713def5143ffef250e54ef1ece18eed62b88eebf6432ee698a83ee17d85beddcf9e1edcd642cedc2208fedaeac85ed771631ec3a6e4eec37a8a4ebdb50a7ebaa5577eba45ecceb86191aeb267b0ceaade011ea9f0c51ea2214bdea20978de9e2c3ace9ce0a8ae9b5bdfbe936dbe8e91c1b9be7fa000ae7c9f7bbe7b38d80e733d936e7126db9e6a3e32ee64e1250e63722e6e6083825e600b12be5f9c30fe5e1375de5821cd2e5673058e50ac2afe4b5364fe4afc7a3e48016fee3d096f1e3c489fde3bd063be3ae92f3e364f421e34af87be30b8310e2bf6959
  | 7, 14 => 0xffe6ebf3ff638fb3fea9eba2fe2d73e2fdff8214fdfe2851fdca2d26fd9a4923fd99d49efca45aa7fc60950afbc83a74fbb7d641fbb29ff4fb75caabfac9505ffa640fbcfa30e118f9b4a13ff882393af803cf42f802fa3bf7471e5bf6efe83ff6e1774af6b11bdcf68cee03f636c076f5debaa7f5da4433f5631b73f4b2a2fdf4a89823f3f1910ef3b7d1eff3aa68a7f3a686b0f35d09aff3481180f3399440f2e06376f2c1052af2955918f28940ba
  | 8, 0 => 0xfca45aa7e50ac2afd9e66a7cc853e5fac742b862c224757b98d72b3f96692c988d034d13552177dd4d5615d92e54f183204bc7c71c7fdeee0ff5fcaa
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 4, 0 => 0x420c820400000420c8201000004310820300190524c030000000431082000008450085301001842048030100000420c820100188104403010000043108200
  | 5, 0 => 0x304c020100000534022010000000000005000005008520100000304c020100000000000030000000000000000005408120000000000000010000051480202000000000000000000001081030000000000002000000000000400000000000030000054081200000000000000000000420c82010000000000008000000000000000000530412020000054085202000005110d20200000544c020200000000c81040000000000004000002048020200000000000040000054081200000000000000100000544402000000000000005
  | 5, 1 => 0xc51000000000000002000004310820000000540c92000000050085201000005340a20100000304c0202000000010c10300000000000080000000000002000000000000500000000c810600000204802000000020480201000005210d2020000020480201000005348420000000524402010000000000002000000010d10400000000c5101000005010d20200000000c8101000005340a20100000000000030000000000004000005210d2010000000000008000000000000300000214842010000000000001
  | 5, 2 => 0x431082000000020480201000005210d20100000304c020200000000000000000000000005000005440220200000500852020000000000001000004050020000000000c8108000000000000500000540412010000000000000000005340220100000420c8201000005204120200000304c02000000000000005000000010810000000540812000000000000007000005204120100000530412020000000000005000005210d20100000544c02020000050085202000000010c103000005010520000000530412020000052412200
  | 5, 3 => 0x1000005341220000000540812000000043108200000005210d202000005308520200000000000000000000000002000000010c100000000000000500000000000000000000000002000005408520200000000c41050000000000005000000010d101000005210d201000000000000800000000000060000053041201000005008520200000304c02000000040500200000000000000300000420c8201000005210d20100000000c9103000005348020000000000c410500000400c020200000000000000000052440201
  | 5, 4 => 0x52101201000005204120100000000c010100000000000050000043108200000005150c2000000000000006000005210d20100000000000040000053041202000004210c200000000000000500000540c920000000000000000000053081202000000010c1000000000000008000000000000500000520c120200000524c020000000000c810600000304c020200000544c02020000000108100000000000000800000000000080000020480202000005008520200000000000080000052041202000000010c103000005010d202
  | 5, 5 => 0x5010d2020000050085201000000010c1000000050085201000005304120200000000000000000052041201000000010d10200000304c020000000324c820200000540c92000000020480202000002048020100000500852010000000000005000005308520200000524c02000000054440200000000010d10400000000c010100000000c81010000054402202000005110d20200000000000040000053101201000000000000600000000c510100000001081010000000000002000004050020000000540c92000000000108100
  | 5, 6 => 0xc51010000052412200000004210c2000000000000009000000000000300000420c820100000544c02010000053041201000000010c1000000000108100000005210d202000000000000300000520412010000000000005000005010520000000000000000000000100100000005408120000000420c8201000000000000500000304c02020000053101201000000010c100000005408120000000544c0201000004350c200000004050020000000000000080000000000002000000010810400000540c92000000000000001
  | 5, 7 => 0x4050020000000500852010000000000001000004350c20000000000c410500000000c910300000540c92000000053085202000005210d2010000043108200000005210d20100000540412010000000108101000005440a201000005210d2010000043108200000000000000200000510812010000053081200000005244020100000000000080000000000004000001044020100000524c0200000004050020000000000c81010000050105200000005308120200000000000030000020480201000005440a20100000520c1202
  | 5, 8 => 0x501052000000000000003000005010520000000000000000000000000008000005341220000000000000040000000000008000000000000400000420c8201000005204120100000000c810800000000c810100000520412010000000000003000002048020200000540c92000000000000002000000000000800000000c810400000000c81080000051480202000000010c103000000010c10300000000c8106000000010c100000000000000600000520412020000053081200000000000000800000001081000000051480202
  | 5, 9 => 0x100000000000010000000000000000005010d202000000010c1000000053041202000000000000800000520412020000000000001
  | 6, 0 => 0x40000000000008000000010c100000000000000300000001091010000000000001000000000e1010000000000006000000010d1010000000101100000000000000500000000c010200000000c110000000000000000000000108100000000000a10100000000000060000000000002000000010510200000000c11000000000000008000000000e10100000000000040000000000008000000000000500000324c8202000000000a101000004050020000000300c1200000000004110200000000c51010000000000006
  | 6, 1 => 0xc110000000000c010100000544c020100000000c1102000000000e10200000000000090000000000005000005210d202000000000000500000000c8106000000010d101000000010510000000000000030000000041100000004050020000000000000030000043501201000000010810000000000000060000000000001000000004110000000000000040000000081100000000000000400000000801000000000000008000000000000500000000000040000000100100000000000000500000000000060000000000002
  | 6, 2 => 0xc010100000000021000000000000008000000000000200000000c110200000000000090000000100100000000004110200000000c51010000000000003000000000000400000000000030000000080102000000004110200000000000030000000002100000000010c10000000000c81010000000081101000000000000400000000811010000000000005000000000000400000000000040000000000005000000000000600000000c110200000000000000000000000006000000008010100000000000090000000000000
  | 6, 3 => 0xc5101000000010c10000000001011010000000000003000000008510200000001051010000000000003000000000000200000000000010000000000000000000000000200000000c1101000000010010200000000061000000000000001000000000e10000000000811000000000000009000000010c10000000000000080000000000003000000000a102000000000000100000540c920000000000c01010000000006100000002048020100000000851020000000000005000005308520200000324c82010000000100102
  | 6, 4 => 0x8000000000000600000000c8102000000000000100000000c01010000000012100000000000000300000000000030000000000004000000000000200000000000010000000000008000000000000800000000c010100000000c01010000000000005000000000a1000000000041101000000010c100000000010110200000000c8101000004350c20000000000c910200000000000000000000101102000005308520200000000c51010000000081102000000000a100000000000a1010000000000008000000010d101
  | 6, 5 => 0x5210d20100000540c9200000000010c10000000000000030000000081101000000010d100000000000000400000000411000000000085102000000008110200000000811020000000081102000000001210000000000411020000000000003000000000000800000000c1100000000000e1020000000000004000000000000800000000c910100000304c0201000000010d10200000000000050000000000006000005150c2000000000000006000000008110000000000000020000000000005000000008010100000000c1101
  | 6, 6 => 0x200000000811010000000000005000000000000500000524c020000000001091000000000000002000000000e10000000000c5100000005210d201000000000000600000000000030000000000001000000010010000000000c91000000000101100000000000210100000000000040000000000000000000000000000000544c02010000000000009000000000000400000000000020000000000001000000000000400000000000030000000000003000000000000100000000801010000000000004000000000e102
  | 6, 7 => 0x1091000000000000000000000000a1010000000000001000000000610000000540c9200000000000000000000001091020000000000002000000000000100000200812020000000000008000000010c10000000000000030000000000003000000000210000000000000000000051480202000000000000500000000000010000000000002000000000e1020000000000005000000000e102000000010c1000000000000000000000000210000000000000020000000000005000000000000200000001011010000000081101
  | 6, 8 => 0x5000004350c200000000004110100000000000000000000105100000000001210000000000c910300000000000080000000109102000000008110000000540812000000000000008000000008110200000000c010000000000000080000000000001000000000000000000304c02010000000012100000000010d101000000004110100000304c020000000000000030000000000003000000000000100000000000010000000000001000000001210100000000000000000000000003000000008110100000000c9100
  | 6, 9 => 0x40000000000009000000004110000000000021010000000000004000000008510200000000c5102000000010d104000000010110000000000000030000000000006000000000000900000000c9100000000000000500000000c010200000000000000000000105100000000000000100000000121010000000000003000000000000300000000c110000000001051000000020480202000000000000000000000c11000000000081101000000000000000000001051000000000000007000000000000400000000c5100
  | 6, 10 => 0xc8102000000000e1010000000000007000000000000500000000c9100000000000000100000000000000000000006101000000000000500000000000060000000000003000000000000900000000c01010000000081101000000000000100000000021010000000000009000000000000300000300c120100000524c02000000000000005000000001210000000000000030000000000002000004050020000000000000030000000000003000000000000800000544c02010000000000006000000008510200000000c5102
  | 6, 11 => 0x304c0200000000000000900000000000060000000012100000000000000200000304c020200000000c110200000000000030000000000004000000010910100000000000000000000002101000000000000800000000c1102000000008510000000000000080000000000006000000000000900000540c9200000000000000100000000000000000000041100000000000a1010000000000008000000000000300000000000040000000101100000000000210100000000c9100000000000000000000000000080000000000000
  | 6, 12 => 0x101100000000004110200000001011010000000000003000005210d20200000000000030000000000008000000010510000000000000020000000000002000000000000300000000c810100000000000000000000000004000000010d1040000000000008000000010010000000524c0200000000000000000000000000080000000000003000000000210100000000c1102000000010110000000000000090000000000000000000010d102000000000000000000000c5100000000010c1000000000000004000000000a102
  | 6, 13 => 0x540c92000000000000005000004050020000000000c510100000530412020000000000003000000010d10400000000c8101000000000000800000000801010000000000001000000010c1000000000006102000000000000200000544c52010000000000005000000000000400000324c8201000000008110200000000000020000000101102000000010d102000000000e10000000000801020000000081100000000004110000000544c02020000000000004000000008510000000000c910000000001091000000000000001
  | 6, 14 => 0xc91000000000100100000000000000300000000000050000000000000000000000a1010000000000008000000010c100000000000000300000000c0101000000000000300000000c51000000000000003000000000000300000000c810100000000c110100000000000030000000000008000000000000400000000000010000000000000000000000e10000000304c0200000000008510100000001001000000000012100000000008510100000000000010000000002101000000000000300000001011000000000041100
  | 6, 15 => 0x20000000000004000000004110100000000000030000000000009000000000000200000001081010000000000004000000000e1010000000000003000000000000300000540812000000000000005000000000000500000000841010000000000006000000010d10100000204802010000000000003000000000000400000544c020200000000000030000000000008000000008010100000000c810100000000000020000000000008000000000000300000000c110000000001011020000000000002000000000a102
  | 6, 16 => 0x500000320c9202000000000000500000000000000000000012102000000000000100000000021000000000000003000000010d1010000020480201000000000000300000000801010000000109101000000000000500000000000000000000000004000000000000800000000000050000000012100000000000000100000000c1102000000008010200000000c0101000000000a10200000000000010000000000002000000000000400000000000030000000000001000000008510100000000000020000000081102
  | 6, 17 => 0xa102000000000000400000530852020000000000004000002048020100000000000090000000085100000000010d10200000000c81010000000101100000000010d102000000000000000000000000090000000000004000000000000000000000121000000000081101000000000000400000000000000000000000003000000008010100000000000020000000002100000000000000100000304c0202000000010d10100000000000050000000000004000000000000600000000c810100000000000050000000012102
  | 6, 18 => 0xc5100000000000000300000000c4105000000000210200000000c0101000000000000900000324c8202000000000000400000000000030000000000000000000000e10100000000000050000000000003000000010510000000000000060000000000002000000000000900000000021020000000081102000000010510200000000000020000000000005000000000000300000000000030000000105102000000010510000000304c020100000000000010000000000003000000000000000000000000010000000041100
  | 6, 19 => 0x544c020100000000000090000000000008000000001210100000000000030000000002100000000000000700000000c91000000000109100000005210d20100000000000020000000000006000000000000200000000c5100000000000000300000000000060000000000001000000008510200000000021000000000081100000000000000400000000c1101000000000000900000000c5100000000010d1000000000080101000000000000800000000000080000000100100000000000000500000000000000000000000003
  | 6, 20 => 0x500000000c1102000000000000100000000000040000000006101000005210d2010000000000000000000000000800000000c5102000000000a10000000000000030000000000002000000010c100000000000000000000001051010000000000000000000000000700000000c1101000000000000500000000000080000000105100000000000000400000000021000000000000008000000000000500000540c9200000000010d1010000000000003000000004110100000304c020100000000000010000000006100
  | 6, 21 => 0x320c920100000001001020000000000005000000008510100000000c91010000000041102000000000210000000000000030000000000005000000000000200000000c810400000000000080000000000005000000000e10000000000000030000000000004000000010c1000000000000002000000000210000000544c0201000000000000400000000c510100000544c020100000001011000000000000004000004350c200000000010d101000004010120000000000000000000000000005000000000a100000005210d201
  | 6, 22 => 0x1210000000000000080000000000008000000010d10000000540852020000000105100000000000000200000000000010000000000008000000010d10400000000851000000000081102000000000000900000000000000000000000004000000010d1010000000000008000000004110200000000c010100000000c1101000000000a1000000000041102000000000000500000000c110200000000000000000000002101000000000000300000000061010000000000008000000000000600000000000020000000000004
  | 6, 23 => 0x10d1010000000000005000000000e100000000000000300000530412020000000000004000000000000800000000000060000000000004000000010010000000001011020000000000006000000000000100000000000030000000000006000000010c103000000000000200000000c51000000020081201000000004110000000000000060000000000004000000000000100000540812000000000012100000000000000900000000000030000000101102000000000000600000000c910200000530412020000020480202
  | 6, 24 => 0x400000000c810100000000000090000000000001000004350c200000000000000200000000000040000000000003000000004110100000000000010000000000001000000000000200000000000090000000000009000000000000400000001011000000000012101000000000210000000000000080000000000002000000000000400000000000080000000000001000000000000200000001011020000000000008000000008110100000000000040000000108100000000000000600000000c81010000000000007
  | 6, 25 => 0x5000000008010200000000c110000000000000080000000000005000000004110100000000000050000000000004000000010d10100000000000080000051480202000000000000300000000000040000000000002000000000000800000000c8101000000010010000000000851010000000000005000000000a100000000000610000000000c51010000000000005000000000e10200000000c81010000000000005000000000000300000001081010000000081100000000000000200000000021000000000101102
  | 6, 26 => 0x51480202000000000000200000000c51000000000000000000000000210000000001091020000000000000000000000000200000000061010000000000004000000004110000000000000040000000000008000000000000300000000000000000000002101000000000000000000000c810100000000000000000000000003000000004110200000000401010000000000005000000000000900000000000010000000080102000000000000200000000021010000054081200000000000000300000000411010000000000005
  | 6, 27 => 0x300000000000010000000000004000000000000000000000000030000054081200000000004110100000000000010000000085100000000000000400000000000080000000000006000000010c1000000000000008000000000000800000000c51010000000041100000000008510000000000000010000000000002000000000000600000000c010200000524c02000000000000000000000000000300000324c8201000000000000300000001011010000000000008000000000000600000000000080000000000003
  | 6, 28 => 0x300000001011020000000000009000000000000800000000000040000000006100000000000000400000000c51000000000085102000000000000400000000000000000000000004000000000000300000001011000000000002100000000010d102000000000000100000000000040000020480202000000000000300000001011000000000108100000000010d102000000000e102000000000e100000000000000800000000000050000000000000000000000000800000000000010000000002100
  | 6, 29 => 0x61010000000108101000000000000400000000000090000000000005000000000210100000000000050000000000004000000000000300000000000050000000000001000000000000100000000000080000000000002000000010d1020000000000000000000000000900000001051000000000081100000000000000600000000000050000000000008000000000000500000000000080000000002101000000000a102000000000000300000000c81080000000081100000000000000400000000000030000000002102
  | 6, 30 => 0x50000000000005000000000000600000000c910100000000c8106000000000000300000000c01010000000000006000000000a1010000000000006000000000000800000000000080000000006101000000000000000000000c1100000000000000100000000000040000000000002000000000000400000544c02020000000000009000005148020200000000851010000000000002000000000000200000000c11020000000000001000000010c1000000000000004000005210d20200000000000040000000000004
  | 6, 31 => 0x50000000105101000000010c10000000544c020200000000c110000000000c810100000000c01010000000000001000000000a101000000000000900000000c0102000000010d101000000010d100000005210d20200000001011000000000000009000000010c10000000000000050000000108100000000008510100000000c910300000000000020000000000001000000000000700000000c010100000000c510100000544c02010000000000000000000000000500000000000050000000000000
  | 6, 32 => 0xc010200000000c81020000000000004000000001210000000001011000000000000005000000000000300000000c91030000000000003000000008110100000000000050000000000005000000000000700000000000090000000000003000000010c103000000000000000000000c8101000000008510000000000c81020000000000000000000000000100000001001000000000000008000000000000500000000c5100000004310d2000000000000006000000000a101000000000000100000001081000000000000005
  | 6, 33 => 0x2100000000010110100000000c810400000000000040000000012100000000000000500000000811000000000000002000000008110000000000000030000000012100000000000000300000001011000000000081101000000010c100000000000000000000000000090000000000002000005404120100000000000080000000041100000000000000300000000000030000000085101000000000000500000000c8101000000000000200000000801010000000000000000000000000500000324c82010000000000005
  | 6, 34 => 0x524c02000000000000005000000000000000000000c11020000000000007000000010c10000000514802020000000000002000000000000000000000c010100000000000040000000041100000000000210200000000000020000000000001000000000000500000000000000000000000003000000010510000000000000020000000000000000000000a100000000000000800000000c51000000000000000000000010c10000000000000040000000000005000000010d101000000000000900000000801010000000000003
  | 6, 35 => 0x10d1010000000002102000000000000400000000c9100000000010910000000530412020000000000004000000000000900000000000040000000006102000000000610200000000c51010000000000005000000010910000000000000070000000000000000000000000100000000121000000000000006000000000000300000000000010000000000002000000008010200000300c120200000000000050000000012102000005308520200000000000050000000000009000000008110100000000000060000000000005
  | 6, 36 => 0x2102000005110d202000000000000000000540c9200000000010110000000000000080000000085101000000000e100000000010510200000000c0102000000000000400000000000050000000000005000000010c100000000000000800000001091000000000002102000000010510200000000c51000000000000006000000008510100000001051010000000000004000000000000400000000c5101000000010d10000000000c0101000000000000800000304c0200000000000000500000324c82020000000000008
  | 6, 37 => 0x300000000000020000000000002000000000a100000005210d20100000304c020200000001011010000000000002000000000000300000000000080000000000001000000000000800000000000040000000000001000004350c200000000000000000000000000050000000002102000000000000500000000c9102000000000000000000524c0200000000000000300000000000060000000000008000000000000100000000c110000000000000030000000101100000000000000900000001011010000053041202
  | 6, 38 => 0x400000000811010000000000008000000000000000000514c820100000000c1100000000010c100000000000000800000001011000000000100100000000000000500000000000040000000000004000000010d102000000010d100000000000000000000530852020000000000008000000000a100000000000000400000544c0201000000000a102000000000000600000000000000000000000000000000000000200000000000030000040500200000005210d201000000000000300000000c51010000000000000
  | 6, 39 => 0x1000005150c20000000000c11010000000085101000000010d10400000514c02010000000000001000000000a1010000000000003000000008110000000000c81020000000085101000000000000100000000000010000000085100000000004110100000000c110100000000c8106000000000000600000000000050000000105100000000000e1000000000000002000000010010000000524c0200000000000000100000001081010000054081200000000000000300000544c02020000000000003000005210d202
  | 6, 40 => 0x1051000000000109101000000000e1000000000000005000000000000800000000c9103000000000000600000000c810100000000c9101000000000000500000304c020000000000c4105000000008110200000000000030000000081102000000010510000000000c1101000000000000600000000000080000000000009000000000000100000000000000000000000008000000000000200000000c91000000000000005000000010d10000000000c81010000000000000000005408120000000000000030000000006101
  | 7, 0 => 0x10000000000003000000008510100000000121000000000000003000000000000300000000811010000000000000000000000210000000000000000000000000009000000000000400000000000000000000000001000000000000500000000000050000000000009000000000e10200000000000030000000000000000000000000000000000000020000000041100000000008010100000000000030000000000003000000010d1020000000100100000000010910000000000c5102000000000a1010000000081100
  | 7, 1 => 0xc1101000000000210000000000000000000000000000000000000610100000000000080000000000001000000000000900000000000080000000109102000000000000000000000c8101000000008110100000000c510000000000000050000000000005000000000000300000000000020000000000002000000000000300000000000010000000000001000000000e102000000008010100000000000000000000006100000000000000300000000411000000000002100000000000000000000000000020000000000001
  | 7, 2 => 0x90000000012100000000008510200000000c5102000000000000900000000c010100000000000020000000000000000000000000100000000000010000000000002000000000000500000000000000000000000004000000000000600000000c51000000000006100000000000000200000000c910000000001091000000000000000000000000210000000000000030000000000001000000000a1010000000000001000000000000100000000000080000000000002000000000000100000000121000000000000001
  | 7, 3 => 0x300000000000030000000000009000000000e1000000000012101000000000000300000000c51000000000041101000000000000200000000c8102000000000a1010000000000002000000010110000000000000080000000000000000000000000000000000000000000000000003000000000000100000000000060000000000001000000000000800000000c11010000000000005000000010c10000000000000040000000000004000000000000000000000000010000000000002000000010d1000000000000001
  | 7, 4 => 0x300000000c510000000000000020000000000009000000000000800000000021010000000000001000000000000200000000000060000000000008000000000000300000000c91000000000109100000000000610200000000000030000000000004000000000000400000001011010000000105100000000000a1020000000000004000000000000100000000000010000000000004000000000000800000000c1102000000000000200000000411010000000000002000000000000400000000000080000000000008
  | 7, 5 => 0x100000000000020000000000000000000000000000000000121010000000000009000000000a100000000010d102000000000e100000000000e10100000000000020000000006102000000008110100000001011000000000000004000000000000800000001051010000000000000000000010d1010000000000008000000010d10100000000000040000000105101000000010c100000000000000300000000c0101000000010110100000000000050000000002101000000008010200000000000040000000000004
  | 7, 6 => 0xc910200000000000040000000000005000000000000100000000c010200000000000000000000000002000000000210100000001091010000000000001000000000a1020000000000004000000000e1010000000000008000000000a10200000001001000000000000005000000000e1010000000000004000000000000400000000000090000000000000000000000000400000000000080000000000004000000000000400000000000020000000000001000000004110100000000c91020000000100100
  | 7, 7 => 0x811020000000000002000000010c10000000000000020000000000000000000000e10000000000000080000000000007000000000000400000000000020000000000003000000010910100000000000090000000012102000000008010200000000000020000000000003000000000a102000000008510100000000000030000000000006000000004110000000000000090000000006101000000000e101000000010d100000000000000500000001011020000000002101000000000000000000000000010000000000001
  | 7, 8 => 0x1000000000000900000000000060000000002102000000008010200000001051020000000000000000000000210000000000c8101000000010d1020000000100100000000000000100000000000000000000000004000000000000600000000021000000000000008000000000000400000000000000000000000000000000000000100000000000010000000000000000000000000400000000000010000000000005000000000000100000000000000000000000001000000000000200000000000010000000000001
  | 7, 9 => 0x30000000000003000000000000800000000c81010000000105100000000000000400000000000050000000041100000000000000100000000c8101000000000000000000000000020000000105100000000000000200000000c110000000000000020000000000002000000000a10100000000000040000000000000000000000210200000000000040000000000001000000008110200000000c110100000000c0100000000000000100000000000010000000000001000000000610000000000c5101
  | 7, 10 => 0x8000000000000300000001011000000000000001000000000000300000000000000000000000009000000000000500000000000020000000000006000000004110200000000000050000000002100000000000000800000000000000000000000006000000010910200000000000000000000000001000000000a10100000000000000000000000004000000000000500000000c110100000000000080000000000003000000000000600000000000050000000000001000000000000100000000851010000000000004
  | 7, 11 => 0x10d1010000000081100000000000000000000000000030000000000005000000000000500000000c0101000000000e102000000000000200000000000030000000000008000000010510000000000000090000000041102000000010110200000000000050000000000003000000000000600000000000010000000000006000000000a10000000000c510000000000000090000000006102000000000000600000000c01020000000006100000000000e102000000000000100000000851000000000002100
  | 7, 12 => 0x2000000010510000000000000030000000000000000000000000000000000000060000000000004000000010d100000000000000800000000000040000000000001000000000000000000000c9102000000000a10100000000000040000000101102000000000000800000000000030000000000000000000000000000000000000040000000000002000000000000500000000000020000000000003000000010510100000000c01010000000000002000000000000800000000c910100000000000080000000000006
  | 7, 13 => 0x80101000000000e10200000000000010000000000004000000000000300000000c81010000000000005000000000000100000000000020000000000002000000000a101000000000e10000000000c51000000000000005000000000a100000000000000300000000000000000000000001000000000a102000000000000400000000000000000000000004000000000000100000000411010000000000001000000000000300000000c0101000000000e1020000000000000000000001210100000000c01010000000000000
  | 7, 14 => 0x81102000000000000300000000c0100000000000000500000000061010000000080102000000010510100000000121000000000000004000000000000800000000021010000000000004000000000000500000001091020000000000002000000008110100000000000050000000000009000000010d101000000000000000000000000010000000000003000000000e102000000000000200000000000010000000000001000000004110100000000021010000000000001000000000000100000000000020000000012101
  | 7, 15 => 0x1000000000000100000000000050000000000000000000000000700000000000080000000006101000000000e100000000008510200000000c510200000001091020000000000004000000000000300000000021010000000000005000000001210000000000000000000000000004000000000000400000000000000000000085101000000000e1020000000002101000000000000500000000c110000000000000010000000000003000000010d1000000000000003000000010c100
  | 7, 16 => 0xe1000000000000009000000000a10200000000000000000000000003000000000000100000000c010000000000000060000000000002000000008510200000000c5102000000000000600000000c11020000000000000000000000000000000000000020000000000002000000008510000000000000040000000000002000000010d100000000000000800000000c8102000000010d102000000000000200000000000090000000000004000000000000000000000000010000000000003000000000000200000000c5101
  | 7, 17 => 0x210100000000851010000000101100000000000a102000000000000000000000000000000000101101000000000000500000000c11020000000000002000000010c1000000000000006000000008110000000000000080000000000008000000000000300000000021000000000041102000000000e10000000000c810200000000000030000000012100000000000000100000000c110000000000851010000000000008000000000000000000000021000000000000001000000000a10200000000c91000000000109100
  | 7, 18 => 0x3000000000000200000000000060000000000006000000000000000000000000030000000000002000000000000500000000000030000000000003000000000000800000000c110000000000000080000000000000000000008510000000000000030000000000008000000010110200000000c1100000000000000200000000021010000000000003000000000e100000000008510200000000000000000000000000000000010510200000000c01000000000000003000000000000800000000c51010000000012100
  | 7, 19 => 0x300000000000050000000000002000000000000500000000000000000000000004000000000e1010000000000005000000001210000000000c8102000000000e1020000000000000000000000000200000000000060000000000008000000008510000000000c01020000000000000000000000a101000000008110000000001051000000000000006000000000e101000000000000200000000000050000000000001000000000000100000000000000000000000006000000000000200000000c91010000000000002
  | 7, 20 => 0x8000000000a10000000000000020000000109102000000008110100000000000050000000000005000000000000200000001001000000000000006000000000000200000000021020000000012100000000008110000000000000020000000080101000000000000800000000c010200000000000020000000000005000000000e10200000000000020000000000004000000000000200000000000010000000109101000000000000000000000000000000000012102000000000000600000000000050000000000003
  | 7, 21 => 0xc9100000000010910000000000c8101000000010d101000000008510200000000c51020000000000001000000010d10100000000000030000000012100000000004110000000000021020000000000000000000000a10100000000c9102000000000000400000000000020000000000001000000000000100000001051010000000000000000000000610200000000121020000000000002000000010510000000000021020000000105102000000010d10100000000c1102000000000000000000000c91010000000002102
  | 7, 22 => 0x200000000c5100000000000000000000000c9102000000000000300000000000020000000000000000000000e101000000010c100000000008010100000000000090000000002102000000000a10100000000c81020000000002100000000000000000000000121000000000000000000000000000400000000c11010000000000001000000010d1000000000000001000000000210200000000000000000000000004000000010510100000001051020000000000008000000000000100000000000050000000000008
  | 7, 23 => 0x3000000000000200000000000010000000000003000000000e101000000000000300000000000040000000000005000000000a10200000000000040000000000004000000000e10000000000000030000000000001000000000a1020000000109101000000000000400000001011000000000000004000000000610000000000061000000000000003000000000000500000000121000000000000000000000008110100000000c110200000000000090000000000000000000000e100000000000a1000000000002100
  | 7, 24 => 0xc910100000000000000000000000000000000000e100000000000000700000000811020000000085100000000000000600000000c5101000000010c10000000000000000000000080102000000000000200000000c1100000000010d100000000000000100000000000000000000000008000000010110100000000c910000000000c010000000001091000000000000002000000000000600000000811020000000000005000000000000000000000000030000000000002000000001210000000000000000000000000003
  | 7, 25 => 0x10c10000000000000010000000000008000000000000400000000000060000000000004000000000000800000000000000000000085100000000000000700000000000050000000000002000000000e101000000000000800000000c51010000000000000000000000000100000000c510100000000c510000000000c01010000000000001000000000000400000000c91000000000109100000000000a100000000000e100000000000000000000000000010000000000006000000000000200000001011000000000101101
  | 7, 26 => 0x2000000008110000000000121020000000000009000000000000300000000000000000000000001000000000e10000000000000000000000000000000000000e10100000000c1100000000000000300000001011010000000041101000000010110000000000000000000000000009000000004110200000000000010000000000000000000000000000000000121010000000000002000000010010000000000c01000000000000005000000000000900000000000050000000000008000000000000300000000c0102
  | 7, 27 => 0x4000000000610100000000000070000000000009000000000000100000000000060000000002101000000000000600000000000070000000000003000000000000500000000000040000000000003000000000000400000000c9100000000000000600000000000000000000000005000000000000600000000021010000000041102000000000000100000000c51010000000041100000000000e1000000000000000000000000000600000000000050000000000002000000010910100000000000070000000000007
  | 7, 28 => 0x81100000000000000500000000c91010000000000001000000000e10100000000c81010000000000002000000000a10100000000000090000000000009000000010d1020000000002100000000000000300000000000000000000101102000000000000200000000021020000000000003000000010010000000000000010000000000001000000000210000000000c010000000000c91010000000000000000000000e101000000000000500000000000010000000002102000000000000000000001051020000000085100
  | 7, 29 => 0x12100000000000a1010000000000003000000000000400000001091010000000000009000000004110000000000c11010000000000008000000000000100000000000000000000080101
  | 8, 0 => 0x100000000000000000000000000000000000000000000000000020000000000001000000000000000000000000020000000000002000000000000100000000000010000000000000000000000000200000000000000000000000001
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 12 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 8 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 9 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 0 → S63_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_0 : ∀ i, 0 ≤ i → i < 64 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_64 : ∀ i, 64 ≤ i → i < 85 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 21 64 = true)
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 85 → S63_Z 5 i = true := (range_split S63_z5_0 S63_z5_64)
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
private theorem S63_z6_320 : ∀ i, 320 ≤ i → i < 347 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 27 320 = true)
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 347 → S63_Z 6 i = true := (range_split (range_split S63_z6_0 (range_split S63_z6_64 S63_z6_128)) (range_split S63_z6_192 (range_split S63_z6_256 S63_z6_320)))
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
private theorem S63_z7_320 : ∀ i, 320 ≤ i → i < 323 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 3 320 = true)
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 323 → S63_Z 7 i = true := (range_split (range_split S63_z7_0 (range_split S63_z7_64 S63_z7_128)) (range_split S63_z7_192 (range_split S63_z7_256 S63_z7_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 28 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 28 0 = true)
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
def goalR : Nat := 0xfee8eee8fae88888fee8eee8fae88888fee8eee8fae88888fee8eee8fae88888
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_79019__k10_aux

theorem PEqualNP.Outside.V_meta_79019__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639934600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79019__k10_aux.upper, PEqualNP.Outside.V_meta_79019__k10_aux.lower⟩

