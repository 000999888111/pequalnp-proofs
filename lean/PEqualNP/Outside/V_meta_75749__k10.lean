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

namespace PEqualNP.Outside.V_meta_75749__k10_aux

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
def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3f3f3f3fffffffff3f3f3f3fffffffff3f3f3f3fffffffff3f3f3f3fffffffff
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5fffffff5fffffff5fffffff5fffffff5fffffff5fffffff5fffffff5fffffff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3f003fffffffff003f003fffffffff003f003fffffffff003f003fffffffff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3f3fffffffff00003f3fffffffff00003f3fffffffff00003f3fffffffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff5fffffff000000ff5fffffff000000ff5fffffff000000ff5fffffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f3fffffff0000003f3fffffff0000003f3fffffff0000003f3fffffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3f1fffffff0000003f1fffffff0000003f1fffffff0000003f1fffffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_38
def pairsG : List (Nat × Nat) := [(38, 6), (38, 34), (38, 36)]
def r1sG : List Nat := [38, 38, 38]
def r2sG : List Nat := [6, 34, 36]
def mpG : Nat := 0x7
def pool6G : List Nat := []
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550000000000000000000000000000000000000000000000000000000000000050000000500000000000000000000000000000000000000000000000000000004400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x700000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x600000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_38 == dom_38) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 3 := S_38.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(29, 13), (29, 21), (29, 25), (29, 28)]
def r1sG : List Nat := [29, 29, 29, 29]
def r2sG : List Nat := [13, 21, 25, 28]
def mpG : Nat := 0xf
def pool6G : List Nat := []
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000000000000000000000000000000000000000000000000000000003300330000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000000022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000007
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 4 := S_29.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_38

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_54 : Lower dom_54 roots_54 goal_54 4 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

namespace S_61
def pairsG : List (Nat × Nat) := [(29, 13), (29, 21), (29, 25), (29, 28), (40, 8), (40, 32), (41, 9), (41, 33), (44, 12), (44, 36), (45, 13), (45, 37), (48, 16), (48, 32), (49, 17), (49, 33), (52, 20), (52, 36), (53, 21), (53, 37), (56, 24), (57, 25), (60, 28)]
def r1sG : List Nat := [29, 29, 29, 29, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 56, 57, 60]
def r2sG : List Nat := [13, 21, 25, 28, 8, 32, 9, 33, 12, 36, 13, 37, 16, 32, 17, 33, 20, 36, 21, 37, 24, 25, 28]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x74924aef
  | 4, 0 => 0xd98a08a4c6921eafb14a8b599246903e862b57e66aff788d625a9f311220986e
  | 5, 0 => 0xe335c3d3c6921eaf782e51cd76e6845d653667d830ead9671c4a1dc1145017b2
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222222222220000000000000000000000000000000000000000000000001313131313131313000000000000000000000000000000000000000000000000303030302020202000000000000000000000000000000000000000000000000033333333202020200000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000202000000000000000000000000000000000000000000000000000003300330033003300
  | 0, 1 => 0x33333333303030300000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000220022002200220000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000002000200020002000000000000000000000000000000000000000000000000000202020202020202000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000003300330030003000
  | 0, 2 => 0x303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x1814c410c0a410c0b410d49410d07410c06410c054208604
  | 5, 0, 0 => 0x10c0782804302906071d8a2181ca510c0e3a886e3a55e2180ea2181cd5
  | 6, 0, 0 => 0x2181c75
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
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
  | 0, 0 => 0x2ccccf000000000000000000000000000000000000000000000000000000000073f3f000000000000000000000000000000000000000000000000000000000004f0f0f00000000000000000000000000000000000000000000000000000000007fffff00000000000000000000000000000000000000000000000000000000007ff00f00000000000000000000000000000000000000000000000000000000007ffff000000000000000000000000000000000000000000000000000000000007ff00f0000000000000000000000000000000000000000000000000000000000700fff
  | 0, 1 => 0x7fffff00000000000000000000000000000000000000000000000000000000004f0f0f0000000000000000000000000000000000000000000000000000000000200ccf000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000c0f00000000000000000000000000000000000000000000000000000000000c0c0f00000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000000000000700fff
  | 0, 2 => 0x30f0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2cccc7000000000000000000000000000000000000000000000000000000000073f3fc00000000000000000000000000000000000000000000000000000000000e0e0300000000000000000000000000000000000000000000000000000000000eaea3000000000000000000000000000000000000000000000000000000000075500e00000000000000000000000000000000000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000000040002000000000000000000000000000000000000000000000000000000000070055d
  | 0, 1 => 0x4fafab00000000000000000000000000000000000000000000000000000000004f0f0b0000000000000000000000000000000000000000000000000000000000200445000000000000000000000000000000000000000000000000000000000075555f000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000c0c0300000000000000000000000000000000000000000000000000000000000ffaa20000000000000000000000000000000000000000000000000000000000400509
  | 0, 2 => 0x30f0f4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(30, 14), (30, 22), (30, 26), (30, 28), (38, 6), (38, 34), (38, 36), (40, 8), (40, 32), (42, 10), (42, 34), (44, 12), (44, 36), (46, 14), (48, 16), (48, 32), (50, 18), (50, 34), (52, 20), (52, 36), (54, 22), (56, 24), (58, 26), (60, 28)]
def r1sG : List Nat := [30, 30, 30, 30, 38, 38, 38, 40, 40, 42, 42, 44, 44, 46, 48, 48, 50, 50, 52, 52, 54, 56, 58, 60]
def r2sG : List Nat := [14, 22, 26, 28, 6, 34, 36, 8, 32, 10, 34, 12, 36, 14, 16, 32, 18, 34, 20, 36, 22, 24, 26, 28]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 20
  | 5 => 48
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf361dbcaa6ae1dc5a159a18f7a26ff076c827880647ef6dc5ffdb8dd56da705556cd3bf05410b7db426054262a5bba552991cda3261c659c1877df15125292280a3284b109e11a14052a3d8f02cfd6ea
  | 5, 0 => 0xfa8cc79de276f2b0e143169fb88e7d9fa7d06f859ec973069e7b792b98532ea0962bac2b93787a54915cd8778a42ac8380a166b17b5fe0e67a26ff0773995112722f80266c82788061e456b156da70554f7db8ca4c93db9b4bb708f84a70dfc04a2fc11a495441603e3348253b0dd74539b2d1a631c95a62310bfbbd2942567f285c575e263206e41c65853c1a3d9d9119df4e04188d805d1877df1517b655ee10abd7050d4f12330c99170a04ed301804cf312202e5783201fc61bd00ec874e
  | 6, 0 => 0xef945754d1229a47b88e7d9fa4e5cfac9e7b792b8159b5297d2307bf6c827880616ad6cd4a8681083ee011902957f7c720b8053b1a3d9d911a38d814188d805d12ad22850c99170a01faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555500550055000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000555500004444000000000000000000000000000000000000000000000000000040404040404040400000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000015151515151515150000000000000000000000000000000000000000000000000000000055555555
  | 0, 1 => 0x55555500555555000000000000000000000000000000000000000000000000005500000055000000000000000000000000000000000000000000000000000000444044404040404000000000000000000000000000000000000000000000000055005500400040000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000555555555555000000000000000000000000000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000004040404040400000
  | 0, 2 => 0x5555000055550000000000000000000000000000000000000000000000005540554055405540000000000000000000000000000000000000000000000000400040004000400000000000000000000000000000000000000000000000000055555555404040400000000000000000000000000000000000000000000000004040404000000000000000000000000000000000000000000000000000000000554055404040404000000000000000000000000000000000000000000000000055405540550055000000000000000000000000000000000000000000000000005555000055000000
  | 0, 3 => 0x5050505050505050000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000555555555500550000000000000000000000000000000000000000000000000055505550555055500000000000000000000000000000000000000000000000005000500050005000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000050505050404040400000000000000000000000000000000000000000000000004444444444444444
  | 0, 4 => 0x55555555444444440000000000000000000000000000000000000000000000004444444400000000000000000000000000000000000000000000000000000000555500005050000000000000000000000000000000000000000000000000000055555050505050500000000000000000000000000000000000000000000000005050000050500000000000000000000000000000000000000000000000000000555555005555000000000000000000000000000000000000000000000000000051515151515151510000000000000000000000000000000000000000000000005544554455445544
  | 0, 5 => 0x5555505055555050000000000000000000000000000000000000000000000000545454545454545400000000000000000000000000000000000000000000000044404440444044400000000000000000000000000000000000000000000000001010101010101010000000000000000000000000000000000000000000000000444444444400440000000000000000000000000000000000000000000000000055005500000000000000000000000000000000000000000000000000000000005500550055000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x183084418304b4183482418308141834444190084418f384418308d418330440c42c040c21004289084418308841870c4418508440c20404
  | 4, 0, 1 => 0x1842d741835954503093418310b4
  | 5, 0, 0 => 0x18380211460d810b51830844d460da60b51830847d460c26045003084010609a79757460c211460dc6d8518309a61460d6084518308401460c260151830845d460c26585
  | 5, 0, 1 => 0x183084554018308449c60c2114018308141830a611670c26a651a509a614309a78051a40c261460c28c451a209a61460c279f51830a179426985c0518f0c2114309a1005
  | 5, 0, 2 => 0x5060c211463ce698518308e114309a60051830a161460c2b44518309a79460c26ac518309aad466982d75743a5a61460c26aa51830a911460e869850060c42d060c21015
  | 6, 0, 0 => 0x18309a60060060c269e518308e69862860c26986000183084418309a60b618309a61e61830ad698618309a60461830a969860060da60b51ae0c269860060c2604518309a6d860060c269859c60c26986
  | 6, 0, 1 => 0x18309a626618f0c2698600309a6005
  | 7, 0, 0 => 0x60c26985
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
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
  | 0, 0 => 0xffff8f0000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffc00f000000000000000000000000000000000000000000000000000000000010207f0000000000000000000000000000000000000000000000000000000000ffc00f0000000000000000000000000000000000000000000000000000000000e03f8f0000000000000000000000000000000000000000000000000000000000efdf80000000000000000000000000000000000000000000000000000000000000000f
  | 0, 1 => 0xffff8f0000000000000000000000000000000000000000000000000000000000e0000f000000000000000000000000000000000000000000000000000000000050267f0000000000000000000000000000000000000000000000000000000000e03f8f00000000000000000000000000000000000000000000000000000000001fc0700000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffc000000000000000000000000000000000000000000000000000000000000010207f
  | 0, 2 => 0x3ff00000000000000000000000000000000000000000000000000000000000f03fff000000000000000000000000000000000000000000000000000000000000200f0000000000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000001020700000000000000000000000000000000000000000000000000000000000f03fff0000000000000000000000000000000000000000000000000000000000f03fff0000000000000000000000000000000000000000000000000000000000ffc00f
  | 0, 3 => 0x63c7800000000000000000000000000000000000000000000000000000000000acd9800000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fc3fff000000000000000000000000000000000000000000000000000000000080380f00000000000000000000000000000000000000000000000000000000009c387f00000000000000000000000000000000000000000000000000000000009c387f000000000000000000000000000000000000000000000000000000000053267f
  | 0, 4 => 0xffffff00000000000000000000000000000000000000000000000000000000005326700000000000000000000000000000000000000000000000000000000000ffc00f0000000000000000000000000000000000000000000000000000000000fff87f00000000000000000000000000000000000000000000000000000000009c000f0000000000000000000000000000000000000000000000000000000000ffff8f0000000000000000000000000000000000000000000000000000000000bcf9ff0000000000000000000000000000000000000000000000000000000000f33fff
  | 0, 5 => 0xfff87f0000000000000000000000000000000000000000000000000000000000df3e7f000000000000000000000000000000000000000000000000000000000050267f00000000000000000000000000000000000000000000000000000000008c1800000000000000000000000000000000000000000000000000000000000053267f0000000000000000000000000000000000000000000000000000000000e03f800000000000000000000000000000000000000000000000000000000000e03f8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe02a8d00000000000000000000000000000000000000000000000000000000000a9560000000000000000000000000000000000000000000000000000000000051000600000000000000000000000000000000000000000000000000000000001020130000000000000000000000000000000000000000000000000000000000f5400e0000000000000000000000000000000000000000000000000000000000e02a8d0000000000000000000000000000000000000000000000000000000000efdfec0000000000000000000000000000000000000000000000000000000000f56a9f
  | 0, 1 => 0xf56a8f0000000000000000000000000000000000000000000000000000000000e0000c0000000000000000000000000000000000000000000000000000000000102013000000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000001fd5720000000000000000000000000000000000000000000000000000000000ffd56e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002
  | 0, 2 => 0xabff10000000000000000000000000000000000000000000000000000000000f02a9f000000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000001ab573000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020130000000000000000000000000000000000000000000000000000000000e02a8d0000000000000000000000000000000000000000000000000000000000e0000c
  | 0, 3 => 0x63c7a40000000000000000000000000000000000000000000000000000000000acd9c80000000000000000000000000000000000000000000000000000000000eabfed0000000000000000000000000000000000000000000000000000000000fc3adf000000000000000000000000000000000000000000000000000000000080280900000000000000000000000000000000000000000000000000000000009c385b00000000000000000000000000000000000000000000000000000000001830530000000000000000000000000000000000000000000000000000000000532637
  | 0, 4 => 0x5bb7770000000000000000000000000000000000000000000000000000000000020420000000000000000000000000000000000000000000000000000000000094000a00000000000000000000000000000000000000000000000000000000009c385b000000000000000000000000000000000000000000000000000000000094000a0000000000000000000000000000000000000000000000000000000000f5400e0000000000000000000000000000000000000000000000000000000000bcf9db0000000000000000000000000000000000000000000000000000000000f32ebf
  | 0, 5 => 0xfd785f0000000000000000000000000000000000000000000000000000000000df3e7f000000000000000000000000000000000000000000000000000000000050221700000000000000000000000000000000000000000000000000000000008c1848000000000000000000000000000000000000000000000000000000000042262500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000c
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
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_15 : ∀ i, 15 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 15 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_15)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_10 : ∀ i, 10 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 10 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_20 : ∀ i, 20 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 20 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_29 : ∀ i, 29 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 29 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_39 : ∀ i, 39 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 39 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split z5_0 (range_split z5_10 (range_split z5_20 (range_split z5_29 z5_39))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_7 : ∀ i, 7 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 7 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_14 : ∀ i, 14 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 14 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 (range_split z6_7 z6_14))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(29, 13), (29, 21), (29, 25), (29, 28), (30, 14), (30, 22), (30, 26), (30, 28), (31, 15), (31, 23), (31, 27), (38, 6), (38, 34), (38, 36), (39, 7), (39, 35), (39, 37), (40, 8), (40, 32), (41, 9), (41, 33), (42, 10), (42, 34), (43, 11), (43, 35), (44, 12), (44, 36), (45, 13), (45, 37), (46, 14), (47, 15), (48, 16), (48, 32), (49, 17), (49, 33), (50, 18), (50, 34), (51, 19), (51, 35), (52, 20), (52, 36), (53, 21), (53, 37), (54, 22), (55, 23), (56, 24), (57, 25), (58, 26), (59, 27), (60, 28)]
def r1sG : List Nat := [29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 55, 56, 57, 58, 59, 60]
def r2sG : List Nat := [13, 21, 25, 28, 14, 22, 26, 28, 15, 23, 27, 6, 34, 36, 7, 35, 37, 8, 32, 9, 33, 10, 34, 11, 35, 12, 36, 13, 37, 14, 15, 16, 32, 17, 33, 18, 34, 19, 35, 20, 36, 21, 37, 22, 23, 24, 25, 26, 27, 28]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 16
  | 5 => 150
  | 6 => 477
  | 7 => 266
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd5d7661c6a1abb6b27e31e7b1a2b3509d292a3a9672c98b854ff98764bce8a56179b393609e57665cb96411462b287431aa291e30c6d543291eced91ee1bb23
  | 5, 0 => 0x457a8313450267fa4485107843799e9942dafab64104b3d53ecd5e923cf59fa73b7055253a32a99838b15cc537019ac232dec13331e4def23198629c30add8313097867d2f16a1f22e885dfe2e1292722d4616aa2ad806982ac4728a28ae18e0289c233c276e876a2733dbc4272248e825ec22f123c2733721de943220989ea8202215df1f78a0061f545cc81d14025e1c7e9ffd1be9e7da1b4356841905c3fe18b7e6441867deea17c6e7da16e2ff4416d59983168a1e3616124a0513afdb2613a9513d12dd842a1233000611e6f46f11d7cc691170c20a112956e211023f6a0f5f754d0b1c30760a0a630b0830d45e079a590005bbdc2b02e354b501a8b10f
  | 5, 1 => 0xb61d8054b3e5b81eb1ac1c95b03d7c2dafb2c6ceaeb9329fad35e4acab32f530a9131683a883222da7fed1d9a4362333a2ff1743a108416d9e8c9e819e5dc7819bef1ee59a5dece3924cf9fc8f4176b68b4204968aa2bc0a876fc54e866258168445423c8395b87a820efdfa81b6647b819c5b1b81183bb181098c6d80efd7b07eca5d7d7e5a75b37321442c72a6e3cb71db4ea26b1dbf986ac8a732696295bc6717990264f43d1b64962ebb643ed2a96203adb1604c2f1d5dd2cdec5cfacb9d5cda5e445c3bd1665a142d17596458f2589cee02571d0c425679599655a646f3541f6f63539a7a6e517775834c9c482b4ba12c15490f8e0446d0e326468718fd
  | 5, 2 => 0xf7c4505ae9d11ce7e831ed40e406eb44e29740cadfccedcdddfd709bd8ed1826d7f74de8d2175d9dce31cde1cbb7cc7fc90786fcc7e3e572c6f7d690c2f2f18fbfe6a6e8bfe0aea9bef72815bebc13a8be8c39b1b9eca76c
  | 6, 0 => 0x16f8a2b716b942b416b2e32c1665524716101a23160d7694154ed0c31536cb6113e9ada913b13c8e13115dd912f1e78d12dc1a0212b7be2112a2c4111287de69126f016b1240154c11f932bf11d3f4b7113550d410fdcf460fe9d28f0f7738da0f7412130f511aab0f47b66e0efb67af0dee402b0d0e33010cc42d5e0c5be1980bcd61570b8dbacc0b1419d90ae66c630a5a9dcf09f5ae2b08ee83a708c52faf08a115d8088b9c370868352707d033f8071ebcc606b6b9590629e3f6061ec7a905eabb9705a60b08051ad3df04e3ee6c0434951c03bc6c10039208d602cdd66e0207ae4701925d2d0181d8bf01766d8101753c12016f12a7013f60c60010041b
  | 6, 1 => 0x2c25485b2c076e612b6387552b0af04f2aef28452ae33e892a936c3b2a68e7fb29f7ba8529c07ba3294cfc6729450b27290561be28ff38532865253a281b220126aab89b268ef2fd265652fe2608ac4425eb7b9e25a5a00525999f732591c76d2577626024f266bc2424837a24009d1123c595ed2318ae5622d3c4e0229e4def2279c581220e8aa62199873d217ea90520d1f9c1208e87cc208180e4207a01a220179d6d1f9fd7081f6445561f511eb71f11a54f1e6c83fa1e04fa621d36d8aa1c970e8c1bb968751b59c8011af56c211ae7fbd11a81704b1a46ab791a4399e019af0e9618c3e95518856cbc1783d36c17744cf81769e4221702112816feec43
  | 6, 2 => 0x3fc476753f6a061b3f410f7c3f313b653ebf5c103e12c7723b7a7d2d3b6430643ad9d2103a8d85f339d4ef2839ab8d18398d44de397815b6395f96ae395acc263936b2b9389505f63846d2f037bf091a37bcebda379ef89d37529b8337495683373f3ec337128ea33710c81936ad5c4d3641940935ab712835a3a0cb35389f9734fe1ea634b7dd443465e45b3459aef9343628403376f899327a6dd9323bd53431fe05c631ee6b7b31a80884310afcac30918162305bb5122ff3c2772f5cbd842f27ccae2f161f872f0f0a0f2f0560702ef7ff242edf2e362e6c35b72e3e0f752e1a16992da924992d776fb92d73c7652cf5eb502cb458b02ca0d2d22c32132d
  | 6, 3 => 0x5ce0e9ea5cd1fa5f5c70547a5b4d1cbb5b45a6f85b385e255a2cc3f4589e80dc5896ffd458048aff5780f02c56c6742755c348e955819afd54b718e2544b60a4531589c75185174c50e906c74f780cbc4f690f5c4ec38c944db9c2c54d24b39b4cf01bbb4cea2c554c9daadc4c2526b84bd0eb074b6919fd4b3060ba4b1961f04ae5e9754aa4fd714a4de9fd4a48324d49a50a454978a404490b118a482ca655481447104780bd45476d8aaf471e576f47100617465d31f045ec42b745eb8b7045b3e40645701e22453d38a844b6ee2f43be6a8e43616eee434532bf42ed00d2426b628541d2730b417b9a4a4121eb9d40eb2da740d19f5740c4f7b8408dc430
  | 6, 4 => 0x7bdf88aa7a43b17a79e743ee7983600478c6f98a779a8f9a7763250376f1123b76b7804a7603a2dd7522b5f774cf0ef9747f652874391d8f73f22cab7341d9d6724a28ca715349d87116393b703bd3726ff14a9a6fcecbca6f11f65b6e4ea9736db1f2b26d70ac7d6d3049b76d11c6576cfe7e6f6cedc8756ceb68816cc1acb76b9f4e406ac84e426ab20ffa6a4c55d86a36bc496a081d1269aa60c36915d84d68b84301689eda76684b836e681de9dc68155dca67f9790a67848dec6539ae4664be282364afc7f863e8e7d0633d0b9862d8cb5d62b100ea62af288e628562b161a039b760b20f5b60956ca76046d9e55f6df6ac5ea41ea85e46b5315dc250ec
  | 6, 5 => 0xa39dd200a2c78c72a22bb6c1a19c8a8ba0bf45979fa8567c9f67cab99eda370b9e0d9f229dc1a8b89d70937f9d132a089c8c23ff9c1628249b5bb1f19b27dcd09af07c7b9989660c992a33c9973426a296e3c84d96d5b93495ba23469558991a948155ab9455e6db93103986923b94a0919d96c19180cfe5917016bd90857e208fc23b448f8758ac8d517e338d3896d58ccae75c8c848aed8c7d340b8c1b82d38ac1d5438ab2318f8a7a9db88a72c7c088bd926385d6dadd85bc2eb185478094836fb0fb8341e6cc8285088f8277192480f5fc9980ad4d1480a2987a801b2c617fb5ccba7f9e142e7edd4d4e7e6b005c7dffcae67da655b47cdf2d337cbcea42
  | 6, 6 => 0xd931b023d9302160d72af889d4686c5ece5d270ecb1a2b04c9f55571c8bad58ec81312a9c802f5cdc529e424c416c343c393d79fc2aec2d5c1438dfbc132758bbfb9dd08bfa3b8d5beff635cbeea596dbc9fcb20bc12611abbf07120bb6563aabb61a7a0b878f4a0b7beecdcb730488db711908ab68c435eb5a0a8acb533f09fb530b720b4f26a23b4c8bb29b2614162b244fabcb23f27e3b1f63de9b1a7c4f6b0af902baf1922c0aeedc4f7ae809003adbd7e87ac2f3536ab28cf69aa939139aa5dbcceaa4d43a7a8dca043a893362ca838429ba76b4f4da70aed3fa6ff52c9a69b6edfa6768364a651a406a5dcee7fa5af1f2da473baa0a431f6aca406231d
  | 6, 7 => 0xfec627fefe265f62fd93ab53fcda5616fa80a179f9d08faff9c8911ff78944b0f7751f32f7276be1f5232901f308600ef01d6f7dee58be30ee1f2b3eeccd7a93eb412c1eeb191113e965cbc5e85bc3b8e60feb89e44e20b4e3fb0dd6e0e275e3de236814dc0fa01edbc07111da3fbdddd9bc2e31
  | 7, 0 => 0x2cc710002c9d909e2ad2a9b429a772d928a5bcb426f8d6fa26c5dee72616df2125db464a25029ba324c4815c241a19e723bebf212232fccd21f40ce01eb180c41e135a8d1dbf2e791d1de2b21c02e4e51b96e8611ae5543519c3701b1983ef5b196939d2186b8f5c17c2485d17802805161ad83315f3584814c25be7147be17a147387c814445611131d3b5412895f39122bc8a910ea986710d62296108d2ef0108cbea2101b3e7b0f52f7e70ecd7e060de1f81f0db3a33c0d359d660a3f1533093db6800934282e088c92c20766c93f063f5ebf05a02dba059994e1046cf47e0451cc9a043b1bdf041be4ce0402104d02c7e1c601c0cf2f0122554d00653881
  | 7, 1 => 0x52652dd551726d4d51529dc4509cfade5036a9804de98c734d2885244cae6cf64c50a0f34b8b4c2a4b550f7149dab08a49579d5148a30f4847a51ae0479295b946f3f1d6467f515d45db640945d1eda14541e84844aae8624433319843cfd02242a809fe419260b740fd5c893fd89f2f3f11611b3cc117773ca8ff913c0c48d03c05e1c63bcc4b8e3b9517d93b5dde5d3a9cdd1a3a2919be3922a4603889bf72381d549c37c1649335db239335c89bc93578c84e35672767352ef43834bd92e333ac49493357dd2733513a60333c765832c6a5cf31b30d7c315f0dca313507a630c2219f30b17a1b30a94148304644a5301873802fdad6522e97aff22df05a09
  | 7, 2 => 0x8e6f71098d8425078d44af8b8b607f798af19b8f8ae474e18ac1d3288a78f12b89bfb9c8857337a783b31a7d83199136824ebd7680e178188077f7197db3707d7db0481d79fc07f679a3e8de79200ff078e4682f780e4084773a3b4c76d9ecb1768bc9317437449d71631f676f7a8d556f36b6b86f0d25076e85e98a6d7b8cdc6d08e2276bf88c416bee9c076aae48df6a75398c69415288690b0d3968c0f37f68b3dea46640f86d655e0be16438425e6430b85d63d8096f63b2ef38618d750561279f2a5e4f53365e4e7aea5be34c245bcd8fcd5b92ecf35a72328059bf3e13595bb8d458bcfd23572c39ee560409b2555e780a54552b86538ed0be5310cae8
  | 7, 3 => 0xe4bfa865e45de151e407de2ee183f5d5e173acfedefad26fde7c5035de355179dd3b2710db27b5cbd6dad02ad62a8a16d5f72ec6d423db70d24ac501cdc8ba32cc669043ca94fea2ca5b3b4dc9d81675c7abb727c54d108ec52293c1c3101f35c18ac36bbffa0036bc79815cbc327097bb5f66ffb9653685b7f96484b7aa7e56b7794bf6b2a876d2b19e29acb1838f47afd73875ad259200acd99b96ac0f0adeaba7945fa9bb98f1a888922ba831e22ca7cc66c2a6ea9da8a6bea662a4ef5610a3ac4ce7a304b735a1232981a0c6aa12a022680c9cee05e09c26fc249c0a3ca09b9526e997e4107296f519d995546bd0950b535294ffe11f9492ddb291869cbe
  | 7, 4 => 0xfb32252bf2c5148df1dccc71f071128bef7f27d4ec4ae460eac36ef1ea15debbe9a376e3e7baf5ff
  | 8, 0 => 0xfe971ab2f92dd199ee12c54de5f2c308df3078b4d43a869fb749d50ab40748eeb03b1c5fa42346309990e4098ff96af677cbd1825d017f515a785beb46d957713ef2c9303d084ce71957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee00ee00ee00ee00000000000000000000000000000000000000000000000000f0c0c0c0e0c0c0c0000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f0c0c0e0e0c0c00000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 1 => 0xf0f0f0c0e0e0e0c0000000000000000000000000000000000000000000000000e0f0c0c0e0f0c0c000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xffffff0000000000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000e0c0f0c0e0c0f0c0000000000000000000000000000000000000000000000000ffc0ffc0eac0eac0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 0, 3 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f0000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000f3f0f3f1f3f1f3f
  | 0, 4 => 0xffccffccffccffcc0000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffcccceeeecccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0f0f0a0a0f0f0000000000000000000000000000000000000000000000000feccfecceecceecc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffff000000000000
  | 0, 5 => 0xf0f3f3f0f0f3f3f000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000efccefccefccefcc000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 0, 6 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 0, 7 => 0xff0000ffff0000ff000000000000000000000000000000000000000000000000ffffffffeeeeeeee0000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000f0f00000a0a00000000000000000000000000000000000000000000000000000f0f0f0f0e000e000
  | 0, 8 => 0xf0f0f0f1f1f1f1f000000000000000000000000000000000000000000000000eeff0000eeff0000000000000000000000000000000000000000000000000000f0c0f0c0e0c0e0c0000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffcceecceecceecc000000000000000000000000000000000000000000000000f0c0c0c0f0c0c0c00000000000000000000000000000000000000000000000000000ffff1111ffff000000000000000000000000000000000000000000000000efefccccefefcccc
  | 0, 9 => 0xf0f0f0c0f0f0f0c000000000000000000000000000000000000000000000000000ff00ff0fff0fff0000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ffffe0e0e0e0e0e000000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000033003311331133
  | 0, 10 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000f0e0f0e0e0e0e0e0000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000ffff0000f0f000000000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000fffff0f000000000
  | 0, 11 => 0xffffffffff000000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000f0a0f0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eeffcccceeffcccc000000000000000000000000000000000000000000000000e0f0e0f0e0f0e0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc
  | 0, 12 => 0xfffffff000000000000000000000000000000000000000000000000000000000ffffff00ff0000000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ff00ff00e000e000000000000000000000000000000000000000000000000000e0e0f0f0e0e0f0f0000000000000000000000000000000000000000000000000ff00ff00ee000000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ff00ff00ff00aa00
  | 0, 13 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000eee0eee0e0e0e0e0000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fff0fff0aaa0aaa0000000000000000000000000000000000000000000000000ee00ff00ee00ff00
  | 0, 14 => 0xe0e0e0e0e000e00000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffc0ffc0c0c0c0c000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffffffffee00ee00
  | 0, 15 => 0xf0000000f0000000000000000000000000000000000000000000000000000000ffffff00aaaaaa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fcccfccceccceccc000000000000000000000000000000000000000000000000ffffffcceeeeeecc000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000a0f0a0f0a0f0a0f0
  | 1, 0 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0f5f5f5f5f000000000000000000000000000000000000000000000000ffcccccceecccccc00000000000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000ffccccccffcccccc
  | 1, 1 => 0xffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f000f0f0f000f0f00000000000000000000000000000000000000000000000000f0f0f0f0f0f0000
  | 1, 2 => 0xff00ff00f000f0000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000f0f0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000af00af00af00af00000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000fffff0f0fffff0f00000000000000000000000000000000000000000000000003333333333333333
  | 1, 3 => 0xaaff0000aaff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000ff00ff00ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00
  | 1, 4 => 0xff00ff55ff55ff000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000003333333333330000000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa
  | 1, 5 => 0xf0f0f000f0f0f0000000000000000000000000000000000000000000000000003330333033303330000000000000000000000000000000000000000000000000afafafafaaaaaaaa000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 1, 6 => 0xf0f0f0f0f0f0f0000000000000000000000000000000000000000000000000003333333330303030000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000eeeeee00eeeeee0000000000000000000000000000000000000000000000000000000f0f0f0f0f0f000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ffffffffaaaaffff
  | 1, 7 => 0x1111ffff1111ffff000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffff0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 1, 8 => 0xcfcfcfcfcccccccc000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000aa00ff00aa00ff00000000000000000000000000000000000000000000000000efefefefefefefef000000000000000000000000000000000000000000000000afafafafafafafaf00000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 1, 9 => 0xabababababababab000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000ff00aa00aa00aa000000000000000000000000000000000000000000000000000000333333333333000000000000000000000000000000000000000000000000fffff0f0ffff00000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0
  | 1, 10 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000f0f0f0f0f0f000000000000000000000000000000000000000000000000000000f0fffff0f0fffff000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000
  | 1, 11 => 0xaaffaaffaaaaaaaa0000000000000000000000000000000000000000000000000505050555555555000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000ffff00ff00ff00ff000000000000000000000000000000000000000000000000cccfcccfcccfcccf000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000fa00fa00aa00aa00
  | 1, 12 => 0xff00ffffffffff000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000cfcccfcccfcccfcc0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffffffffafafafaf000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000afaf0000afaf0000000000000000000000000000000000000000000000000000fffffafaaaaaaaaa
  | 1, 13 => 0xff00ff00ffffff0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000fafafafaaaaaaaaa0000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000ccccccccccffccff
  | 1, 14 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aaffffffaaffffff000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 1, 15 => 0xff0000ffff00000000000000000000000000000000000000000000000000001100110011001100000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000ccccccccdddddddd0000000000000000000000000000000000000000000000000f0f0f0f0f0fffff00000000000000000000000000000000000000000000000000ff00ff00ff0000
  | 2, 0 => 0x55005555555555000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000ffccffccaa88aa88000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000c0c0c0c0c000c000
  | 2, 1 => 0xaaaaaaffaaaaaaff0000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000eeeee0e0eeeee0e000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000000050505050000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0
  | 2, 2 => 0xfcfcfcfcecececec000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a800000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000afffafffafffafff
  | 2, 3 => 0x1010101010101010000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c00000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000000000ff0000ffff
  | 2, 4 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000000000055005500000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000fffffff0f0f0f0f0
  | 2, 5 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ccccffffccccffff00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000fcfcfcfccccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000
  | 2, 6 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffff0000ffffffff0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f0f0000000000000
  | 2, 7 => 0x33333333000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000000303030303030303
  | 2, 8 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ff00000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48140419401814041840b8582a14401814041340181424114018280410401814040f401814020d4018141c0d401828040c402808020b401828040140481410074018140406401814040440180802004
  | 5, 0, 0 => 0x181404100ca80c5a0816055406050104056a0302808102a50180852240a285c0a280a85140605138084ca2502808100b501808482300280c0a02110214060a010842aa200f8203c145018740a190aa80c0a100e03540a020a85036a0302868100d5
  | 5, 0, 1 => 0x18fc10150a28f8060501041406051b8a02aa03028200e3d5018f00a0803a80c760212051406051d0d02aa0312814100d501814043912280c0a021c055406051b8d82aa031a80868155018cc043218a80c0a271802140605010705ea03170200e155
  | 5, 0, 2 => 0x1814040c24a80c0a020412140633010c832a03028082a4750189c041900280c04082305540003028088a803029100419501814421506a80c0a1a18021406052180810a0302808841c501808101520a80c0a02200c540a190a83416a05010842a0b5
  | 5, 0, 3 => 0x2808ae150a280c0a022b0554060501070aaa0501064a80b501814041929a80c0a02040054a4021205016a0301054285152801474150a280c0a022787140633040c81aa0302890284e5010202a1426a80c9802258914064a028082aa3301020640b5
  | 5, 0, 4 => 0x181488022b280cc202060514064c300202aa5f0b8202a14501814883004280cbc020c855406050117448a032e014041952d88004190aa80c5a160a8514060501020b4a03028081832501814b21506a80c0a022c06540652120501aa03170a02a145
  | 5, 0, 5 => 0x182804190aa99c0a110a85140605138641aa03330202a145018144e0210a8144e020c82d40633028c010a03028083265501828041518a80c0a640c85540605010300ea0302848040850181404630aa80c0a270801d40605310202aa030291010075
  | 5, 0, 6 => 0x19786e080aa80ca4020c855406521d09028a71010202a14538014d4080aa9b80a0237855406300405400a6e02808da15501814046c0aa80c0a0200855406020a89800a6b029a848145018940a0200a80c0a6908855406083405400a0a010202a0b5
  | 5, 0, 7 => 0x1814047c04280cf605010214067a011e42aa0302808487850181404770aa80c14300405540605010dc8aa730194804245018144e083b280c0a7508851406080a850e8a73018140401501808e4150a280c5c11120514a43a3785428a0314890280d5
  | 5, 0, 8 => 0x1814105a06a80c0a82010214062d3e8642aa0501020a88150181500020ca8240a020407140a020e15416a0501030380b5019700408192978d4280a85140a020a89816a0301040380050181404192a280c5a7f120514067e3e8202aa03010d048005
  | 5, 0, 9 => 0xa021a09016a030280848835018f00a020ca80c32150680140605320202aa030286804315
  | 6, 0, 0 => 0x291004080a02d8060506054280d60180810244600180605010204215645814046f0a851806051b9f4101560181514020a85180605012242a1460181404150a22180687010202a0060181404080a88d81205010202a1463980c0a860105580605432140415602808101505a05908023785428006
  | 6, 0, 1 => 0x3980c0415188018060504054289760181404080aa5980605010212a1560181404940a85187c05010202a0b60181404080aa4d80003028e84814501a1c0a020424180692010202a1463980d22022585587c03028083215642014046f0a2418068f01054288e60181410190a83580605012342a146
  | 6, 0, 2 => 0x18cc0a02040c980a0208890280b61f00c0a080a83580a0204070a80b60181404080e14d8060550008101560181410154f8358069e028093a146028202a9c0682d8069b0112c2a1460181404080aa698e60501020480b60181488080a0358062d02844481463980c0a300405580a990405428986
  | 6, 0, 3 => 0x1aa40a020405580605010d02a3160181404193c85580605012a03215601a780a020e05580605010202aa7653014886a0405180605260082a31601814040852851806055205428a360180810152480180a0204055180b63980c0a02480c5806050102028a26018143e0812051806050128448146
  | 6, 0, 4 => 0x3980c0a021b055806050102028ae6018140415568c58060504055180d60000c0a270401d4065e01054283160181558080a8518060508890280d60181556080a8518063302808181c60181548240a0358b6200105428316018143e080f0518060501160101c6018140408550558e60302820480d6
  | 6, 0, 5 => 0x2d88004080e0558063330808101463980c5a7d0405591620010202a1460181404085a055806052900848146018143402040558061d0412c2a1460280810530a02d8060513808383160181404150a2cd80652011bc2a1460181564020c85580605012c4381565800c0a020405580605012bc48146
  | 6, 0, 6 => 0x53014d4085c05180605010642a2660181564110e05580605012dc2a1462d8803e080a8518e60204054000b60181404080a2d980687028082a3160197804080e05593c0501054280b63980c0a02140558065c02808101c6018156a020c85580652010204814601808108c4800180605010202a836
  | 6, 0, 7 => 0x18803e080a851806bd028082a1460181404240a239806bc0280810146018b8fa080a8518be05350202a1460181576020405580633028081007601a78a4020a851806ba02808101560187c10150a001806055c8442a1463980c5c02040558062e4280810156018150c4401051806050414c280d6
  | 6, 0, 8 => 0x18b4bc080a85180602040c82a0060293004080a82d90805011bc381560181404080ab0d8060501021845360181404081227180a020ab04620b63980c6a02040558e603040541a00653014d40812051806050109028c0601a780a150a0358e60501021200b60181404080aafd806055f0200e156
  | 6, 0, 9 => 0x18140408638518e60302821200d60181410c60a8358bc0204054280b66280c0a300405580a0208054280b63980c0a3a0405587c050102150156019f80a02040558062001020641564201404240a02d8060501055883160280810340a82d806050f8202890601814d4111205180691028e82a146
  | 6, 0, 10 => 0x1b300a020405580605040d02a0d63580c0a021205187c03028c0101560181404080e195806050132c10156018144e020e065806050102028ca601814044b0c85580605260202a0d6018140415248c5908032900848146018142ac118835806c90112c2a1460181404150a32180ab208854280b6
  | 6, 0, 11 => 0x18082a8c1880190e05010202a0b63980c0a021a091806910105428d266881410150a34180605010202acf60181420150a03580003028082a2650000c66050106540605010582a146018147408670519080302890280d63700c0a020c85580a2701020380b62d88010150a03580605013342a146
  | 6, 0, 12 => 0x6b80c9802040558ce05010202a1463980dac05010218060501021aa1560181404d4040558000302808181c5018b404d30a85190852011bc2a146018157644010218e0030280810156018144e080e0358e6030286804086018140437040918065201020289060000c0a3004055406054300848146
  | 6, 0, 13 => 0x180848141880180602148202a1460181404080ab75806dc010202a1463981404151882d806024485428006629700a02040518060204054460063980c0a0225891806910112c4814601a1c0a080a835806db028202a1460180810070a8018060501021b414601815b2150a035806050136010156
  | 6, 0, 14 => 0x181404320a8c58060501020721560280810152482d806e00280810156018144e020406580605010642a4960181404080ab7d8060a01020381560181404080ab798060229850620062d80c3a080a8518060501021389060181404150a0bd8062d028083215653014d4080a2418061d6b01410146
  | 6, 0, 15 => 0x181404420a85180605013a4101560181404285c05194c0302808321560181404087405187c030289c040865301410150a39d80605010642a0d60181404080ab998060501021ca1460000c04190a801406050102048e467180c0a020a8c580605013882a496018ec04080a8518060501055c2316
  | 6, 1, 0 => 0x102048140002d96003010202a0060181410150a3bd80605010a048146029a810150a3b98060505008101563980dda02040558067d0405428ec6018202a8c068018062d3e8204814601a78044b0a85180605013ac102463980c0a02043a980605010dc10906018150c020a241806520105428316
  | 6, 1, 1 => 0x18144e080e01d80605010c83215601930040825855806f20280810146018141015788358e6030280818156018140434258558060501055383160194804080e055806020a240620060181404e20e0558062e01020481463980c0a0210855806050109028f060181404c20a8c5806910112c28906
  | 6, 1, 2 => 0x1814888501021806050105428f9601814040829b05806050405428f8601814044f0a8518060504054284e60181404081230580605011a83215601bdc0a020c855806020405400e460181404f60a8518060504055ea0d60181404080abd180a02040c82a0b60181404f30405180608120501a006
  | 6, 1, 3 => 0x1814041c298c58060501054aa1460180850150a0018065e010a02a146018140428800518a40204054280b60180810150a3fd80602758202a0060181404080abf9806fd0405428fc60000c0a1a0102140605010702afb60181404084839180a023785428f060181404087d055800030280868245
  | 6, 1, 4 => 0x181404080ac1d80706010202a1460180811050a001804080a240000b60181404280a24180605010202b0460181404080ac0d90805013acde156018b40a08038558065204054280d60181404240a3498062d3e820289060181404eb042418060581008101560181405010405580605010202a816
  | 6, 1, 5 => 0x181404080ac2d98a0302808421560181404080e15190803028083215601814040860a418060585008101463980c0a020414d80605010702a26602808a6141882d806058480810156018202890068018060542808102460280848141882d8062e010202890601808101560801806050102210156
  | 6, 1, 6 => 0x181404eb0a8c58060501308a63160181404080ac418061d4f0142a1460181404080ac3d8b6032600810156018cc0a080e03580005010642a0b50181404080ac398060501020f21561f00c0a021085594c17028202a146018140408868558060225854290c601814041518b91806020e05462006
  | 6, 1, 7 => 0x2d87440080a8518062e0105428316018144e02041258060501064da1563980cbc0204055806050131c283160105428310002da24030280810156421cc0605010918b6731000810156018146e080a8358060543054280d601815000204071800030280842155018b4fa150a0c5806050105429116
  | 6, 1, 8 => 0x102038150002d9087302808de1560181404280e0558062502930040860180838190a801806150a0c41a0060280a26150a3018061d040542800601874bc080a85180a020a240620b6018b4fa080e05580605011bc3215601814047f1205194c05431a82a1460181404080a8998069125854280d6
  | 6, 1, 9 => 0x1808101475001806dc010542831602809d6080a82d806080e0541a0060180810150a4618b6200134c2a14602808481405b0190805011bd9c1460181404080aab5806050145c101568b00c0a0212051806050145410156018b804080e0558060501020181c64201572020a8518062d0405429146
  | 6, 1, 10 => 0x1c7804080a85190803028086815601b580a020a0c580605011f4321561700810150a02d80605010223a1464201404150a471806050146c321560181404088d051806200134c2a1460280850150a02d8dc0302808101560181404080ac658063c02808101c601809a6150a00185a7d04054280b6
  | 6, 1, 11 => 0x18140523040558060501051d4316018a410150a0358060208890280060280838151882d806521d0202a14601b580a0204071806910112e441460191004080a00180721010202a14601c800a020a85180605010202b1f60280810156082d80605013942831604054280d0002d98a030280818146
  | 6, 1, 12 => 0x530150a6a0405580605010642a0b60181404210e0558060501498101567180c0a020405590805011bc481460185cfa080a85180a020e0642a0b60181404190a8c5a4a03028086815601a44a4020a85180605010202b2460181404081a091806050114d823160181410156f835806050109182316
  | 6, 1, 13 => 0xa020a954280b60280810190a82da2c050105429276018140408610558be03168202a14601814040816055806050102068906018b4107f0a8518060501305203163980c0a02298c58e60302808483160280810147502d87c03028082a316
  | 7, 0, 0 => 0x1a780a020405428e00018cc0a02040718e60302808fa080ab9cc0605010202a0070000c0a022985062c5b0188004080a851c060501020961c0ab80e5205010202a1470181564080a8501ae000181404240a0c5806d60288004080a380c0a02940202a1472d80c04080a85000ea60181404080a241c0605010202a148e38000605010200e156
  | 7, 0, 1 => 0x1bf404080a85000e030280810110a241cb6051000810150a380c0a0204055823174200c0a023785428e0001814043704055800000181404190aa8000605430082a14601814052b0405428e030e81440080a851c0605010202a1495380c5a05010542831701a440a020405120e03011a810150a001c0602040442a140039cc06051000810157
  | 7, 0, 2 => 0x1404081205016c03010225a150a001c060501020381524b80c0a020a850620d7018740a020405428e00018082a14188018062d02808101c0ab80c0ab2040442a1470181404080a851dce030280810150a4b1c06050102020150a380006910112c2a14601814bc020405428e8401814040812051c0605011a81014483814040825854280b7
  | 7, 0, 3 => 0x181488020405428e840180810150a001c0691028082a1418ba98060501020381571681404080a85016e0302808101c0a835c0003028081015723000060504090280d60000c04080e05400c032801404080a851da2030280810150a380c0a080a8501ad070181404080a851cee8402808106f0a851c000302808289018b29806050105428317
  | 7, 0, 4 => 0x4200c0a020405120ea6018b40a080a851c0605010202a147e38000605010a02a1466280c0a270102028e0302808d4150a0c5c0627010202a1400380c0a0208854283174580c0a020405428e00018b4fa080a8518062d028202a1406b8000605013ac10156018144e020805428e73018cc0a0204055c060501020de240a39cc0605010202a317
  | 7, 0, 5 => 0x181532020405428e000280810144802d806050102260150a380c0a0204055180079780c0a020405428e030280810150a431c06050102038320aba980a0204054280b70000c5c020405428c730181404080a82dc0a0204054280d05b80d2205010203815701814052e0405428e0302ac8044b0a851cb6030287c10150a380004080a850000b6
  | 7, 0, 6 => 0x181404082985428e030280810240a001c062d0282022150a380d1e05010542831701808106f0a85000e910280810150a02de6605010202a1405b800060504051200d60181404150a0c664e000181474080a85180605010202a1493b80c053104054280070000c0a020405582c00018202a140680180605011a8101c0ab80dee050102038157
  | 7, 0, 7 => 0x8b00c0a020a85062e3e3980c0a0204055c0605520202a1406ba100605010542831701a780a200105428ec53980c0a0204055c06050116010150a380d220504054280d70181404083785120e05011a810150a02dc06050128410150a38000605010702a3160181440020409028e5b0181410150a035c0605011f410240a381404082a054280b7
  | 7, 0, 8 => 0x1880047d0405428e03011f410150a001c06053080810150a3b5ce60302808101570185c0a020405428e840181404080e055c000302a1404080ab00cb805010202a14701814a4020405428e00028082a141882d800030280896240a300c0a02042bc2a147018144e020a85062e0001b580a020405180605350202a1406b80c0a0808854280d7
  | 7, 0, 9 => 0x181404081205062e0302ac804110a851c06050144c10150a380d0e0510008101574201404080a85016e0302808de150a0c5c060504054280d51b80c0a6a040442a1473980c0ab2010202ae030280810150a301c0605011f4101448380c0a0204051200070181404080a8511ce030280a62150a0c5c000501020381505b00006050107032156
  | 7, 0, 10 => 0x280a62080a85016e03010202a14003f1c00030280810190ab0000605010302a1461f3140605010202ae730181404081a055c0605138202a1406b80c0a0204090280b73980c0a4c010202ae0302808106f0e055c06910280811220a3a100652010202a1470289c04080a85016e030280810530a0c5c000302808101475300c0a020405428657
  | 7, 0, 11 => 0xc0a020405518c03010202a140002dc0605011f4101c0aba100605590082a1470000c0a080aa701ac0302cd404080a851c060501020289018b800e603028081024601814051b040702ae001f00c0a020405580602040542831003814040837854280b701814047d0a85062e7301814040825855e68030280810150a3a980605010a02a147
  | 7, 0, 12 => 0x6280c04080a85000e03028202a1406801c007301808101500300c0a020405428f070181405390405428e05010202a1405cb1c0a023e8202a1405b80c0a02040a02a1470000c0a020414c28c030280810150a4e1c062d029f410150a3cdc0605010202a1473980c5a05010202ae030280a6c080a851c060501020289005b80c0a020405429147
  | 7, 0, 13 => 0x9e80c0a020405428e0302808101c0a8c5c06050114c2a1418b80c0a020a850620b70000cbc020405428c004200c0a02120518005b1000810150a3000060501020681560181404150a0c64ee00018140415608c5806059e00810150a3800e60302808109060181564020409028f3b0180810150a001c0605010202a149d3a98e6030280810157
  | 7, 0, 14 => 0xc0a020405492c030280a80080a851c06050102038190ab80c0a0204054293f76280c0a020a85062e0302809d60837855c007301814041518b00c0a02041502a1470280810150a0c416e0302808104b12051c060501020381505b80c0a023792c2a1470181404089f05428e0042014046f0a8518069b0280810150a380c0a020405428d27
  | 7, 0, 15 => 0x181404080e2a02ae030280811410a851d4c030280810240a3b140a0204054280b72f80c0a020405428e003981404080a82d8060501020fe150a3a100605010219c1475300c0a02042e028e034781404080a851d08730181404080ab8f8060501020381570181404080a851d8e0316814040812051c06054000810150a380c0afd010202a147
  | 7, 1, 0 => 0x24a730181404080ab9cc0605010202ae47018b40a020405120e050144c10150a02dce60302808106f0ab80c7805010202a1470280810150a02d80e7301814053104055c0605a100810150a3c580605010202a147
  | 8, 0, 0 => 0xc0a020a85062c000181404080a24194c030280810150a380006020405428006018b40a020405428e0001814040812051806050102096150a380c0ab2010202a1476280c0a020405428e003980c0a020405580605010202a1405b80c6605010202a1470181404080a85062e030288004080a851c0605011f410150a380c0a020405428007
  | 8, 0, 1 => 0xc0a02041bc2a1470181405310405428e000280810150a02d908030280810150a380006050102038156
  | 9, 0, 0 => 0x605010202a146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c00079f807ff000000000000000000000000000000000000000000000000000218006001ffff0000000000000000000000000000000000000000000000000003ffff800007ff000000000000000000000000000000000000000000000000000218007801ffff0000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003e0007ffe07ff00000000000000000000000000000000000000000000000000021f806001ffff000000000000000000000000000000000000000000000000000000007ffff800
  | 0, 1 => 0x21f807e01ffff00000000000000000000000000000000000000000000000000001f806001ffff00000000000000000000000000000000000000000000000000001fff8001f80000000000000000000000000000000000000000000000000000021f806001ffff00000000000000000000000000000000000000000000000000000000000007ff0000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000003fffffffff80000000000000000000000000000000000000000000000000000021f807e01ffff
  | 0, 2 => 0x3fffffffe000000000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000001987861e1fff0000000000000000000000000000000000000000000000000000156665999c70f000000000000000000000000000000000000000000000000000018007e01ffff0000000000000000000000000000000000000000000000000003f8007fffffff000000000000000000000000000000000000000000000000000200007e0007ff000000000000000000000000000000000000000000000000000218007e01ffff
  | 0, 3 => 0x3e0007ffe07ff0000000000000000000000000000000000000000000000000001987861e1fff00000000000000000000000000000000000000000000000000003fffffffe07ff0000000000000000000000000000000000000000000000000001de7e79f9ffff0000000000000000000000000000000000000000000000000001e07f81fe07ff0000000000000000000000000000000000000000000000000003f8787fffffff00000000000000000000000000000000000000000000000000001e007801ffff0000000000000000000000000000000000000000000000000001e7ff81fe0000
  | 0, 4 => 0x3f8787fffffff0000000000000000000000000000000000000000000000000003e1ff87fe00000000000000000000000000000000000000000000000000000003ffffe1e1ffff000000000000000000000000000000000000000000000000000018006001fff0000000000000000000000000000000000000000000000000000016007e01ff0f0000000000000000000000000000000000000000000000000003d8787ff9ffff00000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000003ffff80000000
  | 0, 5 => 0x1e07f9ffe00000000000000000000000000000000000000000000000000000003fffffffe07ff0000000000000000000000000000000000000000000000000003fffffffe07ff0000000000000000000000000000000000000000000000000001c000000007ff000000000000000000000000000000000000000000000000000018007801ffff0000000000000000000000000000000000000000000000000001f87879ffffff00000000000000000000000000000000000000000000000000021fff800007ff00000000000000000000000000000000000000000000000000021f807e01ffff
  | 0, 6 => 0x3e0007ffe070f00000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000003ffff800007ff00000000000000000000000000000000000000000000000000021f807e01ff0f0000000000000000000000000000000000000000000000000003ffffe1e1ffff0000000000000000000000000000000000000000000000000001de7e000007ff0000000000000000000000000000000000000000000000000001e07f81fe00000000000000000000000000000000000000000000000000000003e0007ffe07ff
  | 0, 7 => 0x3e0000001ffff0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000000787800000000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000003e0007ffe07ff00000000000000000000000000000000000000000000000000021f800000070f00000000000000000000000000000000000000000000000000021f807e01ffff
  | 0, 8 => 0x1e07f81fe00000000000000000000000000000000000000000000000000000001dfff800007ff000000000000000000000000000000000000000000000000000218007e01ffff0000000000000000000000000000000000000000000000000003f8787ffffff00000000000000000000000000000000000000000000000000003f87879f9ffff000000000000000000000000000000000000000000000000000218006001ffff000000000000000000000000000000000000000000000000000000007ffff8000000000000000000000000000000000000000000000000000001fe7fe1e1ffff
  | 0, 9 => 0x21f807e01ffff00000000000000000000000000000000000000000000000000001fff8001f800000000000000000000000000000000000000000000000000000000007fffffff0000000000000000000000000000000000000000000000000003ffff8000070f00000000000000000000000000000000000000000000000000021f80000007ff0000000000000000000000000000000000000000000000000003fffff801ffff00000000000000000000000000000000000000000000000000022181860600000000000000000000000000000000000000000000000000000000078780000000
  | 0, 10 => 0x21f807e01f80000000000000000000000000000000000000000000000000000021e007e01ffff000000000000000000000000000000000000000000000000000018006001ffff0000000000000000000000000000000000000000000000000001987861e1ffff0000000000000000000000000000000000000000000000000001f87fe1fffff00000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000001e07ffe01f8000000000000000000000000000000000000000000000000000003fffffe01f800
  | 0, 11 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffff800007ff000000000000000000000000000000000000000000000000000216007e01c70f0000000000000000000000000000000000000000000000000003ffffe1e1f8000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000001dfffe1e1ffff00000000000000000000000000000000000000000000000000001f807801ffff00000000000000000000000000000000000000000000000000039ff861e1ffff
  | 0, 12 => 0x3fffffffff8000000000000000000000000000000000000000000000000000003fffffffe07ff000000000000000000000000000000000000000000000000000000001e1e00000000000000000000000000000000000000000000000000000003e0007ffe07ff00000000000000000000000000000000000000000000000000001e007e01ffff0000000000000000000000000000000000000000000000000003e0007ffe07ff0000000000000000000000000000000000000000000000000003ffff800007f00000000000000000000000000000000000000000000000000003e0007ffe07ff
  | 0, 13 => 0x21f807e01f8000000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000001e007801f8000000000000000000000000000000000000000000000000000001de0079f9ffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003e0007ffe00000000000000000000000000000000000000000000000000000003ff807fffff0f0000000000000000000000000000000000000000000000000001c0007ffe07ff
  | 0, 14 => 0x1e007801ffff00000000000000000000000000000000000000000000000000023fff8607f8000000000000000000000000000000000000000000000000000003f8007ffffff000000000000000000000000000000000000000000000000000001ffffffe00000000000000000000000000000000000000000000000000000003ffffffffff0f00000000000000000000000000000000000000000000000000021f8001fe07ff0000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000003ffffffffffff
  | 0, 15 => 0x20000000007ff0000000000000000000000000000000000000000000000000003fffffffe070f0000000000000000000000000000000000000000000000000003e000000007ff000000000000000000000000000000000000000000000000000398787fe1ffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffff801ffff00000000000000000000000000000000000000000000000000001e00000007ff00000000000000000000000000000000000000000000000000001f805801ff0f
  | 1, 0 => 0x3ffffd999c70f0000000000000000000000000000000000000000000000000003ff807fffffff0000000000000000000000000000000000000000000000000003f6667fffc70f0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000001e07f81fe00f00000000000000000000000000000000000000000000000000003f87861e1ffff00000000000000000000000000000000000000000000000000000000000007ff0000000000000000000000000000000000000000000000000003f87861e1ffff
  | 1, 1 => 0x3ffff81fe07ff0000000000000000000000000000000000000000000000000001e07f8000000000000000000000000000000000000000000000000000000000021f807e01ffff000000000000000000000000000000000000000000000000000156667fffff0f0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ff807e01ffff000000000000000000000000000000000000000000000000000200007e01ffff0000000000000000000000000000000000000000000000000001e07f81fe0000
  | 1, 2 => 0x1fff8001f8000000000000000000000000000000000000000000000000000001566659ffc70f00000000000000000000000000000000000000000000000000021f805801c70f00000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000001e00059fe070f0000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000003fffffe01ffff000000000000000000000000000000000000000000000000000267879e1e000f
  | 1, 3 => 0x15fff8000070f0000000000000000000000000000000000000000000000000003fffffe01ffff000000000000000000000000000000000000000000000000000198786001fff000000000000000000000000000000000000000000000000000015fffd999ff0f0000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000156665999c70f0000000000000000000000000000000000000000000000000003e0007ffe07ff00000000000000000000000000000000000000000000000000000000000007ff
  | 1, 4 => 0x1fff8001f8f00000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000019fffe1e1fff000000000000000000000000000000000000000000000000000021ffffe01ffff00000000000000000000000000000000000000000000000000001f800001f800000000000000000000000000000000000000000000000000000267879e1e000f00000000000000000000000000000000000000000000000000021f807fffffff0000000000000000000000000000000000000000000000000003fe7e7fffff0f
  | 1, 5 => 0x21f807e0007ff000000000000000000000000000000000000000000000000000267801e1e000f0000000000000000000000000000000000000000000000000001f67fd9ffc70f0000000000000000000000000000000000000000000000000003ff807ffe07ff0000000000000000000000000000000000000000000000000003e0007ffe07ff0000000000000000000000000000000000000000000000000001de7e79f9ffff0000000000000000000000000000000000000000000000000003ffffd999c7ff0000000000000000000000000000000000000000000000000001de7e79f9f800
  | 1, 6 => 0x21f807e01ffff000000000000000000000000000000000000000000000000000267879e1e000f0000000000000000000000000000000000000000000000000003fe007fffffff0000000000000000000000000000000000000000000000000001de7e79f807ff0000000000000000000000000000000000000000000000000000000001fe00000000000000000000000000000000000000000000000000000003ff807fffffff00000000000000000000000000000000000000000000000000021f807801ffff0000000000000000000000000000000000000000000000000003ffffffffff0f
  | 1, 7 => 0x22181fffff8000000000000000000000000000000000000000000000000000003fe7e7fffffff0000000000000000000000000000000000000000000000000003ffff81fe00000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fe7e7fffffff0000000000000000000000000000000000000000000000000003ffffffffc70f0000000000000000000000000000000000000000000000000003ff807ffff8000000000000000000000000000000000000000000000000000001987861e1fff0
  | 1, 8 => 0x1f87fe1fffff00000000000000000000000000000000000000000000000000001dffff9f9ffff0000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001f66659ffc70f000000000000000000000000000000000000000000000000000140007ffe070f0000000000000000000000000000000000000000000000000001fe7ff9ffffff0000000000000000000000000000000000000000000000000001f67fd9ffc70f00000000000000000000000000000000000000000000000000000000000007ff
  | 1, 9 => 0x17667d99fc70f0000000000000000000000000000000000000000000000000001987861e1fff000000000000000000000000000000000000000000000000000021f807fffffff0000000000000000000000000000000000000000000000000003fffffe01ff0f0000000000000000000000000000000000000000000000000003e0005998070f000000000000000000000000000000000000000000000000000000001e1e000f0000000000000000000000000000000000000000000000000003fffffe01ffff000000000000000000000000000000000000000000000000000000007e01ffff
  | 1, 10 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffffe1e1fff00000000000000000000000000000000000000000000000000001de7e7fffffff0000000000000000000000000000000000000000000000000003dffe7ff9ffff00000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000001e07ffffff8000000000000000000000000000000000000000000000000000003fffffffff80000000000000000000000000000000000000000000000000000001fff8001f800
  | 1, 11 => 0x15fffd999ff0f0000000000000000000000000000000000000000000000000000a019806600f0000000000000000000000000000000000000000000000000000157e7d999c70f0000000000000000000000000000000000000000000000000003ffff81fe07ff0000000000000000000000000000000000000000000000000003ffff8001f8000000000000000000000000000000000000000000000000000001987fe1e1fff000000000000000000000000000000000000000000000000000021ffffe01ffff000000000000000000000000000000000000000000000000000340007f98070f
  | 1, 12 => 0x1fff8001ffff0000000000000000000000000000000000000000000000000001f67fd999c70f0000000000000000000000000000000000000000000000000001f87861fffff000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000003ffffffffff0f00000000000000000000000000000000000000000000000000023f81fe07ffff0000000000000000000000000000000000000000000000000001f67f8000070f0000000000000000000000000000000000000000000000000003ffffff99ff0f
  | 1, 13 => 0x1fff8001f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff800007ff000000000000000000000000000000000000000000000000000000000001f80000000000000000000000000000000000000000000000000000035fe67f99ff0f000000000000000000000000000000000000000000000000000207801e00000f000000000000000000000000000000000000000000000000000356667f99c70f0000000000000000000000000000000000000000000000000001987861e1fff0
  | 1, 14 => 0x3fffff9f9ffff00000000000000000000000000000000000000000000000000021f807e1fffff00000000000000000000000000000000000000000000000000015fffd999c70f00000000000000000000000000000000000000000000000000015fffffffff0f00000000000000000000000000000000000000000000000000039ff861e1fff00000000000000000000000000000000000000000000000000003ffffe001fff000000000000000000000000000000000000000000000000000015fe65999ff0f0000000000000000000000000000000000000000000000000000000000000000
  | 1, 15 => 0x1fff800007ff00000000000000000000000000000000000000000000000000022000060600000000000000000000000000000000000000000000000000000003e0007fffffff000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000001c07e01f800000000000000000000000000000000000000000000000000000001987861e1fff00000000000000000000000000000000000000000000000000001e07f81fe000000000000000000000000000000000000000000000000000000001fff8001f800
  | 2, 0 => 0x999800038f00000000000000000000000000000000000000000000000000003ffff800007ff000000000000000000000000000000000000000000000000000198787ffffff0000000000000000000000000000000000000000000000000000156667fffc70f000000000000000000000000000000000000000000000000000156665999c70f0000000000000000000000000000000000000000000000000003f8787fffff0f00000000000000000000000000000000000000000000000000035fe67f99ffff000000000000000000000000000000000000000000000000000018006001fff0
  | 2, 1 => 0x156665999ff0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de7e7801ffff0000000000000000000000000000000000000000000000000000000001fe000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000003f87861e1fff00000000000000000000000000000000000000000000000000003f6665999c70f0000000000000000000000000000000000000000000000000001de7e79f9ffff
  | 2, 2 => 0x39ff87fe1ffff0000000000000000000000000000000000000000000000000003fffffffff80000000000000000000000000000000000000000000000000000039ff87fe1ff0f00000000000000000000000000000000000000000000000000001ffffffff80000000000000000000000000000000000000000000000000000021f807e01ffff0000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000001e07f81e000000000000000000000000000000000000000000000000000000001ffffd9ffff0f
  | 2, 3 => 0x20180060000000000000000000000000000000000000000000000000000000003ffff800007ff000000000000000000000000000000000000000000000000000218007e01fff00000000000000000000000000000000000000000000000000001e07f81fe07ff0000000000000000000000000000000000000000000000000003dffe7ff9ffff0000000000000000000000000000000000000000000000000001987861e1fff0000000000000000000000000000000000000000000000000000156667f99ff0f000000000000000000000000000000000000000000000000000000000001f800
  | 2, 4 => 0x1e07f81fe00000000000000000000000000000000000000000000000000000003dffe7ff9ff0f0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000003e0000000070f000000000000000000000000000000000000000000000000000198786001fff00000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 5 => 0x3ffffffffffff00000000000000000000000000000000000000000000000000039ff8000007ff000000000000000000000000000000000000000000000000000198787ffffff000000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000039ff87fe1fff0000000000000000000000000000000000000000000000000000000007ffff8000000000000000000000000000000000000000000000000000003fffffe0007ff0000000000000000000000000000000000000000000000000003e0007e0007ff
  | 2, 6 => 0x3ffffffffffff00000000000000000000000000000000000000000000000000039ff87fe1f8000000000000000000000000000000000000000000000000000003ff807fffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff800007ff0000000000000000000000000000000000000000000000000001e00001fe000000000000000000000000000000000000000000000000000000039ff87fe1ffff00000000000000000000000000000000000000000000000000021f8000000000
  | 2, 7 => 0xf00000000000000000000000000000000000000000000000000019fffe1e1fff00000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fff87fffffff0000000000000000000000000000000000000000000000000003fffffffff800000000000000000000000000000000000000000000000000000000007e01f8000000000000000000000000000000000000000000000000000003e00061e007ff00000000000000000000000000000000000000000000000000006007801e0000
  | 2, 8 => 0x3ff807e01ffff00000000000000000000000000000000000000000000000000021f807e01fff00000000000000000000000000000000000000000000000000003e00000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c00068a805550000000000000000000000000000000000000000000000000000180060004b300000000000000000000000000000000000000000000000000003faaa800006ee0000000000000000000000000000000000000000000000000000180068004b31000000000000000000000000000000000000000000000000000005551555b0000000000000000000000000000000000000000000000000000003e0006aaa05dd00000000000000000000000000000000000000000000000000001a0060004b32000000000000000000000000000000000000000000000000000005557ffff911
  | 0, 1 => 0x1a0068004b3300000000000000000000000000000000000000000000000000001a8060004b3200000000000000000000000000000000000000000000000000001fff9555fa2200000000000000000000000000000000000000000000000000021a8060004bba0000000000000000000000000000000000000000000000000003faaaeaaa4fff0000000000000000000000000000000000000000000000000001da2a00000666000000000000000000000000000000000000000000000000000000500140900000000000000000000000000000000000000000000000000000021f807e016bbb
  | 0, 2 => 0x20500140120880000000000000000000000000000000000000000000000000001987861e0df70000000000000000000000000000000000000000000000000000156665999c707000000000000000000000000000000000000000000000000000018006a004b310000000000000000000000000000000000000000000000000001580068884f35000000000000000000000000000000000000000000000000000200006a000199000000000000000000000000000000000000000000000000000218006a004bb9
  | 0, 3 => 0x3e000000004cc00000000000000000000000000000000000000000000000000019878014096600000000000000000000000000000000000000000000000000003e0006aaa05dd0000000000000000000000000000000000000000000000000001de7e79f9df7700000000000000000000000000000000000000000000000000021ad56b54dbbb0000000000000000000000000000000000000000000000000001d87869e8df7500000000000000000000000000000000000000000000000000001e0078014b330000000000000000000000000000000000000000000000000003e7ff97ffb4ce
  | 0, 4 => 0x3f8786beadffd0000000000000000000000000000000000000000000000000003e1ff87feb4cc0000000000000000000000000000000000000000000000000001da7a61e0df760000000000000000000000000000000000000000000000000000180060004b30000000000000000000000000000000000000000000000000000017007e016b130000000000000000000000000000000000000000000000000001d87869e8df7500000000000000000000000000000000000000000000000000001f007c016b330000000000000000000000000000000000000000000000000000000000000000
  | 0, 5 => 0x1e57f9fffb4450000000000000000000000000000000000000000000000000003faaa800006ee0000000000000000000000000000000000000000000000000003faaaeaaa07ff0000000000000000000000000000000000000000000000000001c000000004440000000000000000000000000000000000000000000000000000180068004b310000000000000000000000000000000000000000000000000001f87869eadf7500000000000000000000000000000000000000000000000000021aaa800002aa000000000000000000000000000000000000000000000000000205007e012199
  | 0, 6 => 0x1400048880505000000000000000000000000000000000000000000000000000217007e01639b00000000000000000000000000000000000000000000000000035aa2000006ae000000000000000000000000000000000000000000000000000017005c0163030000000000000000000000000000000000000000000000000003fafae1e0dffe0000000000000000000000000000000000000000000000000001da2a000006660000000000000000000000000000000000000000000000000001e07f81fe94440000000000000000000000000000000000000000000000000001c00068a80555
  | 0, 7 => 0x3e5551555fccc0000000000000000000000000000000000000000000000000001df7f7dfdff7700000000000000000000000000000000000000000000000000000787941520020000000000000000000000000000000000000000000000000003fafaebeadfff0000000000000000000000000000000000000000000000000002000000000088000000000000000000000000000000000000000000000000000200006a0001990000000000000000000000000000000000000000000000000000120000000202000000000000000000000000000000000000000000000000000005007c012111
  | 0, 8 => 0x3e0ff83fe94cc0000000000000000000000000000000000000000000000000001daaa800006660000000000000000000000000000000000000000000000000000180068004b310000000000000000000000000000000000000000000000000001987861e0df700000000000000000000000000000000000000000000000000001d87869e8df750000000000000000000000000000000000000000000000000002180060004bb8000000000000000000000000000000000000000000000000000225d5fffff9990000000000000000000000000000000000000000000000000001fa7ae1e0df76
  | 0, 9 => 0x21a806a004bbb0000000000000000000000000000000000000000000000000001ffff95fffe660000000000000000000000000000000000000000000000000003ffff9555b6ee000000000000000000000000000000000000000000000000000152220000060600000000000000000000000000000000000000000000000000021a80000002aa00000000000000000000000000000000000000000000000000001e0078014b330000000000000000000000000000000000000000000000000002218186062088000000000000000000000000000000000000000000000000000227879617208a
  | 0, 10 => 0x1e52a94ab244400000000000000000000000000000000000000000000000000001e0078014b3300000000000000000000000000000000000000000000000000021a806a004bbb0000000000000000000000000000000000000000000000000003fafaebeadfff0000000000000000000000000000000000000000000000000001f87fe1fedf7400000000000000000000000000000000000000000000000000021a80000002aa0000000000000000000000000000000000000000000000000001e52afe016d550000000000000000000000000000000000000000000000000000050014012000
  | 0, 11 => 0x3e5551555b4cc0000000000000000000000000000000000000000000000000003e000000004cc000000000000000000000000000000000000000000000000000016005801430300000000000000000000000000000000000000000000000000000050014090000000000000000000000000000000000000000000000000000003ffff9555b6ee0000000000000000000000000000000000000000000000000001dafae1e0df7600000000000000000000000000000000000000000000000000001f807c016b3300000000000000000000000000000000000000000000000000039af861e0dffa
  | 0, 12 => 0x500140120000000000000000000000000000000000000000000000000000003e000000004cc000000000000000000000000000000000000000000000000000005051e1f2001000000000000000000000000000000000000000000000000000000006800011100000000000000000000000000000000000000000000000000001f007e016b330000000000000000000000000000000000000000000000000001c0000000044400000000000000000000000000000000000000000000000000019828000006600000000000000000000000000000000000000000000000000003e000488805cd
  | 0, 13 => 0x5001401200000000000000000000000000000000000000000000000000000001f557d55fb33000000000000000000000000000000000000000000000000000004001001000000000000000000000000000000000000000000000000000000001e0078014b33000000000000000000000000000000000000000000000000000205557f55b1990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157005c8967070000000000000000000000000000000000000000000000000001c0006aaa0555
  | 0, 14 => 0x4007801011100000000000000000000000000000000000000000000000000023fff9757faaa0000000000000000000000000000000000000000000000000000180060004b3000000000000000000000000000000000000000000000000000001aaaeaaa0333000000000000000000000000000000000000000000000000000157775dddf70700000000000000000000000000000000000000000000000000021ad501fe92aa000000000000000000000000000000000000000000000000000000006aaa49110000000000000000000000000000000000000000000000000001c5557dfdb555
  | 0, 15 => 0x200000000008800000000000000000000000000000000000000000000000000015222488807070000000000000000000000000000000000000000000000000003e000000004cc0000000000000000000000000000000000000000000000000001987869e0df710000000000000000000000000000000000000000000000000001da7a69e8df770000000000000000000000000000000000000000000000000003feaaf8014fff00000000000000000000000000000000000000000000000000001a000000022200000000000000000000000000000000000000000000000000001f805c016b23
  | 1, 0 => 0x156665999c70700000000000000000000000000000000000000000000000000021f807e016bbb000000000000000000000000000000000000000000000000000156665999c70700000000000000000000000000000000000000000000000000021fd57f55fbbb0000000000000000000000000000000000000000000000000003e8ffa3fe9cfc0000000000000000000000000000000000000000000000000001d87861e0df740000000000000000000000000000000000000000000000000001da2a68a84f770000000000000000000000000000000000000000000000000003f87861e0dffc
  | 1, 1 => 0x3faff81fe96ee0000000000000000000000000000000000000000000000000001e02a8000044400000000000000000000000000000000000000000000000000021f807eab6bbb000000000000000000000000000000000000000000000000000157777fffff1700000000000000000000000000000000000000000000000000021fd51555b2aa00000000000000000000000000000000000000000000000000021f807e016bbb000000000000000000000000000000000000000000000000000205007e0169990000000000000000000000000000000000000000000000000001e07f81549444
  | 1, 2 => 0x1fd51555fa220000000000000000000000000000000000000000000000000001567759ffd707000000000000000000000000000000000000000000000000000016005801430300000000000000000000000000000000000000000000000000021d007e016bb90000000000000000000000000000000000000000000000000001e00048aa05450000000000000000000000000000000000000000000000000003f828000006ec0000000000000000000000000000000000000000000000000003ffaafe016fff000000000000000000000000000000000000000000000000000267879e1f208f
  | 1, 3 => 0x15aaa8000062600000000000000000000000000000000000000000000000000021f807e016bbb0000000000000000000000000000000000000000000000000000180060004b3000000000000000000000000000000000000000000000000000015fffddddff270000000000000000000000000000000000000000000000000003ffaafeab6fff0000000000000000000000000000000000000000000000000001f66ed9bbc7470000000000000000000000000000000000000000000000000003faaaeaaa4fff0000000000000000000000000000000000000000000000000003e0006aaa05dd
  | 1, 4 => 0x2bfffb777fafa0000000000000000000000000000000000000000000000000003e5557fffb5dd00000000000000000000000000000000000000000000000000019afae1e0df7200000000000000000000000000000000000000000000000000021fffff55fbbb00000000000000000000000000000000000000000000000000001f8014016a22000000000000000000000000000000000000000000000000000267879415208e00000000000000000000000000000000000000000000000000021fd57ffffbbb0000000000000000000000000000000000000000000000000001567659d9d707
  | 1, 5 => 0x21a806a0003bb000000000000000000000000000000000000000000000000000267801e0b208f0000000000000000000000000000000000000000000000000001567759ddd7070000000000000000000000000000000000000000000000000003e0006aaa05dd0000000000000000000000000000000000000000000000000003e0006aaa4ddd0000000000000000000000000000000000000000000000000001de7e115196660000000000000000000000000000000000000000000000000001de6e5999c7670000000000000000000000000000000000000000000000000000045411519000
  | 1, 6 => 0x21f807e0123bb000000000000000000000000000000000000000000000000000207851e15208b0000000000000000000000000000000000000000000000000003fe007aab4fff0000000000000000000000000000000000000000000000000001da2a68a807770000000000000000000000000000000000000000000000000001e07f81fe94440000000000000000000000000000000000000000000000000003ff807eab6fff00000000000000000000000000000000000000000000000000021e8078014bbb000000000000000000000000000000000000000000000000000157777fffff17
  | 1, 7 => 0x225d5fffff9990000000000000000000000000000000000000000000000000003fe7e7bfbdfff0000000000000000000000000000000000000000000000000001e07f81fe94440000000000000000000000000000000000000000000000000001987861e0df700000000000000000000000000000000000000000000000000001de7e79f9df77000000000000000000000000000000000000000000000000000156665999c70700000000000000000000000000000000000000000000000000000500140120000000000000000000000000000000000000000000000000000001805061e09550
  | 1, 8 => 0x1987d61f4df700000000000000000000000000000000000000000000000000001dffffdfdff7700000000000000000000000000000000000000000000000000019d7d75f5ff700000000000000000000000000000000000000000000000000001f66659bbc747000000000000000000000000000000000000000000000000000140006aaa05150000000000000000000000000000000000000000000000000001fe7ff9ffdf770000000000000000000000000000000000000000000000000001f67fd9ffd74700000000000000000000000000000000000000000000000000021a806a004bbb
  | 1, 9 => 0x17667d99fc707000000000000000000000000000000000000000000000000000018506140db3000000000000000000000000000000000000000000000000000021f807eab6bbb000000000000000000000000000000000000000000000000000157225c0167070000000000000000000000000000000000000000000000000001400048880505000000000000000000000000000000000000000000000000000267879e1f208f0000000000000000000000000000000000000000000000000003ffaa940126ee00000000000000000000000000000000000000000000000000021f807e016bbb
  | 1, 10 => 0x3ffffddddf7ef0000000000000000000000000000000000000000000000000001987861e0df700000000000000000000000000000000000000000000000000001df7f7fffff770000000000000000000000000000000000000000000000000001df7e7df9ff7700000000000000000000000000000000000000000000000000021f80140122aa0000000000000000000000000000000000000000000000000001e57ffffffd5500000000000000000000000000000000000000000000000000001fff9555fa22000000000000000000000000000000000000000000000000000005551555b000
  | 1, 11 => 0x157775dddf7070000000000000000000000000000000000000000000000000002a899a26618f8000000000000000000000000000000000000000000000000000157e7dd9de7070000000000000000000000000000000000000000000000000003faaa80aa06ee00000000000000000000000000000000000000000000000000001fff9555fa220000000000000000000000000000000000000000000000000001987fe1f4df7000000000000000000000000000000000000000000000000000021faafe016bbb0000000000000000000000000000000000000000000000000001400048880505
  | 1, 12 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000001f66ed999c7470000000000000000000000000000000000000000000000000001f87861eadf740000000000000000000000000000000000000000000000000002a888a22208f80000000000000000000000000000000000000000000000000001f77fddfff74700000000000000000000000000000000000000000000000000023f81fe076bbb0000000000000000000000000000000000000000000000000001f22a80000646000000000000000000000000000000000000000000000000000157665d99e707
  | 1, 13 => 0x1ffffffffb3300000000000000000000000000000000000000000000000000001aaa80004a220000000000000000000000000000000000000000000000000003f222000006ce000000000000000000000000000000000000000000000000000005551555f800000000000000000000000000000000000000000000000000000157665d99e707000000000000000000000000000000000000000000000000000207801e01208b000000000000000000000000000000000000000000000000000156665999c70700000000000000000000000000000000000000000000000000019afae1e0df72
  | 1, 14 => 0x3fefef9f9dfff00000000000000000000000000000000000000000000000000021f857e1f6bbb00000000000000000000000000000000000000000000000000015eeed999c72700000000000000000000000000000000000000000000000000015fffffffff370000000000000000000000000000000000000000000000000001987861e0df700000000000000000000000000000000000000000000000000000180060004b3000000000000000000000000000000000000000000000000000015fe65d99ef270000000000000000000000000000000000000000000000000001e02a80aa0444
  | 1, 15 => 0x3faaa800006ee00000000000000000000000000000000000000000000000000022000020200880000000000000000000000000000000000000000000000000003e5557ffffddd000000000000000000000000000000000000000000000000000000006aaa01110000000000000000000000000000000000000000000000000001c07e01f894440000000000000000000000000000000000000000000000000003b8f8e3e2dff80000000000000000000000000000000000000000000000000001e07febfedd5500000000000000000000000000000000000000000000000000001fff9555b222
  | 2, 0 => 0x2a999a66638f80000000000000000000000000000000000000000000000000003fa80000006ee000000000000000000000000000000000000000000000000000198786beadf71000000000000000000000000000000000000000000000000000156667bbbc717000000000000000000000000000000000000000000000000000156667bbbcf170000000000000000000000000000000000000000000000000001507049c8d70500000000000000000000000000000000000000000000000000015f667d99ef370000000000000000000000000000000000000000000000000000000060000110
  | 2, 1 => 0x157775dddff0700000000000000000000000000000000000000000000000000022080820200880000000000000000000000000000000000000000000000000001de2a78014f770000000000000000000000000000000000000000000000000000005501fe900000000000000000000000000000000000000000000000000000020880220008b80000000000000000000000000000000000000000000000000001987861e0df70000000000000000000000000000000000000000000000000000156665999c70700000000000000000000000000000000000000000000000000001e547951db33
  | 2, 2 => 0x19f787de1ff730000000000000000000000000000000000000000000000000001e57f95ffb444000000000000000000000000000000000000000000000000000117705dc1f70300000000000000000000000000000000000000000000000000001ffffffffb330000000000000000000000000000000000000000000000000003ffaafeab6fff000000000000000000000000000000000000000000000000000225d59757b0880000000000000000000000000000000000000000000000000001e07a81e094440000000000000000000000000000000000000000000000000001ffffddffff67
  | 2, 3 => 0x20180060020880000000000000000000000000000000000000000000000000003faaa80aa06ee0000000000000000000000000000000000000000000000000000180060004b300000000000000000000000000000000000000000000000000003faffebfedfff0000000000000000000000000000000000000000000000000003dffe7ff9ffff0000000000000000000000000000000000000000000000000001f87ae1eadf74000000000000000000000000000000000000000000000000000157667f99ef17000000000000000000000000000000000000000000000000000005557ffff911
  | 2, 4 => 0x5501549000000000000000000000000000000000000000000000000000000157765dd9f70700000000000000000000000000000000000000000000000000035ff77fddffbf0000000000000000000000000000000000000000000000000002a000222200d800000000000000000000000000000000000000000000000000014000000004040000000000000000000000000000000000000000000000000001982860004f7000000000000000000000000000000000000000000000000000039aa8000006ea00000000000000000000000000000000000000000000000000021f807e016bbb
  | 2, 5 => 0x3ffffffffb7ff00000000000000000000000000000000000000000000000000039aa8000006ea00000000000000000000000000000000000000000000000000019d7d7fffff710000000000000000000000000000000000000000000000000003faaa800006ee00000000000000000000000000000000000000000000000000019d7875e1ff70000000000000000000000000000000000000000000000000000005551555b0000000000000000000000000000000000000000000000000000003faaaea0007ff0000000000000000000000000000000000000000000000000003e0006a0005dd
  | 2, 6 => 0x3ffd57fffffff000000000000000000000000000000000000000000000000000005501541b0000000000000000000000000000000000000000000000000000003e5007eab25dd0000000000000000000000000000000000000000000000000003fffff5f5fffe0000000000000000000000000000000000000000000000000003faaaeaaa4fff0000000000000000000000000000000000000000000000000001e00000aa044400000000000000000000000000000000000000000000000000039ff87fe1fffb0000000000000000000000000000000000000000000000000000000000000000
  | 2, 7 => 0x262828a0a008f00000000000000000000000000000000000000000000000000019ffff5f5ff7200000000000000000000000000000000000000000000000000039ffd7ff5fffb0000000000000000000000000000000000000000000000000003fff87febffff000000000000000000000000000000000000000000000000000005557ffff911000000000000000000000000000000000000000000000000000005007e0169110000000000000000000000000000000000000000000000000003e00060a005dc00000000000000000000000000000000000000000000000000006007801e0004
  | 2, 8 => 0x3ff807e016fff00000000000000000000000000000000000000000000000000001d0074016b300000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 323 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 323 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 323 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 323 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 107
  | 6 => 412
  | 7 => 248
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf01f3a2ba9ca0fc2a0fa824f8a40ee63823d69cf6b9cc3a76401067255abf53d4465c0e12ac4728a
  | 5, 0 => 0x6e36462b6cff116e6b64c5a469904ec9686f96e067f9bda56688b993666ca50964472ad66401067262ee39d35d30a04a5b88b5d3583e1f3b5797000755abf53d53a5d60b538384be510e2ddf4f2bc90b4edfc1e34e7245ba4c94665b4c7a4f8c4b80002a4a26e76d4773e76243616eee40c4f7b83eee24883c5e44293b8500573b83d3073b6430643a0a00b839df312638602c053332d7573248c8052feb11f92c6df66c2a2214b729cd0f79294e8b8d28e8e2b328db66832894fc1b28089603274e61d12425e12b2314bb4f230a6d6f214b06f91d9322111b1136bb143947c010f9457210d622960fd51b670e9bf33909da865d099db7430918b10708c52faf
  | 5, 1 => 0xf05d51a8eb4e6a0ae9cfae65e3121f5bdcc095bfd68a13d9d6457c2ed3574d3dd31d6db2cd624452cc16bd64c7569e43c699a5bcc5820f85c5592e5ac2b33467aeb060d3a652b36ba564f9c7a53a766da2d439219cc890759c1628248f35c4c58f0c97808c526fab8b22538289ff47f8891db6a5885fcf0b885978c78781856c843a131f8052bc107feb89ed7e631785791b11f4764bf1b875b35efb7522b5f77341d9d671ce48a16e70299d
  | 6, 0 => 0x17b900e11788ef501746a36f1681cb89167e970116541029158dc6c7155987f91487069a146dd678145b541c11bbe6541182c6e91165a58611154bd010ea9867108dfb00108d2ef0106dcc03104494740fb57c4d0f856abc0f6fde560f310df40ef7b7110e26c0ce0db0d3410d8ada210d51e7e00cdf040e0cd8b7280c86d19d0c3154750c247e450bb309740a0a894309ee73c409edd585097f4255096402b7090ca4c608f4d4d4086456d607fe25ca070b6e2706a21a96063f5ebf063edf00063e36ac062f755a059656bd0573298d0524aa2c04d532940447531e043b1bdf0420f9b1035dc8b30336944e02afc55900fc8e2b00ea61a600a31e230045c762
  | 6, 1 => 0x3a06291538f97f9d381d549c378e899b376989723624d83235c5e4f83582312934173658336f48963342e2e6333c765832a180f43231cd20322057b63173559f30fa9789304a722b301975583003045b2fcf65772fcb4fee2e88cb2d2e66f2e72e5faa492d7eac952d4129642cb9db182c6de4ae2bede9602ae868082aa184d62a1cd3222916daf82896304b281aa24227bf8f0324da37ac2494ac0023ca24ee22c5bbeb21e87aa921d6d2582112502420fd6b5a2090380e202745e320171dae200439501f859b9f1f4a28031ec9a2f71ea0a4c31e96ee281e7df9bb1e7897721da40df11d1577801cb356241b2970011a5d57271a20168418917f94186be731
  | 6, 2 => 0x60829233604f4969601ccd3f5fd9bb605fd8c3b25fcffab75f1f3ab55f16df6a5eb23f4b5e8fa8d75dd275755d9bc4b85c9ba2565c6e97165be1ec575aaea9d15a785beb59c54f38594090be58814a3c5858fe2257df6a97578a2c9a55dbdb8a55cefd0e54552b8653ddd8b053d640c153caba2e53a4c05a538a35da52baea5c518ce16f4eefe9d04ed4afe64de1bf624d8440ef4d4787444d0678c84c7d48184c450d694b72124948275b624769244146d1522545f7656045e1f0ef4516d08944e31715449a9b484479c3844383eba243830b56434798fc42a7b76542965868420309254197cdb1419260b740d6b7d63f11611b3de08a373c4fdf293a98e90c
  | 6, 3 => 0x8115682e8041186a7f2faef77eb41dca7eac1aee7d9e80da7d88ebb87d7f8f387d0b23917bb3936c7b510dbe7b1c54007acc2fde7a27881779db45ca79200ff077bb559077a5651f76eb3c567678912575985b98758c4baf7574ca9175319faa752b753174f651ad74ad0989745dbfd0739d8de67394cc8b7318cf6c72ac622e7197b2e17183ab2f715db15b7056d65b6f0cb6a46e89a2ed6e85e98a6da2f8dc6d9722a26d3a6e526c5e9d666c195fe56b22e6936a74f28469fdfe6a69904ec96915364267ef153f67a1484c678355e2675939d066bc1b0d65a9b2fb6480d82f644c16fc6383c83262ef45bf623677e9622c5a99622c0f3461e3211860fb2cc9
  | 6, 4 => 0xa9bb98f1a9a47e1ea920a530a87daad0a84c9b72a7eb8b52a750f76aa6bbd83da5cc4276a49fd24ca4333b0ba413b9c7a3e4c9d5a3898700a214b22aa0c6eeada073a5669f439daf9eafc1bc9d96e8fd9cc890759ba4cf5f9b9526e99a799d4d9990e409979436cb971839ac9714711d95fdd15295e9fdcf93b3847892890d2d91fa1401918e0a45910b504390411bec902178088fe63c128f648a5d8e8e3ec98e7926458e6f71098e26e5f78e1327d68c83f89b8c50b5c68b5be9dd8af19b8f897d0b8e87acf2eb86eeafff8577d88585753428857337a785048bb88498e7e7844d313283ac3a0d83a89c8882cc14a781e74172819b4b08815b949081290602
  | 6, 5 => 0xdf3078b4dd580b4fdb010e31dad02734d8fccb51d7730725d5cd1e69d43a869fd32cbde8cf548207cc7d1510cc18db51cc0a1f19cb5b9707cb1fb958cac9b635c8afae3fc75d6f1fc6d99631c58686dfc3ef848ac0eb8503bfc3819cbec23783be8e6fa5be1587d9bae5b377ba7473f1b91fed18b83becbbb80fdac9b749d50ab6125a89b5fcf7eab57d0e0db573cce7b4fd6111b451dbfbb1cdb429b1c9a275b16c7579b148adb3b08c28c5b03b1c5fb02a2632afd73875af9f186daf46fb46af1ad1fbadfd644fad51179fad259200ace12613acc407ebacc127e2acb66d47ac614bdbac1043eaac0f0adeab94a992ab48556baab832bfaa9b79a9a9dbad5c
  | 6, 6 => 0xffbc9c1dfd03f230fcd91e0cfcb5304ffc697111fc672583fad792e2f8fd18b4f8c5a600f6b5bc52f65e2a99f2d509ffefa55d17ef0000a9ee12c54dedc12b2eed7fe2e4ed4fbe9eec3582c3eb24c538ea77d118e8ce8d80e65553bee57da34de50508b7e3774721dfec5b18dfd42396
  | 7, 0 => 0x292e66d9290f7cbd27ded5572563fe1924f1d90e244dff9123ca24ee23b78f4823a42b1a2358f6eb20bd10b41d0c61251c59361b1c4478291c1160c61b9b06e31acafc521ab4d5741a28899f19252d2118b98c20169873f51681b180167ebc1d161a6e1f1605923f141f8fdd140ddc3213ec0a3313b478a21295c32811f546a611c9fc590fb8102d0f310df40e43a0310db6ae630d31a8270c5bb0680c56f7340c11c00d0b8bbf6b0b5d6d290ae68dfb0ae213d90a6e47250a5f088e0a4a180909c8d28f07852a5a07540f0806d973590626d8910564122f04e60c590499b2c10396e73d0346c6ec02fbbdeb02f5fddb028b04db00f26ece00e84b5e002f4827
  | 7, 1 => 0x64bb1a6862a89ff76271ccbe61d2dd3a608a602b60546a1f6013f4555b69e4945ab5abb158845ced56713ef9563a363755ffc229542b0a205390ad19537f76e652b2351450c1bb7d509f8ca34e26b9014cfebf194c8d80f44b36c4a04969bbff48bd6fe846e757da46d95771469d1ebe461f18e845a5e830452bb7f6400015073fbcbaf63eca17bc3e22f7d83da2639c3d084ce73cf2573b3bb15d483b8c25f93a43de83386dc67537890e2236de1e223661bf2536496b5d35d7bc1835895b043582615734d1c21a339b920631dfadd331c32ec330fa978930ecf6272fcf65772ee5f83b2eb1aa0b2d6782ad2cf45da32ce9fef52c6e01d62c5672462b537948
  | 7, 2 => 0xa8aceb64a3dc3944a039bc459deb9d439bea8a5f9bca85189b94a72a9b5cbbda9a7f96a998a6ec689668f5c09613053594dbd1b492c42ceb9242763791c994b790943691902d5b0c900cc7b68ed4acb68d0214918c97eb368c0b847c8b9a7c8c8b3625d88b3305c988c8f860861a5c81853493fa84fccbd184d2c17584135e9583490ab0824f20f680b185228052bc107f9e832d7e31995e7c3a52057c10b6727b7c8fb07b63897078e4f5a276d9479776abcfae75aa92f971e3fb216ee55b736ecdfb846e52937b6bbf6b7e6b22e6936afb3f026ad542766a48894c69904ec96986998d6874221a679e3ab8673423ef6722ad00664a2e4d6608c413659019af
  | 7, 3 => 0xff33d146fee14d72fcd91e0cfa359d84f7601a9af75ba0adf3b2e47fef1b1762edfb11d3ec663512e9208258e8f3ed30e72b167be5f93c5de4386609e1f09bdddd44ebefdc5b1b28dabcacbbda5e734ed848c9e2d8387e39d358ca24d2b37aa2d2a1a93ccf1a6defcdef810bcd52d7cdca323fe6c972257ac90dcec6c8c510c0c87c4895c437aadcc2d474bfc11b76cfc08ae272c060a091bf8bfaeebd15572dbab4727aba8fd8e1ba11faf3b8db3bf4b5e0fc76b57d0e0db3034916b1914e94afe37ca7af99e6ccaf359018ac911da0ab7128a0aabb0592a9536d8da8fc3611
  | 8, 0 => 0xc0a94172ba47a138b91fed18a7eb8b52a0e187959437159c8f8b65ae8302b3d669904ec962a89ff74e31041e44efaef6448b58423e51fe3b358f846f242a74e0196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1001220000188544403000000000040100000001000a2000000010012200000000004010000000000401000000000040100000001000e2000018450508300
  | 5, 0 => 0x51101201000000584020000000000401010018c4144030000000000401000000000012100000000004010100000531052010000053101201000001000e2000000000000000000001000a20100000521012010000000040101000000000e100000005110120100000510812000019442440300000001000a2000000053101201000001001220100000531052010000010012200001094204030000000521012010000000040100000005310520100000000401000018c41440300000001000a20100000000401010000052105201
  | 5, 1 => 0x18c41440300000000584020000000000000000018841440300000001001220000000000401000000000012100000000004010000000000401000000005840200000000004010000000530402000000000040100000000004010000000000401000000053101201000400380a300001954304030000000000401000018d42040300000000004010000000000061000000050105201000400480e3000000053101201000c93204030000000000c41010000052101200000000004010000000000401000000053105201
  | 5, 2 => 0x58402010018c42440300000005210120100000100122000000051101201000000000000000000000401000018051508300000001000e20100184505083000000000040101000005110120000000531052010018c414403000000051101201000001000a2000000052105201000000584020100000531012010018841440300000001000e2000000051101201000000004010000000000401000000054440200000005310120100000511012010000051101201000005050820000000410402000000000040100000000000a100
  | 5, 3 => 0x52105201000000000000000000511012010000010012201000001001220000000511012010000000040101000001000a200000003044020000000000401000000051101201
  | 6, 0 => 0xe101000000000a1000000000101101000000000000000000000401010000000006100000000480e20000000000000000000000006101000004150420000000000000010000051109200000000000e101000000000e1000000050406200000000000610100000531092000000000000000000000004010100000324c8200000000000000000000100122000000000040101000000000610100000000121000000000084101000000480220000000001051010000050508200000000000610000000000000010000021484200
  | 6, 1 => 0xa100000000000a1010000000012101000002148420000000000021000000052105200000000001210000000410402000000050105200000000000610100000000c41010000000101101000000380a200000000010110100000511092000000000108100000000480220000000515082000000000105101000000000610000000000121000000000012101000000000e1000000000000001000000008410100000000061010000000002100000000000000000000210402000000053508200000001000a20000000510c1200
  | 6, 2 => 0x12100000005050c2000000000012100000000000a101000000000610100000000c41010000000084101000000000610000000001051010000000040100000000000e1010000000000000000005210d200000000008410100000048062000000000012101000005150c2000000053105200000000000a10100000000000010000051101201000001000e200000000000000000000510c120000000000401000000000002100000000000a101000005040620000000000000010000000002100000000280220000000000c0101
  | 6, 3 => 0x61000000041504200000005350820000000000c1100000000000000000000000c0101000000000e1010000002806200000005110d2000000000006100000000000000000000511092000000000000000000005210d200000000000a1000000053105200000000000000000000214842000000043040200000000000e101000000000e100000001000e2000000051081200000003204020000000001051010000004806200000001000e2000000041440200000004350c2000000031040200000000000a1010000000006100
  | 6, 4 => 0xe1000000000084101000000001210000000510c1200000000380220000000000121000000042508200000000000a10000000000401000000000000001000000004010100000000000000000000040100000000000000100000000000000000050085200000000001210100000504062000000000012100000000000e1010000000000000000005100220000000531052000000010006200000000480a2000000000012101000005210520000000000401000000000006100000000000e10100000038022000000000040100
  | 6, 5 => 0x10000001802200000005150820000000414402000000000000000000001000e200000005210120000000000061010000000040100000000004010100000000000000000010012200000000000a1000000010012200000000000a100000000008410100000000000000000000006101000000380620000000000000010000000002101000000004010000000000c0101000000000e1010000050406200000005050c200000004250820000000000801000000010006200000000004010000000314c42000000000101101
  | 6, 6 => 0x5110920000000018022000000000002100000005040620000000324c8200000000000e1000000000000001000001001220000000001011010000031040200000000000a10100000415042000000000000001000000380620000000000021000000000000000000000000000000000000401010000000006100000000000610100000531092000000000000000000005310520100000510022000000000000000000005010d200000000000e100000005210d200000000000a100000000000000000000000021000000000040100
  | 6, 7 => 0x10110100000324c8200000000008410100000000021000000000105101000000000000000000038022000000000012100000004250820000000000000000000053508200000000380a20000000000000000000004802200000000000610100000000c41010000000000000000000000e10000000000000010000053508200000000000210000000000061000000000000000000005150c20000000000000000000000000000000000000000000000000c01010000000012101000000000e101000000480e2000000053105200
  | 6, 8 => 0x40101000000004010000000000000000000000101101000005150820000000324c8200000000001210000000214402000000000000000000000000e100000004150420000000001011010000000000000000000380a2000000004802200000000000a100000000000a1000000053508200000000000610000000214842000000000006101000000010110000000510c12000000053109200000000480e2000000000101101000000000000000000511092000000041440200000004350c20000000000121010000000000001
  | 6, 9 => 0x6100000000004010000000000c4101000000000e10100000048062000000000000000000000000a10100000310402000000053105200000000000000100000000000000000000000000000005050c2000000000101101000001000e200000000001210000000000401010000000000000000005250c2000000051508200000000004010100000000061000000050406200000000380620000000000000010000000006101000000480620000000314c42000000000000000000000000a10000000000121010000000006100
  | 6, 10 => 0x8410100000000121000000000101101000001000e200000000480e200000000000e1010000000000000000000001210100000001011010000000006100000000000e100000000000a10000000531092000000000040100000000004010100000000000010000000101101000005110d200000000010510100000510022000000000000000000005210120100000000c410100000000121000000000101101000000010410000000000121010000000012100000000000000000000000000000000000000000
  | 6, 11 => 0xa1010000050406200000000000000100000100062000000000000001000000000610100000000061000000000101101000000000000000000000061010000021040200000000001210000000000000000000051101200000004244020000000510c1200000000004010100000000c41010000000000001000000000a10000000000000010000050508200000000000000100000000401000000051002200000003244020000000000c41010000000000000000000000000000000000000000000000000001
  | 6, 12 => 0x121010000000000001000004144020000000000000000000000002101000000000610100000000000000000000040100000000180220000000000000010000010012200000000001210100000324c820000000000121000000000101101000000004010100000510812000000000040100000005040620000000000000010000000012100000000001210100000100122000000000012101000000004010000000100122000000000000000
  | 7, 0 => 0x610000000000c510000000000000010000000012100000000000a101000000000000100000000000010000000081100000000000000000000000061010000000104100000000000e100000000000000000000001091000000000000001000000010510000000000000000000000012100000000000e10100000000021000000000000001000000010810000000000841000000000000001000000010910000000000000010000000084100000000000000000000000c4101000000000e100000000000a1000000000000001
  | 7, 1 => 0x100000000811000000000000000000000001210100000000061000000000105100000000000610000000000c910000000000000000000000000001000000000a10000000000c510000000000000010000000000000000000000a10000000000121000000000000001000000000000100000000061000000000040100000000001210000000001081000000000000001000000000e1000000000084100000000000000100000000411000000000012100000000000000000000000c110000000000061000000000002100
  | 7, 2 => 0xc510000000000121000000000000001000000001210000000000061000000000104100000000010d100000000000000100000000811000000000000001000000004110000000000021000000000000001000000000000100000001011010000000108100000000010510000000000000000000000109100000000008510000000001011000000000000000000000000a100000000000e10000000000061000000000000000000000000a10100000000000010000000000001000000001210000000000841000000000006101
  | 7, 3 => 0xc4100000000000000100000000c9100000000000000100000001011000000000000001000000000e1000000000040100000000000000000000001051010000000000000000000000000100000000c81000000000040100000000010110100000000c810000000000c9100000000000a10000000000811000000000104100000000001210000000000851000000000000001000000004010000000000411000000000000001000000001210000000001081000000000084100000000000a1000000000012101000000000e101
  | 7, 4 => 0x2100000000000e1000000000000000000000004010000000000000000000000040100000000000e1000000000000001000000000e100000000000610000000000c910000000000c81000000000000001000000000a100000000000210000000000000010000000000001000000004010000000000000010000000000001000000010d100000000000e10000000000811000000000000000000000000e1000000000000001000000000000100000000c810000000000021000000000000000000000000a1000000000040100
  | 7, 5 => 0x121000000000000000000000000610000000000121000000000002100000000010810000000000000010000000101100000000004110000000001051000000000012100000000000e100000000000e1000000000000001000000000000100000001011010000000012100000000000000100000000811000000000006100000000000000100000000061000000000002100000000000e101000000000e10000000000000000000000109100000000000a1000000000012100000000000e10000000000061000000000006100
  | 7, 6 => 0x100000000000010000000041100000000000610100000000000010000000012101000000001210000000000000000000000012100000000004010000000000121000000000006100000000000000000000000000010000000040100000000000000100000001051000000000000001000000001210000000000061000000000006101000000001210000000000401000000000101101000000000000000000000061010000000006100000000010110000000000000010000000000001000000000e1010000000006100
  | 7, 7 => 0x10000000006100000000000000100000000061000000000085100000000000000000000000c91000000000000001000000010110100000000c810000000000401000000000000001000000001210100000000000000000000000001000000000210000000000021000000000000001000000001210100000000000010000000000001000000000000100000001041000000000012100
  | 8, 0 => 0x10000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_15 : ∀ i, 15 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 15 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := (range_split z4_0 z4_15)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_9 : ∀ i, 9 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 9 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_18 : ∀ i, 18 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_27 : ∀ i, 27 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 27 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 36 ≤ i → i < 45 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_45 : ∀ i, 45 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 45 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_54 : ∀ i, 54 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_63 : ∀ i, 63 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 63 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_81 : ∀ i, 81 ≤ i → i < 90 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 81 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_90 : ∀ i, 90 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_99 : ∀ i, 99 ≤ i → i < 108 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 99 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 108 ≤ i → i < 117 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_117 : ∀ i, 117 ≤ i → i < 126 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 117 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_126 : ∀ i, 126 ≤ i → i < 135 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_135 : ∀ i, 135 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 135 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 150 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 150 → Z 5 i = true := (range_split z5_0 (range_split z5_9 (range_split z5_18 (range_split z5_27 (range_split z5_36 (range_split z5_45 (range_split z5_54 (range_split z5_63 (range_split z5_72 (range_split z5_81 (range_split z5_90 (range_split z5_99 (range_split z5_108 (range_split z5_117 (range_split z5_126 (range_split z5_135 z5_144))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_6 : ∀ i, 6 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_18 : ∀ i, 18 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_30 : ∀ i, 30 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_42 : ∀ i, 42 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_54 : ∀ i, 54 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 60 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_66 : ∀ i, 66 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_78 : ∀ i, 78 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 84 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_90 : ∀ i, 90 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 102 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_102 : ∀ i, 102 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_108 : ∀ i, 108 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_114 : ∀ i, 114 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 126 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_126 : ∀ i, 126 ≤ i → i < 132 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_132 : ∀ i, 132 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_138 : ∀ i, 138 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 150 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_150 : ∀ i, 150 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_156 : ∀ i, 156 ≤ i → i < 162 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_162 : ∀ i, 162 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 162 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 174 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_174 : ∀ i, 174 ≤ i → i < 180 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 174 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_180 : ∀ i, 180 ≤ i → i < 186 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_186 : ∀ i, 186 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 198 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_198 : ∀ i, 198 ≤ i → i < 204 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 198 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_204 : ∀ i, 204 ≤ i → i < 210 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_210 : ∀ i, 210 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 210 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 222 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_222 : ∀ i, 222 ≤ i → i < 228 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 222 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_228 : ∀ i, 228 ≤ i → i < 234 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_234 : ∀ i, 234 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 234 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 246 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_246 : ∀ i, 246 ≤ i → i < 252 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 246 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_252 : ∀ i, 252 ≤ i → i < 258 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_258 : ∀ i, 258 ≤ i → i < 264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 258 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 270 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_270 : ∀ i, 270 ≤ i → i < 276 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 270 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_276 : ∀ i, 276 ≤ i → i < 282 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_282 : ∀ i, 282 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 282 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 294 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_294 : ∀ i, 294 ≤ i → i < 300 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 294 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_300 : ∀ i, 300 ≤ i → i < 306 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_306 : ∀ i, 306 ≤ i → i < 312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 306 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 318 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_318 : ∀ i, 318 ≤ i → i < 324 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 318 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_324 : ∀ i, 324 ≤ i → i < 330 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_330 : ∀ i, 330 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 330 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 342 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_342 : ∀ i, 342 ≤ i → i < 348 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 342 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_348 : ∀ i, 348 ≤ i → i < 354 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_354 : ∀ i, 354 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 354 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 366 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_366 : ∀ i, 366 ≤ i → i < 372 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 366 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_372 : ∀ i, 372 ≤ i → i < 378 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_378 : ∀ i, 378 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 378 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 390 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_390 : ∀ i, 390 ≤ i → i < 396 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 390 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_396 : ∀ i, 396 ≤ i → i < 402 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_402 : ∀ i, 402 ≤ i → i < 408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 402 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 414 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_414 : ∀ i, 414 ≤ i → i < 420 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 414 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_420 : ∀ i, 420 ≤ i → i < 426 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_426 : ∀ i, 426 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 426 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 438 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_438 : ∀ i, 438 ≤ i → i < 444 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 438 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_444 : ∀ i, 444 ≤ i → i < 450 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_450 : ∀ i, 450 ≤ i → i < 456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 450 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 462 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_462 : ∀ i, 462 ≤ i → i < 468 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 462 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_468 : ∀ i, 468 ≤ i → i < 474 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_474 : ∀ i, 474 ≤ i → i < 477 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 474 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 477 → Z 6 i = true := (range_split z6_0 (range_split z6_6 (range_split z6_12 (range_split z6_18 (range_split z6_24 (range_split z6_30 (range_split z6_36 (range_split z6_42 (range_split z6_48 (range_split z6_54 (range_split z6_60 (range_split z6_66 (range_split z6_72 (range_split z6_78 (range_split z6_84 (range_split z6_90 (range_split z6_96 (range_split z6_102 (range_split z6_108 (range_split z6_114 (range_split z6_120 (range_split z6_126 (range_split z6_132 (range_split z6_138 (range_split z6_144 (range_split z6_150 (range_split z6_156 (range_split z6_162 (range_split z6_168 (range_split z6_174 (range_split z6_180 (range_split z6_186 (range_split z6_192 (range_split z6_198 (range_split z6_204 (range_split z6_210 (range_split z6_216 (range_split z6_222 (range_split z6_228 (range_split z6_234 (range_split z6_240 (range_split z6_246 (range_split z6_252 (range_split z6_258 (range_split z6_264 (range_split z6_270 (range_split z6_276 (range_split z6_282 (range_split z6_288 (range_split z6_294 (range_split z6_300 (range_split z6_306 (range_split z6_312 (range_split z6_318 (range_split z6_324 (range_split z6_330 (range_split z6_336 (range_split z6_342 (range_split z6_348 (range_split z6_354 (range_split z6_360 (range_split z6_366 (range_split z6_372 (range_split z6_378 (range_split z6_384 (range_split z6_390 (range_split z6_396 (range_split z6_402 (range_split z6_408 (range_split z6_414 (range_split z6_420 (range_split z6_426 (range_split z6_432 (range_split z6_438 (range_split z6_444 (range_split z6_450 (range_split z6_456 (range_split z6_462 (range_split z6_468 z6_474)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 4 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_4 : ∀ i, 4 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 4 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_8 : ∀ i, 8 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 8 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_13 : ∀ i, 13 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 13 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_18 : ∀ i, 18 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_23 : ∀ i, 23 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 23 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_28 : ∀ i, 28 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 28 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_33 : ∀ i, 33 ≤ i → i < 37 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 33 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_37 : ∀ i, 37 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 37 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_41 : ∀ i, 41 ≤ i → i < 45 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 41 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_45 : ∀ i, 45 ≤ i → i < 49 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 45 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_49 : ∀ i, 49 ≤ i → i < 53 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 49 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_53 : ∀ i, 53 ≤ i → i < 57 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 53 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_57 : ∀ i, 57 ≤ i → i < 61 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 57 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_61 : ∀ i, 61 ≤ i → i < 66 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 61 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_66 : ∀ i, 66 ≤ i → i < 70 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_70 : ∀ i, 70 ≤ i → i < 74 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 70 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_74 : ∀ i, 74 ≤ i → i < 78 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 74 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_78 : ∀ i, 78 ≤ i → i < 83 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_83 : ∀ i, 83 ≤ i → i < 87 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 83 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_87 : ∀ i, 87 ≤ i → i < 91 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 87 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_91 : ∀ i, 91 ≤ i → i < 95 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 91 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_95 : ∀ i, 95 ≤ i → i < 99 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 95 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_99 : ∀ i, 99 ≤ i → i < 103 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 99 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_103 : ∀ i, 103 ≤ i → i < 107 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 103 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_107 : ∀ i, 107 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 107 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 117 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_117 : ∀ i, 117 ≤ i → i < 121 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 117 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_121 : ∀ i, 121 ≤ i → i < 126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 121 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_126 : ∀ i, 126 ≤ i → i < 130 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_130 : ∀ i, 130 ≤ i → i < 134 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 130 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_134 : ∀ i, 134 ≤ i → i < 138 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 134 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_138 : ∀ i, 138 ≤ i → i < 143 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_143 : ∀ i, 143 ≤ i → i < 147 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 143 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_147 : ∀ i, 147 ≤ i → i < 151 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 147 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_151 : ∀ i, 151 ≤ i → i < 156 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 151 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_156 : ∀ i, 156 ≤ i → i < 161 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_161 : ∀ i, 161 ≤ i → i < 166 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 161 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_166 : ∀ i, 166 ≤ i → i < 171 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 166 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_171 : ∀ i, 171 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 171 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 181 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_181 : ∀ i, 181 ≤ i → i < 186 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 181 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_186 : ∀ i, 186 ≤ i → i < 190 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_190 : ∀ i, 190 ≤ i → i < 194 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 190 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_194 : ∀ i, 194 ≤ i → i < 199 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 194 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_199 : ∀ i, 199 ≤ i → i < 203 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 199 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_203 : ∀ i, 203 ≤ i → i < 207 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 203 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_207 : ∀ i, 207 ≤ i → i < 212 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 207 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_212 : ∀ i, 212 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 212 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 220 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_220 : ∀ i, 220 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 220 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 228 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_228 : ∀ i, 228 ≤ i → i < 232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_232 : ∀ i, 232 ≤ i → i < 236 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_236 : ∀ i, 236 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 236 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 245 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_245 : ∀ i, 245 ≤ i → i < 250 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 245 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_250 : ∀ i, 250 ≤ i → i < 254 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_254 : ∀ i, 254 ≤ i → i < 258 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 254 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_258 : ∀ i, 258 ≤ i → i < 263 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 258 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_263 : ∀ i, 263 ≤ i → i < 266 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 263 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 266 → Z 7 i = true := (range_split z7_0 (range_split z7_4 (range_split z7_8 (range_split z7_13 (range_split z7_18 (range_split z7_23 (range_split z7_28 (range_split z7_33 (range_split z7_37 (range_split z7_41 (range_split z7_45 (range_split z7_49 (range_split z7_53 (range_split z7_57 (range_split z7_61 (range_split z7_66 (range_split z7_70 (range_split z7_74 (range_split z7_78 (range_split z7_83 (range_split z7_87 (range_split z7_91 (range_split z7_95 (range_split z7_99 (range_split z7_103 (range_split z7_107 (range_split z7_112 (range_split z7_117 (range_split z7_121 (range_split z7_126 (range_split z7_130 (range_split z7_134 (range_split z7_138 (range_split z7_143 (range_split z7_147 (range_split z7_151 (range_split z7_156 (range_split z7_161 (range_split z7_166 (range_split z7_171 (range_split z7_176 (range_split z7_181 (range_split z7_186 (range_split z7_190 (range_split z7_194 (range_split z7_199 (range_split z7_203 (range_split z7_207 (range_split z7_212 (range_split z7_216 (range_split z7_220 (range_split z7_224 (range_split z7_228 (range_split z7_232 (range_split z7_236 (range_split z7_240 (range_split z7_245 (range_split z7_250 (range_split z7_254 (range_split z7_258 z7_263))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_3 : ∀ i, 3 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 3 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_6 : ∀ i, 6 ≤ i → i < 9 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_9 : ∀ i, 9 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 9 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_13 : ∀ i, 13 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 13 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_17 : ∀ i, 17 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 17 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_20 : ∀ i, 20 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 20 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := (range_split z8_0 (range_split z8_3 (range_split z8_6 (range_split z8_9 (range_split z8_13 (range_split z8_17 z8_20))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_75749__k10_aux

theorem PEqualNP.Outside.V_meta_75749__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (271119810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75749__k10_aux.upper, PEqualNP.Outside.V_meta_75749__k10_aux.lower⟩
