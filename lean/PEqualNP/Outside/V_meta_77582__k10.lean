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

namespace PEqualNP.Outside.V_meta_77582__k10_aux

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
def dom_19 : Nat := 0xa000a000a000a0
def goal_19 : Nat := 0xa0008000800000
def roots_19 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_91 : Nat := 0xa0a0a0a0
def goal_91 : Nat := 0xa0808000
def roots_91 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_109 : Nat := 0xaa00aa00000000
def goal_109 : Nat := 0xa8008000000000
def roots_109 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_141 : Nat := 0xcccc00000000
def goal_141 : Nat := 0xc88000000000
def roots_141 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_147 : Nat := 0xf0f00000
def goal_147 : Nat := 0xe0800000
def roots_147 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_155 : Nat := 0xff000000
def goal_155 : Nat := 0xe8000000
def roots_155 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_159 : Nat := 0xff00000000000000
def goal_159 : Nat := 0xe800000000000000
def roots_159 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_167 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_167 : Nat := 0xa0a08080a0808000
def roots_167 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_173 : Nat := 0xaa00aa00aa00aa
def goal_173 : Nat := 0xa8008000880000
def roots_173 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_181 : Nat := 0xf000f000f000f0
def goal_181 : Nat := 0xa0008000800000
def roots_181 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_189 : Nat := 0xcccc0000cccc
def goal_189 : Nat := 0xc8800000c800
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_195 : Nat := 0xf0f00000f0f00000
def goal_195 : Nat := 0xe0a00000e0800000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_199 : Nat := 0xff000000ff000000
def goal_199 : Nat := 0xe8000000e8000000
def roots_199 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_201 : Nat := 0xaaaaaaaa
def goal_201 : Nat := 0xa8888800
def roots_201 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_203 : Nat := 0xaaaaaaaa00000000
def goal_203 : Nat := 0xa8a8888000000000
def roots_203 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_207 : Nat := 0xcccccccc00000000
def goal_207 : Nat := 0xc888c88000000000
def roots_207 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_209 : Nat := 0xf0f0f0f0
def goal_209 : Nat := 0xe080c000
def roots_209 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_211 : Nat := 0xf0f0f0f000000000
def goal_211 : Nat := 0xe0a0c08000000000
def roots_211 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_213 : Nat := 0xff00ff00
def goal_213 : Nat := 0xe800c800
def roots_213 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_214 : Nat := 0xff00ff00000000
def goal_214 : Nat := 0xa8008000000000
def roots_214 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xe800c80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_217 : Nat := 0xffff0000
def goal_217 : Nat := 0xe8880000
def roots_217 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_218 : Nat := 0xffff00000000
def goal_218 : Nat := 0xc88000000000
def roots_218 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_219 : Nat := 0xffff000000000000
def goal_219 : Nat := 0xe8a8000000000000
def roots_219 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xa8a88880a8888800
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xc888c880c888c800
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0a0c080e080c000
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xa8008000880000
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xe800c800e800c800
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xc8800000c800
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_229 : Nat := 0xffff0000ffff0000
def goal_229 : Nat := 0xe8a80000e8880000
def roots_229 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xe888c800
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xe8a8c88000000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xe8a8c880e888c800
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_19
def pairsG : List (Nat × Nat) := [(7, 23), (7, 39), (21, 23), (21, 53), (37, 39), (37, 53)]
def r1sG : List Nat := [7, 7, 21, 21, 37, 37]
def r2sG : List Nat := [23, 39, 23, 53, 39, 53]
def mpG : Nat := 0x3f
def pool6G : List Nat := [23120433194775, 40712350799655, 7855849026855, 40772243498805, 23248776931125, 23119927908119, 7786895709975, 23180294297367, 23120433190679, 7787399943959, 7726765123351, 7786894665495, 23120431228695, 23120432277271, 40712619239191, 7856119424791, 7787397985559, 7727269491991, 40712618325271, 23180561822999]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x369f9b98
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a0000000a000000080008000800080
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)], [(0xcccccccc, 30)], [(0xffff0000, 16)], [(0xcccc0000cccc, 14), (0xcccccccc, 30)], [(0xcccc0000cccc, 14), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_19
theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit
namespace S_91
def pairsG : List (Nat × Nat) := [(7, 15), (7, 23), (13, 15), (13, 29), (21, 23), (21, 29)]
def r1sG : List Nat := [7, 7, 13, 13, 21, 21]
def r2sG : List Nat := [15, 23, 15, 29, 23, 29]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14324070160143, 23120028962583, 7786994801943, 23145697187613, 14383963903773, 14323834359567, 7752534920975, 14349705744143, 14324070158095, 7752770195215, 7726764594959, 7752534398735, 14324069242639, 14324069766927, 23120163182351, 7787129935631, 7752769281295, 7727000001807, 23120162790671, 14349839572239]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc7f8021
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a000a0000000000080808080
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xcccc0000cccc, 14)], [(0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xcccc0000cccc, 14)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_91 roots_91 goal_91 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_91
theorem low_91 : Lower dom_91 roots_91 goal_91 4 := S_91.noCircuit
namespace S_109
def pairsG : List (Nat × Nat) := [(35, 39), (35, 51), (37, 39), (37, 53), (49, 51), (49, 53)]
def r1sG : List Nat := [35, 35, 37, 37, 49, 49]
def r2sG : List Nat := [39, 51, 39, 53, 51, 53]
def mpG : Nat := 0x3f
def pool6G : List Nat := [40833079653159, 54027017856819, 38693983696179, 54035573322549, 40892973396789, 40832843851559, 38642411317031, 40841468258087, 40833079650087, 38642646329127, 38633820599079, 38642410533671, 40833078735655, 40833079522087, 54027219186471, 38694185939751, 38642645415207, 38634056267047, 54027219055911, 40841669457191]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaf4e9558
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a000a0000000000088008800000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc, 14)], [(0xf0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c, 2), (0xcccc0000cccc, 14)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_109 roots_109 goal_109 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_109
theorem low_109 : Lower dom_109 roots_109 goal_109 4 := S_109.noCircuit
namespace S_141
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (38, 39), (38, 46), (42, 43), (42, 46)]
def r1sG : List Nat := [35, 35, 38, 38, 42, 42]
def r2sG : List Nat := [39, 43, 39, 46, 43, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41932473379623, 46330452780843, 38663935700523, 46343286893358, 41962420251438, 41932355479335, 38646705760039, 41945291171623, 41932473378599, 38646823397159, 38633820597031, 38646705498919, 41932472920871, 41932473183015, 46330519890727, 38664003267367, 38646822940199, 38633938300455, 46330519694887, 41945358085671]
def xsM : List Nat := roots_141.map (· &&& dom_141)
def goalM : Nat := goal_141 &&& dom_141
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcee0398e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00000000000000c0c0000000000000888800000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_141 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_141 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_141 == dom_141) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_141 goalM u ys) : RunD dom_141 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_141 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_141 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_141 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_141 roots_141 goal_141 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_141 goal_141 := by
    have h0 : isConstB dom_141 goal_141 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_141
theorem low_141 : Lower dom_141 roots_141 goal_141 4 := S_141.noCircuit
namespace S_147
def pairsG : List (Nat × Nat) := [(21, 23), (21, 29), (22, 23), (22, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [21, 21, 22, 22, 28, 28]
def r2sG : List Nat := [23, 29, 23, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24279921859863, 30876890961693, 23210373881373, 30881168694558, 24309868731678, 24279803959063, 23184587691799, 24284116162327, 24279921858327, 23184705197847, 23180292332823, 23184587300119, 24279921401111, 24279921794327, 30876991626519, 23210475003159, 23184704740887, 23180410166807, 30876991561239, 24284216761879]
def xsM : List Nat := roots_147.map (· &&& dom_147)
def goalM : Nat := goal_147 &&& dom_147
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2b3d9b74
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000c0c0000000000000a0a00000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_147 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_147 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xaa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_147 == dom_147) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_147 goalM u ys) : RunD dom_147 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_147 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_147 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_147 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_147 roots_147 goal_147 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_147 goal_147 := by
    have h0 : isConstB dom_147 goal_147 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_147
theorem low_147 : Lower dom_147 roots_147 goal_147 4 := S_147.noCircuit
namespace S_155
def pairsG : List (Nat × Nat) := [(25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28695148240155, 30894137940765, 27608487763485, 30898415934750, 28707982613790, 28695097711387, 27599881181979, 28699409652507, 28695148239643, 27599931579163, 27595586084123, 27599881051419, 28695148043547, 28695148174619, 30894171495707, 27608521514267, 27599931383323, 27595636547099, 30894171430427, 28699443142171]
def xsM : List Nat := roots_155.map (· &&& dom_155)
def goalM : Nat := goal_155 &&& dom_155
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x954997a5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_155 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_155 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_155 == dom_155) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_155 goalM u ys) : RunD dom_155 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_155 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_155 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_155 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_155 roots_155 goal_155 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_155 goal_155 := by
    have h0 : isConstB dom_155 goal_155 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_155
theorem low_155 : Lower dom_155 roots_155 goal_155 4 := S_155.noCircuit
namespace S_159
def pairsG : List (Nat × Nat) := [(57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3f
def pool6G : List Nat := [64017498258747, 66216487959357, 62930837782077, 66220765953342, 64030332632382, 64017447729979, 62922231200571, 64021759671099, 64017498258235, 62922281597755, 62917936102715, 62922231070011, 64017498062139, 64017498193211, 66216521514299, 62930871532859, 62922281401915, 62917986565691, 66216521449019, 64021793160763]
def xsM : List Nat := roots_159.map (· &&& dom_159)
def goalM : Nat := goal_159 &&& dom_159
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf734c51d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa00000000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_159 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_159 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_159 == dom_159) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_159 goalM u ys) : RunD dom_159 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_159 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_159 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_159 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_159 roots_159 goal_159 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_159 goal_159 := by
    have h0 : isConstB dom_159 goal_159 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_159
theorem low_159 : Lower dom_159 roots_159 goal_159 4 := S_159.noCircuit
theorem low_167 : Lower dom_167 roots_167 goal_167 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 7, 15)] (by decide +kernel) (by decide +kernel) low_19
theorem low_173 : Lower dom_173 roots_173 goal_173 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 35, 39)] (by decide +kernel) (by decide +kernel) low_19
theorem low_181 : Lower dom_181 roots_181 goal_181 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 22, 23)] (by decide +kernel) (by decide +kernel) low_19
theorem low_189 : Lower dom_189 roots_189 goal_189 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 7, 39)] (by decide +kernel) (by decide +kernel) low_141
theorem low_195 : Lower dom_195 roots_195 goal_195 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_147
theorem low_199 : Lower dom_199 roots_199 goal_199 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_155
theorem low_201 : Lower dom_201 roots_201 goal_201 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 25, 29)] (by decide +kernel) (by decide +kernel) low_91
theorem low_203 : Lower dom_203 roots_203 goal_203 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 35, 43)] (by decide +kernel) (by decide +kernel) low_109
theorem low_207 : Lower dom_207 roots_207 goal_207 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_141
theorem low_209 : Lower dom_209 roots_209 goal_209 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 22, 23)] (by decide +kernel) (by decide +kernel) low_91
namespace S_211
def pairsG : List (Nat × Nat) := [(37, 39), (37, 53), (38, 39), (38, 46), (44, 46), (45, 47), (45, 61), (52, 53), (54, 55), (54, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [37, 37, 38, 38, 44, 45, 45, 52, 54, 54, 60, 60]
def r2sG : List Nat := [39, 53, 39, 46, 46, 47, 61, 53, 55, 62, 61, 62]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40875961296679, 66130622098983, 59567809967399, 42014380799271, 40914734364455, 66130621119783, 48542478839342, 66203249225518, 66229406416174, 40914869104181, 40914767920693, 40940538312509, 66164981841469, 66203249223486, 66203383967294, 49710575726142, 66203249229118, 59632083478311, 57338721937191, 48611449972519]
def xsM : List Nat := roots_211.map (· &&& dom_211)
def goalM : Nat := goal_211 &&& dom_211
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e81f9ce
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000c0c0c0c000000000a0a0a0a000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000030c0000000000000063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc20000000000000e780000000000000b3d00000000000005e7
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_211 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_211 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_211 == dom_211) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_211 goalM u ys) : RunD dom_211 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_211 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_211 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_211 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_211 roots_211 goal_211 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_211 goal_211 := by
    have h0 : isConstB dom_211 goal_211 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_211
theorem low_211 : Lower dom_211 roots_211 goal_211 4 := S_211.noCircuit
theorem low_213 : Lower dom_213 roots_213 goal_213 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 13, 29)] (by decide +kernel) (by decide +kernel) low_155
theorem low_214 : Lower dom_214 roots_214 goal_214 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_109
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 45, 61)] (by decide +kernel) (by decide +kernel) low_159
theorem low_217 : Lower dom_217 roots_217 goal_217 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 25, 29)] (by decide +kernel) (by decide +kernel) low_147
theorem low_218 : Lower dom_218 roots_218 goal_218 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_141
theorem low_219 : Lower dom_219 roots_219 goal_219 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 54, 62)] (by decide +kernel) (by decide +kernel) low_159
namespace S_221
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (7, 15), (7, 23), (7, 39), (9, 11), (13, 15), (13, 29), (17, 19), (21, 23), (21, 29), (21, 53), (25, 27), (25, 29), (35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (41, 43), (45, 47), (45, 61), (49, 51), (49, 53), (57, 59), (57, 61)]
def r1sG : List Nat := [3, 3, 7, 7, 7, 9, 13, 13, 17, 21, 21, 21, 25, 25, 35, 35, 35, 37, 37, 41, 45, 45, 49, 49, 57, 57]
def r2sG : List Nat := [11, 19, 15, 23, 39, 11, 15, 29, 19, 23, 29, 53, 27, 29, 39, 43, 51, 39, 53, 43, 47, 61, 51, 53, 59, 61]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [49723426940733, 38676936465683, 23335316303635, 49723594456339, 49568976551197, 38590502346035, 23145697187595, 40720940604683, 62685165857547, 40721543142159, 49586354991887, 9969376629523, 7787534553875, 7735454931731, 18903111245079, 49654874709275, 38591240940315, 14487681574699, 45231057350443, 3337543824171, 7787531410707]
def xsM : List Nat := roots_221.map (· &&& dom_221)
def goalM : Nat := goal_221 &&& dom_221
def NN : Nat → Nat
  | 4 => 3
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x941309a82043761e1ab539c3
  | 5, 0 => 0xe76c0702cef65dffccde467b42c74d75
  | 6, 0 => 0x5e605c4a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa00aa88aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a08080a0a080808888888888888888888800008888000022222222222222220000aaaa0000aaaa
  | 0, 1 => 0xaaaaaaaa00000000aaaa8888aaaa8888aaaa0000aaaa0000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa87535a96525a86435
  | 5, 0, 0 => 0xa8653260a65305a9865360a86515
  | 6, 0, 0 => 0xa86535
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33830e000000000033830e00000000000360edc0000000000000e1c000000000001c01f00000000000000000000000003fe3fe000000000003fc0ff
  | 0, 1 => 0x3ffc0000000000003c1ff1f0000000003c03f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x379b7ef000000000338b4e50000000002b66edc0000000002b66edc00000000015bd37f000000000141130a0000000002a42c8000000000001ac075
  | 0, 1 => 0x3ffc8100000000003ffffff0000000003e53f8a
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x72677dc5
  | 5, 0 => 0xf7c60b5cf38b611fe128ae5cdac949dec012d4d3ab3dcdb098ac46c55e605c4a4f85b93243411736209a85a71c411839
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x20000000000002000000000000200000000000020000000000000000000000000000000000000020000000000002000000000000000000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_173 roots_173 5 s ws hint
  | 1 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 2 => checkCutEntry dom_167 roots_167 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_221 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_167 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_221 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_221 == dom_221) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_221 goalM u ys) : RunD dom_221 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_221 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 4 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 4 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := z_6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_221 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_221 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_221 roots_221 goal_221 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_221 goal_221 := by
    have h0 : isConstB dom_221 goal_221 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_221
theorem low_221 : Lower dom_221 roots_221 goal_221 7 := S_221.noCircuit
theorem low_223 : Lower dom_223 roots_223 goal_223 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_189
namespace S_225
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 23), (7, 39), (12, 14), (13, 15), (13, 29), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (28, 29), (28, 30), (37, 39), (37, 53), (38, 39), (38, 46), (44, 46), (45, 47), (45, 61), (52, 53), (54, 55), (54, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [6, 7, 7, 7, 12, 13, 13, 21, 21, 21, 22, 22, 28, 28, 37, 37, 38, 38, 44, 45, 45, 52, 54, 54, 60, 60]
def r2sG : List Nat := [14, 15, 23, 39, 14, 15, 29, 23, 29, 53, 23, 30, 29, 30, 39, 53, 39, 46, 46, 47, 61, 53, 55, 62, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [49642242710798, 30843170856221, 49568975568181, 66228597952062, 30906955730446, 59494108565006, 24421942103822, 24241166490894, 49504666396430, 49710860545550, 7860412822798, 23145933059342, 13224827631374, 66022456311054, 59468471024910, 23146485653007, 59567272500751, 49710709488911, 14350226963983, 57205140098583]
def xsM : List Nat := roots_225.map (· &&& dom_225)
def goalM : Nat := goal_225 &&& dom_225
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf365959ecec4f5cb
  | 6, 0 => 0x1e70901d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a03030303030303030
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5431055432106
  | 6, 0, 0 => 0x543215
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0000000000003e03f8000000000031c30700000000000c30c0f000000000018c3ee00000000033cf3f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc2080000000003f0bfc400000000039e39730000000002cf6cbf000000000179d7ee0000000001309340
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1e70901d
  | 5, 0 => 0xf075592de92cd0d8cfbcf212cca289b1bbe3b20bb080e670a138e22f993e22a596ce178c935c918991655375913b5c7c8f3eb4a28ca3e2b2861a6dd87aaa898c64c3bdfb5f535b175b9ee7b650ea7df43c0674b63535cb89346ad26e2f3b07872d9ab0821e70901d1b2139c113cc6e780f95ed050ae44b06099b52b6049440b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x30000000000000000000000000000000000000010000000000001000000000000300000000000000000000000002000000000000300000000000010000000000001000000000000100000000000020000000000003000000000000200000000000000000000000000000000000000000000000000030000000000001000000000000000000000000030000000000001000000000000000000000000000000000000000000000000000200000000000010000000000000000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_167 roots_167 5 s ws hint
  | 1 => checkCutEntry dom_181 roots_181 5 s ws hint
  | 2 => checkCutEntry dom_209 roots_209 5 s ws hint
  | 3 => checkCutEntry dom_195 roots_195 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_225 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_167 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_225 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_225 == dom_225) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_225 goalM u ys) : RunD dom_225 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_225 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
private theorem z_4 : ∀ i, 0 ≤ i → i < 0 → (Z 4) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 2 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 2 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := z_6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_225 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_225 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_225 roots_225 goal_225 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_225 goal_225 := by
    have h0 : isConstB dom_225 goal_225 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_225
theorem low_225 : Lower dom_225 roots_225 goal_225 7 := S_225.noCircuit
theorem low_226 : Lower dom_226 roots_226 goal_226 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 18, 19)] (by decide +kernel) (by decide +kernel) low_173
theorem low_227 : Lower dom_227 roots_227 goal_227 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 13, 29)] (by decide +kernel) (by decide +kernel) low_199
theorem low_228 : Lower dom_228 roots_228 goal_228 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 9, 11)] (by decide +kernel) (by decide +kernel) low_189
namespace S_229
def pairsG : List (Nat × Nat) := [(17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [19, 19, 23, 29, 53, 23, 30, 27, 29, 27, 30, 29, 30, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [55187011934995, 28837317653779, 23198078022931, 53988698700563, 54134610727709, 66220631203102, 31036259251486, 57419858055989, 62746137532179, 27746396680979, 59606515784471, 53954338954007, 55234236980503, 24263144650007, 24439340864283, 53971466264091, 62887265252635, 57432675850013, 30860298099997, 62763197870877, 23210373881373]
def xsM : List Nat := roots_229.map (· &&& dom_229)
def goalM : Nat := goal_229 &&& dom_229
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4e281af92bf7a923
  | 5, 0 => 0xf7c02148cf84214ec8a6a23c8af3830a5f4919f63048116e
  | 6, 0 => 0x6eb47690
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee0000ee000000ee000000e0e00000e0e00000cccc0000cccc0000aaaa0000aaaa0000888800008888000055550000555500003333000033330000
  | 0, 1 => 0xffff000000000000ff000000ff000000f0f00000f0f00000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa95435a86435
  | 5, 0, 0 => 0xa9843260a98305a987436a984316a9843060a98415
  | 6, 0, 0 => 0xa98435
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ee7ff0000000000780780000000000006007c0000000000668662000000000018619d00000000000000000000000001e79e62000000000199799d
  | 0, 1 => 0x1ffe0000000000001f81f80000000000187187c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffffff0000000001fc1fc80000000001d75d7c00000000016eb6e70000000000bbebbf00000000002aa2a700000000014414400000000000914918
  | 0, 1 => 0x1ffe0100000000001fc1fc80000000001d75d7c
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb09f5dba6eb4769062098636
  | 5, 0 => 0xefd062d2e3a077fcb3abe969af970ecba900610b90f286588ac7e3d66eb476906dc8fddb6b7846b26954e0245fd9d3785dab45a242ebc3f73c805a53358c41251b3efffa15e850f10457f90d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000000000010000000000000
  | 5, 0 => 0x2000000000000100000000000000000000000003000000000000300000000000010000000000004000000000000100000000000040000000000000000000000000100000000000010000000000002000000000000100000000000020000000000001000000000000400000000000040000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_219 roots_219 5 s ws hint
  | 1 => checkCutEntry dom_195 roots_195 5 s ws hint
  | 2 => checkCutEntry dom_199 roots_199 4 s ws hint
  | 3 => checkCutEntry dom_155 roots_155 4 s ws hint
  | 4 => checkCutEntry dom_217 roots_217 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_229 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_229 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_229 == dom_229) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_229 goalM u ys) : RunD dom_229 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_229 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 2 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 2 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 6 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 6 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := z_6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_229 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_229 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_229 roots_229 goal_229 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_229 goal_229 := by
    have h0 : isConstB dom_229 goal_229 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_229
theorem low_229 : Lower dom_229 roots_229 goal_229 7 := S_229.noCircuit
namespace S_230
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (6, 14), (7, 15), (7, 23), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 9, 10, 10, 12, 13, 13, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [11, 19, 14, 15, 23, 11, 11, 14, 14, 15, 29, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [19881875283475, 11033939479307, 30842631888139, 18769444211475, 28699409652499, 14323868175115, 28695047376395, 7752887504395, 28617805205003, 7769714528011, 9921745525515, 30898466397451, 9947615534603, 30812382104334, 13271667969550, 24279668952846, 11089959392014, 27518159426318, 27501096803598, 14388511317518, 3371768421651]
def xsM : List Nat := roots_230.map (· &&& dom_230)
def goalM : Nat := goal_230 &&& dom_230
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x92b4184b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa0000000033333333
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x543105
  | 6, 0, 0 => 0x543215
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80000000000007e07e0000000000061e71c00000000001990df0000000000066e3b0000000000666f20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc1200000000007f47ed000000000075e79c00000000005bbbff00000000002efe7b0000000000244400
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xea902df2e0fa09f4c3e14ac6b41bdfa39dcd98c68fd54a8759ebe1ec599be9b2564c93562c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20000000000000000000000000300000000000010000000000002000000000000000000000000020000000000003000000000000300000000000000000000000002000000000000000000000000000000000000000000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 1 => checkCutEntry dom_217 roots_217 5 s ws hint
  | 2 => checkCutEntry dom_213 roots_213 5 s ws hint
  | 3 => checkCutEntry dom_209 roots_209 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_230 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_230 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_230 == dom_230) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_230 goalM u ys) : RunD dom_230 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_230 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
private theorem z_4 : ∀ i, 0 ≤ i → i < 0 → (Z 4) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := z_6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_230 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_230 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_230 roots_230 goal_230 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_230 goal_230 := by
    have h0 : isConstB dom_230 goal_230 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_230
theorem low_230 : Lower dom_230 roots_230 goal_230 7 := S_230.noCircuit
namespace S_231
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [35, 35, 35, 37, 37, 38, 38, 41, 42, 42, 44, 45, 45, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [39, 43, 51, 39, 53, 39, 46, 43, 43, 46, 46, 47, 61, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [49629106087719, 59567660410663, 49689436433191, 49629306760999, 41975724850727, 48568449313582, 38732605631291, 54035943928615, 48538335458599, 49710910356775, 63983036608043, 59623644999211, 45338634433835, 54052921228587, 54066057985323, 63965923584814, 40862908885806, 63931295869742, 46395213884206, 55208418946606, 40833214397223, 59623645000499, 54108974951989, 57368787758635]
def xsM : List Nat := roots_231.map (· &&& dom_231)
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x77623474
  | 5, 0 => 0xf69a2bdcea23b14ce05280a9dc3f5ac0dbed3bd2d2ec14a4d1e2f935d129852fbbea86bdaab687d4a7d21667a4c1e8433cdc2d4c169ce0f10a98d2bb0854d8be009e3c06
  | 6, 0 => 0xfa75eb75d4369f1ac5ee96e7be37fa2fb433ea0595a507ef8ec3435871399c1b656bd4902f061eb4048b280d009e3c06
  | 7, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a00000000088888888000000008080808000000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | 0, 1 => 0xffa0ffa000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cc00cc0000000000c0c0c0c000000000aaaaaaaa00000000aaaa000000000000
  | 0, 2 => 0xffffc0c000000000ffff000000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10728e65
  | 5, 0, 0 => 0x839ac495a0e6292768b9ac525810734835839ac399a0d62d2260418910540e6b0805839aa49980e625025041a918541062d225041c918960f6b1276041cc209410731225
  | 5, 0, 1 => 0xe624405
  | 6, 0, 0 => 0x41ac5a5410735235041cd611410735895039ac48160e6b1226041ac48560e6b1266039ac4a160e6b1496839ac49d810731225
  | 7, 0, 0 => 0x10735895
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1818000000000000000700000000000000000000000001e787600000000001997c98000000000078e387000000000007e07f0000000000001fff
  | 0, 1 => 0x1f81f980000000001f81f800000000001871c78000000000066836700000000006003000000000000060060000000000018789f0000000000186000
  | 0, 2 => 0x1ffe0600000000001ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x93583900000000002aa9af000000000002082900000000014406400000000000915010000000000028a186000000000003e03d0000000000000feb
  | 0, 1 => 0x1ff5ffb0000000001fc1fc20000000001d75e7900000000016eafef00000000016c0fc20000000001460e690000000000bbf9bf0000000000bbf014
  | 0, 2 => 0x1fffe7d0000000001fff014
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 18 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 2 16 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 18 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_16)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 102
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7d8cd1ebe37fa2f6d49ace057cfd6924a696a8d27c3393b
  | 5, 0 => 0xa03894939679e01095a507ef92281677918de1a390db66e6903cc33f8ec343588e1dac5584bf332e7b6a797b79aa47097816b3f07626549571399c1b6d2271486c041bdb6b71363b6b440ffa69e7b28166dfdbb4656bd49064e03a7f63faa34d60a276b55b059c215ad6ddab5ac7b2eb57ee725254b9fd2d51707f1e47c5c92c45025efc40c9195340c3ab3d3bd8c2aa37e8d82736e80aa035f71db933ccc1272f061eb42dbe913525e57dcb21be2bba20417aa91e3429711d5297771b37ef83187c0be7186d767c153c135015328dd8137071a312c11b5310749060103305020be420150b87d7e608846f4a07d65116048b280d0350b0fc022c882d00fff5f6
  | 5, 1 => 0xff3d1c49ff224cb3fc2b79f8fa75eb75f071db4bf05209a8ec3bca35ec36395de9a78c85e8136c8ae7e3c785e6cd3d82e3937a6fde1be501d639f915d4369f1ad39edb72cc7ab485ca328ef0c5ee96e7c56ee521c445a4ddc3c729e0be37fa2fb8d898c5b7eaa194b433ea05b393d88ab359b6c2ae66e979ad778d61ad4bb647abbf026eaa8f4c3ca833d057a716f0c1a4742f52a1a9c5d6
  | 6, 0 => 0xec3bca35e9a78c85c3c729e0b393d88ab0753b33ae66e979aa8f4c3ca716f0c1903cc33f79aa470963faa34d57ee725245025efc3bd8c2aa37e8d8272dbe91351f3caa08153c135015328dd80b87d7e600fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300000000000020000000000001000000000000000000000000000000000000000
  | 5, 0 => 0x60000000000003000000000000500000000000020000000000002000000000000500000000000030000000000001000000000000000000000000020000000000000000000000000700000000000050000000000006000000000000500000000000080000000000006000000000000200000000000000000000000002000000000000700000000000040000000000000000000000000600000000000020000000000000000000000000200000000000050000000000002000000000000400000000000030000000000000
  | 5, 1 => 0xc4105000000000000300000000000040000000000002000000000000600000000c0100000000000000500000000000060000000000000000000000000900000000000010000000000005000000008010200000000000030000000000002000000000000200000000841050000000000008000000000000000000000c0100000000000000800000000000020000000080106000000000000500000000000050000000000000000000000000200000000c01060000000000000000000000000600000000c41050000000000000
  | 5, 2 => 0x600000000c010700000000000000000000000008000000000000000000000801020000000040105000000000000500000000000010000000000000000000004010600000000c4105000000000000100000000000020000000000000000000000000700000000000020000000000002000000000000600000000000060000000000005000000000000600000000000000000000000000000000000000000000000000080000000000002000000000000200000000c0100000000000000200000000000070000000000003
  | 5, 3 => 0x700000000c01060000000000006000000000000000000000000010000000080102
  | 6, 0 => 0x600000000000000000000000002000000000000600000000000070000000000000000000000000200000000000020000000000005000000000000800000000000050000000000006000000000000700000000000020000000000002000000000000600000000000060000000000005000000000000500000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_207 roots_207 5 s ws hint
  | 1 => checkCutEntry dom_141 roots_141 4 s ws hint
  | 2 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 3 => checkCutEntry dom_109 roots_109 4 s ws hint
  | 4 => checkCutEntry dom_211 roots_211 4 s ws hint
  | 5 => checkCutEntry dom_218 roots_218 5 s ws hint
  | 6 => checkCutEntry dom_214 roots_214 5 s ws hint
  | 7 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 8 => checkCutEntry dom_219 roots_219 5 s ws hint
  | 9 => checkCutEntry dom_159 roots_159 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_214 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_231 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_231 == dom_231) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 1 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 1 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 17 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 17 → (Z 5) i = true := (range_split z_5_0 z_5_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 12 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 12 → (Z 6) i = true := z_6_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := z_7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
  · exact fun i hi => z_7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_231 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_231 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_231 roots_231 goal_231 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_231 goal_231 := by
    have h0 : isConstB dom_231 goal_231 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_231
theorem low_231 : Lower dom_231 roots_231 goal_231 8 := S_231.noCircuit
namespace S_232
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (6, 14), (7, 15), (7, 23), (7, 39), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 7, 9, 10, 10, 12, 13, 13, 17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 35, 37, 37, 38, 38, 41, 42, 42, 44, 45, 45, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 19, 14, 15, 23, 39, 11, 11, 14, 14, 15, 29, 19, 19, 23, 29, 53, 23, 30, 27, 29, 27, 30, 29, 30, 39, 43, 51, 39, 53, 39, 46, 43, 43, 46, 46, 47, 61, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [62866060551979, 49710859424559, 53967238929973, 13444157083147, 38526209955595, 28837233767179, 59623645320974, 24379142910734, 66164981906190, 14543584695055, 55225699212563, 19881875290899, 49491665029911, 23120784014871, 45312878779947, 31044495351342, 23283725188661, 59567657127735, 62887869356855, 63883783838523, 27638873001491, 14388259132174, 23120566500627, 48490603683086, 48491004762894]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 2
  | 4 => 17
  | 5 => 46
  | 6 => 123
  | 7 => 135
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5ae38949236a88c0
  | 4, 0 => 0xfec22c47dbae5bdfcb363f65bf395b95ad58dd33aa8bdad7931949e99270ed9090d06a8e865539c057a683224e771d754185647a404d802e3ebb75d00cf75767065e7341
  | 5, 0 => 0xff58a24cfe9a3518fc1bd50afbd8290ef4c97063d487befacb3e1e98ca76dcc1ba2304a8b8c1c08fb3ae81edb1b307e4a540570ca1416e8c9a9c91eb934e0ec291d8d3b8905b92688e48f620897e02fa872945d783811d347f8cfedd6d0490666b49025369785be15f700c2c52d56ddb4d6ae22f4cfe2d8a49f5324848da6143460343c740c9177c40042e2b3fc9e9c03debd7883de39b7538ba310033fe19ca317eb55526699590256acc762008e56a11aeaf7f0784ed88
  | 6, 0 => 0x89cec5d18847b150852cab0a83b3482181a7924b80dfb0f9801009e77fd768fe7f62fa5e7901513c78c8b0537677049a7598852974f84cc66ebef2bf6b083a4e689eda76670627f366c2968c61b23a5a5fb3dde15b8166785b4dc58956c1f2db55fd98a95528539552d5d4c551f858f950bb410449e34a3c4842476b3f722c783a34dc653837a20035823129341a38d529c23bf526be55842685b49b2583446c24de53b524b4e40c2136eaf11feea6f71d62fcac19eb164a191cb5ea190d0e0418917f94170d28fa16ec6915165bdebe1418e158127ef21a1221617911fe55591182c6e90d18ec360d0ad67c099629580718331806df922f06ac90760538d64f
  | 6, 1 => 0xff6fc038f85e0625f6b5bc52f4a8b4e9f4687078f4554b3befa703a7ec9aa4e8eb34bbdaea61fcb4e991c590e7f1e0ade7b6c98ee493496fe40156b1e0a810e3e0a453aed6d98d7ed2b65212cfa9f353cb5a3da3c8c1c799c89b3aa8c8863972c84bbe41c72a1e6ec6bcc5edc1e2db65c13d0596c017848cbfbb59a1be766b2cbbe7a43ebad682a3b8b56134b5c215ffb4df9fc6b14c23c6afedb434afecda51ae7a07f8ae1ea2cdadce3011ad14b3cda8ce08f3a76b4f4da6f93ceba6bf7766a5a45fe2a4e102aba01537359da56a379a1c3b6199f7dc248e65152b8ddc96dc8cc954598afb28808a7a9db8
  | 7, 0 => 0x81f06d1281c3b1568130b34b80cb92077c1b05047a923800773a3b4c770282c0768e6365748bed8267e36ec2664a2e4d64bb1a6863ff7f4760c081b76014a9d05ddc019c5db7a25f564fc878555e780a5264f30150c1bb7d4c8364a343cfd0224323f83b411da5b73d32d0403cc117773c153f903a36cad5395780d4376a4f6935958136325683a6321de2bd3092a0e22ee5f83b2ceb381e26f479f92572009523fc0e4421f40ce02136416c20bd10b41feab86f1c7f660e1bd38e271ae5543519b15e681909104b17c2485d16ff67ae155b07071444561112c7ac7e0e62c7b30db6ae630d359d660c041eab0b8daa5b07e6419707540f0806c8af81007bfa2a
  | 7, 1 => 0xef2e9b0fee82c328ec7b5624ec663512ec58a0dbea7e1bbfe9430aa7e604fcffe50d18f3e1f09bddddaadc85db2c04c2dae1e332d175aa0ed111535ad0c9d227d0bc3a17ce16f6e3cd52d7cdcb5387c3cad7f953cab0ad57c9ad816cc8a2587dc8357a45c7b80108c753aa54c1645d2cbfa320febf75efa6bdf9dc12baf2a1aeb5111350af359018abb1a6e8ab7128a0aa70fe3da8fc3611a837e8f9a5c07eeda37ea8d1a1a94993a185d9499ee8d9bc9ba44aeb9b4c7f429a385a6c99fd434d956af0e4941af69192a935379244de838d4f66ca8c53b6888c0b847c8b9a7c8c8b3625d88863d05b861a5c8185db4289855c7284852f6aa284fccbd183974926
  | 7, 2 => 0xff123350fdf4a2a0f8037aa5f46969daf38a0ecff2dc4118f0457ffe
  | 8, 0 => 0xf9554771f61649e1f56a71faeab44034d43a869fc68acfd0c43bc065c0a94172b749d50ab158ad0fb03b1c5fa5d0888e9437159c8ff96af68302b3d662a89ff75df820a744efaef6448b58423e51fe3b17a485a0
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff0000000000ff000000ff000000cc00cc00cc00cc00aa00aa00aa00aa0000ffff0000ffff
  | 0, 1 => 0x77777777777777775f5f5f5f5f5f5f5f5555ffff5555ffff55555555555555554c4c4c4c4c4c4c4c3f3f3f3f3f3f3f3f33333333333333330f5f0f5f0fff0fff
  | 0, 2 => 0xa8a8a0a088880000a0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a0a000000000a0a00000a0a00000888888888888888888008800880088008080808080808080
  | 0, 3 => 0xaaaa8800aaaa8800aaaa0000aaaa0000aaa0aaa0aa00aa00aa88aa88aa88aa88aa88aa00aa88aa00aa22aa22aa22aa22aa00aa00aa00aa00a8a8a8a8a888a888
  | 0, 4 => 0xc0c0c0c0c0c0c0c0c080c080c000c000bb33bb33bb33bb33b3b3b3b3b3b3b3b3aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaa00000000aaaa8888aaaa8888
  | 0, 5 => 0xeeaacc00eeaacc00ececececececececececa0a0ececa0a0ecec0000ecec0000cccccccccccccccccccc0000cccc0000cc80cc80cc80cc80cc00cc00cc00cc00
  | 0, 6 => 0xf0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f000f000f0a0c080f000c000f0a00000f0000000f030f030f030f030f000f000f000f000eeccaa00eeccaa00
  | 0, 7 => 0xfcecfcecfcccfcccfcec0000fccc0000fcccf000fcccf000faaaf000faaaf000f888f888f888f888f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000
  | 0, 8 => 0xffaaff00ffaaff00ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff33ff33ff33ff33ff00ff00ff00ff00ff000000ff000000fcfcf0f0cccc0000
  | 0, 9 => 0xffffcc00ffffcc00ffffc080ffffc000ffff0000ffff0000fff0fff0ff00ff00ffccffccffccffccffccff00ffccff00ffc0ffc0ffc0ffc0ffaaffaaff00ff00
  | 0, 10 => 0xffffffffff00ff00ffffffff00000000fffff0a0fffff000ffffccccffffcccc
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1caf246d559f3
  | 4, 0, 0 => 0x14dd2f24936135566140395078925288e97925013daab46801d2f568926c54e5892cd849ca92500c559e3a909f35568d67426aad1acd84d55a05a3099ab46b09db8567966c268ad1a8072bd5a34
  | 4, 0, 1 => 0x42729cf125
  | 5, 0, 0 => 0x135aab508d66c24e58a1269b318ab4649804d84ad1885014dd283c49404d98c558c59b155a74659a6c26aad5236a53613b5659a6c274ace9269b09d2b465da64274acf1269b09db8568d804774ad11e5a511d283c49804d74a109c5
  | 5, 0, 1 => 0x9b29c31568d804772ad19e59b15d2b464da8cd84d55a3684e18ab3c49a6c26aad3a36014dd2f568d684d84d55a36a709d273c49804d62ad19d5a509dba5679a6c274ad09b601318ab467963b862ad19e60109d2b3c7569cd849cb126
  | 5, 0, 2 => 0x9b15d2b4639a6c26aad32368ee9cab4679804d84d518950109aab460166c26ed55a369b15d2b2c49a6c26acd5a369b09fb5568d804d98c518959b09d2b3c75804c62ad1805014a13a5e4966c280c55a36
  | 6, 0, 0 => 0x14a6ba18242b009b09d2b4271804d84e9aab46c0294246784866014e3ba568cf3529b09d2e2c49e6c884e95a312e01d2b461420060149d2b1814034d9909d2b4649e6c274ad1a104e0294274a0f1260135d3856302b009b3213a5631a94d84ad39624f4a6c274c15a37
  | 6, 0, 1 => 0x109d3846240300a4e919e121580529aac6060ac026c274ad19d69b09c3156a91b8074e15a33c15804c84e95a33cd363c274e15a37a509d2b3c487bd29b09e3a568de94484e959e24f4a6c274b55a37014a6c474a11b4784e9c2b4679e94278e95a33ce026ba46242846
  | 6, 0, 2 => 0x14a123121803009b2dd284685804d9109d2312d3654274e15a37012213a568c03529b09eba568dc0529b0939624c0294d74a119c6a53613a568cd380a4ad19e0c15a94d84e95a446f4a6c276e95a37014a13a5ead1b00a509d2b3c3da6c274ad19426f3644274dd5a37
  | 6, 0, 3 => 0x109d23422403529b098ab2c49e94d84b93a32ce026c884ad18669b09d2b2c5093cd84e972b4651c04d74e11890ac026cc84e91896a51dd31568cf38074e15a30a01804c84e95a300c0213a70ad18d6a509d2b467813cd84e18ab4649c04d84e18ab18c0004d98c55a35
  | 6, 0, 4 => 0x13614074ad1b4d9109d2b548dc052568c30500d4a6c274ad2a3701095a34218035284e959e2415c05284ad18d0cc026ba56302846a53613a568c5b8084e9c2b3c49a6c384e9c2b46e0213862ad19e6014a13a4e78934d9909d2b4679e94d8ee98ab46e0293a46242806
  | 6, 0, 5 => 0x9b3213a56a91b8084e9c2b1801a94274b15a32ce01d2b46782846a53613a64ad1bd29b0dd2b4665e94274c559e24f4a6c274ad19b79b09d2b465073809b21d2b508da6ca84e95a342e0294d96e940c6014a6c662ad1b00a5351890c1580009b09aab46a026c246844866
  | 6, 0, 6 => 0x109d3846784b009b09c314625a94d84e95a30ef4a13a567891170109c31568c035284e959e2441e94d84e95a946e02942743048060135d2342242b009b15d2b4659a94d88e95a846e01d2b46842806014a12b3c4833009b09d381825a94d94e98ab46e0293a568c6856
  | 6, 0, 7 => 0x529b0dd31568de94d88e942324e0294d843048669b09c31568cf3cd9109d2b4e8de6c2569d19628e029425630300601355a342182b009b09c36568d805274acf120ad361c274ad1a17
  | 7, 0, 0 => 0x14a6c274ad38c700026c884e95a36014a6c274d95a37a53613a568cb108a5365c274ad1968014a6c274c51897a53613a56a91998014a6c274a11897014a6ba568c2827014a13a62ad1807a53613a568cf058a53613a568c90f8a53624274ad1928014a13a56a11807014a6c2569d1967013613a70ad19e7
  | 7, 0, 1 => 0x13613a70ad523700026ba70ad185600026cc84e95a36014a6c274ad18f7014a6c2568cf067014a6c484e95a3701365c274e15a37014a6ca84e95a37a53613a56a91968000294d848c4866a53613a62ad19e8014a6ba568cb057a53613a569d1928014a6ba6ead1857013613a6ead1a170002942568c3006
  | 7, 0, 2 => 0x294274acf126014a6c384e95a37a53613a62ad5238014a6cb84ad1867013613a62ad1a17014a6ba568cf057013613a56a11a17000294d748c485600026c2748d0896a53613a56a91858013613a568d0857000293a568c2806000213a568d0806000294274ad18d6014a13a569d19e7014a6c274ac6097
  | 7, 0, 3 => 0x26ba568d0856013613a568cb147014a6c274ad1827013613a70ad1927a53613a568cc89800026c274e158c6014a6cb74ad1857014a6c684e95a3701365c274ad1a17014a6c2749d1927014a6c274ad1817014a6c274ad19c7014a6c274dd58c7014a6c256a91867000294d568c305600026c2568d0866
  | 7, 0, 4 => 0x14a6c274ad40c7014a6c274acb127014a6c2749d1897014a6c2748c9097a53613a568cb098a53613a568c9058000294d84e86096014a13a569d1807014a13a568c9007014a6c262ad1967014a6c274ac6057014a6ba56a91857a53613a568cb138013613a56a91a17000294274ac6006a53613a569d18a8
  | 7, 0, 5 => 0x14a13a56a119e7014a6c2568c90670002942748cf096014a6c384e91897a53613a568c4858000294d84ac6066014a6c274ad18a7014a13a568cf057013614174ad1a17a53634274ad1968a53613a62ad1928013613a70ad1897a53613a56a11928014a6c274c558c7000213a70ad19e600026c270c55a36
  | 7, 0, 6 => 0x14a6c2748cc897014a6c274ad50c7014a6c2568c486700026ba568c2846000294d74ac6056a53613a568c9118014a13a568cc8070002942568cf066014a6c274ad18e7a53613a569d1908a53613a568c9108a5364c274ad3a38a53613a62ad1898014a6cb84e958c7a53613a5cad1968014a13a62ad19e7
  | 7, 0, 7 => 0x14a6ba568c4857013613a568d0897000213a70ad1806014a6c282e958c7014a6c274ad1907000293a568cf056014a6c784e95a37014a6c984e95a37014a6ba568c2837014a6c2748cb097014a3c274ad19e7000294d96e94236014a13a568cb007014a6ba569d1857014a6ba568c9057013613a569d1a17
  | 7, 0, 8 => 0x14a6c2748c48570002942748c4806014a13a568c2807014a6ba568c281700026c274e11896a53613a568cb0e8014a6c274a11927
  | 8, 0, 0 => 0xa53613a62ad1bd29b09d2b4679e94d84e95a846e0294d84e91896a53613a568c2b80a509d2b4601804d84e9c2b46d4a6c274ad1967a53613a6ead1bd29b09d2b4665e94d84e95a312e0294274ad19e6a53613a569d1bd29b09d2b4649c0529b09d2b18d4a6c282e95a37
  | 8, 0, 1 => 0x14a6c274ad5237014a6ba568c2b009b09d2b4685a94d9709d2b46e0294d84ad1866
  | 9, 0, 0 => 0x294d84e95a36
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3c73e79f1c30000f1c70e7831c300000fc0fe07f03f00000fc0fe00000000000fc00007f00000000d00ce06203f000000c03e01d03b0000003ffe000fff
  | 0, 1 => 0x3fffff1ffffc40003ffcfcffe33c70003cf3fffe62fff0003cf0ec1e623840000cd06ce6621870003f3ff3ff9ffc3000332f93199de400000ffc7ce7ff1ff
  | 0, 2 => 0x3030000000000000303001cc380000003030000c000000003030000000000000000001c000000000000e00003b00000000000000000000000000000038
  | 0, 3 => 0x30c00019d000000030c00019d0000000303130180c40000030310e180c7b0000303100180c40000030f13019dc400000303100180c40000000303e000c3b
  | 0, 4 => 0xc00c006003c0000000000000000000332f93199de40000332f93199de78000030f13e19dc7b000030f13e180c40000030f13e000000000030c00e19d03b
  | 0, 5 => 0xf0c60079d1800000cd36fe67edbf0000cd303067ec380000cd000067e0000000cd06ce6621bf0000cd00006620000000c006006001b80000c00600600180
  | 0, 6 => 0x30e000187c00000030c38c1860e3c0003003831800e0000030000018000000003000001800000000302383181ce000003003801800e000000fd31007e2c40
  | 0, 7 => 0x3cd3effe62fbf0003cd0001e620000003cd3801e62e00000330f80199de00000300380f800e3b00030e38f187ce3c00030e38f1800e0000030e38f0000000
  | 0, 8 => 0x3f0ff01f9dfc00003f03f31f9cff80003f03f31f80fc00003f03f0ff80ffb0003f2ff31f9dfc00003f03f01f80fc00003f00001f800000003cf38f0662000
  | 0, 9 => 0x3ffc601fff1800003ffc001fff0000003ffc001fff0000003fe3ff1f80fc00003fd3fcffe2fff0003fd3f01fe2fc00003fc3fc1fe0ffc0003f0ff3ff80fc0
  | 0, 10 => 0x3fffffff80fc00003fffffe0000000003fff831fffe000003ffc6cffff1bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x53c32c2930c3000051430c2830c3000007c07a037032000007c07a010020000007c028037012000005405a027032000007c07a0370320000001fd60007ed
  | 0, 1 => 0x3aaaca1d58b040002d94f8d6c33c70002881fd74407ed0002880c814403040002d94f8d6c33c7000173e32cb9b8c3000122a020918800000051430c2a70d3
  | 0, 2 => 0x177f07a2b7032000126b07293cc38000126b072918c28000126b072010020000126a02093c810000055535e2a74fb00005013042804c90000041052024438
  | 0, 3 => 0x177f32cbbfcdb000177e028bbf812000176b376b98ce9000175735ebafcfb000175730cbafcdb000172b324b98cc90001703304b88cc9000177f37ebbfcfb
  | 0, 4 => 0x28c1cd346473c00028c1cd344072c000172b324b98cc9000126b07293cc38000177f37ebbfcfb000177f37eb98ce9000177f37e010020000177f37ebbfcfb
  | 0, 5 => 0x3ffffadffffdf0003ffffffffffff0003fff07bfffc3a0003ffe029fff8120002dd5fdf6e77ff0002dd40096e70120002dc1fd76e47fd0002d81f856c07cd
  | 0, 6 => 0x3aea021d7c8100003ac3cd3d6cf3c0003aebcf3d58f2c0003aebcf3d58f2c0003aea021d588000003aabca1d58f0c0003a83c81d48f0c0003fd730dfefcdb
  | 0, 7 => 0x3ffffffffffff0003ffe029fff8120003fd7c89feff1e0003fffca9ffff1e0003fd7fdffeffff0003aebcf3d7cf3c0003aebcf3d58f2c0003aebcf2010020
  | 0, 8 => 0x3ffffadffffdf0003febff7ffcffd0003febff7fd8fed0003fd7fdffeffff0003fabfa5fd8fcd0003f83f85fc8fcd0003f82001fc88000003fffcfb6f7032
  | 0, 9 => 0x3ffffadffffdf0003fffcfbffff3e0003ffe029fff8120003febff7fd8fed0003fd7fdffeffff0003fd7f8dfeffdf0003fc3fd7fecffd0003fffffffd8fed
  | 0, 10 => 0x3fffffffd8fed0003fffffe0100200003fffcfbffff3e0003ffffffffffff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 32 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_32 : ∀ i, 32 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_48 : ∀ i, 48 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 80 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_80 : ∀ i, 80 ≤ i → i < 84 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 80 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 84 → wireDOK i = true := (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32)) (range_split wireD_ok_all_48 (range_split wireD_ok_all_64 wireD_ok_all_80)))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 21
  | 5 => 91
  | 6 => 663
  | 7 => 922
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb58efae5415dc3b626044be206425436
  | 4, 0 => 0xed94b375e383d13ce1510eabe07473cfd1d49704cec19707b7b45102b682d0b6aebdf16b9c8e11af9331efb7870d26cc6e0be5533659cd7b29c7fa0e296e58e21d73690111db3adf10cf7a950d234efe00f1bbc6
  | 5, 0 => 0xa0b376d09e5a73e1963cfd4e8fa1088c8bef5dc78919ac46889fb0a582e0523f814c45677d73adbe7bb9e8137abdca0a7519a16370129c356fd4b1ba6dcf24506d3a303c6a3adcdc69904ec9625f6b09621be14161a900945ddc019c5a69c52c587f20f3541f25c8509f21f94c06999b40726122406ab4b53e085cf83aa49de5387f2398352155d033355e8933193f7e2f7e85f52f1a2f412d9f1c192d6f37062a8ce7872a586f8429587028293316da282f6a7523c1f2c821cc5b9e2120b1ca1c338e761bd1c14f19a85ee9174db7e0169ccf4116342d7c1576485513fcc24d0f30bb360d4792510c9924a70c4ea4ac08ca1469044c4ee502f116b10117c258
  | 5, 1 => 0xffebc8a8ff7df0b5f68e3b6df5e70113f46fda19f3096727ebd12c0feaf60d4be8b19a34e1196db1dcbdca84d6563bf3d214e2d1d1259c62ceddb612cc3a803bca1cd0a1bd519748b570edadb2e3b875af3793a6ad7065bcad0fec4aaa92cca4a501dbe6a28674aba17c85ab
  | 6, 0 => 0x17a485a017729eb2176c3e8717226896168d303e159c89ed159b56a6149a449b13a474e1138f3c1d135dacf01341152f12e86add1264f2e0113c3e2d10dda38810d6ef02108dfb00103b60050f0a2ca10efbc6a40ef87a470ec0af850ea563de0d9e6beb0d8687440d7d42ea0d70e2290d3bcf6d0cb543b20c95bc360c76b2fc0bf759b40b619aaf0ae213d90ace5c21099deaf4097f4255092f766607b4649407805d24070b6e270661f0810626d8910612365d05eae67805e4af240584e5c60573298d0567fa51052fb64a04e292420475b40a02f5fddb02d338cd0286c1a002828f6e0220bdc802111ec50208f236019520ef006610b3005fdb1f000f0637
  | 6, 1 => 0x322743673217f3fc31ceea5331ca60f031b0b551319aa21e318eea8b3153ffba314fc4ae30341d6c2f3b9f092edc33462e717f782e346ced2d7eac952ceadb072ce182462c85b9c32be732d62baddc6e2b07e8d52a6115a22a410c0329fd531429d5dd3c28ebeb2e28d62a6228bcab8d2866bf5627bf8f0326ec74d026b384d126833e65264a9d7c2525ce5d24e23c6a24c51141243a5fd623a8da942399309c2344052422cf3d0a225902f921d6d2581fb10f7a1e8098ff1d9638b71c4c67451c47a89d1ba8fd461ae508631ab7088719d9d27319c89624198da03b1972832319703b8c194dd786194a0e4819369a0d192c533a18bc18ae1843d43e17e5a7ad
  | 6, 2 => 0x45dc9cc345d63c984554e7114537953244efaef644d0cc86448b58424445aa47442c5ec64343aa7c4328f2a34247e3604246a26b421b7fb6417c5d424134ca4540f9b32640eb3681407b21bb404969473fd51e4d3f8b2cfe3f55384c3ecd8cab3e7a10553e51fe3b3dc213db3d32d0403cd9ac753cb3b2033c904c443c7923253c43a1fe3c33c6be3bdade643bbe47b93b250a443aa265f23a4335e73a1aabca39ce9729393b61c939385a3237e5ddd9378bca193770653b375c328c37460a90368f5c033664ee0d3661bf253641f86235fdbf9935d7765e35d3d2c83588daac35803823354d2f2234e1be4134d9e90234d65942341a9a9d33355e89327c4ab0
  | 6, 3 => 0x5cb463d25c52e2da5c4b40a05c47f1045b141d745aecdca25a998ca65a85e4375a68458d5993d6c3598f6cca58871ddb5886feea5861e55057258dfa571071d556f452ca56c9312956b21c845695158655a96084557784d654a4a83a547c7bae540f9d7653f65705539c07b252d861ad521f743d51eea6ae514d322450cb4eac50a6c5dd5089760850353bb14f8c699d4f680a604f5a6fd74f015e844e832a774e8225634e7581dd4e4076434d24cf014ceeefb94ce69ba94c3ac3c24b84bc614b49a5424b36c4a04b0cf1054ae2c4eb4a4282984a113262499b5245490ec1af48ef842648ef7a5e48bcadee4858573a47730c86475821f247398a3046373f9e
  | 6, 4 => 0x744fee307424c7d173b481e772f8e37072e11b4c702202f4701c39856fd9c9166fc54aba6fa133606f9ad4d36f7cb01d6f658ee36f5fbdb46f0092436efa09de6ef970426e1a826b6e13b8366dc766ec6d5d4dc16cdf737c6cb0da246c5e9d666c3d237c6c3046616c1784556c022fd66c020c5d6beb02eb69904ec96984ffb668f3bf6068a8fe1a685f355268353e5967e36ec267d1992867b8600567729a9d663c55836606f81565e5a9e963d9d96f62a89ff76287a97662750559616d20b060d16e9160273d5c5fe1aeb85fae7b465f9930b05ef83f6a5e5e18185e3900465e3446a55e24e8325df820a75dd029f45db7a25f5d8fa1b45d6eca4c5cfc81f0
  | 6, 5 => 0x91fd9dd791d7069f914a5a3a904717af8ff96af68ff85e438fd91ed38f01131f8e65280c8e5cb29f8c8712ec8c764e5c8bfbf0ad8bb1328c8b5db7548af2be0a87f0511687886c4b8695eaf1862496c985cb5e9285785a418577d8858437049b83b2ceab8302b3d682900703827719248182b7598130b34b80f382ad8073565a7f9ad7a77f7a16f57ed302697e761cb27de83b6e7dbbec7d7d8606b07d1d729b7c1fa32f7b3759e07afdbccf7af2a18d7a5ac63379e6410379bb57ff79973c807976ef167975fb40795b686a78ba69f27877a19e77732a267739122a7700b52976ad33d276865e3c76583ef075f7d78c75d13e927597ba99753363e5751d2dd8
  | 6, 6 => 0xa9688716a8ea807ea8a6931ba852fbc1a8255610a8126a7ca80f1d43a7f51b36a7d8b05da7d433ada6c17b51a6768364a63eab4ba5d0888ea5c07eeda5bed7a8a58f0b63a51dfaf1a4d670c4a4b45bdfa423a887a4234630a406231da38c6ac2a35a4b36a2b12677a010042b9f67cab99ee8d9bc9ee548c99e341bb39dc7b8199d6407ef9d620ee99d00bb7c9ce2885c9cc81a939cc395079c887de89bd345fc9bab3d6d9b5baa0a9b52b2589aac9e129a158b9b9980551b9978fe479859a4849827ec179770e6ee9702333596f5e57696e7d77e96652bf4952d3a689522500394c61d669490db3e9437159c9425a7329336f63492db9ffa92a2d2b2927e36f2
  | 6, 7 => 0xc610ee06c531a405c52caadfc43bc065c41b8bd1c406c3f6c2cb0974c25748e3c1af1774c1489010c1438dfbc0a94172c0a17699bf3fcb31beb94159bea3ddd5be31cb13bdef137fbd70ed10bcf80b4bbc9d4c23bc8b9d4cbc886154bb548879ba52c07eba042ecbb9e5e246b934748ab7d57de9b79eb81eb79bd4deb749d50ab65df673b6270e3bb5088a0ab4fddd0cb4f4f445b4e91c9db4d69545b4cc6c9eb4c8726fb2e9d6e1b1c85c1fb193fd03b158ad0fb0cc2747b0414e66b03b1c5fafc738ddaf2498e4aeb1faadae35dd2cae2c4afead81abe0ad708793ad1a0d32ad05f863ac3bcc57ab9587ddab66b2a0aab36682aa6a444daa4ba25ea9bbfd4a
  | 6, 8 => 0xe1df2d73e1c5a193e1b39f56df705132defff307de63604fddaadc85dd95649fdd8ebd7add580b4fdcedb578dc8d66eadc2e83c0dc14de50daf372a8dab5fe11da75e434da3e75dbd902a855d8f349e5d89baa02d80bf947d72eec8dd55d9e42d4f26931d4cb51d3d4ae00d2d4903ab4d478b198d43a869fd3d60096d36c2b26d2824f4dd2124fbed1b5873ad142131bd136acc7d11892ced0ece3ffd0c2ed06d0631327d05b3056d03db7cad01c4179cf93d6a0cf5b4486ce928553ce8e225cce604b23cdf47238cda55937cd4f7ce0cd474596cc59ebcdcbd8f5b7ca1620dbca011952c92eff1fc8e1e841c85246a6c74cab47c6ea212bc68acfd0c62e6725
  | 6, 9 => 0xf61649e1f615496af6019973f5e011dcf5bafda5f56a71faf44e454bf420369af40419c4f3bd91f3f3487b4df303c3f4f2e2cd85f1845b90f15ee254f1582cd2f1514d15f0d07d81f022e5d0efa50aa1ef0690bfeeb6c0aeee82c328ee6b8ab2ee066d8fedcabfbded98e6d4ed79846ced2e695fed0f2146ecec3956ece046c1ec41d777ebed4b1aeb7f1823eafba58bead79b37eab44034eaac3b0bea34adbdea2c176de9bd95f2e9a06d57e8634e53e7d82b47e6e7ac54e6e1e32be68fcee2e60e7e17e5ff1560e5de7765e5dd1d52e5977d04e542f83be53c6fd6e4ad51dce461410ce3a2e59be31c2994e31753a7e2ea9506e25e7820e200b8b2e1f5e7ff
  | 6, 10 => 0xff6b706aff083ac1fe6faf54fd890f63fd6ada13fc510e04fc3af37afbca0a4cfb30815ffad3ffe0f9978828f95590f2f9554771f91f3fb8f8e7657ff8d4c65cf8791782f82d452cf7998eaff760f6a9f75dcfb9f6ee937ef66bbbf2
  | 7, 0 => 0x13b478a2133606d912fd05a512a036a6128177ed126f593f11f546a611c9fc59116093e1111d5c611101c9f510eee49c10bcd6ce10af5719109989db108a8de8107ac0640f970d4b0f88aeee0edcd7070ed133ec0ecd7e060eccb7400eb2ba8a0e532e160de1f81f0dd0f89d0dbed9ef0db3a33c0c9500f20c5bdf350c0c577e0b8bbf6b0b203b970b15b6280aeb16150ae68dfb09d69a710954eda1092808eb08719fb80801277907f0d0240790ca2a07852a5a076d9aca04e56c620499b2c1046cf47e0451cc9a0426a54103e5727603a5f4b30346c6ec0327c54502fbbdeb02cb0995028b04db020fff7e01c0cf2f0193adbd011dc73700f26ece002f4827
  | 7, 1 => 0x241a19e7240356ad23d4986c2358f6eb226d9e5f225227cd2238b79e220a9a9b2209c1492205790021da3c2021d460ea21b44742214b2741213fea01212bd532201138cd1fbe639e1f96edc61f505e561ed943511eb180c41e21c84f1dbf2e791da3c2791d42c60e1d22f2e51c91f0b51c1160c61c02e4e51b9b06e31b6588df1b54b30e1b36540e1ad3e37a1a93f4c61a52295d1a44266019edd2a919e4b4771983ef5b196926bf194d07b41917953718b98c20189246be1867ad14184d71d418097fbf18035660178028051742223f174164871703b38d16c885cc169f5cd9169ead13169ad4dc168319a4167ebc1d14f312d414c25be7147be17a147387c8
  | 7, 2 => 0x37a1d1e436c151b136a016f7363bc04336209e1535db2393356e0b5e352b3a5934bd92e334bca48e33e83ed833ac494933740dd1335a9b0e32db8bcc32c96d1e32b9d019327c9e7a31c32ec331b30d7c31701ec5315f0dca313507a63116eaad30c2219f30b17a1b30a9414830a6803d300d39e9300c253e3002663c2ffd69612ff1212a2ff00c9c2f57be142ea7d59d2dbb214e2d7c3bfb2d6782ad2cfda1512c9d909e2b5379482aa9504829f7564d29ac83962990644b293de185292e66d9292c0d9728f2496d2880e0ed280c081527d93e00276f815f26c74c0626b6092925e008592547379b250869ae250036df24f1d90e24c4815c24bad1af244d7067
  | 7, 3 => 0x46e757da46ce968746cd9c50465f78f84621c46945db640945d1eda1458b6160455fb1d04541e848452bb7f64488eff6440fed9243fdcee443ee7c4343cc4196434d744142ed440f42a809fe4298d5fc424b4c7341cd32dd417604ab414c6349412582f040f62fdf409e34a4408d4406400015073ff1a89f3fd89f2f3fd242ec3fc0243e3f9ad3953ecd8cab3e0da1cd3e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d628f123d41059b3d0bb5b13d084ce73ce7d84a3c5cd0913bcc4b8e3bbd9fd83b9517d93b76d13c3b6b92a33b41294f3aefec363aa5adab39c95bf039559c2f38f32a20386dc6753860df7e38495668380b1a5e37fc88ca
  | 7, 4 => 0x55a960845516b86d545907f85400b90d53ebb6ee53e4bf6553d94335538ed0be537f76e6533d435d532b31af5310cae852c6dafb52bef5e252652dd552377d0751f0701b51bbbb755169512f5164663951529dc4509f8ca3506e3a1a505960925046c44250429db55015e3964fed6a864fddd8694fa888a84f85907a4f1d7d8f4f1c75a54f01e97c4ef5be6c4ed13bb34d8180284d476b1d4d2f3c8a4d2885244cd3f7294cccf8674cae6cf64c8d80f44c6505a34c50a0f34c1021324c02950f4be20cd84b0d46544a93910d4a1cb69d4a0c99e0492e513d48be36e948a30f48482cc71147e5621747c0936847aec13b479da6ee477294e64749554c470ecdb2
  | 7, 5 => 0x6874221a686021f6685bd80f67af13ba67a3692b679e3ab86724e6de6722ad006716b47367108e52664b1a336608c413655e0be1655be55d64f109006448c29f6438425e6371691462a89ff762a0b64a62615f4b621b7fc562125aeb620d6f8d61fe34066167758561318505611f6657606aaea5604bbc7e60364b426013f4555ff63ef25fecffb25faaa4325f6ce3e65eec2d245e6214035e4f53365e471a635dfdbd4f5bf8a09c5b919bb95b8b47325ab5abb15a910ab55a5fb9955a24f22f59428c4e58bcfd2358871ddb58652e3d57c46348572b3dcc571cea83571071d556cff38d56cdce4e567ab1f4564cc3ef562852a05619d07f55fdc57d55b00d5b
  | 7, 6 => 0x79fc07f6794886ac78e4f5a278d7caf178a935797858dcaa77e48d2577d5519e776a85b476abcfae7673e45e7663a7c676518918764d3db575b7bbb075a3370775910ad37547f2db751d0c7d74b31bd7749f06a7749a204b7414985b740279ad739f2b397391a15173793d24733d13567278be2072675a3b724ff73c71e3fb2171801e44712a2db9711403f870e422b070821968706ffaba6f9675c96f36b6b86f321f156ee55b736ebd78496e3ca8b56e04382c6d97aec66d6ed5cb6d42739e6c96dad26c8cdfa26c33a3606bf88c416bf2d3266bd02c766bbf6b7e6b58cb236af4746f6aeac5db6a866f276a314b076999900369904ec9690b0d3968f8c50e
  | 7, 7 => 0x8b1d15ca8ac1d328895dd9a18911bc2488f2ca4188c8f86088ad1ada88a3b6dc889ee77a87a84624878389bf86bb27768695eaf1868acfaf85e77d9d85b3ccb1857f37778507f4ca84d2c17584d0ab2d84613cd4841693fa84135e9584013fe783f3378c83b31a7d838f9fac836cb1a6836a9b7e83490ab0828431898260f229824f20f6824ebd7681f4635f81d2870381a9d2f7812fe8bb8128f3f38124f5e7811ec7de805efbd8804dee4d7fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7dd7bdf57dcefbd27dc3c7c37d57e2b57c40e7c27c3a52057bdc910e7b84bff87b7c8fb07b4367897b3302f57ae964887a98c0657a7938dc7a51c30479ff8fe9
  | 7, 8 => 0x9bea8a5f9bca85189b87d20b9b2c66e99b237b579a8d182a9a7af97c9a31aaa69a02cdee99f9d8c399d4553f999e3acc98fd6fd798e639c898c8770b989ed467988b180e98440b2297b7adba97b3be8397a2ad8897941ecf977c745d97181da996f519d9967edfc8966e67f0964fc4fc960bbbd995f9626495a70165959b5dd2954959739542aab194ea215094e23c7194dbd1b494acc9529492ddb294213f909406f9df9353153f92bd4609928a05769242763791ffdd0791869cbe913e368f90dec3a2903af60b8f9730f68f87e3d58f66a91b8f0252678ef8c9ee8ed4acb68ea1b5b78e5c135a8d8425078cb80d3c8cac4f718ca877188c90870c8b659dc4
  | 7, 9 => 0xada97aa9ad48081dad1f9a1cacab5189ac584a90aba7945fab8e1314ab2b8525aabb0592aa7319c3a99d0106a96bd003a9536d8da92e1f67a91c00b9a8fdcabba8fa3d0ba8dc75baa888922ba86f1acca86c13e6a85bc329a7de7870a7697e48a7420870a70cc526a6ea9da8a64e8b36a648124ca643b4c5a5ef21d7a5dd0329a54e664ba549f6c7a54349f0a4c9dd97a42a80b8a3dc3944a3d3d878a3bebdf8a3ac4ce7a3091510a304b735a2729855a26835d3a258df4ea203df1fa1f4e361a1eb8460a1ea2ffda184c90da10a5eb9a07a6a93a04f7c21a039bc459f9b20929f36c9de9e34edaf9df24a1a9d3b975e9ce2885c9c26fc249c08a19f9bed4a37
  | 7, 10 => 0xbf942fc8bf42ed9bbebd2cbbbe769f18be2c3e52bdbc8780bd95ab3dbd541193bd4e9e51bd15572dbcc844cbbbe6ae2bbb70a784bb67486ebb5f66ffbab4727abaa031c9ba53eca2ba322c81ba2b822db9fc0058b9c192a0b97ac3e0b940c30cb8db3bf4b83b37d1b7ba7b55b7acf0edb7aa7e56b6e02c80b6b375dab5f481dbb5ec2866b5e0fc76b5c668b8b5bdd37bb5611d4db536f93db535655eb4f2b450b49043bcb41a71fab40c0b47b3ef6d88b37b151bb35ff266b275c1e6b259a973b19f34c8b19e29acb1838f47b158ad0fb14a7c74b0b62913b0b06ff8b084e60eb0316723b0049811aff87daeafe37ca7afabcd08af99e6ccaeaf7316adf473f8
  | 7, 11 => 0xd35f5289d358ca24d2c7c583d277431ed24ac501d23eabb7d1c37e0ed15e3226d0774f61d0657b73cf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce8e225cce0e84ffcdef810bcdef7705cd9702facd79adfbcccd458fcc39a4bbcbcb9f73cb884e68cb78c448cb694c08caccec61cacb121cca94fea2ca8c625dca2c216cc98e47ffc972257ac90dcec6c8f91191c8e27018c82a4e78c7fd48dcc7abb727c77e7691c77d5d96c76b3ee8c74aa3c2c724aea6c613a061c5eaeea0c5af49adc58557c3c5547d17c4cca2acc492f2f4c41fa15ac3e57ed0c2d474bfc2157f87c1522335c11b76cfc0edcc81c09467eac08ae272c060a091c02126d4c016ba9b
  | 7, 12 => 0xe703cb5fe6c3db03e6a45857e6918e0be4ee680be4386609e3cc9162e3a3bb46e3963e6de286305de27a972be173acfee0b0bd65e07b3ab3e0637ff5e010dfbadffd34dddf5c7d15df1c1212df1b03fddf0b1436deae0fc1de9c7c68de7c5035de2570bcde139a83ddf5fcc6ddb2f137ddae2572dd44ebefdd09d483dcf66048dccedae9dc851221dc64a835dc5b1b28dbff73e2db3264eddab6ff36da8a437ada70651bda5e734eda5a94e6da1ba67fda067d68d9f67adfd99ad6ebd992242bd982c8fbd916e5cfd7c1c93cd753c3f4d7000549d6a4388cd69e5019d6363344d58f793dd519e096d4c65289d4b4a79ed48d31c6d45050ead428db12d3ba0645
  | 7, 13 => 0xf78cfa2ef7174645f687dafdf4ed8e48f4c886ecf4b6683ef4643038f452118af3caa704f303e5cdf303c3f4f2feec90f2c3d571f29f8f19f29bf981f2894adcf26d989ff24622c7f1de1c4af1dccc71f1af9c79f179c596f13196a3efb5a3deeee28738ee9b0dd6ee18b783edbd194fedacebaced98e6d4ed95a377ed71f1d3ed6973f8ed070007ecf3ebfdece046c1ecc677f9ec85e6b5ec4ae460ec23b66cebf3dd49ebeba476ebc5bbfbeb500845eb406b8feb1c83beeb05af72eacf38b1eaac3b0beaa4dc92ea5d0618ea36d74ae9e3dfc4e9d243d8e9b88a37e9a376e3e9877a69e8a9e5dbe8a202a5e7c6b1e2e78c552be76e1fb8e72b167be7125d9f
  | 7, 14 => 0xff89d50dff652815ff33d146ff257e59fee14d72feceb7ccfe87aae0fddc089cfdb187fafda9c5a0fce97b37fc68aba3fc453af5fbcfa734fbadfa39fba0a51cfb8cf931fb3c38d9fb25dc2ffab21684faa3a2ccf9dd0963f99e9bb1f8efc2edf7fa7a3ef7af6be0
  | 8, 0 => 0xfe971ab2f92dd199ee12c54de5f2c308c708d5a6c02871debc1d1430ba47a138b40748eea4234630a0e187958f8b65ae77cbd18269904ec95d017f515b40b6ca4e31041e46d957713ef2c9303d084ce73ba45360358f846f242a74e0196926bf19570811167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x410c920000000424c020200000520c520100000410c9200
  | 4, 0 => 0xc810100000000c810100000410c920000000300402040000000000001000004004020500000410c9200000005010d203000000000000100000000c510100000410c920000000000c910000000400c920000000000c9100000005210d2030000054080204000000000000100000000c010100000424c02020000000000001000005210d203
  | 5, 0 => 0xc91000000000100105000004000e205000004004020a0000000040108000000000000800000001081090000000000001000004004020500000410c4208000005344020900000000000000000000006105000000000000100000210402030000000012105000005150820900000000401080000000000001000000000000100000524c02070000021040203000005350020900000000c91000000030040206000000000000100000400402050000051109208000005110920800000000c010700000300402060000052500206
  | 5, 1 => 0x5348020500000001081040000000000001000005344020900000000c0104000005110920800000300402040000051109208000000010810400000000000060000053500209000003004020600000000401090000000000000000005250420800000000c410000000544c420600000001041050000000000005000000000000800000000c9100000000000000800000400402050000000000007000005350020900000000000080000000000000000000010d103000000000000800000000c910200000000c810a0000000000001
  | 5, 2 => 0x80000000000001000005408020400000524c02080000000000001000000000000800000000c01010000000000001000000000000500000535002050000000000000000000000000600000000c910b000000010010500000300402060000030040206000000000000500000000401050000000100107000000000210500000525042080000000040106000000010d103000003004020600000511092080000000108103
  | 6, 0 => 0x4010400000000c01060000050085205000000010810900000001001090000000812205000000004010600000320802090000053508209000000000e1060000000000006000005110d20500000000c010800000000000050000000000007000000000e1050000000002109000000000e108000000000000400000000c01060000000002106000005010d205000000000a108000000010010a000005000e2050000000000007000000000000000000000000030000000000000000000004010800000000c410000000000c810a
  | 6, 1 => 0x10c1050000000104108000000000000c00000535042050000000000009000000000000300000510022050000000012105000000180a205000000000210a00000001001090000000080108000000010010a000000010010700000000401050000040040205000000000e108000000080620500000000c4108000000000e10a000000010010a000000000e10800000000c810a000000000000600000000c01060000000000004000000010910600000001091080000000108104000000010010500000028122050000000002108
  | 6, 2 => 0x108104000000010810400000000000060000000104107000000000a10600000000801040000000006106000000000000700000001081030000000100109000000000000800000000000000000053500205000000000000a00000000c0106000000000000800000000061090000000006105000000000000600000000c81050000000000003000000004010a00000000c010600000510c1205000003110020500000420c820900000000c410000000000000060000000100105000005108120500000000c51090000000002108
  | 6, 3 => 0x4010a0000000000001000000010010a0000000000007000000000a10800000000000000000030040206000000080620500000400062050000040040205000000010810300000038122050000000000006000000080a20500000000000040000000000008000000004010c00000059002050000000000000000002110020500000000021090000000812205000000010810300000000c0106000000000210800000000000070000000100107000000000a105000000000a10900000001081030000031040205
  | 6, 4 => 0x524c0208000000000000800000000c910800000300402060000040040205000000000000700000000c8109000000000000000000001001090000000000000000000000a109000000000610a000000000210800000000c810500000540c12050000000000000000000010410a000000004010800000510c9205000000000e10a000000000000c000000000000000000001081040000000000006000000180e2050000054080209000000000e10a00000420c8209000000000610800000000c0104000000010010a000000008410a
  | 6, 5 => 0x6108000000000000c00000001001030000000000008000000008410500000310062050000000040105000003110020500000000000030000000000005000000004010600000000000050000000006105000000010410a000000000a108000000010010a00000000c810a000000008010800000000c41060000002812205000000004010c00000314c42050000000100104000000000e105000000000e10a00000000021050000031012205000000000e1050000000108103000000010010600000001001060000000000007
  | 6, 6 => 0x1001060000000000000000000000610a00000400402050000053406205000000080e2050000000040103000000000000300000000c01080000000080108000000080a205000004000a2050000000000003000000000a1060000000100106000000010010a00000000c810a000005100a20500000001041080000053504205000000000e1050000000104108000000000e1090000000000008000005250420800000001001090000000040108000000000000800000000c9108000000180a20500000001001070000000000001
  | 6, 7 => 0x30000000040108000000000a1080000000000007000000000e109000000004010a000000004010300000000000070000000100109000005000e2050000000000003000005400e205000000010910600000000c1109000000000e106000004000620500000000c010700000000c0104000000000a108000000000a1080000000002105000000000e10800000310402050000000006108000000000610800000400402050000053500209000000000000a0000000000000000000000000b000004004020500000000c9108
  | 6, 8 => 0x40108000000010010400000000c010c0000000100104000005000e2050000000000008000000000a10800000000c410800000210402050000000006105000000008010800000001041080000000006105000000000000100000000401090000000040106000000010010400000000c0106000000000000900000314c42050000000108109000000001210500000000000040000000000009000000000610600000001001070000000100105000000000000b00000534062050000000000004000000000210500000520c1205
  | 6, 9 => 0xa000000000000300000001091080000000100105000005100e2050000000100104000000080e2050000000000000000000000e105000005350020900000001081090000000000005000000000210800000420c8209000004000e20500000001041080000000006109000000000000a00000510c12050000000000001000005108120500000000c910b00000535082090000000000004000000010010a00000001081090000030040206000005250020600000000c810a0000000100109000000000000500000000c9108
  | 6, 10 => 0x31040205000000010410800000000c010800000000000050000000806205000000010810a000000000210a0000000080108000000000000600000000c010400000000c010700000520022050000000108104000000010810900000000c01080000000006108000000000e10a00000000000090000000100107000005350020500000000000060000000109108000000000000100000008122050000000100103000000000a1080000000000006000000000000300000000c0106000000010410800000000c9108
  | 6, 11 => 0x40104000000000210900000000c01070000000100109000000010810500000535082090000000012105000000000000500000000c0100000000000000a000000000610a0000000000007000004000e205000000004010600000000c010600000314c420500000000000000000000000009000000000e105000000280e2050000020040205000000001210a00000000021060000000000003000000000000600000000c0105000000000000800000018122050000000000008000005100e20500000000000080000000002108
  | 6, 12 => 0x61080000040006205000000000a10600000514c82050000000109106000000010010a00000000c810a000000000000b00000000000090000000040106000000000a108000000080a205000000000000800000000c410a000000010010a00000535002090000000040103000004000e205000000000000600000000c01060000000006105000000010410700000400402050000000002106000000004010300000000c5109000000008010500000534062050000000000007000000000000400000000401080000000002105
  | 6, 13 => 0x3000000004010500000525002060000040040205000000000a109000000010410500000000000010000000040104000000000000100000000c01040000031100205000000180a20500000000000040000000000005000004000e2050000000100107000000000000100000000c0106000000000610a0000000108109000000000000c000000010d105000000000e109000000000000000000001001090000000002105000000004110800000028122050000000006105000000000e10a0000000080104000000001210a
  | 6, 14 => 0x1000000000000700000001001060000000000003000000000000000000001001040000040040205000000000210800000000c01060000000040106000000010010a0000000000001000000000e10500000000401060000000108104000000001210500000000c01070000000000001000000000000700000000c410a0000000100109000000000e109000005348020500000001001090000000100107000005344020900000000000000000000000000000000008010800000000000050000000006108000000000000a
  | 6, 15 => 0xe108000000004010800000000801080000000100105000000004010600000000021080000000104107000000010010500000000841030000000000000000000381220500000000c410500000000c0106000000000a1080000005900205000000000000100000000000010000000000001000000000000c000000000e10800000000061080000000100109000000080e2050000040040205000004000a2050000000000006000000588020500000000c01060000000002108000005100e205000000000610a0000000006105
  | 6, 16 => 0x300000310402050000032100209000003004020600000000c010400000540c1205000000008010c00000000c010400000001001060000000040106000000000610a0000000000001000000000000000000000c0101000000010410a0000050012205000000080a205000000000000c000000000000600000001081040000000084103000000000000000000310022050000000040108000000000e109000000001210a0000000109108000000180e2050000000040108000000000000300000000c81050000000000001
  | 6, 17 => 0xd00000001081040000000100103000000000000300000000c0107000000000000100000000c910800000000000030000000000000000000000000700000000c01070000005880205000004000e20500000000c11090000053500205000005340620500000000000050000040040205000000010010700000001041050000000080108000000000000700000000c0105000000000000000000000061080000000108109000000000000000000420c82090000000000009000000000a10500000001091060000000000006
  | 6, 18 => 0x2109000005204120500000311002050000000000007000000000000100000000c510500000540c52050000000108109000000004010800000000000080000000040106000000008010500000000000070000000040103000000010410a00000000c410800000000000080000000100107000000000000000000000401060000000000003000000280e205000000000210600000000801080000000100103000000000e10a0000000000009000000004010400000000021080000040040205000000008010c0000031040205
  | 6, 19 => 0xe105000000000610a0000000002109000000004010600000000c41060000000000005000000010010900000000000000000000109108000000000a108000000004010500000058c42050000040040205000000000e10a00000000000090000000000003000000008010c000000010810900000001001090000001812205000000001210a000000000000800000000061050000053500209000004000a2050000000109108000000000e1050000030040206000000000a10a0000000002105000005340620500000058c5205
  | 6, 20 => 0x400000000061060000000006106000000000210800000000000050000000000003000000004010900000000c91050000000040108000000000210800000000c01040000000108109000000010410500000314c4209000000000000b0000000000009000002108020500000001081040000000100106000000000e1060000000000009000000010010a0000000104108
  | 7, 0 => 0xa10500000000c4105000000010c105000000004010900000000000090000000006105000000010c105000000000000400000000000040000000002108000000000e10900000000c410600000000c01050000000000004000000000000300000000061050000000000009000000000a1060000000000004000000000e105000000010010600000000c41050000000000004000000000000800000000000060000000000000000000000a108000000000610500000000c810800000000c8109000000000e1080000000006105
  | 7, 1 => 0x210900000000c41050000000000007000000008010600000000021080000000006105000000000000000000000021060000000080108000000000000000000000c8105000000008410500000000000000000000081108000000008010500000000401050000000000006000000000610900000000000040000000000008000000000e105000000000a1090000000000008000000010010500000000000040000000006109000000000000800000001001050000000012105000000000a10600000001081050000000000003
  | 7, 2 => 0x1001050000000000009000000000000a000000008410900000000000070000000040109000000000000700000000000060000000002105000000000000800000000c8105000000008010500000000000090000000000006000000000000500000000c010500000000401060000000000009000000008410800000000c4109000000004010800000001001050000000000008000000000000a0000000000006000000000000500000000121050000000000008000000000610500000001081050000000000009
  | 7, 3 => 0xe10500000000c8105000000000000600000000000090000000040106000000000000900000000841050000000000007000000000000300000000c5105000000000000300000000401050000000100105000000000a1080000000000009000000000000700000000000080000000000009000000000000600000000c01080000000000004000000000a10500000000c410500000000000090000000000004000000000610900000000c81090000000040105000000000a108000000000000c00000000021050000000000008
  | 7, 4 => 0xc0109000000000000900000001001050000000006105000000000e10500000000c5105000000000e10500000000000080000000012105000000000000c00000000021050000000100105000000008510600000000841050000000080105000000000000600000000401050000000000007000000000000a000000000000a000000000e1090000000084105000000000a105000000000000500000000c810600000000c510900000000c410500000001081050000000006108000000000000500000000000040000000000004
  | 7, 5 => 0xc0106000000010c105000000008410500000000401050000000006106000000000e105000000000000600000000c5105000000001210500000000021080000000000009000000000610500000000000040000000000009000000000000800000000c0105000000000000800000000000040000000002105000000000a10500000000c010600000000000000000000000006000000000000400000000000050000000000009000000000e10900000001041050000000080106000000000000800000000021050000000100109
  | 7, 6 => 0x1081050000000000004000000000000a000000000000900000000000070000000000007000000000610600000000c810800000000c01090000000000009000000000000a00000000c510500000000c4105000000000a105000000000000900000000021050000000006105000000000000a00000001081050000000000004000000008110800000001001050000000000005000000004010500000000000040000000000004000000000000800000000000070000000084105000000000000900000000061090000000040105
  | 7, 7 => 0x61060000000000004000000000a108000000000e105000000000000800000000c8109000000000a10900000000c01080000000000000000000001210500000000c410500000000000060000000000008000000008010500000000000030000000104105000000000000300000000c810500000000000060000000100105000000000000c0000000000007000000000210900000000c51090000000080109000000000a1060000000100105000000000e10500000000000090000000006105000000000e10600000000c4108
  | 7, 8 => 0x800000000c0105000000010c105000000008010900000001041050000000000003000000000000400000000000070000000000008000000000000a000000000e1090000000002106000000000000a000000000610500000000000050000000100109000000010410500000000c81050000000000009000000000000400000000c010800000000000050000000100105000000000e10500000000c5105000000000000400000000000090000000000004000000000000a000000000000600000000061050000000000000
  | 7, 9 => 0x10410800000000000080000000006105000000000000900000000c5105000000000000c00000000c0106000000000e105000000000000800000000000070000000000006000000000000400000000401060000000108109000000000a1050000000000009000000000000400000000c010900000001001050000000000008000000000a106000000000000800000000000000000000104105000000008410600000000000050000000000008000000000000900000000c4105000000010010500000000000080000000000003
  | 7, 10 => 0x8410800000000000060000000000005000000000000400000000c8105000000000000c0000000000009000000000e1090000000000008000000010810500000000c810500000000000020000000000003000000000000800000000c410500000000000070000000100105000000000a105000000000000300000000c010900000000000080000000108105000000000000a0000000000000000000000000700000001041050000000080106000000000000400000000000060000000006105000000001210500000000c4105
  | 7, 11 => 0x9000000000000700000000c8108000000000000600000000c01050000000000007000000000000a000000000210800000000c510500000000061050000000000008000000000a10800000000000000000000000009000000000000a000000000000900000000061090000000000006000000000610500000000c01050000000000004000000010c105000000000000400000000c4108000000010810500000000c8109000000000a108000000000e105000000010810900000000c01050000000080105000000000e108
  | 7, 12 => 0x80105000000000000900000000000050000000006106000000008010800000000c4105000000000000600000000c51050000000000008000000000000700000000000040000000000009000000000000700000000c410900000000c51090000000108105000000000e109000000000e10500000000c01060000000000006000000000e109000000000000700000000000060000000000006000000000000000000000401080000000000008000000010c10500000000801090000000000005000000000000c0000000000008
  | 7, 13 => 0x9000000000000600000000021090000000080105000000010c10500000000000040000000104108000000000000a0000000000008000000000000700000000c0105000000008410800000000c8105000000000000800000001041050000000002105000000004010800000000c8105000000010c10500000000c010500000000000040000000108105000000000000800000001001050000000000009000000000000300000000c810900000000c4108000000000e105000000008010900000000000090000000006109
  | 7, 14 => 0xe108000000000000c0000000000003000000000000400000001081050000000000006000000000a10900000000c810900000000000030000000000004000000000000900000000c51050000000084109000000000000800000000401090000000000009000000010410500000000c41050000000000009000000000e1050000000084105000000001210500000000401050000000000004000000000000900000000c410900000001081090000000080105000000000e105000000000000700000000851060000000000008
  | 7, 15 => 0xe10500000000061060000000002108000000000000000000000c4106000000000210500000000000050000000002108000000000000800000000801050000000000009000000000e109000000000000400000000000070000000080105000000000a106000000000000800000001001060000000006108000000000a106000000000000300000000801080000000006108000000000a1050000000000008000000000e10600000000c4106000000000a10800000001081050000000006105000000000000a0000000000003
  | 7, 16 => 0x1001050000000000008000000000210900000000000030000000012105000000000000600000000061050000000084106000000010c1050000000000007000000008010800000000c81050000000006106000000000000900000000000040000000080106000000000210500000001001050000000002108000000010c105000000008410500000000401050000000000003000000000a109000000000e10500000001041050000000012105000000000000c000000000610900000000c410500000000000040000000000003
  | 7, 17 => 0x610500000000021050000000084109000000000000a0000000040109000000008110800000000c51050000000000008000000000000600000000061050000000000008000000000000900000000000080000000000007000000000000400000000841080000000000009000000000000300000000c810600000000c010600000000c5109000000000e10500000000841050000000040105000000000000900000000000080000000000004000000000000800000000c4109000000000e10500000000401080000000100105
  | 7, 18 => 0xc510900000000c41050000000000008000000000e1050000000000004000000000000400000000c810500000000000090000000012105000000000e105000000000e10900000000000060000000084105000000010010900000000401050000000000005000000001210500000000000060000000100105000000000000a00000000000030000000000004000000000a10500000000000000000000000008000000000000600000000c410500000000061090000000000007000000010c105000000000000c00000000c8109
  | 7, 19 => 0x800000000000040000000006105000000010c10500000000c5105000000000a105000000000610500000000c810500000000061050000000000004000000000a109000000000000c000000000000000000000c0108000000010410500000000000080000000006105000000010010500000000000060000000100105000000000000a000000000000a0000000000007000000000000900000000c810600000000061090000000012105000000000610800000001041050000000000009000000000a108000000000e105
  | 7, 20 => 0x1001050000000000006000000000000800000000841050000000000003000000000000300000000061050000000100105000000000000900000000c41050000000000006000000000000900000000000040000000002108000000000000500000000c410500000000000030000000000006000000000a105000000000e105000000000e1050000000000006000000000e109000000010010500000000000090000000100109000000000610500000000801050000000000004000000000000600000000000080000000000009
  | 7, 21 => 0xa106000000000000c0000000000008000000000e1060000000085106000000000000500000000c0109000000000000000000000000040000000000009000000008110800000000c8105000000010010500000000c010500000000000070000000002105000000000000600000000c01050000000000008000000000000800000000c8105000000000000700000000000030000000006109000000000a10500000000c8105000000000000c00000001001050000000000003000000000610500000000c510500000000c4108
  | 7, 22 => 0xa1060000000084105000000004010500000000000040000000100106000000000a10800000000c5105000000000a105000000000000800000000c8108000000010c1050000000108105000000000000a0000000000007000000000a10500000000000070000000006106000000010410500000000000060000000000009000000000000000000000000040000000002105000000000e105000000008410500000000000060000000040105000000010410500000001001050000000000006000000000610500000000c5109
  | 7, 23 => 0xe1050000000002105000000000000500000000c010600000000000070000000000009000000008110800000000c01060000000000006000000000000800000000c51050000000084106000000000000600000000801090000000000009000000000000900000000c810500000000021060000000000005000000000000000000000c010500000000c4106000000000000600000001041080000000080105000000000e10900000000c010800000001001090000000000004000000010c10500000000000090000000000008
  | 7, 24 => 0x4000000000000c00000000c51050000000000004000000000000c0000000000008000000000e105000000008010500000001081050000000084105000000010010500000000000040000000000008000000008410500000000c01090000000040105000000000000800000000c0105000000000000c000000000a108000000000000000000000000090000000104105000000000e10800000000c0105000000000000c000000000000600000000000000000000000006000000000000000000000401060000000000008
  | 7, 25 => 0x3000000008010500000000801080000000000009000000000000800000000021080000000000007000000010c105000000000210500000001081050000000100105000000000000500000000c410800000000c0105000000010810900000000000090000000000004000000000e105000000000000000000000000080000000006105000000008010500000000c4109000000000000400000000c51050000000000003000000010410500000000000000000000000008000000000210800000000000000000000000006
  | 7, 26 => 0x9000000000000900000000000060000000000007000000010410500000000841080000000000009000000000000a0000000000009000000000e1090000000084106000000000000c000000000210900000000c81060000000104105000000008010900000000000030000000000009000000000000800000000000080000000000008000000000000800000000c81080000000000006000000000e105000000000e1050000000000007000000000e1050000000012105000000000000700000000061050000000000000
  | 7, 27 => 0x4010500000000c41050000000104108000000010c1050000000040108000000008410500000000000080000000040105000000000000600000000000000000000000004000000010010500000000c81050000000000000000000000000300000000c0105000000000000700000000061060000000084109000000000610900000000801050000000040109000000000000600000000000040000000000008000000000610500000000021050000000000003000000000000c000000000000c00000000c01060000000108105
  | 7, 28 => 0x8410900000000c01050000000000004000000004010900000000000060000000000009000000000000300000000c81050000000084109000000000000a000000000000c0000000108109000000010c105000000000e10500000000061090000000000003000000010010500000000c41090000000000003000000001210500000000000060000000000004000000000a105000000008510600000000c41050000000006105
  | 8, 0 => 0x50000000000006000000000000500000000000050000000000005000000000000900000000000050000000000008000000000000500000000000090000000000005000000000000800000000000060000000000005000000000000500000000000050000000000005000000000000500000000000090000000000006000000000000800000000000050000000000009000000000000800000000000050000000000009
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_189 roots_189 5 s ws hint
  | 1 => checkCutEntry dom_227 roots_227 5 s ws hint
  | 2 => checkCutEntry dom_195 roots_195 5 s ws hint
  | 3 => checkCutEntry dom_228 roots_228 6 s ws hint
  | 4 => checkCutEntry dom_226 roots_226 6 s ws hint
  | 5 => checkCutEntry dom_231 roots_231 8 s ws hint
  | 6 => checkCutEntry dom_225 roots_225 7 s ws hint
  | 7 => checkCutEntry dom_223 roots_223 6 s ws hint
  | 8 => checkCutEntry dom_221 roots_221 7 s ws hint
  | 9 => checkCutEntry dom_229 roots_229 7 s ws hint
  | 10 => checkCutEntry dom_230 roots_230 7 s ws hint
  | 11 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 12 => checkCutEntry dom_181 roots_181 5 s ws hint
  | 13 => checkCutEntry dom_207 roots_207 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_232 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_232 == dom_232) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_232 goalM u ys) : RunD dom_232 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_232 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_16 : ∀ i, 16 ≤ i → i < 17 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 17 → (Z 4) i = true := (range_split z_4_0 z_4_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 32 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_32 : ∀ i, 32 ≤ i → i < 46 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 46 → (Z 5) i = true := (range_split z_5_0 (range_split z_5_16 z_5_32))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 16 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_16 : ∀ i, 16 ≤ i → i < 32 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_32 : ∀ i, 32 ≤ i → i < 48 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_48 : ∀ i, 48 ≤ i → i < 64 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_64 : ∀ i, 64 ≤ i → i < 80 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_80 : ∀ i, 80 ≤ i → i < 96 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_96 : ∀ i, 96 ≤ i → i < 112 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_112 : ∀ i, 112 ≤ i → i < 123 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 11 112 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 123 → (Z 6) i = true := (range_split (range_split (range_split z_6_0 z_6_16) (range_split z_6_32 z_6_48)) (range_split (range_split z_6_64 z_6_80) (range_split z_6_96 z_6_112)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_0 : ∀ i, 0 ≤ i → i < 16 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_16 : ∀ i, 16 ≤ i → i < 32 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_32 : ∀ i, 32 ≤ i → i < 48 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_48 : ∀ i, 48 ≤ i → i < 64 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_64 : ∀ i, 64 ≤ i → i < 80 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_80 : ∀ i, 80 ≤ i → i < 96 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_96 : ∀ i, 96 ≤ i → i < 112 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_112 : ∀ i, 112 ≤ i → i < 128 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_128 : ∀ i, 128 ≤ i → i < 135 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 7 128 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 135 → (Z 7) i = true := (range_split (range_split (range_split z_7_0 z_7_16) (range_split z_7_32 z_7_48)) (range_split (range_split z_7_64 z_7_80) (range_split z_7_96 (range_split z_7_112 z_7_128))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 21 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 5 16 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 21 → (Z 8) i = true := (range_split z_8_0 z_8_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_9_0 : ∀ i, 0 ≤ i → i < 1 → (Z 9) i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z_9 : ∀ i, 0 ≤ i → i < 1 → (Z 9) i = true := z_9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
  · exact fun i hi => z_7 i (Nat.zero_le i) hi
  · exact fun i hi => z_8 i (Nat.zero_le i) hi
  · exact fun i hi => z_9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_232 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_232 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_232 roots_232 goal_232 10 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_232 goal_232 := by
    have h0 : isConstB dom_232 goal_232 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_232
theorem low_232 : Lower dom_232 roots_232 goal_232 10 := S_232.noCircuit
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_top_bits : ∀ r : Fin 64, roots_232.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_top_lt : ∀ r : Fin 64, dom_232.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_232 T)
    (hlow : Lower dom_232 roots_232 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_232, Avail mask256 roots_232 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_232 hfan 0 roots_232 roots_232 rfl hsup0
  set out := (execN C.gates roots_232).getD C.output 0
  have hout : out &&& dom_232 = T &&& dom_232 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_top_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_232 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_top_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_232).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_232)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2; exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_232.testBit r = false := by
        apply Nat.testBit_lt_two_pow; have hR : dom_232 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_232).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdtop : dom_232 &&& mask256 = dom_232 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_232 = T &&& dom_232 := by rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hdtop, hout]
  have hnc_m : ¬ IsConst dom_232 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdtop]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws_top : ∀ w ∈ ws, Avail dom_232 roots_232 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hdtop]⟩
  obtain ⟨q, next, hq, hav_q, _⟩ := contraction hdtop hdtop hnc_m hrun (show NatReach dom_232 roots_232 0 roots_232 from rfl) hws_top
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t; have : C.gates.length ≤ t := hsz; omega
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77582__k10_aux
theorem PEqualNP.Outside.V_meta_77582__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068869318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77582__k10_aux.upper, PEqualNP.Outside.V_meta_77582__k10_aux.lower⟩
