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

namespace PEqualNP.Outside.V_meta_77776__k10_aux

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
def dom_162 : Nat := 0x4444444444444444
def goal_162 : Nat := 0x4440404044004000
def roots_162 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_196 : Nat := 0xff000000ff
def goal_196 : Nat := 0xea000000a8
def roots_196 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_208 : Nat := 0xf0f0f0f
def goal_208 : Nat := 0xe0a0a08
def roots_208 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_216 : Nat := 0xffff
def goal_216 : Nat := 0xeaa8
def roots_216 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_220 : Nat := 0x5555555555555555
def goal_220 : Nat := 0x4440404044004000
def roots_220 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xccc8c8c8cc88c888
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xe0a0a0a0e0a0a08
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xea00ea00aa00a8
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xeaea0000eaa8
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xeeaaeaa8
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeeeaeaeaeeaaeaa8
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_162
def pairsG : List (Nat × Nat) := [(6, 14), (6, 38), (10, 14), (10, 26), (18, 26), (22, 30), (22, 54), (34, 38), (42, 46), (42, 58), (50, 54), (50, 58)]
def r1sG : List Nat := [6, 6, 10, 10, 18, 22, 22, 34, 42, 42, 50, 50]
def r2sG : List Nat := [14, 38, 14, 26, 26, 30, 54, 38, 46, 58, 54, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6691929067022, 55002193598990, 46274683217422, 11176347575822, 6778031320590, 55002191771150, 19834530568730, 55156071603738, 55191172429338, 6778300799526, 6778165541414, 6812526587446, 55070913083958, 55156071599674, 55156341086778, 24369747597882, 55156071609914, 46394606751246, 37427050581518, 19972439281166]
def xsM : List Nat := roots_162.map (· &&& dom_162)
def goalM : Nat := goal_162 &&& dom_162
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd82e20d3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444400000000444400004444000044004400440044004040404040404040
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_162 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_162 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_162 == dom_162) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_162 goalM u ys) : RunD dom_162 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_162 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_162 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_162 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_162 roots_162 goal_162 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_162 goal_162 := by
    have h0 : isConstB dom_162 goal_162 = false := by decide +kernel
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
end S_162
theorem low_162 : Lower dom_162 roots_162 goal_162 4 := S_162.noCircuit
namespace S_196
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 33), (2, 3), (4, 5), (6, 7), (6, 38), (32, 33), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 32, 34, 34, 36, 36]
def r2sG : List Nat := [3, 5, 33, 3, 5, 7, 38, 33, 35, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6743117595942, 1125382292227, 6743201809155, 4424422786307, 37409735778563, 2345658622211, 1246079558403, 6601937462019, 6601465594629, 6752259212037, 4553271484677, 39737610150149, 39737643902213, 1246146921761, 1246113113633, 39599701623589, 1254703375141, 39728464462630, 39728464471334, 37538115027715]
def xsM : List Nat := roots_196.map (· &&& dom_196)
def goalM : Nat := goal_196 &&& dom_196
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6d592d152bf21732
  | 4, 0 => 0x9b5b931976e5fe7b708f56693e9727f5385d57c42b6625b4195b4b5b
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0000000e0000000cc000000cc000000cc00000000000000c0000000c0000000aa000000aa0000008800000088000000550000005500000000000000ff
  | 0, 1 => 0xff000000f0000000ff000000aa000000ff00000000000000fc000000fc000000f0000000f0
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa9434a7634
  | 4, 0, 0 => 0xa86140a8634ca8635086304a86535ba8635a86325
  | 5, 0, 0 => 0xa8634
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x60000000000000036800000000000003000000000000000060000000000000000700000000000000000000000000000ff8000000000000007f
  | 0, 1 => 0xff00000000000000f870000000000000f800000000000000f780000000000000c70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe720000000000000b690000000000000b400000000000000a6000000000000005bf00000000000001290000000000000a40000000000000003b
  | 0, 1 => 0xff60000000000000fff0000000000000fc40000000000000f7b0000000000000e72
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_196 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_196 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccccccc, 30)], [(0xf0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c, 2), (0xcccccccc, 30)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_196 == dom_196) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_196 goalM u ys) : RunD dom_196 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_196 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := z_5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_196 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_196 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_196 roots_196 goal_196 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_196 goal_196 := by
    have h0 : isConstB dom_196 goal_196 = false := by decide +kernel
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
end S_196
theorem low_196 : Lower dom_196 roots_196 goal_196 6 := S_196.noCircuit
namespace S_208
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (8, 9), (10, 11), (10, 26), (16, 17), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 1, 1, 2, 8, 10, 10, 16, 18, 18, 24, 24]
def r2sG : List Nat := [3, 9, 17, 3, 9, 11, 26, 17, 19, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11072443582746, 1142629270275, 11072595165955, 8839447054595, 19834461163779, 2276737028355, 1177090593539, 10999714484995, 10999579214601, 11098497680137, 8899576008969, 26491661521161, 26491762645257, 1177225333009, 1177124149777, 26422808281881, 1202894541593, 26465605452570, 26465605458202, 19894456484611]
def xsM : List Nat := roots_208.map (· &&& dom_208)
def goalM : Nat := goal_208 &&& dom_208
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x21b3afde205d852e
  | 4, 0 => 0x9d277db14dec476039a06135256ff9442543baa61a9db4f605d02eb9
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000000000000000c0c0c0c000000000c000c00000000000a0a0a0a000000000808080800000000050505050000000000000f0f
  | 0, 1 => 0xf0f0f00000000000f0f0000000000000f0a0f0a000000000f0a0000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb653487534
  | 4, 0, 0 => 0xa7534a75435075304a975350a7514ba7535a75325
  | 5, 0, 0 => 0xa7534
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc700000000000000c0000000000000003680000000000000060000000000000000700000000000000000000000000000ff8000000000000007f
  | 0, 1 => 0xff00000000000000f800000000000000c770000000000000c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe720000000000000e400000000000000b690000000000000a6000000000000005bf00000000000001290000000000000a40000000000000003b
  | 0, 1 => 0xff60000000000000fc40000000000000fff0000000000000fc4
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 12 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 12 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 12 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_208 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_208 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xcccc0000cccc, 14)], [(0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xcccc0000cccc, 14)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_208 == dom_208) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_208 goalM u ys) : RunD dom_208 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_208 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := z_5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_208 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_208 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_208 roots_208 goal_208 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_208 goal_208 := by
    have h0 : isConstB dom_208 goal_208 = false := by decide +kernel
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
end S_208
theorem low_208 : Lower dom_208 roots_208 goal_208 6 := S_208.noCircuit
namespace S_216
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (4, 5), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12]
def r2sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 9, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6640036807950, 1125382292227, 6640121021187, 4424018560259, 11021054052611, 2242175174915, 1142596111107, 6601533229827, 6601465594629, 6648777343749, 4449788037381, 13245847636229, 13245881388293, 1142663480585, 1142629666313, 13211420984077, 1151219927821, 13237106180878, 13237106183438, 11046756745987]
def xsM : List Nat := roots_216.map (· &&& dom_216)
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7d0175b29bc830211004625
  | 4, 0 => 0xd5ebc12657e3d3b02c89b5bf16bd3049129291b90fdaabe907006be5
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cccc000000000000c8c8000000000000c0c0000000000000aaaa000000000000a0a0000000000000555500000000000000ff
  | 0, 1 => 0xffaa000000000000ff00000000000000fcfc000000000000faf0000000000000f0f0
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb8534ba434b9634
  | 4, 0, 0 => 0xb86140b8634b87635086304cb8635b86325ba8635
  | 5, 0, 0 => 0xb8634
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00000000000000036800000000000000600000000000000060000000000000000700000000000000000000000000000ff8000000000000007f
  | 0, 1 => 0xf870000000000000f800000000000000f780000000000000c700000000000000c70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe400000000000000b690000000000000b690000000000000a6000000000000005bf00000000000004320000000000000a40000000000000003b
  | 0, 1 => 0xfff0000000000000fc40000000000000f7b0000000000000ff60000000000000e72
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_216 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_216 == dom_216) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := z_5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_216 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_216 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_216 roots_216 goal_216 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_216 goal_216 := by
    have h0 : isConstB dom_216 goal_216 = false := by decide +kernel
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
end S_216
theorem low_216 : Lower dom_216 roots_216 goal_216 6 := S_216.noCircuit
theorem low_220 : Lower dom_220 roots_220 goal_220 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 12, 14)] (by decide +kernel) (by decide +kernel) low_162
theorem low_223 : Lower dom_223 roots_223 goal_223 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_162
theorem low_224 : Lower dom_224 roots_224 goal_224 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_208
theorem low_226 : Lower dom_226 roots_226 goal_226 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_196
theorem low_228 : Lower dom_228 roots_228 goal_228 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_196
theorem low_230 : Lower dom_230 roots_230 goal_230 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_208
namespace S_232
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (1, 17), (1, 33), (2, 3), (4, 5), (6, 7), (6, 14), (6, 38), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (16, 17), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (32, 33), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 10, 12, 12, 16, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 32, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [3, 5, 9, 17, 33, 3, 5, 7, 14, 38, 9, 11, 14, 26, 13, 14, 17, 19, 26, 21, 23, 30, 54, 25, 26, 29, 30, 33, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [6640861521411, 24447963697429, 57398681741589, 30830151210266, 37401582176003, 1194472187395, 6675387189509, 39703551811853, 57295872081166, 57269934307857, 17833444582681, 26646380355098, 19886437638426, 48387438487075, 48404652242217, 35189407423747, 46248813078019, 61667546301701, 4432577039621, 55062222671365, 30790789236997, 24447424535813, 55182547288865, 39797907072545, 6601838562563, 19796512613635, 46437556630793, 2276351611153, 30933363792145, 24344344994593, 37556203163913, 46403837371937, 1126290565379, 30829478877722, 1168937722641]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 1
  | 4 => 39
  | 5 => 221
  | 6 => 528
  | 7 => 285
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaad0bc43
  | 4, 0 => 0xf86617dff6c8d8c6ef56d0caebe8bb1fe99cb3c3e7816c07e24ce0cbe1af7136d5096de4d12c865dd026d46fcbc433eec32d24b4b2c2bac8af5d7108a59a6db0a17058379e47842090beed018eda2cda87eff97c81760e238021aee075b9dd9f6ec9f56769df4890690b194563cae562632adac15e12230753eeff0e4aeedf2d456a495e39734b1c2ed0ab2c2995fdfe265665e822c26d690cee922b
  | 5, 0 => 0x47645ef34639f0e1459b5d3f44a551e943319c6342e96a184289b01340350b4d3f63a06e3f4bd8cc3dbc91973ba667a539259bc13897142636d90aa0360d5e133541d84733e6ad84337143bd3074cf012d5ce08f2c5ba4d2282df9d624d4ae61234e562a230546c522e3827921ff5f7a202935991f942c271f2aa8e41ef5156c1e13b0a11b19d5681a852e2a1a085695190c22021804189317518aea15d978a614823b8a133805d0126597c81177a50510bb9cdd0e55f46a0c9d7f830c72445d0a8242d60a533c730996daf909382ff208b1c473087ff726076b14b80755dfc907536fcb06595e5904aca314038f95d1036f9893029203c001c1dc3b00693c6d
  | 5, 1 => 0x92a41b4f925a0bda91f33dbe91d9886c900835a78fdf7c278f66e35f8d7562318ba64bfe8aedf87b8a4e354886b61def8677e5d385dd724a84a8260a837a19a582d57254814c63638033ff7e7e704b2f7e6a3bbe7b6f03d67aeb5e607ae71a677a387ae778ef6c3578088b7177fb332575e7b00875c764c975adbe2174e5634274b8d6c67495ab037485da557451d97772e4cf65712a32127099ee5b6c4d153a6b0a446b69b3aa89673eba1f64fcf27f6347a06560b55c615ffaaef85dba50955a50e82e5a28b4275a22b35058a02f6d58203054567018dd56141b5a541ef61c53adc0485181f4a9517d83464ce1c9bd4cbdd8104a4b96d148df0f44479981eb
  | 5, 2 => 0xdc442853dc364605daad27a5d9527f13d901cb71d89202d1d81a681fd711d81cd70e7e19d3ecaa9fd1e32340ccebfffdcaee431ccaeb9839c39e7024c1780f88c0a9b9f6c05ad3f3c011dd03bf4ee9edbefba008be9b698dbd542f69bd1ace95bc8c3fa6bb6f146db895edcdb81ebf97b4f6d51eb465e602b434601db32eaef0b3197a01b221bdacb1136734b0feb3c3afc13b44ad2894f9aca5b320ac67b3f8abdedbf8ab416c63ab14b5c4aa231821a9eb4505a87342eea749ee1da1eb035c9fbb8b9b9f734be49ef80a1e9ca651d69c911ce79c27bf459c264e529c0652039b3bb05a9b228448959781e295562f1b9540fa2c94b44656938994d892b655c2
  | 5, 3 => 0xff852e18ff715a80ff511b8cfecc5b79f9a95614f94c749af8218788f800fcbbf62e310cf5390f78f497d9f2f4568107f3f25fbdf327f92bf05196fdf04c54b9ee6310f6ee332090ed9b1851ed0fb2faec6dd383ec028cbae7433858e62edce6e2588b81e198daabe0273976dfb093c7dd1a5b1c
  | 6, 0 => 0x219f0041212acd6b20e724392056e99320448ff32027e330200769371eddb3ea1d3fbb751d2e7c551c2e05161bf318101aed17821aa2b16e19c933461946ccc418917f9417ec8ed517714d0f1765f31f17015c7216e53d6716da8c6f16d1a88d167ce5471673c4ea16242ffa15e3898f157f2c9b151f94c7141217bc13a474e1139bc739131b153c112082bb108dfb00102a73eb0fa62cf90f1120150efc98350eccb7400ebe310e0e5c2def0dc0f27f0db9ad4e0a6c80af09c7067a08f7f14308c28abe0899341407c8d1c2074bbea706e4120e0686757b06711f8705efd9fd0531d72205032bb4049fe583034547c702f2cd01027b432e01afdb03007d1f41
  | 6, 1 => 0x484290cf47960fd446d407a5466a84624661b93f44ad8b4f447f23434432246e4364db2a42cfc30940f40ffa3fda785c3eebff8f3ec0ecb33e6100763e4ad1f33e118dd93da80a963d927cff3cf861c03af8c8873a75cc8339649a893922fce7388da0e2380acf4537e2065137c82cde363957f735c09364358231293548a1e8353cf1b334d143a23456a4b43424537933f54673332ff0823324466032adc65a32534cc3308b8d4b2f4082e62e5701362e55058a2e3359162d6ecb4f2cdf28f32cd99b922c5e54df2c42fb072b4cdf842b343acd2b2f01052a62b284298caa25274c4bc22690439a254f9c342525c6f923c6de8523baaf5421eb433c21eb3029
  | 6, 2 => 0x65b8497f65a31490657b387864cba8fe6459159463e8c97763593cf16327452262c7ad3b62b6707a6287a9766266db8a61fd58476145d39d606b75185e12ae4b5dd07bcd5dd010335d7c35235d09429c5d08d8905c9ed3475c6954b95c4850ef5c132dfc5bfa05395bec07075b791fcb5affc35a5a1d1ad1594b892058bd7e38572871f656d3c255569eb1a4563267f6562c1268557784d65538472b549d984f5450ce9253703605531c3092523ac82c52352cbc51858ff2514d96cf513a3aeb5009e1004fe087f64f8b1b0d4f87c10a4f5a6fd74e2ee3624e0c25b64d8edfa44d0c14d24cb02b5b4be198184bcac3884a457cb94947355048b14f3c48ae4b26
  | 6, 3 => 0x8746a1cb86d3631f86bfcae3844692f583fd562083e1371582fb85c782e5430282d5725482cc7f64816d22cc8130b7408105c12f80d1c6c180614b0d7fe457a97f295a5c7dbbec7d7d77ddab7d1360dc7cc86c177c6007d37bf891e37b9e53b07b0b46b1799d34767976ef167953367178cdfb5b779b252277300fd377075dda75bddb907404923d73dc775a73ab9b337394312f731d8acd71c5b78b71a8d4f0718e49e471853a976fd553446f7dddb36f04f4606ee8d5556d25116d6ccfc3f86cb4bf456c7449096c6ba2ae6b6726f26b2ac9b66b2aa9616aa02f9d6a62c5fb69d0b506689eda7667d1992867c9752c6784932a67003023667b89e265df9c01
  | 6, 4 => 0xa42629e7a3981dd5a3907eeea3351181a296fa28a26b8c33a24f97f8a204a732a042d5bd9f143c8f9eb8de3d9e73e15c9e6e1c509e48f74f9dd6753a9d5e72479c6f54319c4c8c909c1c128c9b751e6d9b52b2589ac02de29aac9e129a78a26b9967e61e994ec062993ef4b598361428980d6f1897ef9c3997d23c1e97a3ebd596dc14bf95aba284958422a495645720947d9366942d0a499425a732936a0d26934f2dc49274f295918564f39129b3919112ca9d907d5b849036c11c900d21a48e64b5868e15b8678dd098838d9154b78d3df8608c4371148c2b3bce8c0b847c8b5058e28a78343c89f3be1789e9d6fb899478738934dfce888e78d4882f47c9
  | 6, 5 => 0xbf625b31bf1f8944becb0aa5be443450be29d51fbe14a030bde87c34bdb68d3fbc29ef1dbbaadf54bb9554cdbb5cd4dfbb2c7caaba28212eba22d3edb9af9df4b8f867cbb89a142cb85e0dceb853a286b7c51bbdb7aef41ab792a617b7807bd8b6c0a23cb57ac8adb545ff79b4d9c020b4ccb0dbb3667e10b2cea0edb1faf50fb0f72b05b0e041dbb0b0c1eab0a9ff62b03a9b5baf2b6687aeb691e3ae7a07f8ae4f3d3cac637b96ac3c9990ac207a85ac0d8531abea86aeabd33beeabd06a40aba8a25faafbbee0aabce512aaa40444a9f45b6ea8f38970a8a72972a82eb297a80b8a37a8037771a78eb2fba7522783a7454648a5d62380a5695ebba45fc2ff
  | 6, 6 => 0xd7f0ecd4d7e7ef97d7a9a45ed7744917d6c8ee69d67fc5b4d670e276d5fe0fffd548941ed49fd409d420b052d4143e03d3ca8f6fd36c2b26d328d626d3208338d2e347b4d2ca2b1fd2b65212d243bfa0d2339eded1c4f305d1ac48d4d055369fd000bef7cfeb5986cfbb4a85cf6ae6fbcef951f5ced1b316cde9f7c0cd029b64ccbf29a0cc23feedcc0fad05cb1a9116ca8e3519c9fb379ac9ac6cdec928a34fc879566ac862bc51c85246a6c84590d5c840f805c80f6476c7d51cecc6eafab3c64be26fc63deca2c595e201c576664ec527fe33c4f09b0fc46ef841c41f12c6c3b29ae3c3a85e1ec2c9aaa2c1a163d1c17e3825c0a381c5bfdda1e4bfcbde74
  | 6, 7 => 0xf6b5bc52f62b4b74f5c605cbf599514df4d0135ff40a6ed4f2d2cf3cf2b1bdd8f2ab5983f20d2c36f1da64f4f0d99fe8f081ce62efe872aaefd19679efa783c3efa703a7ef5ebb5def1b4214ee60f2f9ed3219b7ecec3956ece05157eccb1c68ec749d24ec5ed828ebd3d22feba3389ce9f6ac67e9a37503e928e2c0e9262754e9191212e8bbfbf8e8ad481ae7bfd717e7aaedb2e6bd54c5e62b425de61a8922e4c6582be29e1d2fe1df2d73e19613c0e0d17bb7e081fa10e032bb3fdfb7fd10df9bd708dea4ce9ede83114dde2d6931dd5162a9dd34ca18dcbc9009dc530cc6dba5c180db9447c5db73afb5dacbece6da4d980ada38631bd9bbcdfdd96a2915
  | 6, 8 => 0xff6a154fff2ee50eff213a97ff0d80a2fef128c4fd6ada13fc02cecffbf35c96fb6e1217fad3ffe0f9f0e2f7f9c5a654f86adfbff854d9e6f7389565f6e37eaf
  | 7, 0 => 0x3002663c2ff00c9c2fd35fd92f474c872f1583e82ea7d59d2ea681922d2b64b72ceb381e2c8995d12bf8d6b72a7d9d1528f2496d27a4a978273fec70268e2ccc24f1d90e22b3913a226d9e5f21f40ce01d42c60e1d3ebfa81d0c61251cc1ea541c1160c61ae5543519728323196939d2196926bf194d07b418bc18ae171222bd16ed244d169f5cd9159b56a6147ef837141f8fdd13ec0a3313b478a210dfc44d10af5719108a8de8106602d20eccb7400de1f81f0d60e47c0cf6d6570b19a1d30b198ec00aeb16150a5133e109bdaa160801277907e6419707a3890606e4120e0544cdf604be9b5d025a06d301dd076b01c0cf2f0185e19d00f26ece002f4827
  | 7, 1 => 0x6952e2d9684ad96a679b211f6722ad0067103ec5664a2e4d64ede015644d152063e033f763e020e462a89ff7619f6a4560c081b7608a602b6013f4555faaa4325db7a25f5b1760205a0f56b156cff38d555e780a545907f852fd234e52d41b9452c6dafb509f8ca34f85907a4eb1e7524ca3de694c8d80f44b953a214a258bc5477294e646e757da46cd9c50449d41de448b58424488eff643cfd0224307780a417604ab3fd89f2f3f643da43eca17bc3eb72f933e51fe3b3e22f7d83da141243ce83b323ca49d893c5cd0913bcc4b8e3aa5adab3a2919be3a1aa6c2386dc675376a4f693661bf25363bc04334f9221f34dfdb9934bca48e31c32ec33092a0e2
  | 7, 2 => 0xa79e5861a77db8c7a70cc526a64e8b36a5ef21d7a4a776579fb89e4d9e86591b9deb9d439b237b579b0e75849839f57d97e41072967edfc894ea215093494f899244de839242763790c13cd390761323900cc7b68f0950aa8f0252678ed4acb68e9d72eb8cbedd858cac4f718c5ba5cf8c0b847c8b3625d8895dd9a188c8f86088a3b6dc8899f1fd8704d3d18646d6de85b3ccb184fccbd184135e9583490ab0813bcdaf81127705810644fc80b18522801c3ae37f2d59fd7d55c27b7ac3e1087a98c0657a076bf276abcfae74e1c74f73a4843a7212583371e3fb2171a8d4f07106087970f1504670e422b0700149d46f36b6b86d7b8cdc6cb455396a866f27
  | 7, 3 => 0xda067d68d80e38fad7a6873cd749a837d6363344d4034cd6d3e57a00d2c7c583d111535ad03a22d3cff609b7cdef810bcddc3d11cd52d7cdcb41d630cad8ea57cad7f953c9d81675c9ac6cdec9123a57c90dcec6c88323f1c66c1ee5c629c73fc5eaeea0c58557c3c4782d84c2d474bfc2157f87c0a2a7aec04a8d0ec026c9e4bf75efa6be620e8cba47a138ba2b822db9a45e1db99fd817b940c30cb749d50ab6c414e4b6b375dab67e4a96b65b2236b3c7f7b0b275c1e6af359018ae39d655ae08364cadf62d26adf473f8ad1f9a1cabf80939ab8e1314ab7128a0aabb0592aa9c248faa6baa8ba99d0106a9536d8da8fc3611a8fa3d0ba888922ba84de7db
  | 7, 4 => 0xff528e91ff257e59ff0a3806febb539efdf4a2a0fd1304b1fbadfa39f8ec2452f87f3071ef2e9b0fece046c1eb8687baeb7d2b56eade399aea5d0618e9e3dfc4e9877a69e72b167be66acd38e5f93c5de5856fa9e5685c65e44b50b2e4386609e1df1b87e042b81ddea4ce9edd44ebefdb08c38b
  | 8, 0 => 0xf92dd199f61649e1ee12c54deab44034d43a869fc02871deba47a138b749d50ab40748eeb03b1c5f8f8b65ae77cbd18269904ec962a89ff75d017f515b40b6ca59e4d220448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00000000ffffffff00000000eeeeeeee0000000077777777000000005555555500000000333333330000000000ff00ff0000000000aa00aa
  | 0, 1 => 0x7777000077770000555500005555000033330000333300000f0f00000f0f00000c0c00000c0c00000a0a00000a0a00000505000005050000030300000303
  | 0, 2 => 0xff00ff00ff00ff00ee00ee00ee00ee007700770077007700550055005500550033003300330033000f000f000f000f0000ffff0000ffff0000eeee0000eeee
  | 0, 3 => 0x3333303033333030222222222222222211111111111111110f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e070707070707070705050505050505050303030303030303
  | 0, 4 => 0x5555505055555050555055505550555044444444444444443377337733773377333f333f333f333f33333f3f33333f3f33333333333333333333333333003300
  | 0, 5 => 0x9999999999999999888888888888888888888080888880807777777777777777666666666666666655555f5f55555f5f55555555555555555555555555005500
  | 0, 6 => 0xaaaaaaaa88888888aaaaaaa0aaaaaaa0aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaa0aaa0aaa0aaa0aa88aa88aa88aa88a8a8a8a8a8a8a8a8
  | 0, 7 => 0xbbbbbbbbbbbbbbbbaaafaaafaaafaaafaaaaafafaaaaafafaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00
  | 0, 8 => 0xccccccc0ccccccc0ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88c8c8c8c8c8c8c8c8
  | 0, 9 => 0xe0e0e0e0e0e0e0e0ddddddddddddddddcccccfcfcccccfcfccccccccccffccffcccccccccccccccccccccccccc88cc88cccccccccc00cc00cccccccc88888888
  | 0, 10 => 0xeeeeeaeaeeeeeaeaeeeee8e8eeeee8e8eeeee0e0eeeee0e0eeee0000eeee0000eeeceeeceeeceeeceeeaeeeaeeeaeeeaeee0eee0eee0eee0ee00ee00ee00ee00
  | 0, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeceeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeee00000000eeeeeeeceeeeeeeceeeeececeeeeecec
  | 0, 12 => 0xf3f3f3f3f3f3f3f3f2f2f2f2f2f2f2f2f1f1f1f1f1f1f1f1f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0
  | 0, 13 => 0xfafafafaf8f8f8f8fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafac8c8fafac8c8faf8faf8faf8faf8fac8fac8fac8fac8f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5
  | 0, 14 => 0xfcfca8a8fcfca8a8fcf8fcf8fcf8fcf8fca8fca8fca8fca8fbfbfbfbfbfbfbfbfafafafafafafafafafafafafaf8faf8fafafafafaf0faf0fafafafafa00fa00
  | 0, 15 => 0xff00ff0fff00ff0fff00ff0cff00ff0cff00ff00ff00ff00ff00fa00ff00fa00fefefefefefefefefefef0f0fefef0f0fcfcfcfcfcfcfcfcfcfcf8f8fcfcf8f8
  | 1, 0 => 0xffaaff88ffaaff88ffaaf0a0ffaaf0a0ffa8ffa8ffa8ffa8ff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33ff22ff22ff22ff22ff11ff11ff11ff11
  | 1, 1 => 0xffccffc0ffccffc0ffccf0c0ffccf0c0ffbbffbbffbbffbbffaaffaaffaaffaaffaaffaaff88ff88ffaaffaaff00ff00ffaaffa8ffaaffa8ffaaffa0ffaaffa0
  | 1, 2 => 0xfffafffafffafffafff8fff8fff8fff8fff3fff3fff3fff3fff0fff0fff0fff0ffeeffeeffeeffeeffeeffeeff00ff00ffccffccffccffccffccffccaa88aa88
  | 1, 3 => 0xffff5555ffff5555ffff3333ffff3333ffff2222ffff2222ffff1111ffff1111ffff0303ffff0303ffff0055ffff0055ffff0000ffff0000fffcfffcfffcfffc
  | 1, 4 => 0xffffaaaaffffaaaaffffaaaaffffaa88ffffaaaaffffaa00ffffaaaaffff8888ffffaaa0ffffaaa0ffffaa88ffffaa88ffffa8a8ffffa8a8ffff8888ffff8888
  | 1, 5 => 0xfffff8f8fffff8f8fffff5f5fffff5f5fffff3f3fffff3f3fffff0f0fffff0f0ffffeeeeffffeeeeffffccccffffccccffffc8c8ffffc8c8ffffbbbbffffbbbb
  | 1, 6 => 0xfffffffafffffffafffffff0fffffff0fffffefefffffefefffffcfcfffffcfcfffffafafffffafafffffafafffff8f8fffffaf8fffffaf8fffffac8fffffac8
  | 1, 7 => 0xffffffff33333333ffffffff22222222ffffffff11111111ffffffff05050505ffffffff00330033ffffffff00000c0cffffffff00000000fffffffcfffffffc
  | 1, 8 => 0xffffffffaaaaa8a8ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaa0aaa0ffffffffaa88aa88ffffffffa8a8a8a8ffffffff88888888ffffffff55555555
  | 1, 9 => 0xffffffffff00ff00fffffffffca8fca8fffffffff8f8f8f8ffffffffeeeeeeeeffffffffccccccccffffffffcc88cc88ffffffffbbbbbbbbffffffffaaaaaaaa
  | 1, 10 => 0xfffffffffffcfffcfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffffa8ffa8ffffffffff88ff88ffffffffff55ff55ffffffffff33ff33
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x997d725c4
  | 4, 0, 0 => 0xcfac964b3b5d2ac964b3b5cfac514b3b5997d72493b5cfac524b3b5b98460553b5c57d60453b5b97d6e453b5b98960453b5997d714a3b5b97d6057335d2ac944b3b5cfaf964b3b5a67d60493b5caac944b3b5b97d6e463b5
  | 4, 0, 1 => 0xcfac94533b5b98860574b5997d605c395b97d69553b5cfa9944b3b5ac945b4b3b5c77d60453b5cfb4ac423b5cfac944a3b5b97d55403b5b97d69563b5cfac764b3b5ac8c704b3b5cfac98423b5a57d604a3b5b97d6057355
  | 4, 0, 2 => 0xc17d60553b5cfb494453b5b98760453b5997d715c4b5cfaf944b3b500cfac433b4cf94554b3b5
  | 5, 0, 0 => 0xcfac944b295cfac944b493b6cfac7f604b3b6cf9976604b3b6cf9984605f3b6c6ac7d60583b6b9ac94844b3b6b9ac84605f3b6998c70604b3b6cfac944b3b0c6b9b17d6b4b3b6b9ac8c604b366c5ac7d604b3b6cfac944b423b6d29984605f3b6cf999860423b6
  | 5, 0, 1 => 0xcf9994604a3b6b99186604b3b6b9a97d79403b6d4997d714b3b600cfac974b3b500cfac4b3b125997d79704b3b6b9af84604b3b6b9b07d604b3b6b9ac8460453b6b9867d734b3b6b9948c864b3b6cfac944b3b2e6cfa094604b3b6cfb47d60453b6b9b47d60573b6
  | 5, 0, 2 => 0xc67d604b453b6b9a07d60463b6b9ac7d514b3b6b9aa7d60553b6b9ac7d524b3b6b9ac7d7358346b9af7d695f3b6cfac7d60583b6cf9994694b3b6b97d60453b336b9998460453b6b9ac7d6a4b3b6c1af7d694b3b6cfac8c734b3b6b9ac84734b3b6d3997d604b3b6
  | 5, 0, 3 => 0xb9ac96844b3b600c1997d695f5b9ac7d5f403b6d2ac7d604b3b6b9ac7d744b3b6b9aa7d60463b6c3ac7d604b3b6cfac604b413b600b994864b3b5b9ac967d4b3b6b9ac7d6d583b69994605b4b3b6b97d6058453b6caac7d604b3b6cf998c714b3b6b97d60553b2e6
  | 5, 0, 4 => 0xb9ac7d764b3b6cf999460533b6b9a97d60463b6997d605c4b386c7ac7d604b3b6baac7d604b3b6d4a57d604b3b6b9af7d4b403b6cfac84604b3b6b9ac987d423b6b9ac7d45403b6cfac944b3b346d2ac84604b3b6cb997d605c3b6b9997d69463b6cfa67d604b3b6
  | 5, 0, 5 => 0xcfac98944b3b6cfa17d604b3b6cfaf7d694b3b6b9ac7d695f3b6cfa58c604b3b6bcac7d734b3b6cf997d715d3b6c1ac7d694b3b6997d5b4f4b3b6b97d60453b356cfac944b3b386b9a97d694b3b6cf9996694b3b6cfa07d605f3b600cf9960433b5cf8c86604b3b6
  | 5, 0, 6 => 0xb9af7d694b3b6b9ac7d73463b6b9ac7d69453b6b9ac7d60593b6b9ac7d6b4b3b6b9aa7d60573b6cf997d605f396b9a07d60453b6d4cfac944b3b6b9b4ac7d423b600ac7d704b3b5b9af7d60463b6b9ac7d6c4b3b6b9ac88734b3b6cf997d695f3b6c8b9997d695f6
  | 5, 0, 7 => 0xb9ac7d605f336cfac944b453b6cfac7d4b403b6b9ac8860583b6b9b37d60583b6b9997d69453b6997d60493b396b97d60574b34600cf86604b3b5b9af84694b3b6cf997d724b3b6cf997d605e3b6cfac945f4b3b6cf997d79403b6b97d60463b34600cfac943b215
  | 5, 0, 8 => 0xd4997d604b3a6b9ac7d7b403b6d5cfac944b3b6c1ac947d4b3b6c1ac7d605f3b6cfac7d605d3b6cfb4ac944b3b600b9a084605f5ca9994604b3b600ac944b3b015d39985604b3b6b9a9947d4b3b6b9a97d605f3b6b9ac87604b3b6d5ac7d60493b6cf9975604b3b6
  | 5, 0, 9 => 0xb9af7d605f3b6997d604a3b38600b9ac7d433b500b99984695f500cf944b3b0c5b9af7d6e4b3b6cfa57d605d3b6d6997d604a3b6b9947d554b3b6b9ac947d533b6c1af7d604b3b6997d714b493b6b9ac7d734b366c1ac7d60453b6d29994604b3b6cf997d605f306
  | 5, 0, 10 => 0xcfac7d694b3b6b9b4947d453b6d5997d605c3b6b9ac947d433b6b9af7d60453b6b988604b453b6b9ac947f4b3b6b96055504b3b6cf998c604b3a6cfac7d604a3b6b9ac7d734b3d6c1997d60453b6b9b27d6f4b3b6c1ac7d734b3b600b9997d602f5b9af947d4b3b6
  | 5, 0, 11 => 0xcf9960524b3b6b9917d60553b6009994704b3b5b9ac7d605f356ac7d605b4b3b6b9ac947d583b6b9b47d73453b6b9ac84694b3b6b9ac7d73433b6b9b47d60463b6cf9985604b3b6997d79605b3b6b9af7d734b3b6cfac944b3b326b97d73554b3b6b9b47d60553b6
  | 5, 0, 12 => 0xb9af967d4b3b6b9ac7d73583b6b9ac89604b3b6d7997d60493b6cf9996604b3b6ca997d605f3b6b9af7d69463b6c6ac7d734b3b6ce997d604b3b6d29996604b3b6a57d604b493b6cf9960514b3b6cfa97d604b3b6b9b17d604b3b6b97d6058553b600b9997d602b5
  | 5, 0, 13 => 0xb9ac7e604b3b6cfaf7d604b3b6c1ac84604b3b6cf9994605d3b6d2997d605f3b6b9ac7d6e4b3b6cf7d60554b3b6b9b87d60453b6d5999460493b6cf99605f413b6cf99944b403b600cfac4b423b5b9ac944b413b6
  | 6, 0, 0 => 0xcfac7d734b3b6b9ac977d734b3b7b9a8997d604b3b7cf997d604b3b25700c1997d604b3b6b9ac997d4b403b700b97d60554b3b6b9ac7d604b3b257b9b6b37d604b3b7c1b9997d605f3b7b9997d73694b3b7b9997d66604b3b7b9ac8f7d604b3b700b97d605f542e6cf998c79604b3b700cf997d605f2e6
  | 6, 0, 1 => 0x9994604b3b01600c5997d604b3b6d6997d604b493b700997d602921066b9ac7d734b3b217d7cf997d604b3b7b9ac7d604b3b35700c19984604b3b600b9997d605f2e6b9ac7d604b3b22700997d603b2101600b9af7d604b3b6b9997d604b3b287cf997d604b403b7b9ac7d604b413b700b9997d6e4b3b6
  | 6, 0, 2 => 0xb999602921176b9997d7b60403b7d5cf9994604b3b700b9a07d603b21600b99984605f3b600b99984605f2e6997d604b493b38700b9a47d604b3b6997d7370604b3b7b9ac947d4b3b34700b9ac948c4b3b6b9a97d73604b3b700b9997d60533b6c199947d604b3b7cf997d7960493b700cf997d3b211c6
  | 6, 0, 3 => 0xb97d603b210c600bd997d604b3b6b9ac7d604b3b2c700cfac7d604b296b9aca07d604b3b7cfac7d604b493b700cf997d714b3b6b9ac9988604b3b7b9ac847d604b3b7b9b4b37d604b3b7cfac7d604b3b0c7b9997d77604b3b700b9b47d60453b6cf997d604b3b1e700b9ac7d673b216b9ac7d604b3b1e7
  | 6, 0, 4 => 0xb999967d694b3b700b9997d693b216b9a79984604b3b700997d4b3b1c016b9997d604b3b0f7b9ac7d604b3b2a7b9ac997d60463b700b9997d60433b6b98c867d604b3b7cfac7d604b3b2e700b97d694b3b116b9adac7d604b3b7b9ac7d604b3b2d7b999947d60533b7cf998c604b3b017cf998c604b3b297
  | 6, 0, 5 => 0xb9ac997d694b3b7b9ad997d604b3b700b9a07d4b3b1c600b9ac603b2117600b9999160413b600c8997d604b38600b9ac7d60583b6b97d7a605f4b3b7b9ac997d674b3b700b9997d605f31600c6ac7d604b3b600b9997d714b3b6cf997d5f4f4b3b7b9ac7d734b3b34700cb997d60493b6c1997d73604b3b7
  | 6, 0, 6 => 0xcfc8998c604b3b7c8b99984604b3b7b9997d605f443b7b9ac84604b3b2e7cf997d70604b3b700b9998c604b326997d605f5b4b3b7cf997d69604b3b700b9a27d604b3b6b999807d604b3b7b9997d604b3b237b999947d60433b7cf997d67604b3b70000cfac944b3b500b9994b291c176b9aa7d604b453b7
  | 6, 0, 7 => 0xca997d604b3b6cdb9997d694b3b700cf998c604b29600b99984604b296c6ac7d604b3b347cfac7d604b3b217b9b5ac7d604b3b7d6cf997d734b3b7cf9994604b3b32700b9997d60583b6b9ac937d604b3b700b9997d6f4b3b600c6997d604b3b600b9a07d694b3b600b9998b604b3b6b9ac98947d4b3b7
  | 6, 0, 8 => 0xb9ac947d5f4b3b700cf99604b413b6b9998469604b3b7b9997d7360433b70099604b291706600a07d604b3b066b9ac827d604b3b700c17d604b3b11600b9ac947d3b216cf997d605c4b3b700c4997d604b3b6b999948c734b3b7b9ac7d60583b34700b97d604b3b106b999948c604b327ccb9997d60483b7
  | 6, 0, 9 => 0xb97d605f554b3b7b9997d63604b3b7b9ac7d604b3b31700b9a0604b3b176b9a9997d604b3b700b97d605f2e11600b9867d604b3b600c1997d603b21600d2997d604b3b6d1cf997d604b3b700b9ac7d734b346cfcc997d604b3b700c3997d604b3b6cf997d714b3b38700b9a77d604b336b9ac7d604b3b0b7
  | 6, 0, 10 => 0xb9af7d694b3b2e7b9ac7d604b3b0d7c1ac997d604b3b7b9ac7d60554b3b7b9ac9f7d604b3b7b9ac7d604b473b700d29984604b3b6b9997d75604b3b700cfa57d604b3b600b9aa7d60443b6b9ac947d4b453b7b9997d65604b3b7b9997d605c4b3b7c499947d604b3b7cfc0997d604b3b7b999907d604b3b7
  | 6, 0, 11 => 0xb9b4ac947d4b3b7b9b4ac7d605f3b7b9b6ac7d734b3b700b9ac7d733b216b9afac7d604b3b7b9ac7d604d4b3b700cf9984604b3b600997d694b3b06600b9997d734b346cfac7d604b3b347b9997d604b3b15700cfac8c604b3b600b9ac84604b3b6b9ac605f504b3b700b9604b3b170c6cf9994604b3b297
  | 6, 0, 12 => 0xb9997d60554b3b7cf997d68604b3b7b99994604b413b700cf9994734b3b600b999694b3b176cf998c604b3b217b99984604b3b15700b9a57d604b3b6d5cf997d605f3b700b97d3b211c116b9998d7d604b3b7b9ac7d735f4b3b7b9ac7d604b3b27700c1a07d604b3b600b99c7d604b3b6b9997d604b3e3b7
  | 6, 0, 13 => 0xb9ac7d604b3b077b9af997d604b3b7b9ac887d604b3b7b9ac7d734b453b7b99d997d604b3b7cf997d604b3c3b7b9997d6e604b3b700b99984604b3b600c1997d4b3b1c6b9b4ac7d60453b7cdc1997d604b3b7b9ac7d604b463b700b9a07d605f3b600b9a07d605f2e6beb9997d604b3b700cf99604b423b6
  | 6, 0, 14 => 0xb9997d604b463b700cf997d6029216b9b4ac7d734b3b7cfac7d604b3b38700b99980604b3b600b9ac7d602921600c1997d694b3b6b9ac7d6d4b3b347cf9994604b423b7b9997d78604b3b700b9997d5f2e1c600b9947d4b3b0c6cfb9997d714b3b7b9b3ac7d60463b7b9997d604b3b277b97d604b453b347
  | 6, 0, 15 => 0xb9b3997d60463b7b9ac7d604b3f3b7d4997d604b3b387b9a7a07d604b3b700b9997d695f3b600b9997d695f2e600cf9994604b29600b9a17d604b3b600b9af7d694b3b6cf9994604b493b7b9997d604b3c3b7b9b4997d60453b7d6d4997d604b3b7cf997d604b3b3a7b9ac917d605f3b7b9999484604b3b7
  | 6, 1, 0 => 0xb9a7997d60463b700b9997d6b4b3b6b9997d694b403b7cfa57d604b3b387cf9982604b3b217b9ac917d60453b7b9b3aa7d604b3b700b9997d6029216b9a07d604b3b0f7b9ac7d736d4b3b7c9b9997d604b3b700b9aa7d60453b6cf997d604b3b187cf9994604b3b2e7b9ac7d604b443b7cf997d604b3f3b7
  | 6, 1, 1 => 0xc2997d604b3b6c8b9a07d604b3b7c6ac997d604b3b700997d604b29016b9ac947d4b3b32700b9997d79403b600cf9982604b3b600c199604b3b17600997d605f2e066b999817d604b3b700cf9997604b3b600b9997d5f4f2e600b97d734b3b0c600cf99604b3b126cf997d79605f3b7d4cfac7d604b3b7
  | 6, 1, 2 => 0x997d604b3b046cfac7d605f4b3b7cf997d604e4b3b7b999857d604b3b700b999605f2e176b9ac7d604e4b3b700cf997d4b291c6b9997d6a604b3b7b9ac997d60583b700cfac7d603b216b9a7997d694b3b7b9ac917d734b3b7cf998c73604b3b700b9997d4b3b1a6b9ac7d604b3b1d7b9998473604b3b7
  | 6, 1, 3 => 0xcfbf997d604b3b700b9ac734b3b176cf998c604b3b38700d5997d60493b600b999504f4b3b6b9997d605f483b700b9997d605f33600b9998c604b31600b9ac7d4b403b6b9a97d604b403b7cf9994604b3b12700b9ac7d4b3b19600b9a07d604b296b9ac9e7d604b3b7d6cf998c604b3b7b9b8ac7d604b3b7
  | 6, 1, 4 => 0xd4997d604b386c3b9997d604b3b700b9a37d604b3b6c8b9997d694b3b7b9ac7d694b3b2e7b9ac8e7d604b3b700b97d604b290c6cfac7d604b453b7cf997d79734b3b7b9ac7d60574b3b7b9a07d69604b3b7cf9994604b3b21700b999604b3b156b9997d60524b3b7c8b9997d604a3b700b99987604b3b6
  | 6, 1, 5 => 0xac7d604b3b016b9aeac7d604b3b7b9999482604b3b7cf997d604b3b39700b9997d605f306b9ac947d4b3b297b9ac7d604b3b14700b9993b211c176b9b67d604b453b700b999604b3b16600c1997d605f3b600c1997d605f2e600c8997d604b376b9997d60514b3b700cf997d605d3b6b9ac867d604b3b7
  | 6, 1, 6 => 0xb9a3947d604b3b700b9ac88604b3b6cbc8997d60483b700b984604b3b116b999967d604b3b7b9997d60574b3b700b99a7d604b3b6cf999773604b3b7b9acab7d604b3b7b9997d64604b3b7b9b7ac7d604b3b7cfb9a57d604b3b7d5cfac7d604b3b700b9997d694b296b9b3ac947d4b3b7cfb4ac7d604b3b7
  | 6, 1, 7 => 0xb99984603b216b9b6ac8c604b3b7b9997d605f413b7b9ac7d604b3b0a7b999947d4b403b7b9997d605f403b700b9ac7d4b423b6cf997d604b3b207b9997d604b3b267b9997d74604b3b700997d605f5a2e600cfa07d604b3b600b9ac604b29176b9997d7973403b700b9997d605d3b6b9ac7d604b3b1f7
  | 6, 1, 8 => 0xb9b47d604b453b7b9ac7d734b403b700cf7d604b3b0c600b999605f502e6b9ac7d674b3b21700b97d604b3b0f6b9ac7d734b3b19700b9ac7d60463b6b9b3ac7c604b3b700bc997d604b3b6cf998c605f4b3b7b9ac7d7b734b3b7c1a7997d604b3b799927d605f4b3b7b9999684604b3b700cf998c603b216
  | 6, 1, 9 => 0xb99c997d604b3b7b9ac947d4b423b700b9ac7d674b3b600cf997d604a3b6b9b3ac7d734b3b7b999987d60423b700b9a07d604b3b6b9997d62604b3b700cf998c604b386b9ac7d604b3b3370099603b211706600b99988604b3b6b9ac9984604b3b700b9997d734b306b9ac7d604b3b367b9ac7d734b3b297
  | 6, 1, 10 => 0xc8c1997d604b3b7b9997d76604b3b700b97d602921116b999847d605f3b7c1ac7d604b3b2e700b9a084604b3b6b9aca77d734b3b700cf997d694b3b600b9997d604e256b9ac947d4b3b0c7b9ac88604b3b34700b9997d603f1e600b9ac7d694b3b6bbb9997d604b3b7b9b37d604b3b3470099605a504b3b6
  | 6, 1, 11 => 0xb9997d604b3b247b9a0947d604b3b7cf997d604b3b30700998c604b3b01600b9998c604b386b9ac7d604b3d3b7b9ac7d604b3b087b9997d61604b3b7b9a0997d605f3b7b9acaa7d605f3b7b9afa07d604b3b700b9ac947d4b29600b9997d60463b6b999957d604b3b7b9ac7f7d604b3b7b9ac7d604b3b097
  | 6, 1, 12 => 0xb97d544f4b3b600b9997d694b3b6b9ac7d60584b3b700b9997d605f376cf997d605d3b387b9ac7d604b3b13700cf998c4b3b1c600b999844b3b1c600c1997d604b296cf997d605f3b2e7b99b997d604b3b7c8b9997d605f2e7b9ac947d4b3b2e7b9ac7d605f3b2e7cf998a604b3b38700b9997d604a3b6
  | 6, 1, 13 => 0xb9af997d694b3b7b9af7d604b3b2e700997d605b4b3b6cf997d604b3b007b9ac7d734b3b0c700b99984694b3b6b9997d604b3d3b7b9ac7d60453b2e7c1997d69604b3b700b9ac977d4b3b600cf9982603b21600b9ac7d4b3b12600b9997d734b326b9acaa7d60453b700b99985604b3b6cf9994604b3b387
  | 6, 1, 14 => 0xb97d4b291c116b9ac7d604b3b0e7d0cf997d604b3b7b9997d6c604b3b7cf999894604b3b7cfb99982604b3b7b999947d694b3b7b9997d69605f3b7b9acaa7d734b3b700cb997d60483b600b9ac7d734b296b9af7d69604b3b7b999947d674b3b7bc997d73604b3b7b9a1997d604b3b7b9ac8c7d734b3b7
  | 6, 1, 15 => 0xb9997d29211c6009984604b3b066b9997d60453b2e7b9ac837d604b3b700cf99604b3b146cfcb997d605f3b700b9b37d604b346d4cf9994604b3b700b9997d654b3b6b9ac7d734b3b2e7b9ac918c604b3b7b9ac97947d4b3b700997d70604b3b600b9a97d604b3b6b9ac947d4b3b127b9a07d73604b3b7
  | 6, 2, 0 => 0xcf997d604b3b28700b9997d4b3b1b600b9ac7d605f2e600997d604b3b056cf9994605f4b3b7d0b9997d604b3b700b9997d602e1d600cf9994603b216cfac7d604b3b29700b9997d605f2c600b9a77d604b346b9997d7360463b7b9ac947d4b3b217cf997d604c4b3b700c1ac7d604b3b6b9997d6b604b3b7
  | 7, 0, 0 => 0xcf997d604b3b297b9a0997d604b3b2e800c8b9997d604b29700b9ac7d604b3b29700b9997d605f3b217b999847d604b3b2e8c8b9998c7d604b3b80000c1997d604b3b600b999837d604b3b7cfb9997d605f4b3b800cbb9997d605f3b700b9997d604b3b03700cfb9997d603b21700b999918c604b3b700b97d605f4b3b11700bfb9997d603b217
  | 7, 0, 1 => 0xb9997d604b3b197b9998c7d604b3b2e800b9997d604b3b25700b9aca77d604b3b700b9997d7b604b3b700b9997d604b3b37700b9aa997d604b297b9ac997d605f4b3b8b999917d73604b3b8c8b9997d604b3b2e800b9998c7d604b2970000b9997d605f2e600b9ac997d603b21700b9b3ac7d604b3b7b999947d604b3b32800cf997d604b3b017
  | 7, 0, 2 => 0xb9997d5f4b3b1c7b999938c7d604b3b8b9997d69604b3b2e80000b9997d3b211c6b9a7997d604b3b218d5cfb9997d604b3b800b9b3997d604b3b7b9ac997d604b453b800b99973604b3b1770000b97d4b3b1c11600b9997d604b413b700b9997d604b3b01700b9997d604b3b29700b9997d604b2e29700b9997d604b403b70000b9ac7d734b3b6
  | 7, 0, 3 => 0xcf997d604b29600b9a0997d604b3b700cf997d604b493b700b9acaa7d604b3b7cbb9998c7d604b3b8c8b9997d604b3b2180000b9ac7d604b296b999978c7d604b3b800b999847d604b3b7ccc8b9997d604b3b800b9ac8c7d604b3b700b9ac7d604b3b0c700b9997d604b3b1e7b999947d604b3b29800cfc8997d604b3b7b9b4ac997d604b3b8
  | 7, 0, 4 => 0xb9997d73604b3b19800b9997d5f4f4b3b700c0b9997d604b2970000997d603b21066c1b9997d604b3b2e800b9997d604b3b0c7b9997d7b73604b3b800b999917d603b21700b9997d604b2921700b9997d604b423b700cf997d604b3b2e700b999947d734b3b700b9ac7d604b3b2e7b9998c7d604b3b21800cbb9997d604b29700b9997d604b3b2c7
  | 7, 0, 5 => 0xb9997d69604b3b700b9997d79603b21700b999605f4b3b177b999947d604b423b800b9997d604b3b2e700b9997d67604b3b70000b999603b21176b9b3997d73604b3b800b99f997d604b29700b97d79604b3b117b9997d73604b3b29800997d605f4b3b067b9997d73604b403b80000b9997d604b29600b9997d604b493b7b9997d67604b3b218
  | 7, 0, 6 => 0xb999827d604b3b700b999977d604b3b700b9997d604b3b127b999827d604b3b21800b999917d4b3b1c700cf997d604b3b21700b9ac7d604b3b217b9a7997d604b443b8b999947d604b3b2e800b999937d604b3b700b9997d68604b29700cfcb997d604b3b700b99984604b3b2e700b999947d604b2970000cfac7d604b3b6b9a7997d73604b3b8
  | 7, 0, 7 => 0xb99997947d604b3b8b999947d604b3b12800c0b9997d604b3b700b9997d603b2921700997d605f5a4b3b700b9997d604b3b317b9aa997d73604b3b800b9997d73604b297cfb9997d604b3b018cfb9997d604b3b29800b9997d604b3b217b9998c7d73604b3b80000b9994b3b1c17600ccb9997d604b3b700b97d604b3b2911700c1b9997d604b3b7
  | 7, 0, 8 => 0x99604b3b17066d4c8b9997d604b3b800b9997d603b211e7b9a7997d605f4b3b8b9b3ac997d604b3b80000cf998c604b3b600b9a7997d603b2170000b99984604b3b600b9ac7d604b3b34700b999605f504b3b7b999947d604b3b218b9ac997d604b3b2980099917d604b3b06700b9997d604b3b0d700b99f997d604b3b7b9997d73604b3b2e8
  | 7, 0, 9 => 0xb9997d73604b3b218cfb9997d604b493b800d6cf997d604b3b7c8b9997d605f4b3b800b99979604b3b1770000b97d604b2911600b9997d4b3b291c700c8b9997d603b21700cf997d73604b3b7b999977d73604b3b8b9aba7997d604b3b800b9997d604b3b347d4b9998c7d604b3b800b9997d604e4b29700b9ac997d734b3b700b9997d68604b3b7
  | 7, 0, 10 => 0xb9997d603b2e21700b9997d67603b217b9ac997d604b3b0c8b9998c7d604b3b14800b999917d605f3b700b9997d605f4b297cfb9997d604b3b2e800b9a7997d4b3b1c700b999948c604b3b700cf997d604b3b38700b9aa997d603b217b9998c7d605f4b3b80000b9997d602921600b97d604b3b2e11700b9998c7d603b21700cfb9997d604b297
  | 7, 0, 11 => 0xb9ac7d603b21600b9997d604b3b1d7b99e997d604b3b21800b9998c7d4b3b1c700b999604b3b2917700b9a07d604b3b2e700d4cf997d604b3b700b9997d79605f3b700997d604b3b29067b9ac997d604b3b2e800b9997d604b3b38700b9997d604b443b700b9997d604b3b18700b9997d604b3f3b700b9ac997d604b29700b9aaa77d604b3b7
  | 7, 0, 12 => 0xd4b9997d604b3b700b97d605f544b3b700b99e997d604b3b7cfb9997d604b3b21800cf997d605f4b3b7bfb9997d604b3b21800b999827d603b21700cbb9997d603b21700b9ac7d605f4b3b700b9997d604e4b3b700b9aa997d4b3b1c700b97d604b3b211170000b9997d4b291c60000cf997d603b21600b999987d604b3b700b9b6ac7d604b3b7
  | 7, 0, 13 => 0xb999917d604b29700b9997d604b3b14700b9997d605f4b3b700b9997d605f4b2e7b9a7997d604b3b0e800b9997d694b3b2e7b9ac997d604b3b2180000b9997d603b216b99998947d604b3b8c8b999917d604b3b800b9ac7d604b453b700b9997d79734b3b7b9a7997d79604b3b800bfb9997d604b3b700b9997d4b3b2e1c70000cf9994604b3b6
  | 7, 0, 14 => 0xb999604b2917600b9997d604b3b0270000b9a07d604b3b6c8b9997d604b483b800997d604b3b2e067b999947d605f4b3b800b9ab997d604b3b700b9997d604b453b70000cf997d4b3b1c600b999947d603b21700d5cf997d604b3b70000997d604b2906600c8b999604b3b1770000997d604b3b01600b9b4ac7d604b3b700998c7d604b3b067
  | 7, 0, 15 => 0xb999837d604b29700b9997d604b3b337b9b3a7997d604b3b8b9ac997d604b3b34800b97d73604b3b117b9a7997d604b3b2980000b97d604b3b0c600d5b9997d604b3b700b999604b3b2e17700cbc8997d604b3b700b9b4997d604b3b700b9997d79604b297c8b9997d604b3b03800b9997d4b3b211c7b9998c7d79604b3b800cfb9998c604b3b7
  | 7, 1, 0 => 0xcf997d79604b3b700b9997d604b2925700b9997d605f3b2e700cbb999604b3b17700997d604b3b210670000b9ac604b3b17600b9997d604b3b307cfb9997d604b3b388c8b9997d604b3b29800b9aa997d605f3b700b9997d603f3b21700c1997d604b3b2e7b9997d73605f4b3b80000b9997d694b3b600b9997d73603b21700b9ac917d604b3b7
  | 7, 1, 1 => 0xb9ac947d4b3b6b9a7997d604b3b2e800b9997d604b3b0e700b9997d604b3b3270000b97d603b2111600b9997d604b483b700b99e997d603b21700b9a7997d604b297d4cfb9997d604b3b800b999604b3b2117700b9997d604b3b137b9998c7d604b413b8b9998c7d604b3b298
  | 8, 0, 0 => 0xcfb9997d604b3b700b97d604b3b116b9997d73604b3b7b999947d604b3b700b9997d604b3b6b9997d604b3b217cbb9997d604b3b700cf997d604b3b600b9ac7d604b3b6b9997d604b3b2e7b9aa997d604b3b700b9997d604b296b9998c7d604b3b7c8b9997d604b3b7b9a7997d604b3b7b9997d604b3b297
  | 8, 0, 1 => 0xb9997d79604b3b700b999604b3b17600997d604b3b066b999917d604b3b700b9997d4b3b1c6b9ac997d604b3b7b9997d605f4b3b700b9997d603b216
  | 9, 0, 0 => 0xb9997d604b3b6
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3800003f0000000007ffffff0000000000763bbf0000000007ffffff0000000007ffffe0000000000789c45f00000000007f03ff000000000000001f
  | 0, 1 => 0x3ff800ffff0000003ff800ffe000000031c800c45f0000000f38003c3f0000000e30003820000000000000001f0000000f38003c20000000010800041f
  | 0, 2 => 0xfc0f87f03ff00000380307603bf00000fc0f87f03ff00000fc0f87f03e000000c40c809005f000003c03807003f0000003ff800ffff0000000e30003bbf
  | 0, 3 => 0xfc70c789c040000000000000001f0000fc71cf89c440000033cf39873c3f0000038e3006383f000033cf39873c3f000033cf39873c20000030410981041f
  | 0, 4 => 0xfff0c7ffc3c00000fc3fc7f8ffc00000038e30763ba00000fff1ffffc7ff0000fff1ff8fc47f0000fc7fff89fc7f0000fc71cf89c45f0000fc71cf80c400
  | 0, 5 => 0xfc71cf89c440000000000000000000000000000000000000ffffffffffff0000038e30763bbf0000ffffffffffff0000ffffffffffe00000ffffff80fc00
  | 0, 6 => 0x0
  | 0, 7 => 0xfc71cf89c45f000003c03807003f0000000f38003c3f00000000007f03ff000000000000001f000000000000000000000000000000000000000000000000
  | 0, 8 => 0x38e00763b800000038000760380000003800076038000000380007600000000000e00703b800000000e00703b800000000e000038000000000000700380
  | 0, 9 => 0x7003800000ffffffffffe00000038f38763fbf0000038e307f3bff0000038e30763ba00000038e300038000000038e300038000000038e30000000
  | 0, 10 => 0x3800076039f0000038000760380000003800076038000000380007600000000038e30763ba00000000e00703b9f0000000e00703b800000000e00003800
  | 0, 11 => 0x38e30763bbf0000038e30763ba00000038e30763ba00000038e3000381f0000038e300038000000038e300000000000038e30763ba00000038e30763ba0
  | 0, 12 => 0xfc71cff9c7df0000cc30c678c3df0000fc71cff9c7c00000cff0fe7fc3e00000cc70ce79c3df0000cc3ffe78ffe00000cc31ce78c7df0000cc30c678c3c0
  | 0, 13 => 0xcc30c678c3c00000cc30c678c3c00000cc30c678c3c00000cc00067803800000cc30c678c3c00000c0300670c3800000cc30c678c3c00000ffffffffffe0
  | 0, 14 => 0xcf80067e00000000cc3ec678fbc00000c03e0600f8000000fc71cff9c7df0000cc30c678c3df0000cc30c678c3c00000cc30c678c3c00000cc30c600c000
  | 0, 15 => 0xf03f3f80fc3f0000f03f3780fc200000f03f0780fc000000f0300780c0000000cfbef67efbff0000cfb0c67ec3c00000cfbef67efbe00000cfb0c67ec3c0
  | 1, 0 => 0xf03f0780fc000000f0300780c0000000f03f0780fc000000f03f0780fc000000ffffffffffe00000fc7fcf89fc5f0000f03f0780fc1f0000fc7fcf89fc40
  | 1, 1 => 0xf3bf07f6ff800000f3b007f6c3800000fc7fcf89fc5f0000f03f0780fc1f0000f03f0780fc000000f03f0780fc000000f03f0780fc000000f03f0780fc00
  | 1, 2 => 0xfc3fc7f8ffdf0000fc3fc7f8ffc00000fc7fcff9ffdf0000fc3fc7f8ffc00000f3bf37f6ffbf0000f3bf3780fc000000f3bf37f6ffa00000f3bf30000000
  | 1, 3 => 0xffffffffffe00000fff1cfffc45f0000ffc007ff001f0000fff1cfffc4400000ffc10fff041f0000ffc0ffff03e00000ffc007ff00000000ffbff7feffe0
  | 1, 4 => 0xffc007ff001f0000ffc007ff00000000ffc007ff00000000ffc007ff00000000ffc007ff00000000ffc007ff00000000ffc007ff00000000ffc007ff0000
  | 1, 5 => 0xfff0c7ffc3c00000ffffffffffe00000fff1cfffc7df0000fff0c7ffc3c00000ffce37ff3bbf0000ffce37ff3ba00000ffc007ff03800000fff1cfffc45f
  | 1, 6 => 0xffffc7ffffdf0000ffffc7ffffc00000fffef7fffbff0000fffef7fffbe00000fff0c7ffc3df0000fff0c7ffc3c00000fff0c7ffc3c00000fff007ffc380
  | 1, 7 => 0xffffff89c45f0000fffff800001f0000ffffff89c4400000fffff9873c200000fffff809005f0000fffff80038200000fffff80000000000fffff7ffffe0
  | 1, 8 => 0xfffff80000000000fffff80000000000fffff80000000000fffff80000000000fffff80000000000fffff80000000000fffff80000000000ffffffffffe0
  | 1, 9 => 0xffffff80fc000000fffffe00f8000000fffffe78c3c00000fffff8763bbf0000fffff8763ba00000fffff80038000000ffffff89c45f0000fffff800001f
  | 1, 10 => 0xfffffffeffe00000fffffff8ffc00000fffffff6ffa00000ffffff80fc1f0000ffffff80fc000000ffffff80fc000000ffffffffffe00000ffffff89fc5f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x180000310000000007bffdef0000000007bffdef0000000007adf54e000000000524b100000000000289444e00000000001b00eb00000000001b00eb
  | 0, 1 => 0x35e800d75600000024a000930000000011480044560000000318000c3500000002100008210000000318000c3500000000000000000000000108000414
  | 0, 2 => 0xdc0f85b02fb00000dc0f85b02fb00000d40e849025a00000900a0400200000004404809005a000000c01803003900000037f800dff700000037f800dff7
  | 0, 3 => 0x54504289404a000054514a89445e0000000000000000000032cb19872c3d000032cb19872c3d000032490985241c0000220801042000000010410881041c
  | 0, 4 => 0xab2ca564b3000000ab2ca564b3000000ab2ca564b30000005d51eac9465e000054d15a8b447f000054535a894c7f000054514a89445e000054514a804414
  | 0, 5 => 0x82101208a100000082101208a100000080001200800000ff7defedf75e0000ff7defedf75e0000ab2fbd64bf350000ab2ca564b3000000ab2ca564b300
  | 0, 6 => 0x54d3581208b1000054d3429b4cce000054d2529b48eb000054d0429b40ca000054c2129b08a90000541342984cc60000509312924ca500004492521a48e3
  | 0, 7 => 0x54d35a9b4cff000054d35a9b4cff000054d35a9b4cff000054d35a9b4cff000054d35a9b4cff000054d35a984cd6000054d35a924cb5000054d35a804c14
  | 0, 8 => 0xabaea576bb800000abaeb576bba10000abaca576b3800000ab8a157628a10000abaeb576bba10000ab2ea574bb800000a2ae1536b9a1000089a6b4729ba1
  | 0, 9 => 0xcd34e678d3c20000abaeb576bba10000abafbd76bfb50000abaeb57fbbeb0000abaeb576bba10000abaeb576bba10000abaeb564bb000000abaeb0520aa1
  | 0, 10 => 0xffffffffffff0000fffef7fffbeb0000fffce7fff3ca0000ffc807ff20080000ffbff7feffe70000ffffffffffff0000ff3fe7fcffc60000f23f07a4fd04
  | 0, 11 => 0xffffffffffff0000fffffffefff70000fffffff6ffb50000ffffffffffff0000ffffffe4ff140000fffff84002100000fffff7ffffef0000fffef7fffbeb
  | 0, 12 => 0xdd75eef9d7de0000dd75eef9d7de0000cd34e678d3c20000cd34e678d3c20000cd74ee79d3da0000cd34e678d3c20000cd35ee78d7d60000cd34e678d3c2
  | 0, 13 => 0xddf7fe7adbf30000ddf6f6fbdbeb0000ddf4e6fbd3ca0000dde6b6fb9ba90000ddb7f6fadfe70000d9b7b6f2dfa50000cdb6f67adbe30000ef3ce77cf3c2
  | 0, 14 => 0xef9a577e68e30000efbef77efbe30000e6be573ef9e30000ddf7fefbdfff0000ddf7fefbdfff0000ddf7fefadff70000ddf7fef8dfd60000ddf7fee0df14
  | 0, 15 => 0xf23f1fa4fd350000f23f17a4fd250000f23f07a4fd040000f23f07a4fd040000ffffffffffff0000fffce7fff3ca0000efbef77efbe30000efbef77efbe3
  | 1, 0 => 0xf6ff17bffdad0000f6fc47bff1ca0000f6bf57befde70000f2bf17b6fda50000fb3fa7e4ff040000f67f4fadfd5e0000f67f4fadfd5e0000f23f07a4fd04
  | 1, 1 => 0xfbbfa7f6ff840000fbbca7f6f3800000f6ff5fbffdff0000f6ff5fbffdff0000f6ff5fb6fdb50000f6ff5fa4fd140000f6ff57bffdef0000f6ff47bffdce
  | 1, 2 => 0xffffffffffff0000ffbff7feffe70000ff7feffdffde0000ff3fe7fcffc60000ffffffffffff0000ffffffe4ff140000fbbfb7f6ffa50000fbbfb2d24ea5
  | 1, 3 => 0xffeca7ffb3080000ffd94fff645e0000ffd94fff645e0000ffc807ff20080000ffc90fff241c0000ffc8a7ff22080000ffc807ff20080000ffbff7feffe7
  | 1, 4 => 0xffdb5fff6cff0000ffdb5fff6cbd0000ffdb5fff6c1c0000ffdb5fff28b90000ffdb47ff6cce0000ffdb17ff6cad0000ffda57ff68eb0000ffca17ff28a9
  | 1, 5 => 0xfffef7fffbeb0000fffce7fff3ca0000fffdeffff7de0000fffce7fff3ca0000ffffffffffff0000ffeeb7ffbba90000ffeeb7ffbba90000ffdb5fff6cff
  | 1, 6 => 0xffffffffffff0000ffffe7ffffce0000ffffffffffff0000fffef7fffbeb0000ffffffffffff0000fffffffffbfb0000fffff7ffffef0000ffffb7ffffad
  | 1, 7 => 0xfffffac9465e0000fffffac9465e0000fffff84002100000fffff94422100000fffff849025a0000fffff8400a310000fffff84002100000fffff7ffffef
  | 1, 8 => 0xfffffadb4afb0000fffffadb42da0000fffffadb0ab90000fffffad84ed60000fffffad24eb50000fffffa5a4af30000fffff8520ab10000fffffd64b310
  | 1, 9 => 0xffffffe4ff140000ffffff7efbf30000fffffe7adbf30000ffffffffffff0000fffffd76bbb10000fffffd76bbb10000fffffadb4eff0000fffffadb4eff
  | 1, 10 => 0xfffffffefff70000fffffffcffd60000fffffff6ffb50000ffffffffffff0000fffffffefff70000fffffff6ffb50000ffffffe4ff140000ffffffedff5e
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 216 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wireD_ok_all_80 : ∀ i, 80 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_96 : ∀ i, 96 ≤ i → i < 112 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_112 : ∀ i, 112 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_144 : ∀ i, 144 ≤ i → i < 160 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_160 : ∀ i, 160 ≤ i → i < 176 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_176 : ∀ i, 176 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_192 : ∀ i, 192 ≤ i → i < 208 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_208 : ∀ i, 208 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 208 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 216 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32)) (range_split (range_split wireD_ok_all_48 wireD_ok_all_64) (range_split wireD_ok_all_80 wireD_ok_all_96))) (range_split (range_split wireD_ok_all_112 (range_split wireD_ok_all_128 wireD_ok_all_144)) (range_split (range_split wireD_ok_all_160 wireD_ok_all_176) (range_split wireD_ok_all_192 wireD_ok_all_208))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 216 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 216 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 17
  | 5 => 308
  | 6 => 1207
  | 7 => 878
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa89280ef7718cd80
  | 4, 0 => 0xfcaf60a8d6f98791d0d3c039c27d8f96b765d09eab8db9de7e0188e372247c1c4423b40340aac8ad3bc16d102fe0635926deb95a1b5cecaf0767da450707867005eb4b59
  | 5, 0 => 0x324d2f7c31b3473630c5f3ad3096d2a62fd2dc832f57936c2eb583cd2e9995e12e7d76d62d5b776f2d1278882c6348a02c50ce042c1303192a3e08e329ec47e229c5e2c328baf62a283dca8427ae3ca326dd07d125f5ad8825aea36e254f1b3024ac94492406fccf237b1fe722a29df721b867b52151196520faf5b120f4f3eb200420601f7e81f01f6262e51dc34ea61d7616be1d0ba2a41bcd91ed1aed17821a34f95a19e12d7c171222bd17015c7215a29c41157f2c9b14c2a90112a55bec10d247280f3815940dc0f27f0db5af300c58b7a50aafe860096daea4090ee8b5072f949c06711f8705d3aff20466960102e58f2b023ee92f01e814b20006f42b
  | 5, 1 => 0x6f04f4606ce888856cd58f866bf75fd76a7e72b869ca2f4a69904ec96906ce2567ea35af67719b9566e44a6966a8949e64f511d36453703c63aac870636ba62462e6489e62b3398161fd5847610bd9af608a65825ffff2a65f5d4c015eed2a7a5dffd2915de8d5245d4e779c5d24474f5d0338e85ca506e5583dea1055401de25409655c52c4552452352cbc510e7bdb506c582d4fbcce014f5f424b4e8385224e09ec584bfcfd794a0191eb49b84a8148d936c347d3629f478064a147261d234693748d4528a29f42cfc3094012939f3e6edb873c349c413aa7052e3a9230503904be5c3741f22b3401de45339e71a6336e3fe93324466032aa2528329797ac
  | 5, 2 => 0x9f23c4889f0b002b9eaa44479d600bdc9d0da1ef9c98a9c49c4e03d69b291e0c9a65bb6699fcfa17995e58c3994239b898a022f997dc28ec9726496297241a7196a67a7994476229942d0a4993d62fa092eb7d7f9129b3918ff1ea0f8f00dfd98edb5a638ebf11788e15b8678d7eb1678ced2d1b8c585ddd8c15dc478af066f98a4bb8e28a0a4c0f88ce1bd888add8b6888812e687e697f487309816858b42c184a9037883fd562082e543028134676480f7cbcb8067eada80528c647fe11d367fc620687ecf471f7c56fd1d7b9a3efc79867874793cf48c7902b96c78ed702f77abe20e771d7a8776fde4cf7528a399728abaa57230cf7770b2846f6f3826e1
  | 5, 3 => 0xd2ac7d38d23338b4d14c3f09d0f9d572d0bf9bcbd0873e96cdf23672cdbbd1cbcd63d924cc9df061cc9aa9a2cc7b7319cc28dba9cb6f04e4c9beac6cc98f8f94c8e2a9fbc52cbf5ac51d0c14c49eaffdc3dac04ac3c9f9ffc34e9aafc1dc6afec18e867bc060d24bbd571ebbbc2a300fb941c1c6b90740a0b8739cbeb71e3394b5fc3d9fb58142b1b560fd86b4551fb7b3c41c7cb34ebff7b339bd14b3131bdeb25aceedb199a3f8b1415347b03a9b5baea199adae5078c5ac3c9990ac1b2c1eaa775744a859a64aa79838c5a5b5e045a4e759d0a4991a39a3e92749a3e82594a2773d47a1fe1088a1e86243a18fa4b8a0993809a08f1eb2a042d5bd9feb257e
  | 5, 4 => 0xfd29b4cafd060b30fc488e46fae4453df8b64958f7a31d20f78db43ef77affd9f7389565f6080268f576dce7f46f5484f2492ba7f161f0b1f145d1a6f0af734ef070b487efe872aaee4f84c0ee1273b9ee0bbc37ed27172eec93350febed4b1aeb4dabbbeab2f1a1eaafd76aeaa95fc3ea078a17e7b82793e653a7ace532ffdee4d4de3fe4197435e3b987f8e032bb3fdf35bab6deacab8bdde62864dd9b697ddd866151dcb35b7fdc484713dc41ce71dc13193dd9a4b253d987b17fd4f8756fd48ef22cd464305dd45ab438d385cd47
  | 6, 0 => 0xe3c2cda0e1170b10ddf97f50db8a9780d60e47c0ce6740c0c95bc360c76b2fc0c4feadd0c1f09b30c11c00d0ba2b5cf0b951c780b64c0700b198ec00ae4e73e0a8353450a3937ce0a07784409f7460b09bdbd2909bdaa16098a34cd097f4255095586ce094b957109109c05088d0f52082b9e3d0816cbb407e5086e078697a1074d75440741a7a4070b6e2706ad6fad06a471e50661f081063a013b0630021d062f60380544cdf60474133404408d8a043d33b904242b7d03b6a79002fbbdeb02d3625402d338cd02c4fbd3025a06d3022109190220bdc801e18342018e690b0183aeef016d7b82014657c0012f0cd001271ba7010155d700412c3d001e7fa1
  | 6, 1 => 0x1aa077081a7cb64b1a63bf4d1a2ff2461a28899f1a11c01919e4b47719dee4d419d8d66d196926bf1929eff6190d0e0418e40e2b18da5da418c4f39e18c367c318bc18ae18a80085185ae16017d900ce17c6a0d017946fc7178e4e9e17340f39169ad4dc1674e95d1658ec5615f1422f159b56a6158cf5071586e4e0154161b0152d86e314c746c7141f8fdd13eef65413e889c513b4922613a260fd134ffb8f1345025312dc3d3312d6319e12bac2b212a6ab2412a3d2d91274662d1269c4071248903711ea65d811e861ff119a20571182c6e9118058891174cb2411743303110084d010987933108e812e103688870f32a2810ebcc9260e4719060e3e7706
  | 6, 2 => 0x28f2496d28d62a6228956d0027bf8f0326f49a4e26b6427c26a98a2026a6ede5266d2ce425d07e9b25651281253f8be525382dc524c4815c24946f0f244c9010242a74e02399309c2394704622db634c22d439e5226fc5be2261afbb225227cd21f40ce021d0d1c621cfe53d212bd53220f7b48820e3556c20cb703a20aee6cc206cf6d72056771b2039fdd72014b8841fe205301fc882a41f0d383f1f00c5871ed2190f1ebc9cbe1e9a33da1e9742441e8569621df5c4f81db9edd31da93eb81d9ebe2f1d7550671d5f696b1d2dbe741d134ea11d125d2a1d0c61251cb356241c91f0b51c166f5f1bdc203c1bdb1f341b1a2c101af080381adf81c01adeceda
  | 6, 3 => 0x36a3c75d36936f683664453f363bc04335fdbf9935f6afb735e7bfcb358f846f35895b0435803823354780663544324d34dfdb9934dd734d34d1c21a340c055d33e9102332dc26f332caf5f432ba0bc3329818b032008a29318ad8e130f8d5e330e5231c3098c3813092a0e2308487ca305329773002663c2ff00c9c2f5c210d2ef501342edd7aa82eb8b4e82ea681922ea3657f2ea15e5e2e796cff2e777b2f2e7580902d7eac952cfda1512cf920e02cf45da32ceb381e2cac7e4a2ca651be2c64bf532c50c6a52c20cee52c1be7cb2c05dd8b2baf016a2b16ab982ac498772ab1ef782ab0e0152a7d9d152a18d00229dab51829676491293e105d290fe47b
  | 6, 4 => 0x445f21a64424775643cfd022433fa33f432c864e4314ce3a4306b86b42f8136942c3c8b24287a39c42856e2f41ff453e41e6977c41deef1b417ae7e740b7fdd840a16ab93ff21efc3fe7e9e73fd81e2b3f9f06203f8bd5363f066aa93ef2c9303ed70dae3e9a40983e8fb1d63e51fe3b3e4fe5173e435d163dfecefd3dded5bf3dd759253dc651123d964f053d68e4823d58ffe73d4337b83cd565433ca49d893c887e7e3c54033b3bec59143bcc4b8e3bc2caa43ba992c83ba453603b9f4fa53aa265f239a6d15b3999ea1d39737e1338f9c94538ab9cc138a6e37638a1d70b384577a0381516bf37fd769b37f131a537c7183d3709d18b36e504ff36b4db04
  | 6, 5 => 0x4ecd1a174eac70544e635b894e31041e4e2e2ce84de119ad4dbba44c4d9a5d704d71b8604d28a2c64d20604a4d08351d4ce69ba94cdc74604cd3f7294ca3de694c8b8f134c2a04e94bd55a304b6be3774b59e9114b4ef6a84b36c4a04b3060ba4a7975864a63da084a13c16a49fffdd949c988b649731863492e513d490997204904ab3748c91b3648699d504861424c483be76747ce98b447c0936847a969a647989971479808d7477294e6472adba1471aecd746b676c4467713e5466b7963463c242d463514bc4625c7c74623f110460ee11d4600690545e12de845df76c645dd1c1545d63c9845379532450f94b944efaef644d0cc86448b58424488eff6
  | 6, 6 => 0x5caba7035c9ba8d35c8bf8425c7937295bef74535bb3a9b85b9966485b4fc2595b448fdc5b40b6ca5b2843a95b0dbc325b0742dd5adf87335abecab35a64b4d15a47b8765a24f22f5a10c59a59f0f96259e4d22059d358765949efae58fc671d588ad6425867f084581d9ded57fa964e57efa476579b647d5764c21c5695158656713ef9566b813a563a3637560d35e855fd98a955e7a0d655dcb79c559b09525530082954f6b5bf54bb11625477e0bf545907f85438ec1952fd234e5281bc6d5270e9b8522087b85200f47051cea8ce51a51a24512fe88d5115050e50eb246750dee382509f8ca34fff27894fc4320d4f680a604f2308104eef42b84eef0c40
  | 6, 7 => 0x699ee82469904ec96986998d69749347690ef28568e6746468d3fc6c6825230067fda5b667e36ec2679b211f67103ec566e4cb6d66a84d03664a2e4d65dc67c365b5e2c86539ae46650c780065079f2e64ef0a7e64d9641d649fdc34647d1d57645d37e66412729763de93156377836d6376351f63668026632c349262d8cb5d62a89ff762a1b8476280cd0861c17e1b61bfce0461bed9f361891ce260d24f0f60b6159e608f0109608a602b604d29c55fd527f15fae7b465faaa4325f7401d15f4c913f5f2bf4dd5f16df6a5ef85f995eda81035e6b51f15e64bd3a5dd95d565db7a25f5dadbc415d6fd37f5d3edab75d03b9ec5d017f515cd1d3785ccb156e
  | 6, 8 => 0x771e3820770282c076df530676d220ec76ad33d2769ada32767a2845763c00f47623de9a7592aa55754e9139753745407526b52174c6a80d74c1d13774b31bd774a69c93748aa99a74289a00740da158732864177320eaf67304240872d87a347273e6997261ed2371c71b6c71bd945971905106714ced83712a33f27106087970f1504670cc7a70706fc19e6ff442ca6f1f7e7a6f062a7c6eb7d4536e62b4746e42516e6e2b15666e27620a6e060c2e6df384186dca375f6d8dd8eb6d0d50876cf10f6b6cd1684b6cb455396c40dc156c0b2e346ba70ca76b9783b06b7a5d706b58ac7e6b18645f6aed43bc6ae8dddb6ad963c86ac1261e6aaf498a6a3a5f1d
  | 6, 9 => 0x84fccbd184f9b78a84b70324848b98f383d5051583bb53a4839c50bc8387f4038346864d8339f19c8302b3d682f798d582afa0b1827719248243cba18209a6128200dc4781dc083d81bd2fb781b1d47381a916158130b34b812181df8103242c80f16ac480767ffc7ff27e617f90b12e7f65b6ab7f3628ef7ef1f6427e2fc5837de26d157da27d9b7d87996f7d66c07c7d1bcfb67c67cfb87c4f43fb7c34e1ed7afac6a87acc1eb87ac9b8907ac3e1087aac77f87a5ac6337a390bfb79c3821679991c2c79160ed178d69b637881ab047873463278204d0577e5fde477e170a577cd771577cbd18277a4114077a285027791cd22777fc3447751c4e1772d50a8
  | 6, 10 => 0x93a54b62935c63ae9353153f92f9ae429274a5289234e50991d7069f91a36be29180cfe591710276911c17639113ee3f9076eb63900cc7b68f8b65ae8f533e868f25bf748edadc728e8b339d8e8725888e3270a98e29d7d78dfeff248dfa8a278dd424298d235a548ce6acb38cbedd858c0f8f5c8bd889a98bb1328c8b933bf28b6a2f168b62f8db8b51c3df8b49d0598b34a47b8b2d69678b1b39fd8ae435ad8acf97eb8a7a9db88a7535398a34c1dc8a28d89689a51b118999368288dd4a2e883893c98807150a8782d64e877d46318778f3be87428a318737a3098724adb58710921c86b4c915864f2f86861cf35e85cf5b4385940efa8577d8858521cc8f
  | 6, 11 => 0xa1ab06dda1381b77a13530fba11b5d71a1120b5ca0e18795a0ba8c4fa08d8ed2a01537359fa695279fa4dbf99f75beff9f67cab99f49056c9f2debc79ed140a09ec9dce29e8e59ac9e8a709c9e86591b9e5cb9a39daa7bcd9d3f0e1a9d17c8749d0f36fa9cb91f069caccde79c4f9bc39c1719c19c0433229beeedbd9be0ecb69bcc10b49bab3d6d9b9499419b291e0c9af4ffc09abd02799a91e3199a791ee89a3d99a19a38fa2c9a31aaa69a23b0e599c450159950b96899357d919929f73198dd158298b5e8a797b291b39724c77e970464ce96ac7d51968194de967edfc89635ae23960d6e4695ef59af9522500394b2eb3894acc952947cc7b29437159c
  | 6, 12 => 0xad5c62cbad4fc582ad4fb26fad1aed5fad09eef0ac7b2136ac3bf529ac260d39abf80939aaf860f8aaadf602aaaa3170aa9c248faa6baa8baa687f22aa32de0caa25f412a9ce7a41a929b3f7a8fc3611a8fa3d0ba8cc5a0fa8a83ea4a8909481a83da742a8255610a79e5861a77db8c7a771757ea76b4f4da75d1072a734afd7a72b3a68a6ff0d79a6f0314ea6f01e3ba6de691fa6d71b65a6877131a6768364a5da4240a50bcd0ba4bc745ba4a82a3ca4a77657a48c460aa468f3e0a3db5ae4a383bf56a3268cfaa307e057a2dee76ea2ca453da2ae2ccaa26df006a25c45d6a24d3e86a23d3a6aa22ff8d2a21667e8a1f4e361a1e53f60a1d8e66ca1ad3066
  | 6, 13 => 0xbab5d615ba91991dba47a138ba3821e1ba2c99ccba042ecbb9ecb4a8b9d31f25b9bb368db99fd817b9713336b94491b5b903b5e1b8bd25c9b8bcc249b800ff14b7ec80c0b7da2f40b7cbebfdb79ae05fb749d50ab6e02c80b68d3f41b67e4a96b657f013b650d6b6b63f71f7b61ecb8fb6187b80b60754e6b5c668b8b574c2ceb4dfa6e8b4ddd1dfb4d5b095b49043bcb48a6129b484ec52b40748eeb3d6fdccb3d27f62b3842a74b3747b57b328f816b2a00218b275c1e6b272ece8b2110892b1e016edb1ba5b38b183e441b0bd8805b03b1c5faff5a17bafedb434af22a460af11b012aee9412baeb1faadae7b7888adf62d26adf473f8add5809cadcd0e94
  | 6, 14 => 0xc7eb7b10c7e9128dc789d034c7183362c6fe3e7cc6d8dc05c66c1ee5c5dbc5b7c5a7e8ddc58ebd33c5265994c524134fc4cca2acc476406ac4625886c43bc065c42db916c406c3f6c4009011c3827a75c368bb42c31c48dac3167bebc2d474bfc2c8998bc2c4be0cc27a1d96c260275fc1a671b8c15279b4c1438dfbc11499b9c10adb92c0ddf788c0aefa8cc0a94172c08ea62ac08bbe84c04a8d0ec02871debf5a3394bf309476bef99761be766b2cbe26d406be014fb1bd015709bcf80b4bbc886154bc878051bc0e880fbc08914dbbed3c4abbe8a43bbbe7a43ebbd828ccbbc01f92bbbca07bbba80b1abb5f66ffbb2d6daebb089912badb5254bac4db6b
  | 6, 15 => 0xd71460e3d7120514d6d52a30d6a332b4d64dbfb4d631ba0ed611a401d60e4952d5fbb8b3d51552b6d5080b7bd4ce7d72d4b508f8d486ed7cd466f399d43a869fd434ed3ad3eac63ed3d75e02d3c82579d39cc05ad395b018d35e178cd2fc88f4d2dbcc80d2846f97d2818fffd242598fd23889ebd1a41867d1669328d0f3126dd0cfb19ad0a665b9d02c02fdcecb05edcea355f7ce7e9b12ce6b659dce4c51a2cdefb0f9cdef7705cd4ae39fccb92b8ccc766c05cc06253ecbd8f5b7cbd0e45ccb840ae8cb808819cb7c3922cb7a0fdfcb78ebb5cb51c437cafc3a61cad7f953cac0bd15ca30e3fcc9fba24bc95b1a9dc8aa7b48c89d7b8fc8821c3bc83a8abd
  | 6, 16 => 0xe31ed1ebe3115863e3106e12e2f07cd8e2e75c7ce2b75037e25821fce243723be232b543e221226ae1fa81cde1df1b87e1c1513be17cf3aae10c9cede0b0c46fe057fc0ce03bd2b0e00a2735dffb16f0dfec8c63dfe05152dfd0a4c9df66c72edf21d78fde90aec2de83f433de81ece7ddb228ecddb00d43dd9db31bdd926bb2dd580b4fdd083698dcf66048dcc9e4eedcad2432dc9f67b7dc9b9739dc41ce71dc240b61db7c6105db6fd9b3db35588ddb32bcf1db24685edad423eedad3c4a1dab5fe11da951939da7c2b47d9b59298d99a9c38d982c8fbd8e09d28d81b3539d80f767ed80bf947d7f9dca0d7d5d77dd7bd1fccd7aaa508d78489b0d74eaf49
  | 6, 17 => 0xf147f2cff102f692f091ca48f06bbb9ff02f9773f02d76b9efbfe7f4efb5a3deefae6c75efa50aa1efa2a6e3ef8bcdfbef3bb4dcef0fd6f5eec7e2cbee74cc72ee6efb64ee2e8df6ee12c54dee0b492fed678808ed557aeded53f630ec8392afec58a0dbec41d777ec39337dec27864aebed4b1aeba0faa8eb9e1ad9eb607d24eb1a9bc8eab44034ea5d6b67ea51b237e9e3dfc4e9c4d5cfe9a9cac8e96d3b16e93b0ce9e9378b9ce80b65fce7f44a52e7f13eace7db55e2e76bc99ce75621b1e72b8cd8e67043e3e61c5f1fe5f93c5de54ed277e542f83be5116fb3e4db98e8e4ae95b3e4a7316be44b50b2e41f2a5be3f343e6e3c6f487e397a25ee33f4fa2
  | 6, 18 => 0xfffc633cff4e3096fe90b031fe6faf54fdf4a2a0fdeb6269fdaefc54fd224669fd03f230fcfad091fc510e04fbfa800afbb2d812fba0428cfb5bab6cfa28cdd3f9f779d9f9da0e89f9c5922bf9966db6f9963cc4f97762a1f9554771f943fd5ff92dd199f89e2a03f81733abf7ae3710f7174645f713a9b3f6f535f7f68f2ba7f625b6f0f61649e1f60f6f16f60892c1f5ff2455f51d4b8df517e2e5f4fbad49f4e4a3ebf45b2b65f45333b1f3caa704f3b09a9bf34e4c97f3431f07f2c3bf19f2ae8a2af29bf981f2318ac2f1fc65ebf17c7acbf17526c4f15bb8ce
  | 7, 0 => 0x12a036a6128177ed126f593f126ac74e11f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10bcd6ce10739a890f970d4b0f1c517e0ecd7e060eb2ba8a0e9187990e62c7b30db6ae630db3a33c0d4c5b2b0d359d660d2c2e290cda57470cd4669f0cd29d6b0cc838990bedd9ed0b8daa5b0b8bbf6b0b203b970b15b6280b0770120af1fed60a9f6c030a4a180909efeca509d69a7109ab8b68097037230954eda10907828d08cb2a35082f241e07f908f707f0d02407cb40340790ca2a07852a5a07695452075d3abb07540f080700687906d33f7406940e5505c078cc0499b2c10451cc9a0426a5410402104d020fff7e01737d88
  | 7, 1 => 0x2358f6eb22f2b390220a9a9b2205790021d460ea212bd53220bd10b4204508b52039fdd71feab86f1f96edc61f505e561f28e87e1eb180c41dbf2e791da0f8bb1d22f2e51c91f0b51c8d2d2f1c7f660e1c3bd1d81c1a73291c02e4e51b9b06e31ad3e37a1a52295d1a4426601a3039c419edd2a919e4b47719b15e681983ef5b1957081118ed5c0818b98c20189246be1803566017c2485d17c0281517a485a0179ba568178028051773f9151742223f17416487172371541703b38d167ebc1d1658ec56161ad83315dadce1155b070715571efa14f312d414c25be7147be17a147387c8144456111439cce4140ddc3213a260fd12fd05a512d88d1712b53745
  | 7, 2 => 0x36fa74a836aa157736a016f736209e1535db239335a83339358f846f3578c84e3544324d352b3a5934bd92e333c0c90033ac49493354954532db8bcc32ba0bc3327c9e7a3265f7993263f9b831b30d7c315f0dca30a33131307f0a6530797d6f3069bd2d30452eee2f55b7b22f21b87a2ee5f83b2eb8b4e82d7c3bfb2d6782ad2d5cd03e2d54bb612c9d909e2c4d451b2c33b3742b5379482ad2a9b42aa950482a9cb8fe2a339e2929ac8396292e66d9292c0d972900b4f728a5bcb427928aca2781934226c74c0625e407c625e00859259565192547379b25029ba324c639ab24ba3ed6249d63ef24923197248349f2242a74e0241a19e723d4986c23937e85
  | 7, 3 => 0x4b43cfa04b0d46544a93910d4a0c99e049e5240849dfd619490e14d748be36e948a30f48482cc71147e5621747aec13b479295b94749554c4716cec6470ecdb246d9577145d1eda1455fb1d04541e848452bb7f644efaef644aae86244333198440fed9243cc419643cb072843a4cbbe42de074342a809fe41cd32dd41a234a6414c634940f62fdf408d44063ff1a89f3fe16c1f3fd242ec3f521ef63f1911403ef2c9303e8587753e0800243da3a9703d9f9c853d9cd9ed3d7b1e3a3d41059b3d084ce73cc117773c8ae61d3c79d3023ba453603b8c25f93b6b92a33a9cdd1a3a4a87f93889bf723860df7e382614fb380b1a5e37fc88ca375c328c372ddac8
  | 7, 4 => 0x5f938c875ebd6c475e4e7aea5dfdbd4f5d3edab75d017f515c6c86d75bf8a09c5b8a9b545b7badac5b40b6ca5a9a33625a910ab55a4482815a24f22f59e4d22059bf3e13592b668a58bcfd2358652e3d57c4634856a65876563d6c9d562852a05619d07f55fdc57d55e7a0d655da7180552f3dc75516b86d5514da2a54bb116253fc1e2653fb90b353ebb6ee53d94335533d435d532b31af5325690852b23514526f455b52652dd551bfab7251a2f1b55164663951529dc450c1bb7d50ba5f8b5046c4424fed6a864fddd8694fc5f4ae4f4e6d214f1c75a54f01e97c4ed13bb34e31041e4e128a734d5602a84d2e4be94cfebf194cae6cf64c50a0f34bba9700
  | 7, 5 => 0x739f2b397357372d72f58c2c7278be207082196870227bd66fef2b266f321f156f1f7e7a6ee55b736ea16f056e3ca8b56e04382c6d6ed5cb6d16df326ce0bd3b6cd46e566c96dad26bf88c416bf5ec266bf2d3266bd02c766bbf6b7e6b3d020a6afb3f026af4746f6aeac5db6ad542766a20792e6a0e5a806999900369904ec9697c3983690b0d3968f8c50e689750756874221a685bd80f682054d9679e3ab867360e8c6716b47367108e52664b1a336608c41365962e4f655e0be1655be55d64d6e24c64bb1a686438425e63ff7f4763d8096f63ce0236630363cc621b7fc5620d6f8d61b0ce8d6131850560f5b64260965ffb6091d25860364b425fecffb2
  | 7, 6 => 0x85db428985cf5b4385a3bc0f859d96c6857f37778513d73f84d2c175848b98f384013fe783b31a7d836cb1a6836a9b7e8302b3d682fc9636824f20f6824ebd7681a9d2f781a2fbbd8128f3f38124f5e78077f719804dee4d80067e947fdfe9057fbb0c1d7f1e4fa97ed5e67c7e67abc27dd7bdf57dc3c7c37db0481d7d57e2b57c3a52057c1b05047bdc910e7b9abeb87b7c8fb07b4367897ac297f57a7938dc7a5ac6337a51c30479ff8fe979fc07f67985c09778e4f5a278ba6f2e77cbd182773a3b4c76e1ad9c76b73a477673e45e7663a7c6764d3db5764401fc76374ac775a337077596bf2d759045d87584e27374b31bd7742c1b037414985b73e927a1
  | 7, 7 => 0x960bbbd995d3ae3195cb9afe95a70165958aec45956af0e495546bd09542aab194ffe11f94dbd1b49492ddb29477c9879452b81d9437159c93a06ffc93080b4c92bd460992a935379291ef96928a0576923c767591ffdd07917f8e9791505196913e368f91360aec911bcb6190dec3a290943691903af60b902d5b0c8ff96af68faa1b9f8f9730f68f8b65ae8f66a91b8e6a85208e349d828e3118c78dbf9f568dbaa4a18d8425078d4f66ca8ca877188c53b6888c27a7848b9a7c8c8b1d15ca8ac1d3288969c3558911bc2488f2ca41881c49d687abe57287a84624877f470c8726336286c3604986bb2776868acfaf861dd7c1861b4d85861a5c8185e77d9d
  | 7, 8 => 0xa57263d1a558841ea54e664ba4c9dd97a4c92733a45bcc45a4234630a3bebdf8a3bd12ada3ac4ce7a38fee89a32c9765a32013a5a3091510a304b735a2729855a203df1fa1eb8460a1ad3066a185d949a156df12a0e18795a08ce91fa039bc45a022680c9f574e1a9f36c9de9ee8568d9e34edaf9ddb52d89dc6e8679d717a869d3b975e9cee05e09c6b500d9c26fc249c0a3ca09bed4a379bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b4c7f429b0132a19a8d182a9a7af97c99f9d8c399d4553f999e3acc9941b916991cda3d98fd6fd798e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b89790a9e097181da9966e67f0964fc4fc
  | 7, 9 => 0xb8b93da7b83b37d1b806c79fb800f691b7f96484b7acf0edb7794bf6b75d58fdb750509fb6e02c80b6df5327b5f481dbb5ec2866b5e0fc76b5d6d36bb535655eb51da5ecb49043bcb4659c05b41a71fab40748eeb3ef6d88b399a266b35ff266b25ec8e9b259a973b1f1f8aeb1d8d9dfb19e29acb1838f47b158ad0fb14a7c74b141b29ab0fdc4c9b0bd8805b0b62913b0b06ff8b03b1c5fb0316723aff87daeaf8e44b8af1d0a4eaf0a244eae6ff2a8adcd7c31adb8d1c0ad70b361ac719787ac584a90aba7945faaea7c7eaa70fe3da92e1f67a906a98fa8fdcabba8f48ae1a8aceb64a7de7870a7787976a7420870a6ea9da8a6d91c97a61c3eeda5dd0329
  | 7, 10 => 0xca965058ca5896e9ca1e5d15c9ad816cc98e47ffc972257ac92fe007c82a4e78c7fd48dcc7abb727c77d5d96c753aa54c708d5a6c6dc9e7ac68acfd0c6579413c638f60bc634e73dc613a061c5ca4838c5af49adc5825014c5742e9cc5547d17c52d073fc5164b1ec48f09f6c43bc065c3827a75c3753fb4c242cba7c1ad5ec7c18ac36bc169a7a0c11b76cfc0edcc81c0a94172c088584ac060a091c02871dec02126d4c016ba9bbfd6d0e9bfa320febf942fc8bebd2cbbbe769f18be2c3e52bd541193bd4946fdbd15572dbcc844cbbc1d1430bb553d6fbaf4e799bab4727aba7a062eba322c81ba11faf3b9fc0058b9c192a0b981579cb93140c9b8db3bf4
  | 7, 11 => 0xe0b0bd65dfcb65f5df1b03fddf0b1436deae0fc1de6748a4de2570bcddce86eeddb2f137dc64a835dc06615adb7c6105db2c04c2dae1e332dabcacbbdab6ff36da70651bda025fd3d99ad6ebd992242bd963f390d7cf11d9d7a32b09d753c3f4d676da41d6494dafd647465fd544585fd5053b33d4c65289d48d31c6d45050ead43a869fd428db12d3f99519d3f12e28d3ba0645d35f5289d358ca24d277431ed271ba71d23eabb7d1c37e0ed175aa0ed118e234d11892ced0bc3a17d0ab1f49cf7791e2cf54f589cee4c42bcedaf033ceb7c1d8ce904c00ce63f497ce16f6e3cd9702facd79adfbcca5cfb7cc766c05cb78c448cb694c08cb5387c3cab0ad57
  | 7, 12 => 0xefb5a3deeeeb9e09eecba126eeca28f2eeb98278ee9b0dd6ee9a4055ee18b783ee12c54dedacebaced6973f8ed070007ed03ec8bece124ddecc677f9ec9f0221ec85e6b5ec663512ec61777fec58a0dbec4ae460ec01c0ebebed4b1aebe13684eb6b0ca8eb5881baeb406b8feb05af72eacf38b1eac36ef1eab44034eaac3b0bea5d6b67ea36d74ae9b88a37e9a9cac8e98254f0e8f3ed30e892c0b4e7c6b1e2e78c552be76e1fb8e7311744e6a45857e6918e0be68136c5e6527f1ce62388c3e5f2c308e5563db7e5116fb3e50d18f3e4ee680be45de151e3cc9162e3a3bb46e3412cc1e33f4fa2e27df1c3e2760958e2182b15e1f09bdde1edd638e183f5d5
  | 7, 13 => 0xff89d50dff123350fee73185fe971ab2fe96364ffe09dc14fd76da79fc4e4806fbcfa734fabb6945fab21684fa359d84f98cef47f9554771f92dd199f8efc2edf879cc89f8350b36f8037aa5f7af6be0f7a272fef78cfa2ef779aaaaf7174645f6b22f67f63e7977f61649e1f4da989ff4c886ecf46969daf4643038f45693a4f452118af42e45c1f29f8f19f29bf981f26d989ff24622c7f2084b3af1dccc71f198da04f179c596f071128bf05ab396f04782b3f029aa86
  | 8, 0 => 0xfe971ab2f9554771e5f2c308c708d5a6c68acfd0c43bc065c0a94172bc1d1430b158ad0fa4234630a0e187959437159c8ff96af68302b3d64e31041e46d9577144efaef63d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x214842000000042041200
  | 4, 0 => 0x1091030000021484200000000010d1040000042041200000004348520400000410812020000041480201000002148420400000434842040000052041204000002048020100000424c020300000410812010000041480201000004108120100000414802020000041480201
  | 5, 0 => 0x5348520600000000000080000000000008000000008410100000424812030000042481205000000000000800000314c420500000434062040000051081205000004248120300000000000070000000000005000005148020600000434402010000000109105000005344020600000000000080000053440205000000008410400000000000070000000000008000005444020500000000000070000051480206000005304120500000514802050000050109205000002148420600000000c9106000000010d1040000050109205
  | 5, 1 => 0x314c42010000000080104000000000000800000001091050000051081206000000008410200000424402010000000000008000000000000800000000000070000000080100000004108120100000000000070000042481205000005344020600000524402060000000000003000005204120500000000000070000042041200000000000000700000534852060000000000008000000000000700000000000090000051081206000005108120500000000000080000000000005000000000000700000520412050000000000005
  | 5, 2 => 0x700000524402050000054440206000004248420500000500c9206000000000000800000000000070000043041201000005444020600000410812020000000000007000000000000700000001091030000000000009000000000000600000314c42050000053480206000000000000700000514802040000000000007000000000000300000000000070000000000008000005348520600000000c0100000000008410200000544852050000051081205000000000000700000514c020500000530412050000010440205
  | 5, 3 => 0x7000000590d204000003248120600000000000030000000084104000005444020500000000000030000000000007000000000000700000000000070000000000009000004244120300000000c910600000530412050000042406203000000000000600000000000080000000000007000005244020500000510812040000010440201000000000000600000514c0205000005010920500000530412050000000109103000000000000700000424842050000010440201000005148020600000434412040000043406204
  | 5, 4 => 0x424812030000000000007000005304120500000324812060000000081101000000008410100000544402050000000000007000005108120400000000000070000053440205000000000000700000000851040000000084101000005344020500000410812010000052440206000004248120500000000851000000000084102000000000000400000000851040000053041205000000000000500000000000080000000000007000004148020200000000000030000000084100000004340a204000005108120600000510c1205
  | 5, 5 => 0x8110400000500c92060000000000005000000000000700000424812030000000000006000000010910300000000c910600000000000040000051081205000000000000800000000000080000000000002000005148020500000000000070000043485204000005448520500000520412060000000040105000004148020100000520412050000010440205000000590920300000000c510600000544852050000000000000000005244020600000314c420500000000c9106000005408120600000000000070000051081206
  | 5, 6 => 0xc910600000514c0205000004204120200000000000070000051081206000005204120400000430412010000000000007000005010920500000000000070000042041201000001044020500000510812060000000000007000000000000700000424c9203000004148020100000000c0103000000010d10400000514c02050000000000007000003248120600000000000090000052440205000004240e203000000008010200000434c920400000000000070000051101206000001044020500000000401050000000000008
  | 5, 7 => 0x700000000000080000042041202000005108120500000500c9206000005244020500000001091050000032481206000003248120600000000811040000042041202000000010d1040000051480206000000008410000000410812010000000000007000004248120500000514c020500000000401010000000000006000004248120300000000000080000052440206000000010910500000000000070000000081104000004204120100000000000070000051081204000000004010100000000000070000000000007
  | 5, 8 => 0x5444020600000000000060000000000005000005204120300000500c92060000042402203000005304120500000420412010000042406203000005448020600000000c91060000000000007000005204120600000000000070000000000007000005244020500000000c9106000004344020100000000000070000000000007000000000000700000000401010000043402204000000000000500000000000080000051480206000003248120600000424812050000052440205000005344020600000000000040000043501204
  | 5, 9 => 0x520412060000041081201000005010920500000510812060000000000007000000000000700000000000070000000109103000005444020500000520412060000053440205000004248120500000000000010000000000008000000000000800000524402060000051081205000005344020500000534852060000032481206
  | 6, 0 => 0xe1020000000002105000000000e10500000001091030000000000009000000000610500000001091050000000000006000000000000200000000021060000000041105000000004010100000000021010000053485206000000000000600000000000060000000000006000000000a10500000000811030000000041103000000000000900000000401060000000000005000000000610100000540412050000000041106000000000000800000000811050000000081106000000008110100000000000050000005909203
  | 6, 1 => 0x8410000000000000080000000006103000000004110600000000c11050000000109103000000000a1020000000006106000000000000200000000000090000000000003000000000000700000001091050000052041205000000000210600000000061000000000000001000000000000500000000000000000000000006000000000a1010000000002105000000000000500000000021000000000081100000000004010500000000401050000000000001000000000000500000000000050000000000009000000010d104
  | 6, 2 => 0x101106000000000000300000000411050000000000006000000000000200000000000040000000000006000000000000400000000000070000000000006000000000000900000000c11010000000000005000004240e203000000000000600000000000090000000006105000000000000600000000000050000000000005000000000210200000000c9106000005344020600000000811040000000080102000000000610400000000c910600000000c91060000000081104000000008110200000000000070000052440206
  | 6, 3 => 0x84105000000000000500000000000080000000006105000000000000500000435012040000000000005000000000000900000000000000000000002103000000000000800000000061060000000109105000000010910300000000c91060000000000005000000004010500000000c410500000000021040000000000004000000008510400000000000010000000000008000000000000900000000000060000000000006000000000000300000001091030000000000008000000000000700000000811030000000109105
  | 6, 4 => 0x8510500000544402060000000000006000000000210300000000000060000000000005000000010910500000434c1204000000000610400000000000070000000000009000005344020400000000000030000000085101000000000000900000000c91060000000000009000000000000600000001091050000000041105000000000000900000000811060000000081104000000000e10300000000000030000000000007000000000000600000000000050000000085105000000000e10300000000c91050000000109105
  | 6, 5 => 0x900000000000090000000100106000000000a104000000010910500000000841050000000081106000005344020600000524402060000000041100000000000000800000000000040000000000006000000000e10300000000c910300000000000080000000101103000000000000900000000c91010000000109106000004340220400000000000060000000084101000000008410400000000061050000000105105000000004110400000000000060000000000002000000004110500000001091050000000040101
  | 6, 6 => 0xc01030000000040101000000000a1060000000002105000000000000300000000801040000000109103000000008410100000000000060000000002101000000000000600000000411050000000000004000000004010600000000000020000000000005000000000000700000000401010000000006101000000004110400000000000060000000000005000000000000100000000c910600000000000010000000000007000000000e10500000000000030000000000009000000000a106000000010110400000000c4105
  | 6, 7 => 0x424c9203000000000610400000001091050000000040106000000000a10600000424022030000000000005000000000000300000000000030000000006106000000000000700000000000050000000040105000000000610500000000000040000000006103000000000000900000000c510500000000061040000000084104000000000e10500000000021040000054440205000000000610300000000c91060000000000009000000000000700000324812060000000000009000000000210600000000401040000000000008
  | 6, 8 => 0x10910500000001011040000000040101000000000000900000000021050000000000004000000000000900000000411050000000000009000000008110300000000000010000000006103000000000a104000000000000400000000c110300000524402060000000000005000000000610500000000c11050000010440205000000000000500000000411050000000109103000000000000800000000061040000000000005000000000000600000000000070000000040105000000004110300000001001060000000105105
  | 6, 9 => 0x8510600000000c9106000000000610600000000121060000000101105000000010910500000000000020000000080106000000010910300000000c51050000000000005000000004110300000000811000000000000005000000000210600000425012030000000000002000000000000600000000000070000000000009000000000000800000000000080000000000001000000010510300000000c51050000000041103000000000e10500000000021030000000006103000000000210300000434c92040000000000007
  | 6, 10 => 0x1011030000000000009000005304120500000000811050000000000005000000004110600000000801040000000002105000000000210400000000000030000000040105000004340620400000000c91060000000041106000000000e1050000000109105000000010910300000000811060000000002103000000010910300000434402010000000000008000000008010600000520412040000000081106000000000a106000000000000700000000000050000000084103000000000610600000000401030000000006105
  | 6, 11 => 0x50000054440206000004248120300000000000030000000041103000000000000900000000c910600000000851050000042481205000000001210600000000000090000052440205000000000a105000000000a1040000000000004000000000000700000000000030000000109105000000010d104000000008110500000000000090000000041101000000000000500000000061030000000000004000000000a1050000000109103000000000000700000000c9106000005108120500000000000060000000000004
  | 6, 12 => 0x500000000c910600000000000030000000000007000000000000700000000000030000000000008000000001210400000000000090000000000005000000000000500000000000060000000006106000000004110000000000061050000000000001000000000a10600000000000040000000081106000000000000600000000811020000000000006000000000a1050000000080105000000004110100000000411060000000040101000000000000900000000061060000000000003000000010d1040000000000007
  | 6, 13 => 0x70000032481206000000001210600000000000080000000000008000000000000900000000000000000000000001000000000000300000434c9204000000000000700000000401010000042402203000000004110000000000000040000000109105000000000000400000000061060000000000007000000010910300000000000010000000000008000000000a1050000000040105000000000e101000000000610100000000401060000000002101000000000000800000000411010000010440206
  | 6, 14 => 0x610300000000411060000000006103000000000a10600000000000070000000084101000000000000100000000c9106000000008510400000000021060000000041103000000010d104000000000000700000000121060000000040103000000010910300000000000030000000006102000000000610500000000000070000032481206000000000000300000000021020000052041206000000000610600000000000080000000109105000000000000400000000121030000000000003000000004110100000424c9203
  | 6, 15 => 0x8110000000000000030000000000004000000000000500000000000050000000000006000000000000200000000000050000000109105000000000000600000000021030000000041103000000000e10600000000000090000000040106000000000000800000000000080000000006104000000000000500000000c91060000000002103000000000000300000000411020000000000004000000004010500000000061030000054440206000000010d104000000008110400000000c11050000000002103000000000e103
  | 6, 16 => 0x41106000000000000000000000121050000000000003000000000000300000000811020000000109103000000000000700000000000080000032481206000000004110100000000c51060000000006106000000010d10400000000000030000000000006000000010910300000000000040000000002104000000000000800000001091050000000000009000000008410200000000c910400000000000090000000002105000000000a10100000000000060000000000005000000000000800000000000050000000000006
  | 6, 17 => 0x7000000008010600000000c910600000000c91060000000002102000000004010400000000c91060000000109105000000000000400000000000080000000000009000000010110600000000811020000000000003000005010920500000000000060000000000001000004248120300000000000040000043481204000000000000500000000c51060000000000001000000000e103000000000000300000000801020000000000004000000008110400000001091050000000080105000000000000400000000c0105
  | 6, 18 => 0x6000000000000500000000841060000000000007000000000000700000000000020000000002105000000010910300000000c1105000000000000400000000c91060000000002105000000010010600000000000050000000000001000000000000500000000c0103000000000a10600000001091050000000000005000000000a10500000000000090000000109105000000010910300000000c410100000000c910300000000c910600000000401060000000000005000000010d10400000000000040000000000005
  | 6, 19 => 0x210400000000000020000000041101000000000000500000000000010000000041102000000000000200000000801020000000040101000000008110400000000c01030000000000005000000008110000000000061000000000006102000000008110500000000000030000052440205000000004110600000001091050000000041104000000000000600000000c9106000000000a103000000000210400000000c910600000000c1105000000010010600000000c91060000042406203000000008110500000000c9103
  | 6, 20 => 0x2102000000008010100000000000070000000080104000000000610400000000000060000000040106000000000a106000000000000700000000061020000000000006000000000610200000000c9106000000010910300000001091050000000000003000000000610500000000c0101000000000610300000000c9106000000008410000000000000040000000000007000000000000700000000c11050000000085106000000000000500000424c92030000000000004000000000000500000000021060000000000005
  | 6, 21 => 0x600000000c11010000000000005000000000a1060000000081105000000000000900000000021040000000041102000000000a10400000000c51050000000084101000000004110000000000c910600000000411060000000081103000000000000900000000061040000000041105000000010910300000000000010000000041104000000000000800000000c110100000000411040000000081105000000000000800000000061040000000100106000000000610500000000c910600000000401060000052440204
  | 6, 22 => 0x434062040000000006102000000000000100000000c9106000000004110200000000c410500000000801060000000084102000000000610000000000851060000000000005000000008110400000000c91060000000002105000000000000600000000000060000000085105000000000000100000000801000000000080101000000000210600000000000080000000000008000000000000800000000021040000000000004000000008110300000000021050000042481203000000000000600000000000050000000080103
  | 6, 23 => 0x10000000002105000000000a106000000000210600000000c91060000000000003000000000000600000000000080000000002106000000004110200000000061020000000101103000000000a10000000000000050000000000005000000004010200000434412040000000109105000000008110500000000411050000000081101000000008110000000000c01050000000101104000000000e10500000424812050000000109103000005244020500000000c1105000000000000200000000841020000000000007
  | 6, 24 => 0x1011060000000006103000000001210600000000021060000000000008000000008110400000000c1105000000000610100000000021040000053440205000000001210600000000801010000000000007000004248120500000000000090000000002103000000010110400000000000070000000081100000000000e103000000000610100000000c910600000000000060000000006104000000000000600000000811060000000081100000000000000500000000c0103000000000000900000000c510500000000c9106
  | 6, 25 => 0xa101000000000e10300000000021030000000000009000000008510200000544852050000000006100000000008110100000000411060000000006104000000000000400000000000070000000041105000000000000900000000c41050000000080104000000010110300000000061060000000000001000000000210500000000061060000000000005000000004010100000000000030000000000003000000000a104000000000610500000000000090000000040105000000000a10200000000021000000000109103
  | 6, 26 => 0x500c9206000000000000300000000851060000000000004000000010910500000000021040000000000003000000000000400000544402040000000000006000000590d204000000000210100000000021030000000006103000000008410000000001091050000000000007000000000210500000324812060000000000006000000001210300000000000050000000002106000000004110300000000c91060000000081104000000000610600000000000040000000041104000000000610400000000000000000000000006
  | 6, 27 => 0x90000000084104000000004110300000000c91060000000006101000000004010500000000000020000000002104000000004010600000000000070000000040106000000000000700000000000090000000000002000004340a2040000000002103000000010110500000000841020000000000001000000000000500000000061030000000000003000000000000300000000c410500000000061010000000006105000000010910500000000000050000000002106000000000000400000000000040000000000004
  | 6, 28 => 0x70000000000009000000000210500000000c41030000000000001000000000000700000000c510500000001091030000000000008000000008110600000000000070000000000005000000010910500000000811050000000000006000000000e105000000000210600000000061010000000000005000000000000600000000021060000000000007000000000610600000000c41010000000000005000000004010100000000c910600000000000060000000081101000000004110500000000c110500000424c9203
  | 6, 29 => 0x6000000000a104000000010d1040000000000009000000000000300000424812030000000041104000000000000600000000000030000000006105000000008110400000000000050000000000006000005108120600000000411060000000100103000000000000100000000061050000000081104000000000000400000000c1105000000008510100000001011060000000002103000000004110500000000000080000000081102000000000000800000000851020000000000003000000000e1000000000000008
  | 6, 30 => 0x8110600000000c010000000000000050000000000002000000004010600000000411000000000000007000004248120500000000000070000000000006000000000000400000000c910600000000000050000000000009000000000210600000000c9106000000004110600000000c91060000000000005000000000000400000000c9106000000000000100000000811040000000002106000000000000400000000061040000000000005000000000000900000000000020000000000004000000008010400000510c1205
  | 6, 31 => 0x400000000000050000042441203000000000210500000000401050000000000008000000000610100000001091050000000041102000000001210300000000000070000000000000000000000000200000000c91050000000006100000000000a1030000000109105000000000000800000424062030000000081106000000000000500000001091030000000081102000000000000900000000000040000042481203000000004010100000000000050000000002103000000008110100000000c91060000000101103
  | 6, 32 => 0x61060000000006102000000000000400000000000030000000000005000000000000200000424c9203000000000000500000000061030000000000006000000008110400000000000010000000109105000000000000600000000c110600000000000070000000000003000000004010500000000c110600000000c910400000000000020000000000006000000010910500000000c910600000000c110600000000000060000000041104000000000e103000000000000800000000c5101000000000000400000000c0103
  | 6, 33 => 0x53440206000000000000100000000811040000000000004000000004110100000000c410500000000000030000054440205000000000e10100000000000090000000000004000000000000700000000121040000000000005000000000000700000000061050000000006100000000000000700000000c91060000000000005000000000000400000001091030000000000005000000000000700000000411030000000006106000000000000400000000c91060000000000006000004348520400000001091050000000000008
  | 6, 34 => 0x210300000000c5103000000008410600000000021010000000000007000000000e104000000000000400000000411010000000000006000000000000400000000c010300000000000050000000109103000000010110600000000c9106000000008510000000000000060000000000005000000000000900000000401050000000081106000000000a10100000000000040000000000003000000000000900000000000070000000041104000000000000400000424c9203000000000610400000000c01050000000000003
  | 6, 35 => 0x300000000c910600000000c910600000000801060000000006106000000008410400000000061010000000000006000000008510600000000061020000000040101000000000000300000000c9106000000008010500000000411030000000081101000000010110600000000000090000000000003000004244020100000000401010000000002105000000000210400000000c510500000000000050000000002104000000010110600000000c91060000000000005000000000000700000000061040000000000008
  | 6, 36 => 0x3000000008510300000000c01050000052440206000000010110500000000000060000000081104000000000210600000000061030000000000002000000000e103000000000000700000000411000000000000006000000000a1050000000000006000000000210600000000000020000042481203000005344020500000000000040000000000000000000000000900000000c010500000000000010000000041101000000000000400000000021010000000000007000005204120300000000811040000000081102
  | 6, 37 => 0x8000000000000700000000c410100000000061060000000006104000004340220400000000021050000051081204000000000610300000000401050000000000004000000000000100000424812030000000006103000000000000800000000000050000010440205000000000000800000000000060000000109105000000000000300000000851040000000104103
  | 7, 0 => 0x60000000105104000000000000300000000000000000000000000000000000000100000001051040000000006100000000010910300000000c1104000000010d10400000001011050000000101103000000010d104000000000000400000000c9106000000010d10400000000c9104000000001210600000000000050000000000008000000000e1060000000000001000000000000400000000000030000000002103000000000610300000000000060000000000006000000000000600000000411060000000101103
  | 7, 1 => 0x851060000000000008000000000610300000000c5105000000000610400000000021050000000000003000000004110600000000c51040000000000002000000000000600000001011050000000006104000000000000000000000061040000000081105000000000a102000000010d10400000000000020000000006106000000000000600000000121030000000000002000000000e10600000000811030000000000008000000004110000000000c9103000000000000300000000000050000000000007000000000a103
  | 7, 2 => 0x300000000c1103000000001210500000000000040000000040105000000000000500000000411030000000000004000000000000000000000000040000000000007000000004110600000000c91060000000000009000000008110500000000000040000000000003000000000000400000000000020000000085105000000010910300000000411040000000006103000000001210400000000000040000000006106000000004110400000000000010000000000006000000000610500000000000030000000000004
  | 7, 3 => 0x40000000002103000000000000900000000c510300000000401030000000000006000000000a10500000000c11030000000000006000000004010500000000851040000000081104000000000000500000000000010000000000004000000010910300000000c910600000000000030000000000007000000000e10400000001051030000000000000000000000a1060000000002103000000000000400000000c5105000000000610600000000000030000000000008000000000000500000000021050000000000006
  | 7, 4 => 0x50000000000006000000000000000000000000020000000041106000000000a10600000000000050000000002103000000000000700000000021050000000000009000000000000500000000401030000000000003000000000000000000000c91030000000000009000000000a100000000000000100000000c9104000000000000000000000000060000000000003000000000000200000000c91040000000085103000000008110300000000c11030000000000004000000000e10300000000000050000000105103
  | 7, 5 => 0x411010000000109105000000000610500000000121060000000002104000000000000300000000000040000000000005000000000000600000000000000000000085102000000000610100000000c110500000000021060000000000005000000000000600000000000020000000000000000000000a10300000000000020000000000002000000008510300000001051050000000000003000000000000100000000000000000000105103000000000a104000000010910500000000c5103000000000e103
  | 7, 6 => 0x200000000851060000000000006000000000610300000000000030000000002104000000008110300000000000030000000000004000000010910300000000061050000000000008000000008110400000000c1106000000000000400000000c51000000000000005000000000000200000000000050000000081104000000000000600000000000030000000000009000000000000000000000000030000000000003000000010510500000000000090000000000009000000000000800000000000040000000109103
  | 7, 7 => 0x50000000012106000000000000400000000411040000000000009000000000000600000000000030000000012104000000000e10000000000c51030000000000006000000000000600000000000030000000006103000000000000100000000061040000000000003000000000000500000000c5104000000001210300000000121060000000000005000000000000000000000000030000000002105000000010d104000000000000100000000000010000000000009000000000a10600000000000060000000000003
  | 7, 8 => 0x21020000000000009000000000000900000000851040000000006104000000000000500000001011050000000000002000000000000300000000000050000000105104000000010110400000000000050000000000006000000000e1040000000002103000000008510600000000000040000000000006000000000000500000000411030000000002105000000010110600000000c11050000000000003000000010d104000000000000100000000000020000000000003000000000000200000000061030000000085100
  | 7, 9 => 0x90000000000004000000000000400000000401060000000000004000000000000300000000c9103000000010110400000000000010000000101103000000000000600000000c9106000000000210400000000000070000000000004000000000000500000000000030000000000001000000000000100000000c5106000000000210600000000851030000000000003000000008510600000000000090000000012103000000000000300000000000000000000109103000000000000600000000c91030000000000005
  | 7, 10 => 0x6000000000000600000000021050000000000005000000000000400000000411040000000000005000000000610500000000411040000000085101000000000610300000000811050000000000006000000000000200000000061040000000000004000000000000900000000021040000000006104000000000a104000000000000500000000000030000000000005000000010d10400000000c110400000000000040000000002106000000010d1040000000002106000000010d10400000001011050000000000005
  | 7, 11 => 0x400000000c910600000000c1103000000000a101000000000210600000000000000000000109103000000004010500000000000030000000006106000000000000000000000000040000000000009000000000000200000000000040000000000003000000008110300000000000060000000000006000000000210000000000c110600000000c51040000000000005000000000000100000000000000000000040104000000000000500000000000040000000000008000000004110300000000c51050000000000003
  | 7, 12 => 0x610600000000401030000000109103000000000000400000000c1106000000000000400000000c5104000000000000500000000000090000000000006000000000000400000000000040000000002102000000000000500000000000060000000000006000000000210300000000000040000000105106000000000210600000000000050000000105103000000000000600000000021030000000000008000000000000500000000c51060000000000006000000008110300000000021040000000000000
  | 7, 13 => 0xe1040000000000004000000000000400000000000040000000002106000000000000000000000000050000000000005000000000a103000000000e10500000000000060000000105104000000000000600000000000010000000000002000000000a104000000010d1040000000101103000000000a10400000000c1106000000000000000000000000040000000000003000000000000500000000c51030000000040102000000000000400000000851060000000012104000000000000400000000000010000000101106
  | 7, 14 => 0x90000000000008000000000000500000001091050000000000003000000008510300000000c11000000000041105000000010910500000000121030000000006105000000010110600000000401060000000000000000000000e105000000000e103000000000610500000000000000000000006104000000008510400000000000030000000081104000000010510500000001091050000000000005000000000000400000000c510600000000000060000000109103000000000000600000000021060000000109105
  | 7, 15 => 0xc51060000000000006000000000210100000000411050000000000004000000000210600000000000010000000000008000000000000300000000121030000000006103000000000000200000000000030000000000005000000000000500000000000030000000000006000000000610500000000000030000000101106000000000000200000000000040000000000004000000000000300000000000060000000109103000000000000400000000021000000000000003000000010110400000000000030000000000004
  | 7, 16 => 0x6102000000000000300000001051030000000012104000000000000500000000c51060000000006103000000000000900000000021030000000040106000000000000500000000021060000000012104000000000000800000000c5103000000000610300000000000060000000000004000000000000300000000c11030000000002104000000008510500000000c510400000000000030000000000006000000008110500000000c5104000000000000000000000411030000000040100000000000000600000000c1104
  | 7, 17 => 0x411050000000000009000000000000200000001051060000000109103000000000000100000000000040000000000004000000000000900000000000000000000000001000000000000200000000000010000000000006000000000e10400000000000050000000040103000000000000200000000c910600000000401060000000000009000000000000300000000000000000000000001000000000000600000000c91040000000040104000000004110300000000c9104000000010110300000000000050000000109103
  | 7, 18 => 0x900000000c9106000000000000600000000000060000000000002000000000000400000000000040000000006103000000000000300000000c91030000000000006000000000210300000000000000000000000009000000000000800000000000000000000000003000000000a10300000000000010000000006106000000000210400000000000080000000081106000000008510300000000000000000000006104000000000000300000000851040000000000004000000010d1040000000085104000000000e103
  | 7, 19 => 0x3000000000000600000000811010000000101106000000000000200000001051040000000000001000000010910300000000c5105000000000000300000000c91060000000081104000000010d1040000000000005000000000000100000000061000000000000007000000000000400000000000010000000105106000000000000300000000000040000000000000000000000000900000000000060000000000006000000000000300000000000020000000000005000000000a10300000000000060000000000006
  | 7, 20 => 0x12105000000000000300000000000050000000040101000000000000600000000000030000000000005000000000000400000000061030000000000002000000004110300000000061060000000000006000000000000600000000000020000000085105000000000610400000000000090000000000004000000000000600000000000030000000000000000000000000200000000021010000000000003000000000000500000000000030000000105106000000000610600000000c11060000000101103000000000a103
  | 7, 21 => 0x300000000c91000000000081102000000000e106000000000a10500000000121050000000002103000000000000600000000c510300000000000010000000002104000000004010500000000000030000000081103000000000000600000000021040000000000009000000000000200000000851050000000000005000000000000800000000000000000000000008000000010110400000000000010000000085104000000000000500000000000040000000000004000000000000000000000000060000000000002
  | 7, 22 => 0x50000000000008000000010510300000001011030000000041106000000000e103000000000210300000000c9104000000000000300000000000040000000000009000000000a10500000000000040000000000004000000000610600000000c1103000000010510600000000c51030000000000006000000000a10400000000000040000000000009000000000000500000000021040000000040104000000000000600000000000050000000000005000000000000200000000c110400000000000060000000040106
  | 7, 23 => 0x41104000000000000100000000000050000000006101000000010910500000000000010000000000009000000008510300000000061040000000000006000000000000600000000000060000000000006000000000e1050000000000003000000000e103000000010d104000000000000100000000c91060000000040103000000000000300000001051050000000000001000000008110600000000851030000000000001000000000000500000000c91030000000081106000000000000600000000000050000000040104
  | 7, 24 => 0x5000000008110400000000c110400000000000040000000000005000000000000300000000c1104000000000000600000000121030000000000008000000000000300000000811060000000000004000000010910500000000000030000000000005000000000000300000000000030000000000004000000000e104000000004110500000000000050000000000009000000010110400000000000030000000000003000000010110400000000000050000000081100000000000610500000000000050000000000003
  | 7, 25 => 0x600000001091030000000000008000000000000600000001051030000000006103000000000000600000000021030000000000003000000000a1060000000000004000000000000400000000811030000000002105000000010510400000000000010000000081106000000000210400000001091030000000000005000000000000200000000000060000000000005000000000000400000000c110300000000000030000000002104000000010d1040000000000005000000000000300000000000060000000000004
  | 7, 26 => 0x5000000000000600000000000020000000000009000000000e106000000000610300000000c1105000000004010300000001091030000000000006000000000210300000000000020000000000006000000004110200000000021050000000000006000000000000700000000c910600000000401030000000000005000000004010400000000000040000000006104000000000000900000000000030000000006102000000004110300000000401040000000000003000000000000300000000000030000000000000
  | 7, 27 => 0xc110500000000061060000000000006000000000000300000000c9103000000000210300000000000030000000000001000000000000600000000000040000000000000000000000000500000000000040000000000004
  | 8, 0 => 0x300000000000040000000000001000000000000300000000000060000000000004000000000000600000000000000000000000006000000000000200000000000030000000000005000000000000400000000000060000000000003000000000000300000000000050000000000005000000000000300000000000040000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_216 roots_216 6 s ws hint
  | 1 => checkCutEntry dom_208 roots_208 6 s ws hint
  | 2 => checkCutEntry dom_196 roots_196 6 s ws hint
  | 3 => checkCutEntry dom_230 roots_230 7 s ws hint
  | 4 => checkCutEntry dom_228 roots_228 7 s ws hint
  | 5 => checkCutEntry dom_224 roots_224 7 s ws hint
  | 6 => checkCutEntry dom_226 roots_226 7 s ws hint
  | 7 => checkCutEntry dom_220 roots_220 5 s ws hint
  | 8 => checkCutEntry dom_162 roots_162 4 s ws hint
  | 9 => checkCutEntry dom_223 roots_223 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_208 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_196 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_220 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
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
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_16 : ∀ i, 16 ≤ i → i < 32 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_32 : ∀ i, 32 ≤ i → i < 39 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 39 → (Z 4) i = true := (range_split z_4_0 (range_split z_4_16 z_4_32))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 32 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_32 : ∀ i, 32 ≤ i → i < 48 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_48 : ∀ i, 48 ≤ i → i < 64 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_64 : ∀ i, 64 ≤ i → i < 80 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_80 : ∀ i, 80 ≤ i → i < 96 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_96 : ∀ i, 96 ≤ i → i < 112 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_112 : ∀ i, 112 ≤ i → i < 128 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_128 : ∀ i, 128 ≤ i → i < 144 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_144 : ∀ i, 144 ≤ i → i < 160 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_160 : ∀ i, 160 ≤ i → i < 176 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_176 : ∀ i, 176 ≤ i → i < 192 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_192 : ∀ i, 192 ≤ i → i < 208 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_208 : ∀ i, 208 ≤ i → i < 221 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 13 208 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 221 → (Z 5) i = true := (range_split (range_split (range_split z_5_0 (range_split z_5_16 z_5_32)) (range_split (range_split z_5_48 z_5_64) (range_split z_5_80 z_5_96))) (range_split (range_split z_5_112 (range_split z_5_128 z_5_144)) (range_split (range_split z_5_160 z_5_176) (range_split z_5_192 z_5_208))))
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
private theorem z_6_112 : ∀ i, 112 ≤ i → i < 128 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_128 : ∀ i, 128 ≤ i → i < 144 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_144 : ∀ i, 144 ≤ i → i < 160 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_160 : ∀ i, 160 ≤ i → i < 176 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_176 : ∀ i, 176 ≤ i → i < 192 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_192 : ∀ i, 192 ≤ i → i < 208 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_208 : ∀ i, 208 ≤ i → i < 224 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_224 : ∀ i, 224 ≤ i → i < 240 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_240 : ∀ i, 240 ≤ i → i < 256 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_256 : ∀ i, 256 ≤ i → i < 272 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_272 : ∀ i, 272 ≤ i → i < 288 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_288 : ∀ i, 288 ≤ i → i < 304 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_304 : ∀ i, 304 ≤ i → i < 320 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_320 : ∀ i, 320 ≤ i → i < 336 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_336 : ∀ i, 336 ≤ i → i < 352 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_352 : ∀ i, 352 ≤ i → i < 368 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_368 : ∀ i, 368 ≤ i → i < 384 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_384 : ∀ i, 384 ≤ i → i < 400 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_400 : ∀ i, 400 ≤ i → i < 416 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_416 : ∀ i, 416 ≤ i → i < 432 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_432 : ∀ i, 432 ≤ i → i < 448 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_448 : ∀ i, 448 ≤ i → i < 464 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_464 : ∀ i, 464 ≤ i → i < 480 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_480 : ∀ i, 480 ≤ i → i < 496 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_496 : ∀ i, 496 ≤ i → i < 512 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_512 : ∀ i, 512 ≤ i → i < 528 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 528 → (Z 6) i = true := (range_split (range_split (range_split (range_split (range_split z_6_0 z_6_16) (range_split z_6_32 z_6_48)) (range_split (range_split z_6_64 z_6_80) (range_split z_6_96 z_6_112))) (range_split (range_split (range_split z_6_128 z_6_144) (range_split z_6_160 z_6_176)) (range_split (range_split z_6_192 z_6_208) (range_split z_6_224 z_6_240)))) (range_split (range_split (range_split (range_split z_6_256 z_6_272) (range_split z_6_288 z_6_304)) (range_split (range_split z_6_320 z_6_336) (range_split z_6_352 z_6_368))) (range_split (range_split (range_split z_6_384 z_6_400) (range_split z_6_416 z_6_432)) (range_split (range_split z_6_448 z_6_464) (range_split z_6_480 (range_split z_6_496 z_6_512))))))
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
private theorem z_7_128 : ∀ i, 128 ≤ i → i < 144 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_144 : ∀ i, 144 ≤ i → i < 160 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_160 : ∀ i, 160 ≤ i → i < 176 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_176 : ∀ i, 176 ≤ i → i < 192 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_192 : ∀ i, 192 ≤ i → i < 208 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_208 : ∀ i, 208 ≤ i → i < 224 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_224 : ∀ i, 224 ≤ i → i < 240 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_240 : ∀ i, 240 ≤ i → i < 256 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_256 : ∀ i, 256 ≤ i → i < 272 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_272 : ∀ i, 272 ≤ i → i < 285 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 13 272 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 285 → (Z 7) i = true := (range_split (range_split (range_split (range_split z_7_0 z_7_16) (range_split z_7_32 z_7_48)) (range_split (range_split z_7_64 z_7_80) (range_split z_7_96 (range_split z_7_112 z_7_128)))) (range_split (range_split (range_split z_7_144 z_7_160) (range_split z_7_176 z_7_192)) (range_split (range_split z_7_208 z_7_224) (range_split z_7_240 (range_split z_7_256 z_7_272)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 24 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 24 → (Z 8) i = true := (range_split z_8_0 z_8_16)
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77776__k10_aux
theorem PEqualNP.Outside.V_meta_77776__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820324567720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77776__k10_aux.upper, PEqualNP.Outside.V_meta_77776__k10_aux.lower⟩
