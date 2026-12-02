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

namespace PEqualNP.Outside.V_meta_128358__k10_aux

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

def frcN {α : Sort _} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def g1b (d m x : Nat) (rs : List Nat) (a b : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let y := rs.getD b 0
    if andD d x y == m then (a <<< 2) ||| (b <<< 6)
    else if orD d x y == m then 1 ||| (a <<< 2) ||| (b <<< 6)
    else g1b d m x rs a (b + 1) f
def g1a (d m : Nat) (rs : List Nat) (n a : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let x := rs.getD a 0
    if negD d x == m then 2 ||| (a <<< 2)
    else
      let r := g1b d m x rs a 0 n
      if r != 1023 then r else g1a d m rs n (a + 1) f
def tgts (d : Nat) (rs : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | w :: ws, acc =>
    let m := w &&& d
    if m == 0 || m == d || rs.any (fun r => r &&& d == m) || acc.contains m then tgts d rs ws acc
    else tgts d rs ws (m :: acc)
def stepS (d : Nat) (par : List Nat) (c : Nat) : List Nat :=
  let a := par.getD ((c >>> 1) &&& 15) 0
  let b := par.getD ((c >>> 5) &&& 15) 0
  let op := (c >>> 9) &&& 3
  let w := if op == 2 then negD d a else if op == 1 then orD d a b else andD d a b
  w :: ((if (c >>> 11) &&& 1 == 1 then [a] else []) ++ (if (c >>> 12) &&& 1 == 1 then [b] else []) ++ (par.erase a).erase b)
def mkH (j d : Nat) (rs ws : List Nat) : Nat :=
  let ts := tgts d rs ws []
  let cs := ts.map (fun m => g1a d m rs rs.length 0 rs.length)
  if ts.length > 4 || cs.contains 1023 then 255
  else j ||| (ts.length <<< 8) ||| (cs.foldr (fun c acc => c ||| (acc <<< 10)) 0 <<< 12)

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x80008000800080008000800080008000800080008000800080008000800080
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0x3f803f80008000803f803f80008000803f803f80008000803f803f8000800080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x555500005555
def goal_30 : Nat := 0x3f003f00000000003f003f00000000003f003f00000000003f003f0000000000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111000011110000111100001111
def goal_60 : Nat := 0xf000f0000000000ff00ff00000000000f000f0000000000ff00ff0000000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333000033330000333300003333
def goal_61 : Nat := 0xafa0afa0aaa0aaa0ff00ff0000000000afa0afa0aaa0aaa0ff00ff0000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xaaa0aaa0aaa0aaa00080008000800080aaa0aaa0aaa0aaa00080008000800080
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xafa0afa0aaa0aaa03f803f8000800080afa0afa0aaa0aaa03f803f8000800080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S15_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (15, 7)]
def S15_r1sG : List Nat := [3, 5, 6, 15]
def S15_r2sG : List Nat := [7, 7, 7, 7]
def S15_mpG : Nat := 0xf
def S15_pool6G : List Nat := []
def S15_xsM : List Nat := roots_15.map (· &&& dom_15)
def S15_goalM : Nat := goal_15 &&& dom_15
def S15_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1
  | _, _, _ => 0
def S15_stateW : Nat → Nat
  | 3 => 8
  | _ => 0
def S15_GT : Nat → Nat
  | _ => 0
def S15_GB : Nat → Nat
  | 3 => 1
  | _ => 0
def S15_symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
def S15_ori (zs : List Nat) : List Nat := pickMin 0 zs S15_symsG zs (hk 0 zs)
def S15_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S15_symsG.getD (k - 1) []))
def S15_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S15_stateB s (j / 1024) (j / 64 % 16)) (S15_stateW s) (j % 64)
    if c &&& 1 == 1 then S15_symA ((c >>> 1) &&& 31) S15_xsM else S15_symA ((c >>> 1) &&& 31) (stepS dom_15 (frcN (c >>> (6 + S15_GB s)) (S15_SF f (s + 1))) (fld (S15_GT s) 12 ((c >>> 6) &&& ((1 <<< S15_GB s) - 1)) <<< 1))
def S15_S (s j : Nat) : List Nat := frcN j (S15_SF 6 s)
def S15_SS (s j : Nat) : List Nat := S15_S s j
def S15_SD (s j : Nat) : List (Nat × Nat × Nat) := (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w))
theorem S15_SD_eq (s j : Nat) : S15_SD s j = (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl

def S15_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S15_S s i))
def S15_NS : Nat → Nat
  | 3 => 1
  | _ => 0
def S15_SP : Nat → Nat → Nat
  | 3, 0 => 0x57e3d3b0
  | _, _ => 0
def S15_spAt (s q : Nat) : Nat := fld (S15_SP s (q / 64)) 32 (q % 64)
def S15_idxH (s h : Nat) : Nat := let q := bsr (S15_spAt s) h 2 0 (S15_NS s); bsr (S15_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S15_NN s))
def S15_idx (s : Nat) (zs : List Nat) : Nat := S15_idxH s (hk 0 zs)
def S15_CN : Nat → Nat
  | _ => 0
def S15_CH : Nat → Nat → Nat
  | _, _ => 0
def S15_CV : Nat → Nat → Nat
  | _, _ => 0
def S15_CB : Nat → Nat
  | _ => 0
def S15_CW : Nat → Nat
  | _ => 0
def S15_chAt (s i : Nat) : Nat := fld (S15_CH s (i / 64)) (S15_CB s) (i % 64)
def S15_cvAt (s i : Nat) : Nat := let c := fld (S15_CV s (i / 64)) (S15_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S15_cidxH (s h : Nat) : Nat := bsr (S15_chAt s) (h >>> (32 - S15_CB s)) 1 0 (S15_CN s)
def S15_cidx (s : Nat) (zs : List Nat) : Nat := S15_cidxH s (hk 0 zs)
def S15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S15_armL : List (Nat × Nat × List Nat) := []
def S15_cutK (s : Nat) (ws : List Nat) : Bool := S15_armL.any (fun a => S15_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S15_cidxH s h
  !(foundH S15_SS S15_NN S15_htAt S15_idxH s h ws) && ((List.range 3).any (fun k => S15_chAt s (i - k) == h >>> (32 - S15_CB s) && S15_checkCutByIdx s ws (S15_cvAt s (i - k))) || S15_cutK s ws)

def S15_cutHit (s : Nat) (ws : List Nat) : Bool := S15_cutHitH s (hk 0 ws) ws

theorem S15_ccb_sound {u ys hint} (hc : S15_checkCutByIdx u ys hint = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S15_cutHitH_sound {u ys} (h : S15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S15_ccb_sound hj.2
  · unfold S15_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S15_ccb_sound hj
theorem S15_cutHit_sound {u ys} (h : S15_cutHit u ys = true) : ¬ RunD dom_15 S15_goalM u ys := S15_cutHitH_sound h

theorem S15_symsG_ok : S15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms S15_goalM == S15_goalM)) = true := by decide +kernel
theorem S15_ori_ok {u ys} (h : RunD dom_15 S15_goalM u ys) : RunD dom_15 S15_goalM u (S15_ori ys) :=
  pickMin_runD 0 ys h S15_symsG ys (hk 0 ys) S15_symsG_ok h

def S15_Z (s : Nat) := bar dom_15 S15_goalM S15_pairsG S15_r1sG S15_r2sG S15_mpG S15_SD S15_SS S15_NN S15_htAt S15_idxH S15_ori 0 S15_pool6G S15_cutHitH s
private theorem S15_z0 : ∀ i, 0 ≤ i → i < 0 → S15_Z 0 i = true := by omega
private theorem S15_z1 : ∀ i, 0 ≤ i → i < 0 → S15_Z 1 i = true := by omega
private theorem S15_z2 : ∀ i, 0 ≤ i → i < 0 → S15_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z3 : ∀ i, 0 ≤ i → i < 1 → S15_Z 3 i = true := span_ok (by decide +kernel : span (S15_Z 3) 1 0 = true)
theorem S15_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S15_NN s, S15_Z s i = true := by
  interval_cases s
  · exact fun i hi => S15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z3 i (Nat.zero_le i) hi
def S15_RootG (s : Nat) : Bool :=
  scr dom_15 S15_goalM s S15_pool6G S15_xsM || S15_cutHit s (S15_ori S15_xsM) || found S15_SS S15_NN S15_idx s (S15_ori S15_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S15_rootChecked : span S15_RootG 1 3 = true := by decide +kernel

theorem S15_proper_failG : ∀ zs ∈ S15_xsM.sublists, zs ≠ S15_xsM → unorientedCov S15_pairsG zs = false := by decide +kernel

theorem S15_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_15 S15_goalM s S15_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S15_rootChecked s hmin (by omega)
  unfold S15_RootG at hr
  rw [scr_no S15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S15_cutHit_sound hcut (S15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S15_SD_eq (by decide +kernel) S15_ori_ok S15_cutHitH_sound S15_checked s hs _ hf.1 (Run.perm hf.2 (S15_ori_ok h))

theorem S15_noCircuit : Lower dom_15 roots_15 goal_15 4 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 4 := S15_noCircuit

def S31_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (8, 40), (9, 41), (10, 42), (11, 43), (12, 44), (13, 45), (15, 7), (32, 40), (33, 41), (34, 42), (35, 39), (35, 43), (36, 44), (37, 39), (37, 45), (38, 39), (46, 44), (46, 42), (47, 45), (47, 43), (47, 39)]
def S31_r1sG : List Nat := [3, 5, 6, 8, 9, 10, 11, 12, 13, 15, 32, 33, 34, 35, 35, 36, 37, 37, 38, 46, 46, 47, 47, 47]
def S31_r2sG : List Nat := [7, 7, 7, 40, 41, 42, 43, 44, 45, 7, 40, 41, 42, 39, 43, 44, 39, 45, 39, 44, 42, 45, 43, 39]
def S31_mpG : Nat := 0xffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 10
  | 6 => 1
  | _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc24
  | 4, 0, 0 => 0xc41100487210852205221883140
  | 5, 0, 0 => 0xc0018410080258f04
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 3 => 7
  | 4 => 10
  | 5 => 7
  | 6 => 4
  | _ => 0
def S31_GT : Nat → Nat
  | 3 => 0x30010
  | 4 => 0x530432410233222200032021020
  | 5 => 0x930810443421244233211200021
  | _ => 0
def S31_GB : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 4
  | 6 => 1
  | _ => 0
def S31_symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
def S31_ori (zs : List Nat) : List Nat := pickMin 0 zs S31_symsG zs (hk 0 zs)
def S31_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S31_symsG.getD (k - 1) []))
def S31_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S31_stateB s (j / 1024) (j / 64 % 16)) (S31_stateW s) (j % 64)
    if c &&& 1 == 1 then S31_symA ((c >>> 1) &&& 1) S31_xsM else S31_symA ((c >>> 1) &&& 1) (stepS dom_31 (frcN (c >>> (2 + S31_GB s)) (S31_SF f (s + 1))) (fld (S31_GT s) 12 ((c >>> 2) &&& ((1 <<< S31_GB s) - 1)) <<< 1))
def S31_S (s j : Nat) : List Nat := frcN j (S31_SF 9 s)
def S31_SS (s j : Nat) : List Nat := S31_S s j
def S31_SD (s j : Nat) : List (Nat × Nat × Nat) := (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w))
theorem S31_SD_eq (s j : Nat) : S31_SD s j = (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl

def S31_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S31_S s i))
def S31_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S31_SP : Nat → Nat → Nat
  | 3, 0 => 0x26930c64
  | 4, 0 => 0xf55fc9a
  | 5, 0 => 0x58fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def S31_spAt (s q : Nat) : Nat := fld (S31_SP s (q / 64)) 32 (q % 64)
def S31_idxH (s h : Nat) : Nat := let q := bsr (S31_spAt s) h 5 0 (S31_NS s); bsr (S31_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S31_NN s))
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | _, _ => 0
def S31_CB : Nat → Nat
  | _ => 0
def S31_CW : Nat → Nat
  | _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) (S31_CB s) (i % 64)
def S31_cvAt (s i : Nat) : Nat := let c := fld (S31_CV s (i / 64)) (S31_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) (h >>> (32 - S31_CB s)) 1 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 4 s ws hint
  | _ => false
def S31_armL : List (Nat × Nat × List Nat) := [(0, dom_15, roots_15)]
def S31_cutK (s : Nat) (ws : List Nat) : Bool := S31_armL.any (fun a => S31_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S31_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S31_cidxH s h
  !(foundH S31_SS S31_NN S31_htAt S31_idxH s h ws) && ((List.range 3).any (fun k => S31_chAt s (i - k) == h >>> (32 - S31_CB s) && S31_checkCutByIdx s ws (S31_cvAt s (i - k))) || S31_cutK s ws)

def S31_cutHit (s : Nat) (ws : List Nat) : Bool := S31_cutHitH s (hk 0 ws) ws

theorem S31_ccb_sound {u ys hint} (hc : S31_checkCutByIdx u ys hint = true) : ¬ RunD dom_31 S31_goalM u ys := by
  unfold S31_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem S31_cutHitH_sound {u ys} (h : S31_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 S31_goalM u ys := by
  unfold S31_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S31_ccb_sound hj.2
  · unfold S31_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S31_ccb_sound hj
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

theorem S31_symsG_ok : S31_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms S31_goalM == S31_goalM)) = true := by decide +kernel
theorem S31_ori_ok {u ys} (h : RunD dom_31 S31_goalM u ys) : RunD dom_31 S31_goalM u (S31_ori ys) :=
  pickMin_runD 0 ys h S31_symsG ys (hk 0 ys) S31_symsG_ok h

def S31_Z (s : Nat) := bar dom_31 S31_goalM S31_pairsG S31_r1sG S31_r2sG S31_mpG S31_SD S31_SS S31_NN S31_htAt S31_idxH S31_ori 0 S31_pool6G S31_cutHitH s
private theorem S31_z0 : ∀ i, 0 ≤ i → i < 0 → S31_Z 0 i = true := by omega
private theorem S31_z1 : ∀ i, 0 ≤ i → i < 0 → S31_Z 1 i = true := by omega
private theorem S31_z2 : ∀ i, 0 ≤ i → i < 0 → S31_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 2 → S31_Z 3 i = true := span_ok (by decide +kernel : span (S31_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 11 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 10 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 10 0 = true)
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

def S30_pairsG : List (Nat × Nat) := [(8, 40), (10, 42), (12, 44), (32, 40), (34, 42), (36, 44), (46, 44), (46, 42)]
def S30_r1sG : List Nat := [8, 10, 12, 32, 34, 36, 46, 46]
def S30_r2sG : List Nat := [40, 42, 44, 40, 42, 44, 44, 42]
def S30_mpG : Nat := 0xff
def S30_pool6G : List Nat := []
def S30_xsM : List Nat := roots_30.map (· &&& dom_30)
def S30_goalM : Nat := goal_30 &&& dom_30
def S30_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def S30_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1
  | _, _, _ => 0
def S30_stateW : Nat → Nat
  | 3 => 5
  | _ => 0
def S30_GT : Nat → Nat
  | _ => 0
def S30_GB : Nat → Nat
  | 3 => 1
  | _ => 0
def S30_symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def S30_ori (zs : List Nat) : List Nat := pickMin 0 zs S30_symsG zs (hk 0 zs)
def S30_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S30_symsG.getD (k - 1) []))
def S30_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S30_stateB s (j / 1024) (j / 64 % 16)) (S30_stateW s) (j % 64)
    if c &&& 1 == 1 then S30_symA ((c >>> 1) &&& 3) S30_xsM else S30_symA ((c >>> 1) &&& 3) (stepS dom_30 (frcN (c >>> (3 + S30_GB s)) (S30_SF f (s + 1))) (fld (S30_GT s) 12 ((c >>> 3) &&& ((1 <<< S30_GB s) - 1)) <<< 1))
def S30_S (s j : Nat) : List Nat := frcN j (S30_SF 6 s)
def S30_SS (s j : Nat) : List Nat := S30_S s j
def S30_SD (s j : Nat) : List (Nat × Nat × Nat) := (S30_SS s j).map (fun w => (w, projBit S30_r1sG w, projBit S30_r2sG w))
theorem S30_SD_eq (s j : Nat) : S30_SD s j = (S30_SS s j).map (fun w => (w, projBit S30_r1sG w, projBit S30_r2sG w)) := rfl

def S30_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S30_S s i))
def S30_NS : Nat → Nat
  | 3 => 1
  | _ => 0
def S30_SP : Nat → Nat → Nat
  | 3, 0 => 0xc59b7b69
  | _, _ => 0
def S30_spAt (s q : Nat) : Nat := fld (S30_SP s (q / 64)) 32 (q % 64)
def S30_idxH (s h : Nat) : Nat := let q := bsr (S30_spAt s) h 2 0 (S30_NS s); bsr (S30_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S30_NN s))
def S30_idx (s : Nat) (zs : List Nat) : Nat := S30_idxH s (hk 0 zs)
def S30_CN : Nat → Nat
  | _ => 0
def S30_CH : Nat → Nat → Nat
  | _, _ => 0
def S30_CV : Nat → Nat → Nat
  | _, _ => 0
def S30_CB : Nat → Nat
  | _ => 0
def S30_CW : Nat → Nat
  | _ => 0
def S30_chAt (s i : Nat) : Nat := fld (S30_CH s (i / 64)) (S30_CB s) (i % 64)
def S30_cvAt (s i : Nat) : Nat := let c := fld (S30_CV s (i / 64)) (S30_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S30_cidxH (s h : Nat) : Nat := bsr (S30_chAt s) (h >>> (32 - S30_CB s)) 1 0 (S30_CN s)
def S30_cidx (s : Nat) (zs : List Nat) : Nat := S30_cidxH s (hk 0 zs)
def S30_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S30_armL : List (Nat × Nat × List Nat) := []
def S30_cutK (s : Nat) (ws : List Nat) : Bool := S30_armL.any (fun a => S30_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S30_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S30_cidxH s h
  !(foundH S30_SS S30_NN S30_htAt S30_idxH s h ws) && ((List.range 3).any (fun k => S30_chAt s (i - k) == h >>> (32 - S30_CB s) && S30_checkCutByIdx s ws (S30_cvAt s (i - k))) || S30_cutK s ws)

def S30_cutHit (s : Nat) (ws : List Nat) : Bool := S30_cutHitH s (hk 0 ws) ws

theorem S30_ccb_sound {u ys hint} (hc : S30_checkCutByIdx u ys hint = true) : ¬ RunD dom_30 S30_goalM u ys := by
  unfold S30_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S30_cutHitH_sound {u ys} (h : S30_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 S30_goalM u ys := by
  unfold S30_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S30_ccb_sound hj.2
  · unfold S30_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S30_ccb_sound hj
theorem S30_cutHit_sound {u ys} (h : S30_cutHit u ys = true) : ¬ RunD dom_30 S30_goalM u ys := S30_cutHitH_sound h

theorem S30_symsG_ok : S30_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms S30_goalM == S30_goalM)) = true := by decide +kernel
theorem S30_ori_ok {u ys} (h : RunD dom_30 S30_goalM u ys) : RunD dom_30 S30_goalM u (S30_ori ys) :=
  pickMin_runD 0 ys h S30_symsG ys (hk 0 ys) S30_symsG_ok h

def S30_Z (s : Nat) := bar dom_30 S30_goalM S30_pairsG S30_r1sG S30_r2sG S30_mpG S30_SD S30_SS S30_NN S30_htAt S30_idxH S30_ori 0 S30_pool6G S30_cutHitH s
private theorem S30_z0 : ∀ i, 0 ≤ i → i < 0 → S30_Z 0 i = true := by omega
private theorem S30_z1 : ∀ i, 0 ≤ i → i < 0 → S30_Z 1 i = true := by omega
private theorem S30_z2 : ∀ i, 0 ≤ i → i < 0 → S30_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S30_z3 : ∀ i, 0 ≤ i → i < 1 → S30_Z 3 i = true := span_ok (by decide +kernel : span (S30_Z 3) 1 0 = true)
theorem S30_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S30_NN s, S30_Z s i = true := by
  interval_cases s
  · exact fun i hi => S30_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S30_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S30_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S30_z3 i (Nat.zero_le i) hi
def S30_RootG (s : Nat) : Bool :=
  scr dom_30 S30_goalM s S30_pool6G S30_xsM || S30_cutHit s (S30_ori S30_xsM) || found S30_SS S30_NN S30_idx s (S30_ori S30_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S30_rootChecked : span S30_RootG 1 3 = true := by decide +kernel

theorem S30_proper_failG : ∀ zs ∈ S30_xsM.sublists, zs ≠ S30_xsM → unorientedCov S30_pairsG zs = false := by decide +kernel

theorem S30_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_30 S30_goalM s S30_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S30_rootChecked s hmin (by omega)
  unfold S30_RootG at hr
  rw [scr_no S30_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S30_cutHit_sound hcut (S30_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S30_SD_eq (by decide +kernel) S30_ori_ok S30_cutHitH_sound S30_checked s hs _ hf.1 (Run.perm hf.2 (S30_ori_ok h))

theorem S30_noCircuit : Lower dom_30 roots_30 goal_30 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S30_xsM ∧ ws.Perm zs := by
    refine ⟨S30_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S30_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S30_xsM
  · subst heq; exact S30_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S30_pairsG (by decide +kernel) hrun'
    have hbad := S30_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_30 : Lower dom_30 roots_30 goal_30 4 := S30_noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_60 : Lower dom_60 roots_60 goal_60 4 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

def S61_pairsG : List (Nat × Nat) := [(5, 69), (8, 40), (9, 41), (9, 73), (12, 44), (13, 45), (13, 77), (32, 40), (33, 41), (36, 44), (37, 45), (37, 101), (65, 69), (65, 73), (68, 69), (72, 73), (72, 104), (76, 77), (96, 104), (97, 101), (97, 105), (100, 101), (108, 109), (108, 104), (108, 44)]
def S61_r1sG : List Nat := [5, 8, 9, 9, 12, 13, 13, 32, 33, 36, 37, 37, 65, 65, 68, 72, 72, 76, 96, 97, 97, 100, 108, 108, 108]
def S61_r2sG : List Nat := [69, 40, 41, 73, 44, 45, 77, 40, 41, 44, 45, 101, 69, 73, 69, 73, 104, 77, 104, 101, 105, 101, 109, 104, 44]
def S61_mpG : Nat := 0x1ffffff
def S61_pool6G : List Nat := []
def S61_xsM : List Nat := roots_61.map (· &&& dom_61)
def S61_goalM : Nat := goal_61 &&& dom_61
def S61_NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 1
  | _ => 0
def S61_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18
  | 5, 0, 0 => 0x405441c60800c
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S61_stateW : Nat → Nat
  | 4 => 7
  | 5 => 6
  | 6 => 4
  | _ => 0
def S61_GT : Nat → Nat
  | 4 => 0x21
  | 5 => 0x841840432244233222211200
  | _ => 0
def S61_GB : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 0
def S61_symsG : List (List (Nat × Nat)) := []
def S61_ori (zs : List Nat) : List Nat := pickMin 0 zs S61_symsG zs (hk 0 zs)
def S61_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S61_symsG.getD (k - 1) []))
def S61_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S61_stateB s (j / 1024) (j / 64 % 16)) (S61_stateW s) (j % 64)
    if c &&& 1 == 1 then S61_symA ((c >>> 1) &&& 1) S61_xsM else S61_symA ((c >>> 1) &&& 1) (stepS dom_61 (frcN (c >>> (2 + S61_GB s)) (S61_SF f (s + 1))) (fld (S61_GT s) 12 ((c >>> 2) &&& ((1 <<< S61_GB s) - 1)) <<< 1))
def S61_S (s j : Nat) : List Nat := frcN j (S61_SF 9 s)
def S61_SS (s j : Nat) : List Nat := S61_S s j
def S61_SD (s j : Nat) : List (Nat × Nat × Nat) := (S61_SS s j).map (fun w => (w, projBit S61_r1sG w, projBit S61_r2sG w))
theorem S61_SD_eq (s j : Nat) : S61_SD s j = (S61_SS s j).map (fun w => (w, projBit S61_r1sG w, projBit S61_r2sG w)) := rfl

def S61_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S61_S s i))
def S61_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S61_SP : Nat → Nat → Nat
  | 4, 0 => 0x138744f8
  | 5, 0 => 0x25001bc8
  | 6, 0 => 0xce061594
  | _, _ => 0
def S61_spAt (s q : Nat) : Nat := fld (S61_SP s (q / 64)) 32 (q % 64)
def S61_idxH (s h : Nat) : Nat := let q := bsr (S61_spAt s) h 5 0 (S61_NS s); bsr (S61_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S61_NN s))
def S61_idx (s : Nat) (zs : List Nat) : Nat := S61_idxH s (hk 0 zs)
def S61_CN : Nat → Nat
  | _ => 0
def S61_CH : Nat → Nat → Nat
  | _, _ => 0
def S61_CV : Nat → Nat → Nat
  | _, _ => 0
def S61_CB : Nat → Nat
  | _ => 0
def S61_CW : Nat → Nat
  | _ => 0
def S61_chAt (s i : Nat) : Nat := fld (S61_CH s (i / 64)) (S61_CB s) (i % 64)
def S61_cvAt (s i : Nat) : Nat := let c := fld (S61_CV s (i / 64)) (S61_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S61_cidxH (s h : Nat) : Nat := bsr (S61_chAt s) (h >>> (32 - S61_CB s)) 1 0 (S61_CN s)
def S61_cidx (s : Nat) (zs : List Nat) : Nat := S61_cidxH s (hk 0 zs)
def S61_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 4 s ws hint
  | _ => false
def S61_armL : List (Nat × Nat × List Nat) := [(0, dom_60, roots_60)]
def S61_cutK (s : Nat) (ws : List Nat) : Bool := S61_armL.any (fun a => S61_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S61_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S61_cidxH s h
  !(foundH S61_SS S61_NN S61_htAt S61_idxH s h ws) && ((List.range 3).any (fun k => S61_chAt s (i - k) == h >>> (32 - S61_CB s) && S61_checkCutByIdx s ws (S61_cvAt s (i - k))) || S61_cutK s ws)

def S61_cutHit (s : Nat) (ws : List Nat) : Bool := S61_cutHitH s (hk 0 ws) ws

theorem S61_ccb_sound {u ys hint} (hc : S61_checkCutByIdx u ys hint = true) : ¬ RunD dom_61 S61_goalM u ys := by
  unfold S61_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem S61_cutHitH_sound {u ys} (h : S61_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 S61_goalM u ys := by
  unfold S61_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S61_ccb_sound hj.2
  · unfold S61_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S61_ccb_sound hj
theorem S61_cutHit_sound {u ys} (h : S61_cutHit u ys = true) : ¬ RunD dom_61 S61_goalM u ys := S61_cutHitH_sound h

theorem S61_symsG_ok : S61_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms S61_goalM == S61_goalM)) = true := by decide +kernel
theorem S61_ori_ok {u ys} (h : RunD dom_61 S61_goalM u ys) : RunD dom_61 S61_goalM u (S61_ori ys) :=
  pickMin_runD 0 ys h S61_symsG ys (hk 0 ys) S61_symsG_ok h

def S61_Z (s : Nat) := bar dom_61 S61_goalM S61_pairsG S61_r1sG S61_r2sG S61_mpG S61_SD S61_SS S61_NN S61_htAt S61_idxH S61_ori 0 S61_pool6G S61_cutHitH s
private theorem S61_z0 : ∀ i, 0 ≤ i → i < 0 → S61_Z 0 i = true := by omega
private theorem S61_z1 : ∀ i, 0 ≤ i → i < 0 → S61_Z 1 i = true := by omega
private theorem S61_z2 : ∀ i, 0 ≤ i → i < 0 → S61_Z 2 i = true := by omega
private theorem S61_z3 : ∀ i, 0 ≤ i → i < 0 → S61_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z4 : ∀ i, 0 ≤ i → i < 1 → S61_Z 4 i = true := span_ok (by decide +kernel : span (S61_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S61_z5 : ∀ i, 0 ≤ i → i < 9 → S61_Z 5 i = true := span_ok (by decide +kernel : span (S61_Z 5) 9 0 = true)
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

def S47_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 69), (6, 7), (9, 73), (11, 75), (13, 77), (15, 7), (15, 79), (65, 69), (65, 73), (67, 71), (67, 75), (68, 69), (70, 71), (72, 73), (74, 75), (76, 77), (78, 79)]
def S47_r1sG : List Nat := [3, 5, 5, 6, 9, 11, 13, 15, 15, 65, 65, 67, 67, 68, 70, 72, 74, 76, 78]
def S47_r2sG : List Nat := [7, 7, 69, 7, 73, 75, 77, 7, 79, 69, 73, 71, 75, 69, 71, 73, 75, 77, 79]
def S47_mpG : Nat := 0x7ffff
def S47_pool6G : List Nat := []
def S47_xsM : List Nat := roots_47.map (· &&& dom_47)
def S47_goalM : Nat := goal_47 &&& dom_47
def S47_NN : Nat → Nat
  | 5 => 1
  | _ => 0
def S47_stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1
  | _, _, _ => 0
def S47_stateW : Nat → Nat
  | 5 => 4
  | _ => 0
def S47_GT : Nat → Nat
  | _ => 0
def S47_GB : Nat → Nat
  | 5 => 1
  | _ => 0
def S47_symsG : List (List (Nat × Nat)) := []
def S47_ori (zs : List Nat) : List Nat := pickMin 0 zs S47_symsG zs (hk 0 zs)
def S47_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S47_symsG.getD (k - 1) []))
def S47_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S47_stateB s (j / 1024) (j / 64 % 16)) (S47_stateW s) (j % 64)
    if c &&& 1 == 1 then S47_symA ((c >>> 1) &&& 1) S47_xsM else S47_symA ((c >>> 1) &&& 1) (stepS dom_47 (frcN (c >>> (2 + S47_GB s)) (S47_SF f (s + 1))) (fld (S47_GT s) 12 ((c >>> 2) &&& ((1 <<< S47_GB s) - 1)) <<< 1))
def S47_S (s j : Nat) : List Nat := frcN j (S47_SF 8 s)
def S47_SS (s j : Nat) : List Nat := S47_S s j
def S47_SD (s j : Nat) : List (Nat × Nat × Nat) := (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w))
theorem S47_SD_eq (s j : Nat) : S47_SD s j = (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w)) := rfl

def S47_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S47_S s i))
def S47_NS : Nat → Nat
  | 5 => 1
  | _ => 0
def S47_SP : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def S47_spAt (s q : Nat) : Nat := fld (S47_SP s (q / 64)) 32 (q % 64)
def S47_idxH (s h : Nat) : Nat := let q := bsr (S47_spAt s) h 2 0 (S47_NS s); bsr (S47_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S47_NN s))
def S47_idx (s : Nat) (zs : List Nat) : Nat := S47_idxH s (hk 0 zs)
def S47_CN : Nat → Nat
  | _ => 0
def S47_CH : Nat → Nat → Nat
  | _, _ => 0
def S47_CV : Nat → Nat → Nat
  | _, _ => 0
def S47_CB : Nat → Nat
  | _ => 0
def S47_CW : Nat → Nat
  | _ => 0
def S47_chAt (s i : Nat) : Nat := fld (S47_CH s (i / 64)) (S47_CB s) (i % 64)
def S47_cvAt (s i : Nat) : Nat := let c := fld (S47_CV s (i / 64)) (S47_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S47_cidxH (s h : Nat) : Nat := bsr (S47_chAt s) (h >>> (32 - S47_CB s)) 1 0 (S47_CN s)
def S47_cidx (s : Nat) (zs : List Nat) : Nat := S47_cidxH s (hk 0 zs)
def S47_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 4 s ws hint
  | _ => false
def S47_armL : List (Nat × Nat × List Nat) := [(0, dom_15, roots_15)]
def S47_cutK (s : Nat) (ws : List Nat) : Bool := S47_armL.any (fun a => S47_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S47_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S47_cidxH s h
  !(foundH S47_SS S47_NN S47_htAt S47_idxH s h ws) && ((List.range 3).any (fun k => S47_chAt s (i - k) == h >>> (32 - S47_CB s) && S47_checkCutByIdx s ws (S47_cvAt s (i - k))) || S47_cutK s ws)

def S47_cutHit (s : Nat) (ws : List Nat) : Bool := S47_cutHitH s (hk 0 ws) ws

theorem S47_ccb_sound {u ys hint} (hc : S47_checkCutByIdx u ys hint = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem S47_cutHitH_sound {u ys} (h : S47_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S47_ccb_sound hj.2
  · unfold S47_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S47_ccb_sound hj
theorem S47_cutHit_sound {u ys} (h : S47_cutHit u ys = true) : ¬ RunD dom_47 S47_goalM u ys := S47_cutHitH_sound h

theorem S47_symsG_ok : S47_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms S47_goalM == S47_goalM)) = true := by decide +kernel
theorem S47_ori_ok {u ys} (h : RunD dom_47 S47_goalM u ys) : RunD dom_47 S47_goalM u (S47_ori ys) :=
  pickMin_runD 0 ys h S47_symsG ys (hk 0 ys) S47_symsG_ok h

def S47_Z (s : Nat) := bar dom_47 S47_goalM S47_pairsG S47_r1sG S47_r2sG S47_mpG S47_SD S47_SS S47_NN S47_htAt S47_idxH S47_ori 0 S47_pool6G S47_cutHitH s
private theorem S47_z0 : ∀ i, 0 ≤ i → i < 0 → S47_Z 0 i = true := by omega
private theorem S47_z1 : ∀ i, 0 ≤ i → i < 0 → S47_Z 1 i = true := by omega
private theorem S47_z2 : ∀ i, 0 ≤ i → i < 0 → S47_Z 2 i = true := by omega
private theorem S47_z3 : ∀ i, 0 ≤ i → i < 0 → S47_Z 3 i = true := by omega
private theorem S47_z4 : ∀ i, 0 ≤ i → i < 0 → S47_Z 4 i = true := by omega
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

def S63_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 69), (6, 7), (8, 40), (9, 41), (9, 73), (10, 42), (11, 43), (11, 75), (12, 44), (13, 45), (13, 77), (15, 7), (15, 79), (32, 40), (33, 41), (34, 42), (35, 39), (35, 43), (36, 44), (37, 39), (37, 45), (37, 101), (38, 39), (46, 44), (46, 42), (47, 45), (47, 43), (47, 39), (47, 111), (65, 69), (65, 73), (67, 71), (67, 75), (68, 69), (70, 71), (72, 73), (72, 104), (74, 75), (74, 106), (76, 77), (78, 79), (96, 104), (97, 101), (97, 105), (98, 106), (99, 103), (99, 107), (100, 101), (102, 103), (108, 109), (108, 104), (108, 44), (110, 111), (110, 106)]
def S63_r1sG : List Nat := [3, 5, 5, 6, 8, 9, 9, 10, 11, 11, 12, 13, 13, 15, 15, 32, 33, 34, 35, 35, 36, 37, 37, 37, 38, 46, 46, 47, 47, 47, 47, 65, 65, 67, 67, 68, 70, 72, 72, 74, 74, 76, 78, 96, 97, 97, 98, 99, 99, 100, 102, 108, 108, 108, 110, 110]
def S63_r2sG : List Nat := [7, 7, 69, 7, 40, 41, 73, 42, 43, 75, 44, 45, 77, 7, 79, 40, 41, 42, 39, 43, 44, 39, 45, 101, 39, 44, 42, 45, 43, 39, 111, 69, 73, 71, 75, 69, 71, 73, 104, 75, 106, 77, 79, 104, 101, 105, 106, 103, 107, 101, 103, 109, 104, 44, 111, 106]
def S63_mpG : Nat := 0xffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 90
  | 6 => 536
  | 7 => 471
  | 8 => 35
  | 9 => 1
  | _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x18
  | 4, 0, 0 => 0x2181583828a4e0
  | 5, 0, 0 => 0x5a2e05d21b100c7547178400703e90b4544d9e41620ab6009207d4638b51b208f3040f1c34e61a3585e8811a007de01228e8807c2211a20e318234869083041000d8e2e807122523081008f8c33ca2d14168b0c58c6906178609bb8148471642b6516240a29426ea070e0388018a81ed82c4102eb8983049c836e000f30818c32cc137900160b180
  | 5, 0, 1 => 0x2ea8ea347166137412c60663026e423291c5d849840bb231d816228c764094a24f0000e81c246ad41ee713d1017507c1004a805b106328
  | 6, 0, 0 => 0x809b03a9c6a171fa687b9c244641d8003ac0e40f14e087c822004c789c098747b090484c789a1e210239e2960c5d8c03b140ec61742846ae238647ec00320c7307088746e8212248ae071e8008f221bc106e842b218d68f3587838191bc0c809919e6871391faf8d31e3340ca1a3056744c0212c084d9c04c78d01e266e0102c33a7898381ce085f9a1faf06c9a03a74
  | 6, 0, 1 => 0x119e08eb8738623c7c989a0085c9e8310874770902c78989c10274738916e00990920428819d02078e1981f43c2e1034808cf8f1fa747d9c0e07866871ee7422271dc388f850625c789d2386c25051ce38b0152f20834221ca28039e27e00b1160d07406820b804b9901c46c168a0ba745400318b4ac000569c250f20e08819903b0ce79604ca4679c06c24648b1fa64
  | 6, 0, 2 => 0xb6861c4644dc12628cb41a38e2446a91a000289e0a078a19d058383d8a1e2d8422706a0cb2861a40840a727210c91a26294d99808878aa9b084783c020bab4549d2a47081ae0e0a4de9714874a9191fab8a90300858b59813674a5020240c199e29a18b5180d098a19c28808050e3285c23ab23a283c0b2c664bf960c0182680098b4af991dc188e1d11a782e0b27a18
  | 6, 0, 3 => 0x67a72266c6f0237e58cd062067844012dc086685108788316286847e9e1801c7d9d1027854ad00ee0c98717a18d3191ee787f16148b4550203224789e2d070c98211e4c2c021641c918419a3c711d0b460b08a21a00af0a180286ca81b274ae8a17a2429820d07813320ca78d32b33a884da7286684db619e742e9e2aa70db972e624590a1ec04ad023364ca91d11208
  | 6, 0, 4 => 0xd61c19e787d133285881173482cd32a2582c7d18318b0e19338658d01c1f824ce9902c68ce9d206a47b10136684d9b35e0c7ea91f69c0ec21643c32a414c2484061eea4989d3641c78a9094288402056ac78a33284c4da1152784da82a4d4521e0ca64712618000c48c1e44c102b16618558907a284d9e30a288e1e0b458d01b1c80c9a800b45c6f090b02498a81c808
  | 6, 0, 5 => 0xbd0f2b22432a2046f45a0e0d0647eb924058911e2aa9ca1b71d038180623c7810351e2e4a92928694a922102acbb1d04c680f8403a647406226789f0b296186c9903b1c132a14c0898b72d074199929608a1c1328607d9e28a0808840f61cda822e60c0589340cc5a8638228c20728a0c8e9736c14711e0ee5c709e0c008aa9d1b27898c12a4788c8b0f63ce606238a4
  | 6, 0, 6 => 0x9c0e2ecb450800fe386e83358741f82188e0989908870688a2fe5cc70003b204d991b63c5fbb384087a982ee242e0911e586f0e202d071343300c8909238882b092626cd01d28678188a31c28908633a6c021819a28159c2266419171b29498a104c74bc8434824180308e68630703a70b4272bc5ca92015828ae972d0fc999e262780b1d26078b11703b2440092b828
  | 6, 0, 7 => 0xc61e19efc409c0b44c3b8b310787b991a43802130e63478991681816803589c381d03abce40a23208488211a647f8612a4cbb1e33e28341b1f21883133409c7f131a6182d8b33ae844061aa24ae0010a102b110aa0851021a424a5032d07814021c2e07e061aa187b0b1a418d40a32c1884090ec0c8f2422a3c3a0332618aa022c6780ead2866c9d0e2be78729317008
  | 6, 0, 8 => 0xa58912028499338a0ca2893a82478bc0fe2489c111428469d2fc0c851403b100eb139c24400632478a1a81ea4c8b09108700f1338220
  | 7, 0, 0 => 0x4ad043c10161e381870156225e0a3845b84ba1578251408a824202463b5c5e18f5a141a2af44c58eda1d980930515890c029005001068589156a24247dd0fad12020c6804c0d090a7014ec0c58780006208904e2083e12902c241d4083000722d4801e8159056a22e808690b20b562024014058e0a1a3ef0
  | 7, 0, 1 => 0x51e02bc077430385090fab1c180cb8553053d156e0ef415700890b1e36047a2050e1b503b106860318021c0c08313102b043c0a607c48ed31878273c25b848e17180cfc4e10a09181a09483d782bf17aa06bc0a6008f15080c0c1c7000f141c26300c888141b2838d44868ab013aa2e283601003169e30d4
  | 7, 0, 2 => 0x4870c3a1c700e3c1460e2c103416b8407078b076e1ef069b8312124a00ac69a8ba10178403419e01521e180c3c2cd814f1f163a302498ecd0e1e091428c8bc6051e38342400d8e0a6a3d5481d0ed5134412447d88499124612ac6c48d0d125038ac1070d2b139a12fc3c8843a12943c2c0c783991d1634e8
  | 7, 0, 3 => 0x1de09201224274808e0924129e38e88808a3f091212307610526122020603d8803c225038d87a3894b1d8e2f644ab09411f5827444ea0801171a143c004895512b20cac2490828100012687670b5720782aac41e09522016123c7930ba41024103c5598a8e051238a07c68d921416263480b05af12920c30
  | 7, 0, 4 => 0x5078a111a7c223c8140f5905743b640c48ec1101e1e3c7868c3f06003a345ab0533221c0c447070d8f04b422f038d0f241d482a7c2538b95107405083ca0a8817462ee86870437145c02e8347033a142c2f205018aba0a782a5c2c6060f221a28c471e8e3c132a2f405e991091e44056888109a312323a88
  | 7, 0, 5 => 0x317825620300eac68788161f6e3e647dd810c211214e881e90af0a6e270412681551f7e303c89589420a3a3a9c0458e2a17ae003878a86c51c6e3b5874a8f231d46283070c8d9b1c7640384088b8e13123b487a40ebb1d9026806d78f8e1c7c34647a88f54185c14b005b8b0e1da23b505000706151e0034
  | 7, 0, 6 => 0x3c49114048005342c6838d1c5222f880481a8049e1ea03849112016a38cc3df0389062c141c807848b0a600c2c7c782850e503b3c3158a2f05163a2850a038b1404382c1588f580e5e3b608878d3c0c7a0c244a681801e1c38d055d830d1d1c1aac50d04bc051a200c7078f93104e0adc3610c0c005e38c0
  | 7, 0, 7 => 0xec502482d34694008e091a103829588b5186e2f6800584351f6a0c5076801bc147c42a00a2911b064e3e30
  | 8, 0, 0 => 0x1e1085c1a010001c3e1302840160604864008c090603620020283a080a0442a160700c380207868
  | 9, 0, 0 => 0x1
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 3 => 6
  | 4 => 11
  | 5 => 17
  | 6 => 18
  | 7 => 15
  | 8 => 9
  | 9 => 4
  | _ => 0
def S63_GT : Nat → Nat
  | 3 => 0x10
  | 4 => 0x200120031030
  | 5 => 0x920910842840832540520443440244233222200151150141130120110054052051050042041040032031030021010
  | 6 => 0xd43d40d30d20c43c40c30c20952951950941910851850842841840832831830821820810644633600550540530520510454451443442441440431430421420410255244233222211200160150140132131130120064062061060054053052051050042041040032031030021020010
  | 7 => 0xd54d53d52d51d50d43d42d41d40d32d31d30d21d20d10c54c53c50c43c42c41c40c32c31c30c20c10963962961960951950942941940931930921920860852851850843842841840832831830821820655644633622611600550540530520465460454452451450443440432430421420266255244233222211200150130060052051050040030021
  | 8 => 0xd54d53d52d51d50d43d42d41d40d32d31d30d21d20d10c43c42c40c32c30c20951821644633622600443255244233222211200
  | _ => 0
def S63_GB : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | 6 => 7
  | 7 => 7
  | 8 => 6
  | 9 => 1
  | _ => 0
def S63_symsG : List (List (Nat × Nat)) := []
def S63_ori (zs : List Nat) : List Nat := pickMin 0 zs S63_symsG zs (hk 0 zs)
def S63_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S63_symsG.getD (k - 1) []))
def S63_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S63_stateB s (j / 1024) (j / 64 % 16)) (S63_stateW s) (j % 64)
    if c &&& 1 == 1 then S63_symA ((c >>> 1) &&& 1) S63_xsM else S63_symA ((c >>> 1) &&& 1) (stepS dom_63 (frcN (c >>> (2 + S63_GB s)) (S63_SF f (s + 1))) (fld (S63_GT s) 12 ((c >>> 2) &&& ((1 <<< S63_GB s) - 1)) <<< 1))
def S63_S (s j : Nat) : List Nat := frcN j (S63_SF 12 s)
def S63_SS (s j : Nat) : List Nat := S63_S s j
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) := (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w))
theorem S63_SD_eq (s j : Nat) : S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl

def S63_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S63_S s i))
def S63_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 6
  | 6 => 34
  | 7 => 30
  | 8 => 3
  | 9 => 1
  | _ => 0
def S63_SP : Nat → Nat → Nat
  | 3, 0 => 0x717e3519
  | 4, 0 => 0x3afe893
  | 5, 0 => 0xd7e6a206badbdf7e7d41342064f42dea2ee8db7101063258
  | 6, 0 => 0xfc3c2408f4f9efbeec73f0c0e339cb05dc4de93dd6289df5d03a2745ca69d308c1928d9ebabbe3e7b25f406da7a661e99f23e05894866c748a1dbba583b2f75e7c5437f575e6d6c46bbe6fb9658a1c395e49d8e757fb54d94e8e58c7468b11df4072ff1639a2ce703126340e29c2fa7b2419ddca1b5708bf1584cf120f1c3c4605efb475002d1ed8
  | 7, 0 => 0xf882393af21e610eeb86191adffc7207d3e6491ecb7f376bc224757bb4bb0b98ad042f43a4e858309a709986919be29a88b945b983bd7a227e08590377acca057154bb1569af616d61e9316a59b6febb5292c411492308e041f7856139b575da3115c78c25a060371cb3daa016666a3d0d0ae82b00238726
  | 8, 0 => 0xc63cd4e37974cc850bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_spAt (s q : Nat) : Nat := fld (S63_SP s (q / 64)) 32 (q % 64)
def S63_idxH (s h : Nat) : Nat := let q := bsr (S63_spAt s) h 11 0 (S63_NS s); bsr (S63_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S63_NN s))
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x3ea4
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 4, 0 => 0x650843058
  | 5, 0 => 0x5884429060a14430500b108805884402c4220162110
  | 6, 0 => 0x1483050
  | _, _ => 0
def S63_CB : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def S63_CW : Nat → Nat
  | 4 => 35
  | 5 => 25
  | 6 => 25
  | _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) (S63_CB s) (i % 64)
def S63_cvAt (s i : Nat) : Nat := let c := fld (S63_CV s (i / 64)) (S63_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) (h >>> (32 - S63_CB s)) 4 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def S63_armL : List (Nat × Nat × List Nat) := [(0, dom_31, roots_31), (1, dom_61, roots_61), (2, dom_47, roots_47)]
def S63_cutK (s : Nat) (ws : List Nat) : Bool := S63_armL.any (fun a => S63_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  !(foundH S63_SS S63_NN S63_htAt S63_idxH s h ws) && ((List.range 3).any (fun k => S63_chAt s (i - k) == h >>> (32 - S63_CB s) && S63_checkCutByIdx s ws (S63_cvAt s (i - k))) || S63_cutK s ws)

def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws

theorem S63_ccb_sound {u ys hint} (hc : S63_checkCutByIdx u ys hint = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem S63_cutHitH_sound {u ys} (h : S63_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S63_ccb_sound hj.2
  · unfold S63_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S63_ccb_sound hj
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h

theorem S63_symsG_ok : S63_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms S63_goalM == S63_goalM)) = true := by decide +kernel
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
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 5 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c5_0 : span (S63_Z 5) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c5_32 : span (S63_Z 5) 32 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c5_64 : span (S63_Z 5) 26 64 = true := by decide +kernel
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 90 → S63_Z 5 i = true := (range_split (span_ok S63_c5_0) (range_split (span_ok S63_c5_32) (span_ok S63_c5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_0 : span (S63_Z 6) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_32 : span (S63_Z 6) 32 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_64 : span (S63_Z 6) 32 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_96 : span (S63_Z 6) 32 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_128 : span (S63_Z 6) 32 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_160 : span (S63_Z 6) 32 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_192 : span (S63_Z 6) 32 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_224 : span (S63_Z 6) 32 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_256 : span (S63_Z 6) 32 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_288 : span (S63_Z 6) 32 288 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_320 : span (S63_Z 6) 32 320 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_352 : span (S63_Z 6) 32 352 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_384 : span (S63_Z 6) 32 384 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_416 : span (S63_Z 6) 32 416 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_448 : span (S63_Z 6) 32 448 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_480 : span (S63_Z 6) 32 480 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_512 : span (S63_Z 6) 24 512 = true := by decide +kernel
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 536 → S63_Z 6 i = true := (range_split (range_split (range_split (range_split (span_ok S63_c6_0) (span_ok S63_c6_32)) (range_split (span_ok S63_c6_64) (span_ok S63_c6_96))) (range_split (range_split (span_ok S63_c6_128) (span_ok S63_c6_160)) (range_split (span_ok S63_c6_192) (span_ok S63_c6_224)))) (range_split (range_split (range_split (span_ok S63_c6_256) (span_ok S63_c6_288)) (range_split (span_ok S63_c6_320) (span_ok S63_c6_352))) (range_split (range_split (span_ok S63_c6_384) (span_ok S63_c6_416)) (range_split (span_ok S63_c6_448) (range_split (span_ok S63_c6_480) (span_ok S63_c6_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_0 : span (S63_Z 7) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_32 : span (S63_Z 7) 32 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_64 : span (S63_Z 7) 32 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_96 : span (S63_Z 7) 32 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_128 : span (S63_Z 7) 32 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_160 : span (S63_Z 7) 32 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_192 : span (S63_Z 7) 32 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_224 : span (S63_Z 7) 32 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_256 : span (S63_Z 7) 32 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_288 : span (S63_Z 7) 32 288 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_320 : span (S63_Z 7) 32 320 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_352 : span (S63_Z 7) 32 352 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_384 : span (S63_Z 7) 32 384 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_416 : span (S63_Z 7) 32 416 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_448 : span (S63_Z 7) 23 448 = true := by decide +kernel
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 471 → S63_Z 7 i = true := (range_split (range_split (range_split (span_ok S63_c7_0) (range_split (span_ok S63_c7_32) (span_ok S63_c7_64))) (range_split (range_split (span_ok S63_c7_96) (span_ok S63_c7_128)) (range_split (span_ok S63_c7_160) (span_ok S63_c7_192)))) (range_split (range_split (range_split (span_ok S63_c7_224) (span_ok S63_c7_256)) (range_split (span_ok S63_c7_288) (span_ok S63_c7_320))) (range_split (range_split (span_ok S63_c7_352) (span_ok S63_c7_384)) (range_split (span_ok S63_c7_416) (span_ok S63_c7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_0 : span (S63_Z 8) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_32 : span (S63_Z 8) 3 32 = true := by decide +kernel
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 35 → S63_Z 8 i = true := (range_split (span_ok S63_c8_0) (span_ok S63_c8_32))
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
def goalR : Nat := 0xafa0aaa03f800080afa0aaa03f800080afa0aaa03f800080afa0aaa03f800080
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 10]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_128358__k10_aux

theorem PEqualNP.Outside.V_meta_128358__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655302558147936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128358__k10_aux.upper, PEqualNP.Outside.V_meta_128358__k10_aux.lower⟩

