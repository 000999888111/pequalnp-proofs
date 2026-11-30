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

namespace PEqualNP.Outside.V_meta_77649__k10_aux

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
def dom_89 : Nat := 0xa0a0a0a
def goal_89 : Nat := 0xa080800
def roots_89 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_93 : Nat := 0xa0a0a0a00000000
def goal_93 : Nat := 0xa08080000000000
def roots_93 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_129 : Nat := 0xaaaa
def goal_129 : Nat := 0xa880
def roots_129 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_133 : Nat := 0xaaaa00000000
def goal_133 : Nat := 0xa88000000000
def roots_133 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_137 : Nat := 0xcccc
def goal_137 : Nat := 0xc880
def roots_137 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_145 : Nat := 0xf0f0
def goal_145 : Nat := 0xe080
def roots_145 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_147 : Nat := 0xf0f00000
def goal_147 : Nat := 0xe0800000
def roots_147 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_153 : Nat := 0xff00
def goal_153 : Nat := 0xe800
def roots_153 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_157 : Nat := 0xff0000000000
def goal_157 : Nat := 0xe80000000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_165 : Nat := 0xa0a0a0a0a0a0a0a
def goal_165 : Nat := 0xa0808000a080800
def roots_165 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_177 : Nat := 0xcc00cc00cc00cc
def goal_177 : Nat := 0xc800c000880080
def roots_177 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_189 : Nat := 0xcccc0000cccc
def goal_189 : Nat := 0xc8c00000c880
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_193 : Nat := 0xf0f00000f0f0
def goal_193 : Nat := 0xe0c00000e080
def roots_193 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_195 : Nat := 0xf0f00000f0f00000
def goal_195 : Nat := 0xe0c00000e0800000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_197 : Nat := 0xff000000ff00
def goal_197 : Nat := 0xe8000000e800
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_201 : Nat := 0xaaaaaaaa
def goal_201 : Nat := 0xaa88a880
def roots_201 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_203 : Nat := 0xaaaaaaaa00000000
def goal_203 : Nat := 0xaa88a88000000000
def roots_203 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_210 : Nat := 0xf0f0f0f00000000
def goal_210 : Nat := 0xa08080000000000
def roots_210 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xea00e80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_216 : Nat := 0xffff
def goal_216 : Nat := 0xe880
def roots_216 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_218 : Nat := 0xffff00000000
def goal_218 : Nat := 0xe8c000000000
def roots_218 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xaa88a880aa88a880
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xc8c8c8c0c888c880
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xa0808000a080800
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0c0e0c0e080e080
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xc800c000880080
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xea00e800ea00e800
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xe8c00000e880
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_229 : Nat := 0xffff0000ffff0000
def goal_229 : Nat := 0xeac80000ea880000
def roots_229 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xea88e880
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xeac8e8c000000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeac8e8c0ea88e880
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_89
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (17, 19), (17, 25)]
def r1sG : List Nat := [3, 3, 9, 9, 17, 17]
def r2sG : List Nat := [11, 19, 11, 25, 19, 25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9908776407819, 18704735210259, 3371701049619, 18730403435289, 9968670151449, 9908540607243, 3337241168651, 9934411991819, 9908776405771, 3337476442891, 3311470842635, 3337240646411, 9908775490315, 9908776014603, 18704869430027, 3371836183307, 3337475528971, 3311706249483, 18704869038347, 9934545819915]
def xsM : List Nat := roots_89.map (· &&& dom_89)
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb18eb449
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a000a000000000008080808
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_89 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xcccc0000cccc, 14)], [(0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xcccc0000cccc, 14)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_89 == dom_89) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_89 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_89 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_89 roots_89 goal_89 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_89 goal_89 := by
    have h0 : isConstB dom_89 goal_89 = false := by decide +kernel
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
end S_89
theorem low_89 : Lower dom_89 roots_89 goal_89 4 := S_89.noCircuit
namespace S_93
def pairsG : List (Nat × Nat) := [(35, 43), (35, 51), (41, 43), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [35, 35, 41, 41, 49, 49]
def r2sG : List Nat := [43, 51, 43, 57, 51, 57]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45231126426411, 54027085228851, 38694051068211, 54052753453881, 45291020170041, 45230890625835, 38659591187243, 45256762010411, 45231126424363, 38659826461483, 38633820861227, 38659590665003, 45231125508907, 45231126033195, 54027219448619, 38694186201899, 38659825547563, 38634056268075, 54027219056939, 45256895838507]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb2eb2c41
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a000a00000000000808080800000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xcccc0000cccc, 14)], [(0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xcccc0000cccc, 14)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_93 roots_93 goal_93 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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
end S_93
theorem low_93 : Lower dom_93 roots_93 goal_93 4 := S_93.noCircuit
namespace S_129
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (9, 11), (9, 13)]
def r1sG : List Nat := [3, 3, 5, 5, 9, 9]
def r2sG : List Nat := [7, 11, 7, 13, 11, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5510594890503, 9908574291723, 3337273937163, 9917130279693, 5536263637773, 5510493832967, 3320060774151, 5519117715207, 5510594889479, 3320161568519, 3311470578439, 3320060513031, 5510594497287, 5510594759431, 9908641401607, 3337341438727, 3320161176839, 3311571504391, 9908641271047, 5519184694535]
def xsM : List Nat := roots_129.map (· &&& dom_129)
def goalM : Nat := goal_129 &&& dom_129
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97ca331c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a0a00000000000008888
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_129 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_129 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_129 == dom_129) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_129 goalM u ys) : RunD dom_129 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_129 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_129 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_129 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_129 roots_129 goal_129 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_129 goal_129 := by
    have h0 : isConstB dom_129 goal_129 = false := by decide +kernel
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
end S_129
theorem low_129 : Lower dom_129 roots_129 goal_129 4 := S_129.noCircuit
namespace S_133
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (37, 39), (37, 45), (41, 43), (41, 45)]
def r1sG : List Nat := [35, 35, 37, 37, 41, 41]
def r2sG : List Nat := [39, 43, 39, 45, 43, 45]
def mpG : Nat := 0x3f
def pool6G : List Nat := [40832944909095, 45230924310315, 38659623955755, 45239480298285, 40858613656365, 40832843851559, 38642410792743, 40841467733799, 40832944908071, 38642511587111, 38633820597031, 38642410531623, 40832944515879, 40832944778023, 45230991420199, 38659691457319, 38642511195431, 38633921522983, 45230991289639, 40841534713127]
def xsM : List Nat := roots_133.map (· &&& dom_133)
def goalM : Nat := goal_133 &&& dom_133
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6110bbdd
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a0a0000000000000888800000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_133 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_133 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_133 == dom_133) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_133 goalM u ys) : RunD dom_133 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_133 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_133 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_133 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_133 roots_133 goal_133 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_133 goal_133 := by
    have h0 : isConstB dom_133 goal_133 = false := by decide +kernel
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
end S_133
theorem low_133 : Lower dom_133 roots_133 goal_133 4 := S_133.noCircuit
namespace S_137
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (6, 14), (10, 11), (10, 14)]
def r1sG : List Nat := [3, 3, 6, 6, 10, 10]
def r2sG : List Nat := [7, 11, 7, 14, 11, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6610123361031, 11008102762251, 3341585681931, 11020936874766, 6640070232846, 6610005460743, 3324355741447, 6622941153031, 6610123360007, 3324473378567, 3311470578439, 3324355480327, 6610122902279, 6610123164423, 11008169872135, 3341653248775, 3324472921607, 3311588281863, 11008169676295, 6623008067079]
def xsM : List Nat := roots_137.map (· &&& dom_137)
def goalM : Nat := goal_137 &&& dom_137
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x25ad4781
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00000000000000c0c00000000000008888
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_137 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_137 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_137 == dom_137) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_137 goalM u ys) : RunD dom_137 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_137 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_137 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_137 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_137 roots_137 goal_137 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_137 goal_137 := by
    have h0 : isConstB dom_137 goal_137 = false := by decide +kernel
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
end S_137
theorem low_137 : Lower dom_137 roots_137 goal_137 4 := S_137.noCircuit
namespace S_145
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [5, 5, 6, 6, 12, 12]
def r2sG : List Nat := [7, 13, 7, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6618746850567, 13215715952397, 5549198872077, 13219993685262, 6648693722382, 6618628949767, 5523412682503, 6622941153031, 6618746849031, 5523530188551, 5519117323527, 5523412290823, 6618746391815, 6618746785031, 13215816617223, 5549299993863, 5523529731591, 5519235157511, 13215816551943, 6623041752583]
def xsM : List Nat := roots_145.map (· &&& dom_145)
def goalM : Nat := goal_145 &&& dom_145
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa7885240
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000c0c0000000000000a0a0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_145 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_145 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xaa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_145 == dom_145) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_145 goalM u ys) : RunD dom_145 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_145 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_145 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_145 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_145 roots_145 goal_145 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_145 goal_145 := by
    have h0 : isConstB dom_145 goal_145 = false := by decide +kernel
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
end S_145
theorem low_145 : Lower dom_145 roots_145 goal_145 4 := S_145.noCircuit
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
namespace S_153
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [11, 13, 11, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11033973230859, 13232962931469, 9947312754189, 13237240925454, 11046807604494, 11033922702091, 9938706172683, 11038234643211, 11033973230347, 9938756569867, 9934411074827, 9938706042123, 11033973034251, 11033973165323, 13232996486411, 9947346504971, 9938756374027, 9934461537803, 13232996421131, 11038268132875]
def xsM : List Nat := roots_153.map (· &&& dom_153)
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8484119
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa00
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_153 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_153 == dom_153) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_153 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_153 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_153 roots_153 goal_153 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_153 goal_153 := by
    have h0 : isConstB dom_153 goal_153 = false := by decide +kernel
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
end S_153
theorem low_153 : Lower dom_153 roots_153 goal_153 4 := S_153.noCircuit
namespace S_157
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356323249451, 48555312950061, 45269662772781, 48559590944046, 46369157623086, 46356272720683, 45261056191275, 46360584661803, 46356323248939, 45261106588459, 45256761093419, 45261056060715, 46356323052843, 46356323183915, 48555346505003, 45269696523563, 45261106392619, 45256811556395, 48555346439723, 46360618151467]
def xsM : List Nat := roots_157.map (· &&& dom_157)
def goalM : Nat := goal_157 &&& dom_157
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47cc91f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa0000000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_157 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_157 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_157 == dom_157) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_157 goalM u ys) : RunD dom_157 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_157 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_157 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_157 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_157 roots_157 goal_157 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_157 goal_157 := by
    have h0 : isConstB dom_157 goal_157 = false := by decide +kernel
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
end S_157
theorem low_157 : Lower dom_157 roots_157 goal_157 4 := S_157.noCircuit
theorem low_165 : Lower dom_165 roots_165 goal_165 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_89
namespace S_177
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (6, 7), (6, 38), (18, 19), (22, 23), (22, 54), (34, 38), (35, 39), (35, 51), (50, 51), (50, 54)]
def r1sG : List Nat := [3, 3, 6, 6, 18, 22, 22, 34, 35, 35, 50, 50]
def r2sG : List Nat := [7, 19, 7, 38, 19, 23, 54, 38, 39, 51, 51, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3393393723143, 24339952305927, 19886540985095, 38577983923719, 6748236031495, 24202730481415, 38577986024199, 24202510272275, 55191172166419, 3393864279575, 55001940952870, 55053263439667, 3513652815411, 24339632493366, 37478473082422, 38698024896263, 37409752811271, 19942374508295, 38560806143751, 19817821308679]
def xsM : List Nat := roots_177.map (· &&& dom_177)
def goalM : Nat := goal_177 &&& dom_177
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x32a0c701
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc000000cc000000c000c000c000c00088008800880088
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000006c0000000000000303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc80000000000000e7200000000000009ed0000000000000737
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_177 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_177 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_177 == dom_177) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_177 goalM u ys) : RunD dom_177 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_177 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_177 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_177 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_177 roots_177 goal_177 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_177 goal_177 := by
    have h0 : isConstB dom_177 goal_177 = false := by decide +kernel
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
end S_177
theorem low_177 : Lower dom_177 roots_177 goal_177 4 := S_177.noCircuit
theorem low_189 : Lower dom_189 roots_189 goal_189 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_137
theorem low_193 : Lower dom_193 roots_193 goal_193 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_145
theorem low_195 : Lower dom_195 roots_195 goal_195 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_147
theorem low_197 : Lower dom_197 roots_197 goal_197 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_153
theorem low_201 : Lower dom_201 roots_201 goal_201 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 3, 7)] (by decide +kernel) (by decide +kernel) low_89
theorem low_203 : Lower dom_203 roots_203 goal_203 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 35, 39)] (by decide +kernel) (by decide +kernel) low_93
theorem low_210 : Lower dom_210 roots_210 goal_210 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 42, 43)] (by decide +kernel) (by decide +kernel) low_93
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_157
namespace S_216
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5523412289287, 3320060774151, 3320161438471, 5510645288199, 6618746392071, 3311504133387, 11033855331595, 9938655448587, 13245780264717, 9921425508109, 9947245840141, 9947312949005, 9917248178957, 13215816551693, 9947346439437, 9947245383181, 3350242987533, 13207075228430, 13245830990606, 13237241121550, 5510594890503, 5549199329037]
def xsM : List Nat := roots_216.map (· &&& dom_216)
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x31d613fd
  | 4, 0 => 0x59359c2e11ffefaf01200217
  | 5, 0 => 0x57e3d3b016bd30490fdaabe9
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000aaaa000000000000aa00000000000000a0a0000000000000808000000000000055550000000000000f0f00000000000000ff
  | 0, 1 => 0xff00000000000000f0f0000000000000f000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x87544
  | 4, 0, 0 => 0xa7214a97545a97635
  | 5, 0, 0 => 0xa9764097604a97645
  | 6, 0, 0 => 0xa9764
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33300000000000000cf00000000000000c0000000000000000c00000000000000000000000000000f3000000000000003c3000000000000003f
  | 0, 1 => 0xfc00000000000000c3c0000000000000c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7700000000000005df00000000000005ca000000000000049d00000000000000150000000000000a2000000000000001420000000000000015
  | 0, 1 => 0xfea0000000000000ebd0000000000000ea8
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
  | 3 => 2
  | 4 => 6
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x57e3d3b002cd65c6
  | 4, 0 => 0x57e3d3b01f38441616bd30490fdaabe907006be501390d86
  | 5, 0 => 0xc3cc1b207006be5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1000000000000000000000000020000000000001
  | 5, 0 => 0x10000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_129 roots_129 4 s ws hint
  | 1 => checkCutEntry dom_153 roots_153 4 s ws hint
  | 2 => checkCutEntry dom_137 roots_137 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_129 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_216 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)], [(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_216 == dom_216) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 3 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 3 → (Z 5) i = true := z_5_0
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
def RootG (s : Nat) : Bool := scr dom_216 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_216 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_216 roots_216 goal_216 7 := by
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
theorem low_216 : Lower dom_216 roots_216 goal_216 7 := S_216.noCircuit
theorem low_218 : Lower dom_218 roots_218 goal_218 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 42, 43)] (by decide +kernel) (by decide +kernel) low_133
theorem low_221 : Lower dom_221 roots_221 goal_221 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 3, 7)] (by decide +kernel) (by decide +kernel) low_165
theorem low_223 : Lower dom_223 roots_223 goal_223 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_189
theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_165
theorem low_225 : Lower dom_225 roots_225 goal_225 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_193
theorem low_226 : Lower dom_226 roots_226 goal_226 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 5, 7)] (by decide +kernel) (by decide +kernel) low_177
theorem low_227 : Lower dom_227 roots_227 goal_227 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_197
theorem low_228 : Lower dom_228 roots_228 goal_228 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_216
theorem low_229 : Lower dom_229 roots_229 goal_229 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 26, 30)] (by decide +kernel) (by decide +kernel) low_195
theorem low_230 : Lower dom_230 roots_230 goal_230 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_216
namespace S_231
def pairsG : List (Nat × Nat) := [(34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [34, 35, 35, 35, 36, 37, 37, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [38, 39, 43, 51, 38, 39, 45, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [58489875344678, 48538436119853, 58451102678329, 66229002184254, 48568197850662, 63961277474342, 46429489276710, 46334814858534, 58421087187750, 58524201072166, 38698480384294, 45239581423910, 39733567896358, 66125939752230, 63952753736998, 45239866109479, 64000015347239, 58524117122343, 40841719987751, 61723715708459]
def xsM : List Nat := roots_231.map (· &&& dom_231)
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd4369f1a0b87d7e6
  | 6, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa000000003333333300000000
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
  | 4, 0 => 0xbe37fa2f
  | 5, 0 => 0xec3bca35e9a78c85d0460a58c9e38dc1c5ee96e7c3c729e0be37fa2fb433ea05b393d88ab0753b33ae66e979aa8f4c3ca716f0c195a507ef903cc33f8ec3435879aa470971399c1b656bd49063faa34d57ee725245025efc3bd8c2aa37e8d8272f061eb42dbe91351f3caa08153c135015328dd8048b280d00fff5f6009e3c06
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x20000000000001000000000000000000000000010000000000000000000000000000000000000000000000000003000000000000100000000000020000000000003000000000000000000000000000000000000001000000000000100000000000020000000000001000000000000000000000000000000000000003000000000000200000000000010000000000000000000000000000000000000010000000000000000000000000200000000000030000000000000000000000000000000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 1 => checkCutEntry dom_210 roots_210 5 s ws hint
  | 2 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 3 => checkCutEntry dom_218 roots_218 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_210 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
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
def RootG (s : Nat) : Bool := scr dom_231 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_231 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_231 roots_231 goal_231 7 := by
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
theorem low_231 : Lower dom_231 roots_231 goal_231 7 := S_231.noCircuit
namespace S_232
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 18, 21, 21, 22, 22, 22, 24, 26, 26, 28, 28, 34, 35, 35, 35, 36, 37, 37, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 13, 7, 14, 38, 11, 13, 25, 11, 14, 13, 14, 19, 25, 19, 23, 29, 23, 30, 54, 25, 27, 30, 29, 30, 38, 39, 43, 51, 38, 39, 45, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [58455330331950, 37405695612679, 3312259573255, 48499142365965, 30860047165197, 58524114301715, 23300669257235, 10008164906771, 28691388640795, 18804256748315, 6847019234846, 48627772230438, 3513722998279, 13216086112007, 45171013455371, 37624804219659, 31027314370059, 24404592110347, 31014247402765, 46219085091598, 48418142240269, 55066783987219, 23128449946397, 58489604815155, 64021791645241, 20040940653881, 48636950359335, 23185243848211, 64000315960851, 24241148205342, 40906158974758, 3350428060939, 24344849355533, 46356589590827, 48559588576526, 23339675297305, 40858613909273, 38741614464566, 58425380513319, 38694334309907, 63931278899475]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 4
  | 4 => 46
  | 5 => 191
  | 6 => 418
  | 7 => 266
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedcbab108846ebb75cded6581405ef9a
  | 4, 0 => 0xf44d9acaed5a9f0beac1f882eabf1257ea98a6a9e0edf43adf2f9985d7d46c07d5581949d373e68bd334fd52c9aeb758b75da63db0b6e5e9a8815903a43801f5a0f6143f9c44014c947eee1c8edc79cb8b375bc4886600f285a887fd72133cab70dbebed67900afa66dbf0a86504773f5eb7bee95df8527d51befffa49840a453d9247ed38b121d7370d311328de4a5f2670d18525707d89253e186f217119771952d5aa1686c1d0153d88ef0e6c542a0859c05001c8c0a5
  | 5, 0 => 0x51e90001519b46534fb597674bfcfd794b2500964a7989ee4a4ff3f94a3d93be484282f045dba36d45bef59044cb0f6b43d89d5143704888435a557042d32ae94134f9f43fa3d7d53c23b23c3c109c643b9c9a303a6de71a3a5763c338b4d9bd38672461381cb86637f8804333e0eaea30cc6d6430a30988303eb2d42f0e8a872e24d2b32e0f94be2d9b35142a0558cd29d73b26297de59728fa696a2763e00126cb411323db0b6223c0bd3c21ff5f7a1e6d66551c56d5e51c39176e1a077bf219f56bab192b27f11883edcc167bb2b7156a78200f88b6f80eb401650cc5a1de0c6f95be0c022e5a0beef1ef054d27970368d211031faaaa02b63eae026b56a6
  | 5, 1 => 0xa00cf2be9f8c16fd9f36a4059eea14769d05e1b89d0249b5992b668898117d9b979b8dd296fd6fd39639fc4f962608589537c5298f66462e8f3726c08f0004c18d8a69db8c099b5d8b537acf893ea0d6890a089588a6a9bb86eb9694861f775385b4c07d84d15eea84005194834f55ff82c0082f8184632e816a05e881224caa80d303417f591f0e7ec1f2fe7eafe74a7da7fee87d4f84c8788667bd7607fc3b7559388d70972556708e7a0a6eb60e686c81f5336c4d153a66e6286f660ce6aa625b300f5fd218b05dcc70e25d8bea725d490a955bd3c4dc5af6358f5ac27db9586e74f858205d2d575062a3552a092854b975b4539d00265353e0c9533f3717
  | 5, 2 => 0xfff1b0afff2fffd9fa813fc6f803f55bf64387e6f49fb168f3913a99f06eb0a2effc64beefad771fee98a802ee01fbcbedc31292ec444b3eebd1819ce9552edee5cf49d5e5b06c26e4d4de3fe43ccc98e1eb9de4e1c9a473e1849551e007538fdd1a5b1cdb9ee58eda55f590d994e8aad8e57884d8512086d5113254d1ebbb7dcc8bf1becc01c56fcb99452bcb8c73e2cb5abbd2ca14fc57c8b3a13cc879c28cc8373744c7d54340c66b30eac66619e2c4a18b24bfede131be75b905bba552feba796e92b7a5899eb77e63f9b6ad0609b5a82bdcb1dd21d1ae369c28aa268faea9a91cf5a66e2fb0a5c57104a462bf2fa2fd2f9ca1578d50a05894d0
  | 6, 0 => 0x245478e6241af07f23eecc9523c6de8523a8da94238f5eae222d2597219f0041213ed2072056e993203a58101f4d462b1eef54901ebd24461e3eb3f51d3fbb751c34d9931ad6fbe31a70570a1a51c6591a2ff24619c9334618917f94188635af180559ee17b900e1167b58e8150f550614f8a44013b13c8e13a474e1138636921345025312f05202126c23b3124890371212edd911dfb0c71187d0a21161f84210baeea5108e812e10032c870f2dc6a80ef6aa630db285d10d8687440c76b2fc0c1e4d650b3fba200ae7c9e50aa68bbe09c80e5009c7067a095aaab70828fed7072a3eea06711f8703e95ef0032150b002f2cd0102d338cd016d7b820146f394
  | 6, 1 => 0x5115050e50069d8a50069a494eef0c404e64a8444e41670d4ce69ba94ce677cb4b9fab674a64fe6e4a21983549731863496afadf490e3b7948eb1a3b4894832747fe246a47d2064b475821f2471e1d82467713e54661b93f45dc9cc345d63c98438c67934256e6bb41aa952341814761417c5d423faf0f873f8b2cfe3e109cd53b7a7d2d38c5a06037c7ad783794c3e23664ee0d358231293580382334658a9e3424537933eeb11b33e04a7133b5a96033994413338b4d173315ebf530d26da530d126632fbea6082f472b912f3679eb2f09ce382e7580902c41083f2accd1b62aaf4fd829b6ee1829676491294551f028ebeb2e26f49a4e2690439a249eb2a4
  | 6, 2 => 0x74ebb28b7496fccc73d7e3bc733b182272eb04327211471c71f3f72071e260cc7186d80d718536a270e9e96e6f68b0726ef970426e2b15666e02eec26c5e9d666bda096e6bc7b2ce69999e6c68b8a84168276ba567b8600566e82d89667b3ebc66759eef663c55836611dad865fdfdb165079f2e64e070d964cba8fe62b6707a62a0e5156284973f62750559626faee7623643aa616d20b0606b75185f734c1e5f2cc3555d186c365d09429c5cb60f8959a370ba5931dfdf58fc671d58c921ed5837f219569eb1a45695158655fd98a95543a95b5538472b54b5972c542a3bbc540e8d8f5372c9bb52f539a1528695835270e9b8525b665b51f858f9516e71ff
  | 6, 3 => 0x9b91d6cf9b52b2589aac9e129a78a26b9a1c8ce89950b968994ec06298805fbe9836142897f3753197bd395a974c6b9497099188952cb0629522500394d018d694a0f5e494788d8393b965b792f6b09392db9ffa9211e6d390fd30bd90d037818fd9bcc18da688e68d0967238cff7f498ce8b6c78bb1328c8b4499f98b1b39fd8aff1af28ae435ad891e503d862496c9859f123d8596b7e08577d88585181d3a83b63187812181df7fabd2ba7ede12097dbbec7d7d18f8ad7c6007d37c4f43fb7c2a65757c19277f7bc583277b8789207a636b4a7a0153037976ef1679245e39790e21ff78ebb70b787346327768666b77075dda7627ff84760f11d27535c06e
  | 6, 4 => 0xbe26d406be159bfbbdbed79abd8cffe8bc886154bc77fd23bbe7a43ebb2c7caabae59c56ba1e1526b954999eb8408bd6b793f6f8b70873a4b63f71f7b63ea31cb5d9cc9cb525ac07b4dfa6e8b2e9d6e1b2e72a0bb28909d7b2110892b12e1caeb083ff86b0041179afedb434af8392a9af614502af11b012ae7a07f8ae651889adc5e519adbef010ad2c0b55ac637b96ac550d37abea86aeabdbcc70aa4ba25ea9f45b6ea9c53c00a8f38970a8a72972a87cd5cfa82eb297a8187f1ba6f3e07ca4a56ad6a3981dd5a1df2514a173ac5ba1381b77a042d5bda02b7493a010042b9f6861d19f49056c9f0c24919ea165819e99574a9dccd3d09dbab39d9c8b5c7e
  | 6, 5 => 0xefc9962aef2f94d6eee0a72fee813f2ced761ca9ecafe3ecebe2db01ebb81449e9a06d57e82d86d0e7c49104e68fdaafe61a8922e5e8d112e4c6582be4ad3c89e44ff1c9e43eabfbe40862a6e397a25ee244b55ee10c9ceddc41ce71dbd89310d9d3059ed982d1cfd81b3539d7a9a45ed6579d0bd645b3d3d5cf0959d5b0e90bd580ed1cd532849fd4ef98fad496ddf0d44d07cdd3f92539d32d5babd2339eded17b8e53cfc9a594cef33960ce604b23cdfb8466cc4eb317cbd0e45ccbb87a08cb808819caca678bca7e7a80ca1620dbca148944c88fb477c866e722c7964f45c70a26c8c6fa342cc595e201c476406ac406c3f6c0bbc5e1c0576f2dbfee1807
  | 6, 6 => 0xfff6ec14ff4427feff213a97fedcbe71fececac1fe9f3493fe6faf54fe6ba94bfc840d7dfc3af37afc12aa91faef58b7fad3ffe0fa57e905fa28cdd3f9f05b4ef9e348d9f997bd61f8791782f7d261fff7ce2a05f7712f20f6b5bc52f692bf43f61f384df6019973f5dd3d9ff5cd4591f568eeddf4e40ad0f3b1fbf5f205f8cef101fc6ef0ffaaae
  | 7, 0 => 0x363bc04336209e153544324d34dfdb9934bca48e33e1e4f4313507a63092a0e2300d39e93002663c2eb8b4e82ea681922e5fa13e2ceb381e2bf8d6b72b5379482a82788c27a4a978250869ae24f1d90e24bad1af24915091226d9e5f2222d26421f40ce0213fea0120bd10b42039fdd71feab86f1ed943511c1160c61c02e4e51a6de56419b15e6819728323194d07b418bc18ae1803566017c2485d1742223f171222bd1703b38d155b07071444561112a036a6128177ed11c9fc5910af57190f88aeee0f1c517e0eccb7400e62c7b30db6ae630c23ba7d0b8daa5b09bdaa1607e64197076fb91e06c8af810670b57b0544cdf60451cc9a0426a541020fff7e
  | 7, 1 => 0x81d287038130b34b7f2d59fd7c1b050479ff8fe97858dcaa773a3b4c770282c07663a7c6764d3db575910ad37547f2db74b31bd7748bed827357372d7106087970e422b0708219686f321f156d5d4dc16c66751b6bf88c41694eed63690b0d3968f8c50e67e36ec26722ad00664a2e4d6608c41362a0b64a62125aeb6131850560c081b75ff63ef25fecffb25e6214035dfdbd4f5dece3b65db7a25f57c46348567ab1f4555e780a54bb1162545907f85310cae852fd234e52c6dafb51529dc44f85907a4d2f3c8a4c8d80f44b953a2147e5621747aec13b47732a2146cd9c5043cfd0224343aa7c40f62fdf39c37352391c69b5376a4f6936a016f73661bf25
  | 7, 2 => 0xb83b37d1b8285278b7c3fbc4b6df5327b67e4a96b259a973b19e29acb18aa1bdb0fdc4c9b0b62913b040f069af99e6ccaf359018af0a244eaef48215ada97aa9ab7128a0aa9c248faa7319c3aa70fe3da906a98fa8fc3611a8fa3d0ba837e8f9a79e5861a768b603a64e8b36a5ef21d7a44c728da1ad3066a1a94993a185d9499e2954c09c08a19f9ba44aeb9b4c7f429a8d182a989ed467976de83c966e67f0956af0e494213f9092a935379244de8392427637913e368f8dbf9f568d4f66ca8cb80d3c8c53b6888c0b847c8b3305c98ac1d328895dd9a188a3b6dc861a5c8185e77d9d85b3ccb184d2c17584d0ab2d848b98f3841693fa84135e9582e694cb
  | 7, 3 => 0xf45693a4f3c7c120f303c3f4efb5a3deef2e9b0feeca28f2edacebacece124ddec58a0dbebed4b1aeb500845eb047504eade399ae7c6b1e2e6a45857e66acd38e604fcffe5f93c5de55c65b4e4386609e1f09bdde1df1b87e17cf3aadd44ebefdccedae9dc851221dc5b1b28dbff73e2db7c6105db3264eddb2c04c2db08c38bda067d68d753c3f4d5e14379d3e57a00d175aa0ed111535ad0bc3a17cdef810bcd52d7cdcd1d75a2cc766c05cb41d630cad7f953cab0ad57c98e47ffc88323f1c8357a45c82a4e78c753aa54c5eaeea0c5ca4838c58557c3c48f09f6c1645d2cc060a091bfa320febf75efa6bebd2cbbbe2c3e52bdf9dc12bc0e880fb970b8a9
  | 7, 4 => 0xff123350fee14d72febb539efb23d5c7f9dd0963f99e9bb1f63b5758f542c7dcf4c886ecf46969da
  | 8, 0 => 0xf92dd199f61649e1eab44034dcc8f24bd43a869fc68acfd0c0a94172ba47a138b749d50ab158ad0f9437159c8f8b65ae8302b3d677cbd18262a89ff75b40b6ca59e4d22044efaef6448b58423e51fe3b3d084ce73ba45360196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aa00aa00aa00000f0f55555f5f00000f0f00000f0f
  | 0, 1 => 0x1f1f1f1f1f1f1f1f11ff11ff11ff11ff0fff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f0aaa0aaa0aaa0aaa05ff05ff05ff05ff
  | 0, 2 => 0x373737373737373733ff33ff33ff33ff33cc33cc33cc33cc33333333777777773333333333ff33ff33333333333333332a2a2a2a2a2a2a2a22aa22aa22aa22aa
  | 0, 3 => 0x5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa557755775577557755555f5f55555f5f55555555555555553f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 0, 4 => 0x88888888888888888888888888008800888880808888808088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 0, 5 => 0xaa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00a000aa00a000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a080a080a080a080a000a000a000a000
  | 0, 6 => 0xaaaaa000aaaaa000aaaa8800aaaa8800aaaa8080aaaa8080aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88a080aa88a080aa80aa80aa80aa80
  | 0, 7 => 0xc0c0c0c080808080c000c000c000c000bbbbbbbbbbbbbbbbafafafafafafafafaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa080aaaaa080
  | 0, 8 => 0xccccc0c0cc00c000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc00cc00cc00cc00c8c8c8c8c8c8c8c8c800c800c800c800c0c0c0c0c0c0c0c0c0c0c0c0c000c000
  | 0, 9 => 0xccccccccc000c000cccccccc88888888cccccccc88888080cccccccc88008800cccccccc80808080cccccccc0c0c0c0ccccccccc00000000ccccc0c0ccccc0c0
  | 0, 10 => 0xe8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ddddddddddddddddcfcfcfcfcfcfcfcfccffccffccffccffcccccccccccccccccccccccccc00cc00
  | 0, 11 => 0xee00ec00ee00ec00ecececececececececececececa0eca0eaeaeaeaeaeaeaeaeaeae8e8eaeae8e8eac0eac0eac0eac0ea00ea00ea00ea00ea00e800ea00e800
  | 0, 12 => 0xeeeee000eeeee000eee0eee0eee0eee0eecceecceecceecceecceccceecceccceeaaeeaaeeaaeeaaeeaaeca0eeaaeca0ee88ee88ee88ee88ee00ee00ee00ee00
  | 0, 13 => 0xf0f0f0f030303030f0f0f0f000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000eeeeeeeeeeeeeeeeeeeeececeeeeececeeeee0e0eeeee0e0
  | 0, 14 => 0xf5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f080808080
  | 0, 15 => 0xfaf0faf0faf0faf0fac8fac8fac8fac8faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f888f888f8f0f8f0f8f0f8f0f888f888f888f888
  | 1, 0 => 0xfcfcfcfcf8f8f8f8fcfcfcfca8a8a8a8fcccfcccfcccfcccfcccfcccf888f888fc00fc00fc00fc00fafafafafafafafafafaf8f0fafaf8f0faf8faf8faf8faf8
  | 1, 1 => 0xff0fff0fff0fff0fff00ff00ff00ff00ff00f000ff00f000fef0fef0fef0fef0feccfeccfeccfeccfcfcfcfcfcfcfcfcfcfcfcfcfcf0fcf0fcfcfcfcfc00fc00
  | 1, 2 => 0xffaaf0a0ffaaf0a0ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff80ff88ff80ff88f080ff88f080ff80ff80ff80ff80ff55ff55ff55ff55ff33ff33ff33ff33
  | 1, 3 => 0xffccffc0ffccffc0ffccf0c0ffccf0c0ffcca080ffcca080ffc8ffc8ffc8ffc8ffc8f0c0ffc8f0c0ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffa0ffaaffa0
  | 1, 4 => 0xffff5555ffff5555ffff00f0ffff00f0ffff0000ffff0000fff0fff0fff0fff0fff0fff0aaa0aaa0ffe0ffe0ffe0ffe0ffccffccffccffccffccffccaa88aa88
  | 1, 5 => 0xfffff000fffff000ffffe0e0ffffe0e0ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0aaaa8080ffffa0a0ffffa0a0ffff8800ffff8800ffff8080ffff8080
  | 1, 6 => 0xffffffff33333333ffffffff0f0f0f0fffffffff00000000fffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ff00f000fffff0f0aaaaa0a0fffff0c0fffff0c0
  | 1, 7 => 0xffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffff88888888
  | 1, 8 => 0xffffffffff00ff00fffffffff000f000ffffffffcc00cc00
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
  | 3, 0, 0 => 0xc25a51394b5a5785a4c2b35a274b55843394
  | 4, 0, 0 => 0xb88e7b51395b57462512d5b27451392d5b58e4342395b59c8e43395b373512d275b5b38e5a275b5825f51395b58e5b43395b58e5b51395745150392d5b5b38e43325b58e8163515007351392d4c2b35a513a5c25141392d5
  | 4, 0, 1 => 0xb58e8262515b58e4339255ac8e745c4e5b5a578412d500b58e431b4c2a5552d2758e735139275b374502d275a58e84413a5b5a555452d5c2b3412d275b574595135500b54339074b37351392d5a57a74512d500b58e39174
  | 4, 0, 2 => 0xb5988e43395b59e8e433a5ab8e745c5158e745039275b59b8e433a5b5a174623a5b59874643a5b5a56b5a275c2a5745a275c27f51392d5c28e41392758e7351392d5b58e5a51395b59474693a5
  | 5, 0, 0 => 0xaf8e7451503a6b5a58e78413a600b38e733a125b5988e8251396b5a57c7451326b59e8e82513a6a58874513a2d6c2a574652d276b5938e74513a6c28e745139276c2ac74513a2d6b38e74503a27600a5a36b513a5b5aa8e7451326b5a58e5c412b6c2af8e51413a6
  | 5, 0, 1 => 0xbe8e7451392d6b5b39474513a6c18e74513a37600b18e74511a5a58e745c4e416b58e7467513a600b373513a2d5b38e7351483a6ac8e744e413a6008e74513a015b58e8251392c6b5b38e7e513a6b3b18e51413a6c2b351413a2d6aa8e74514e3a600b5a58e511f5
  | 5, 0, 2 => 0xb5ac8e745c276b5a59955512d6b5a5a478513a6b58e745139326b59d8e74513a6b5b38e412d276c2a555513a2d6b5b38e8251326bb8e7451392d6b5b38e4139276b58d7451392d6b37451503a2d6a58e874e413a6b18e7451413a6b18e74513a276a58e87513f3a6
  | 5, 0, 3 => 0xa57449442d276b5b39c8e433a6b58e41342a276b5b38e44433a6b58e6d513a386c28e7451392d6a58e745e4b3a600b58e8239125b38e5150413a6b38e744e483a6c2aa8e51413a6008e73513a005aa8e74514b3a6a57451502d276b5745f513a39600b59e74443a5
  | 5, 0, 4 => 0xbe8e51413a396b58e6d513a396b38e5150403a6b58e746351366aa8e7451503a600b38e4e413a500b58e7468275c2a574512d2b6b5a58e552d276b3b274513a2d600b373513a0758e74514e3a396b38e7451473a6b58e825144396a58e74502d276b5b38e43423a6
  | 5, 0, 5 => 0xc2a5745a513a6c2b39a51413a6b58e745137276c28e51413a396b5a18e825139600b5a5513a0c500b5b38e3a175b5b3a18e433a6af8e74514f3a6ab8e7451413a6c28e74513a376b18e74513a2d6b3b28e51413a6b8b38e7b513a6c28e74513a366b5a5745941276
  | 5, 0, 6 => 0xbf8e745139276b5a174443a396008e73513a395b59874513a2c600b5825139075b5ac7459513a6b38e7450483a6b5a599745a51600b58e5143395bfac8e745c516b58e8151443a6b5a56b5a513a6b58e74513a316a58e8951403a600b5b3433a075b58e826951396
  | 5, 0, 7 => 0xb5b38e805132600b38e73511a500b5a5743a155b5a58e745a276b58e7f51392d6a58e745d513a6a58e74654c3a600a574502d275b58e74643a396a57465503a2d68e7451503a396a58e4e413a2a600ab8e74513a5b58e7b513927600c27451392d5b5a58e7443326
  | 5, 0, 8 => 0xb5a57461512d6b28e74513a396b88e745139276b5987451392d600b58e82511b500b5a574511d5b18e7451483a6a5744e443a2d6b5a58e57413a6c2b374512d276b58e74693a256b38e73513a276b58e74513231600b18e743a125a57473512d276b5b39574512d6
  | 5, 0, 9 => 0xb5b38e5a513a6b5a57445412d6bf8e7451392d6b58e745c51356b58e744839276b58e5141392d6bba58e55513a6a58e85744f3a6a58e6b4e413a600b5a58e3a18500b18e51413a5b58e7462513a6b58e825139256b38e744e413a600b18e513a0a5a58e8474513a6
  | 5, 0, 10 => 0xc2a574412d276c2b37451392d6a57f73513a2d6b5a56b66513a6b38e73513a2d6b38e73513a39600b174513a07500b58e4139275b5a59579513a600b5a58e74215a58e7a74513a60000b58e43394c08e74513a366af8e74514e3a600b59774512d5b5a57874512d6
  | 5, 0, 11 => 0xb28e7451483a6b5ada174633a6b5746b51392d600a58e86413a58e74514d3a396b5745144392d6b58e74693927600a5a074443a5b5a57465452d6be8e745139276b59474513a396c2b37f513a2d6c2b38e413a276a595746e512d6b5a56b412d276
  | 6, 0, 0 => 0xc28e74513a396b5aa8e745e513a700a58e514a3a0a6bfac8e7451413a700b5ac8e743a126b5b38e7451453a7a58e7472513a277b5a58e8a413a07700c2a5743a2d12600b58e7468513a6b5a58e55513a2d700a58e7472511a6b5b39f8e74513a700b5a582512a076b5a5a46b6a513a7a58e746b514e3a7
  | 6, 0, 1 => 0xbaa58e74513a2b700c2ad8e74513a600b5a574513a08600b5b38e3a120a600b7a58e3a120a6b8a58e74413a277b5a5745951413a700bfaf8e74513a600b5af8e51413a600b5b37460513a6a58e7451503a2a7b5b37451443a2d700a58e514e3a0a6bfa58e745c5141700b5a5a1743a16600b5a599742d126
  | 6, 0, 2 => 0xbfa58e511a0a600bfb38e743a126b5a58e74513a11700b58e74513927600b5b38e413a12600b5b38e763a12600b5a5741a12076b5a58e80745132700a58e7473511a600b5a574513207600b5a58e513a0f6b5b3746b513a2d700a58e74503a27600b5a575513a05600c2a58e3a120a6b58e74513a39127
  | 6, 0, 3 => 0xb5a58e74512d2b700c2a5513a2d0a600bfa5a46b513a6b5b38e74513a25700b5a58e8a3a196b5b38e5144413a700bfa58e6d513a600b58e743a12006b9a58e745e513a700c2b38e74511a6b8a58e74512d277b5afa18e74513a700b5a59a6b513a6b5a57451442d277a58e7473513a277b5b3958e74513a7
  | 6, 0, 4 => 0xa58e8674513a600b5b38e513a19600bfac8e74513a600b5aa8e743a12600b5b48e74511a6b5a5a47460513a700a58e74513a136c2a58e6b51413a700b5af74513a076bfb38e7451483a700b5a599512d0a6b5aa8e74513a07700b5a78e741a126c2b38e7451413a7c2b38e74513a277b5a5746b512d277
  | 6, 0, 5 => 0xb5a56d513a076a58e7451503a26700bfb38e513a0a6b5af8e7d74513a7b5a58e413a2a27700b5a5511a0a07600c2a5743a12076b5988e74513a39700b5b3743a1207600b7a5743a12076b58e74513a392d7b5a58e56513a07700bfa58e8a413a6b5a58e74513a09700a58e74503a12600a574514e3a076
  | 6, 0, 6 => 0xbba58e7465513a7a58e7472513a2d700b6a58e3a120a600bf8e74513a00600b58e51413a006beb38e74513a39700b5a78e511a0a600b5a5a1443a0a600a57451503a2d6a58e746b51503a7b58e74513a392c700b5a57c743a12600b5a574513b02600bfb38e51413a600c0a5a174443a600bfa574511a076
  | 6, 0, 7 => 0xb5b3513a0a07600a58e51503a0a600a58e744e443a6bca58e74513a32700bfa5a174443a6bfb3a18e74513a700b5a58a413a07600c1af8e74513a6c1a58e8574513a7b5a58e745a513a7b5a5a47d6b513a7b5a58e7445413a700b5a674513a076c2a58a74513a2d7b5b39a8e51413a700b5ac74513a076
  | 6, 0, 8 => 0xb5b38e74513a027b5b38e74513a327b5a58e746a27077b5a58e74513a2f70000b18e74513a500b5978e74513a600bfaa8e74513a600b5a78e743a12600b5aa8e51413a6b5a58f74513a2d7bbb38e74513a2d7b5b38d74513a2d700c2a5513a0a07600b59e8e74513a6b5a58e7874513a7b58e7451413a357
  | 6, 0, 9 => 0xb5aaa18e74513a7bba58e74512d277b5a98e74513a277b5a58e74513a2e7b58e74513a39077b5a58e7b513a23700b574513a0700600c1a5a46b513a6a58e74514c3a2d7b5a58e74513a307b5b38e7468513a7a58e7473513a2d700bfb374513a076bfa58e74513a2b700b5b351413a07600b58e7451392d6
  | 6, 0, 10 => 0xa58e7470513a277b5a5997f74512d7a58e8774514e3a7b5a58e6b413a27700b58e743a3912600b5a774511a076b5b38e8d51413a7c2a57f74513a2d7b5a58e74433a127c2a58e74413a277a58e74514e3f3a7b5a58e74463a277c2b38e74513a2d7b5b38e74413a27700b5b38e823a126c2b38e74513a397
  | 6, 0, 11 => 0xb5a5a17c74513a7c2a58e74512d27700bca58e7451326b5b38e74512d27700b5af8e74511a600b5ae8e56513a6bfa58e74513a33700a57451503a076b58e7451443a397b5b38e74513a037b5b38e74513927700b9aa8e74513a600b5ad8e743a126b5b38e8251443a700b5aa74513a07600b5a574523a036
  | 6, 0, 12 => 0xb7a58e741a12600a58e74723a12600b5a58e513a0b600b5b38e7451326b5a59274513a277bfa58e51413a2a700b5a58e6a270a6b5af8e74513a27700a58e74514e1a6b5a58e74513a10700b5a556513a076b58e746b513a397b58e7451483a397a58e7472513a07700b58e74513a35600b58e74513a366
  | 6, 0, 13 => 0xb5a59574512d27700b5a560513a0a6c2ac8e7451413a700b6a5513a0a07600c0ad8e74513a600b5b08e6d513a600b5a5a46b511a600b58e513a390a600b5a58e6d511a6b5b38e74513a2c7a58e74514e413a700b58e74513a37600c2a58e741a126b5a58c7460513a700b5b38e741a126b5b38e51413a1a7
  | 6, 0, 14 => 0xb38e74514e3a600bfad8e74513a6b5a58e74513229700b5a774513a07600b5ada174443a6bfa57451443a2d700a58e74733a12600b5ac8e74511a600c2af8e74513a600bf8e74513a396b8a58e74513a24700b58e51413a396c2a574513a2d0a7b5a5a46b513a277b5a88e74513a277b5a59574513a2d7
  | 6, 0, 15 => 0xb5a18e74513a39700b5a5746a2707600c2a58e511a0a6b5a58e7e74513a7b5a5997451412d700b5b38e511a0a600c2b38e743a12600c2a574513a1e6b5b3a18e82513a7bfa5746b513a2d700b7b38e743a126b5a56b51413a2d7b5ac8e74513a27700bfa58e3a120a600b5a58e8a411a6c2a57451413a2d7
  | 6, 1, 0 => 0xb5a58e7451322d700b5b382513a07600bfb38e74511a600a57473513a2d600b5b38e51411a600b5b38e51433a6b5a58e74433a177b5a58e825e512a700b5a59274513a600b5b38e6d513a6b58e7469513a39700b5a574513a066b5a5a17463443a700b5a59974511e6a58e746b514f3a700b5a57451452d6
  | 6, 1, 1 => 0xb5ad74513a07600c2ac8e74513a600b5a58e413a2b600b5a574513a046bfa58e6b51413a7b5a58e7466513a700b3b18e74513a600b5a58e8251206b5b38e7b513a27700c2b374513a2d6b5b39e8e74513a700b58e74511a006bfb38e7451413a7c2b38e7451483a7bfb38e74513a27700b574513a39076
  | 6, 1, 2 => 0xb5a58e7451322a7b5a58e74433a077b58e8d74513a397b5a58e79513a277b5a58e74412d277c2a574513a2d12700c2a58e8a413a6b5a58e82745132700a58e8874513a600b5a59574512d600b5a5a174441a6a5a18e7472513a7b5b38e7451392d700b5b39974512d600b5a53a120a07600b5a574513a0e6
  | 6, 1, 3 => 0xc2b38e51413a6b5a58e82512a077a58e74514e3a2d7b5a5997465512d700c2a574511a076b5aa8e74513a277b5a59074513a2d700b5b374511a07600a57472513a07600a58e7451501a600c2a574512d276c2a57465513a2d7b5b38e7f513a2d700bfa5743a1207600c2b38e513a0a600b5aa8e74511a6
  | 6, 1, 4 => 0xb5b3a174443a60000b38e73513a500a5a38e74513a6b5a58e745c41277b5a59c8e74433a700a58e746f3a126b5a58e6d513a2d7b5a58b7c74513a7b5ac8e74413a27700b5a5a4513a0d600c28e74513a006b5a58e7444433a700b5a58e822a126a58e745150413a7a58e7451503a27700a58e74513a146
  | 6, 1, 5 => 0xb5ac8e74513a2d7b5a59674513a2d7b5a58e826d513a700b58e74513a1b600a58e744e413a600bfa5513a0a07600c2aa8e74513a6b8b38e74513a277b5af8e8574513a700a57473513a076a58e74514e3a2a700b6a58e511a0a6a58e897451503a7b58e7451443a367b5b38e7460513a7b5a58e7443423a7
  | 6, 1, 6 => 0xb58e74513a39257bfb38e74513a397b5a5a4856b513a7b5b38e51413a397b5a58e746a270a7bda58e74513a33700b5b38e56513a6b58e746b513a377b5a58e8a413a2d7bfa58e74513a32700c2b374513a076c2a58e74513a2b7b5a58e74652d277a58e745150403a7b5a58e746a2722700b38e7451503a6
  | 6, 1, 7 => 0xbe8e74513a39600b58e7451391a6b5af8e746a513a7b5a5a18e74433a7a58e7471513a2d7b5ac8e745c513a700b5af8e743a126b58e74513a391b7b5a58e7b413a277b5a58e746b51327bfa58e74413a277bfb38e74513a2d7b5b38e74483a277b5b38e51413a2d7b8a58e7b74513a7b5ad8e7463513a7
  | 6, 1, 8 => 0xc2a58e51413a2a7c2a59a7451413a7b5a59574513a247b5a5a18e82512a700b5a58e1a120a6a58e74514b3a2a7bfa58e74512d27700b5ad8e74511a600b5a58e51320a6b58e7451413a397b58e74513a392770000b5b38e433a5b5a57460513a0a700a58e744e3a126b5a58e8a5c413a700b5a58e743a176
  | 6, 1, 9 => 0xb5b38e746a276b5a5a28e56513a7a58e7451503a2d7b5a58e74513327700b5a5a46b3a12600bfa58e74513260000b58e8251395b5ad8e74513a27700b5b38e413a276b5aa8e74513a2d700b5a58e746a226b58e8d7451483a7b5a5a48e56513a700b3b28e74513a600b5a574433a07600b5a58e74511c6
  | 6, 1, 10 => 0xa5a08e74513a600bfa58e741a126
  | 7, 0, 0 => 0xb5a574513a2d077b5a5998e74513a0a80000b5a58e746a27600b5a58e74443a12700b5a574513a0703700b5aa8e74513a2a7b5a58e74513a2722800b5b38e74513a1a7b5a5958e74513a27800bfa58e74513a2a700b5a58e51413a2a70000b5a78e74513a600b5a5918e74513a700b5a5a474513a077b5a5a18e74513a2d8b5a58e746a513a078
  | 7, 0, 1 => 0xb58e74513a39600b5a58e7451411a700b5a58e7451453a700b5a58e7451271a700b5a58e7451433a7b5a58e74513a270a800b5a58e746d513a7b5a58e746b6a513a80000b5b38e82513a6b5a5998e7451413a8b5a5a18e74513a2a800b5a58e746b3a127b5a58e8a74513a2d8b5a58e74513a1a12800b5a58e74511a0a7b5a5a18e8274513a8
  | 7, 0, 2 => 0xbfa58e743a126b5a5a48e74513a1a800c0a58e7451443a700b5a58e6a513a0a700b5a5746b513a2d700bfa58e74513a077b5a58e7b74513a27800b9a58e74513a2a70000b5a58e3a120a60000b5ad8e74513a600b5a574513a2a0770000b5a57460513a6b5a58e7451413a27800b5a57451443a2d700b5a58274513a07700b5a58e513a0a077
  | 7, 0, 3 => 0xc2a58e74513a277b5a58e74513a120a800b5b38e7451413a700b5b38e74513a277b5a5998e74513a12800bfa58e7451443a700b5a58e6b513a0a700b5a58e74513a227b5a58e7f74513a2d80000c2a58e74511a600c2a58e74513a0a70000b5b38e74511a60000a58e7472513a600b5a5958e74513a700b5b3998e74513a700b5a58e51443a0a7
  | 7, 0, 4 => 0xb5a58e7774511a700b5a57451443a07700b5a5a48e74511a70000c2b38e74513a600b5a57452513a077b5a5a18e746b513a80000bfa58e513a0a600b5a5746a513a0770000b5a5743a120760000a58e7473513a6b5a58e8a74513a07800bfa58e746b513a700b5a58e6b51413a700b5a58e74511a12700c2a58e7451413a700b5a58e7451463a7
  | 7, 0, 5 => 0xb5a5513a0a076b5a58e7d746b513a800b5a58f8e513a0a7b5a58e7451413a2d8b5a58e74513a2d27800bfa5a18e74513a700b5a5908e74513a700b5a58e74512d1a7b5a58e74513a2d0a800b5a5a18e513a0a700b5a58e7456513a700c2a58e74513a12700b5a5746b513a07700b5b38e74513a127b5a5a48e74513a27800b5a57574513a077
  | 7, 0, 6 => 0xb5a5a48e74513a128b5a58e7451443a1a8b5a58e74513a2a2780000b5a58e74433a600bfa58e8a74513a700b5a5a48e6b513a70000bfa574513a07600b5a574513a0705700b5a58e74512a1a700b5a58e74513a02700b5a58e743a1a12700b5a58e74513a32700b5a574513b3a07700bba58e74513a2d700b5a58e74513a1e7b5a58e74513a1a078
  | 7, 0, 7 => 0xb5a58e7465513a2d800b5a58e74513a03700b5a58e7454511a7b5a58e74513a2d12800b5a5998e74512d700b5ad8e7451443a700b5a5a174513a07700b5a5968e74513a7b5a58e746b513a1a80000b5a58e82512a6b5a58e745c51413a800c1a58e746b513a700c2a58e74513a2d700b5a58e74413a27700b5b38e74513a2d700b5b38e74513a397
  | 7, 0, 8 => 0xb5a58e7451413a078b5a58e74513a270780000b5a58e741a1260000b5a58e745132600b5a58e743a120a700b5a5998e743a127b5a58e8274513a12800b5a58e74511a07700c2a58e74513a2a700b5a58a74513a07700b5a58e513c3a0a7b5a58e74513a0a07800b5b38e74513a2a7b5a58e746351443a800b5a58e513a1a0a700b5a58e74512d277
  | 7, 0, 9 => 0xb5af8e74513a6b5a58e745144413a8b5a58e7451443a27800b5a58e746b511a7b5a5a18e74513a1a8b5a5998e746b513a800b5ac8e7451413a700b5a5a18e74443a700b5a58e7451441a7b5a58e7451443a0a800b5a58e74413a12700b5a58e743a2712700b5a58e76743a127b5a5a48e74513a2d8b5a58e746a513a0a8b5a58e74513a2a128
  | 7, 0, 10 => 0xb5a5908e743a12700b5b38e746a513a700b5a58e74513a287b5a58e74513a12078b5a58e8a74513a1a80000b5a58e511a0a60000c2a58e743a12600b5a58e74513a1970000b5b38e743a1260000b7a58e743a12600b5a5998e513a0a700b5a574513a1a0770000a58e74514e3a600b5b38e74513a077b5a5968e74513a2a8b5a58e746b513a278
  | 7, 0, 11 => 0xc2a58e746b513a700bfa58e7451413a700bfa58e74513a27700b5b38e746b513a700b5b38e7451483a700c2a58e7451443a700b5a58e53513a0a70000bfa58e74511a600b5b38e7451443a70000b5a5a46b513a600bfa58e74513a0a700b5a58e51413a0a700b5a58e513a270a700b5a58e7c74513a70000b5a58e6d513a6b5a58e74513a2d2a8
  | 7, 0, 12 => 0xb5a58e74513a20700b5a59974513a077b5a58e74513a272380000c2a58e513a0a600b5a58e746c513a700b5a5a48e743a1270000b5b38e513a0a6b5a59a8e7451413a80000b5a58e8a413a6b5a58e746b513a12800b5a5a18e74511a70000b5a59974512d6b5a5a18e74513a0a8b5a58e745e513a2a80000b5ac8e74513a60000c2a574513a2d6
  | 7, 0, 13 => 0xb5a5918e74511a7b5a58e8274513a07800bfa58e74513a1270000b58e74513a00600b5a57451413a07700b5a574513a2707700b5a58e743a2d12700b5a58e8a74511a700b5a58e513a120a70000bfb38e74513a60000b5b38e51413a6b5a5998e8a74513a80000b5a574511a076b5a58e74513a2724800b5a574513a0a077b5a5a48e746a513a8
  | 7, 0, 14 => 0xb5a59a8e74513a700b5a58e74513a2b70000a58e7451503a600b5a58e743d3a12700b5a58e743a2a12700b8a58e74513a2770000b5aa8e74513a600b5a58e82743a12700b5a58e74513a0d700b5a58e74513a05700b5a58e74513e3a7b5a58e74513a2a07800b5a58e7460513a70000b5a78e74511a60000b5a5a174443a600b5b3a18e74513a7
  | 7, 0, 15 => 0xb5b38e8d74513a70000b5a57c74513a600b5a58e74513a16700b5a58e74513a24700b5a574513a1207700b5a58e8374513a700b5a58e513a2d0a7b5a58e74513a1a0a800b5a58e74513a2370000b5a58e56513a6b5a58e7451443a2a800bfa5a48e74513a700c2a58e8a74513a70000c2a574513a076b5a58e827451443a80000b5b374513a076
  | 7, 1, 0 => 0xb5a58e743a1207700b5a58e513a2a0a700b5a58e74513a33700b5af8e746b513a7b5a58e85746b513a80000b6a58e513a0a600bfa58e74513a2d700b5a58f8e74513a7b5a58e7451413a1a800b5a574513a07027
  | 8, 0, 0 => 0xb5a58e746a513a700b5a58e743a126b5a58e74513a077b5a58e74513a2a7b5a58e8274513a7b5a58e74513a2d7b5a5a48e74513a7b5a58e74513a12700c2a58e74513a600b5b38e74513a6b5a58e7451413a7b5a58e74513a27700b5a58e74511a6b5a58e74513a0a7b5a5998e74513a7b5a58e74513a1a7
  | 8, 0, 1 => 0xb5a58e8a74513a700b5a574513a076b5a5a18e74513a700bfa58e74513a600b5a58e513a0a6b5a58e746b513a7b5a58e7451443a7
  | 9, 0, 0 => 0xb5a58e74513a6
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc07f07f80ff0001cc07e07d80ff0001c007007c00f80001bc06f07f80ff00003000f07200e700018c06e00d801f000000f8fff27fe7000000f8f0001f07
  | 0, 1 => 0x3e7ff9ff83ff070033ff07fcffe0ff000ffcfff3ff9fff000fc0ff03fc1ff8000ffcfff38f9f1f000e3cf8f3839f0700018c3ee00d871f000ffcc7f3ff98ff
  | 0, 2 => 0x3fffff1f8fff180033ff3ffcffe7ff00323338fcf267e70033cf3f0ffffff80033cf3f0cffe7ff0033cf3f0c8de71800018c3ee00d871f00018c3ee00d871f
  | 0, 3 => 0x304f39ec71e7e7003fffc7fffff8ff003f8fc6ef8df81f003fffc71ffff8f8003e73f9fff27fe7003e73c11ff278e0003fffffff8fff1f003df3c7ff0e781f
  | 0, 4 => 0xe000000700000000e0000000000000000000000000000000000000000000000000000000003fffff1ffffff8000dbcfe137f9ff8003e7ff9fff3ffe7
  | 0, 5 => 0x18c3e000d871800000c38e00187070000003800000700000000000000000000018006e00c001f00018006000c001800000000000000000000000000000000
  | 0, 6 => 0x18c00000d800000018c00000d800000018c00000d800000018c00000d80000001803e000c071800000038e000070700000000000000000000003800000700
  | 0, 7 => 0x33cf3fec8de71f000fbcfef38f9f1f0001fc3ff07f87ff00018c3ee00d871f00018c06000d801800018c00000d8000
  | 0, 8 => 0xc300003000000000c00c0037018e0000c00c0e3001807000c00c00300180000000000e07000e7000000000000000000000000007000e00000000000000000
  | 0, 9 => 0xc30c0f0000000000c30c0f0000007000c30c0f0000000000c30c0f0000000000c30c0f0000000000c30c0f3021807000c30c0f0000000000c3000037200e0
  | 0, 10 => 0x18006e07c00ff00018006007c00f800000000007000e0003e73c1fff278e7000e3cf8f3f39fe7000dfcc7f37f98ff000c30c0f37218e7000c30c0f3001800
  | 0, 11 => 0xc00c003001800000db0c6f37e18ff000db0c6f30c181800018c3ee07d87ff00018c06e07d80ff00000038007007e000000038000007000000000000000000
  | 0, 12 => 0xdbc00037f8000000d80fe037c1ff8000c30f8f3721fe7000c30c0f37218e7000d8cfee30d9f1f000d8cc6030d9818000c00f8e3001f07000c00f803001f00
  | 0, 13 => 0x31c3070c0c60180031c30700000000003003000c7060e0003183060c0c6018003003000c006000000dbcfef37f9fff000dbcc6f37f98ff000dbc06037f80f8
  | 0, 14 => 0x3ff3c71ffe78f80033cf3f0cfde7f80031ff07fc7fe0ff0031c3070c7c60f80031c3070c0060000031c307000c00180031c307000000000031c30700000000
  | 0, 15 => 0x31c33f0c7c67f800300338ec7067e700318f3eec0de71f003003380c0067000031c307ec7c60ff0031c307ec0060070031c3070c7c60f800300300ec006007
  | 1, 0 => 0x3df3c7fc7c60ff003df3c7f00c001f003c33c0ff7278e7003c33c0fc006007003c03c00f0078000031cf3fec7de7ff0031cf070c7de0f80031c33fec7c67ff
  | 1, 1 => 0x3e3ff8ff83ff07003e03f80f807f00003e03000f806000003dc3ff0f7c7ff8003c33f8ff727fe7003df3c7ff7e78ff003df3c7ff7c78f8003df3c7ff007800
  | 1, 2 => 0x3f8f060f8de018003f83fe0f8c7f18003e03f8ef807f07003e03f80f807f00003e03000f806000003e03f80f807f00003e73f91ff27fe0003fcfff0f8dff18
  | 1, 3 => 0x3e33f80ff27fe0003e33000ff260e0003e30000ff20000003e03f8eff07fe7003e03000ff060e0003e03f80ff07fe0003f8ffeef8dff1f003f8ffe0f8dff18
  | 1, 4 => 0x3fffc11ffff8e0003ffc070fff80f8003ffc000fff8000003fc3ff0ffc7ff8003fc3ff000c0718003f83fe0ffc7ff8003e33f8fff27fe7003e33f8f0000707
  | 1, 5 => 0x3fff000fffe000003ffc060fff80f8003ffcc00fff9800003ffc000fff80e0003ffc00000d8000003ffc060fff8018003ffc000fff8000003ffc000fff8000
  | 1, 6 => 0x3ffffffc8de718003ffffff3839f07003ffffff0000000003fffc71ffff8f8003fff070fffe0f8003fff070f806000003fff07000d8018003fff000fffe0e0
  | 1, 7 => 0x3ffffff00d871f003ffffff00d8018003ffffff00c0718003ffffff0000707003ffffff0000700003ffffff00c001f003ffffff00c0018003ffffff0000007
  | 1, 8 => 0x3fffffff807f00003ffffffc006000003ffffff3001800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf403b05680ad0000f403b05680ad0000e003305400a90000f403b05680ad0000f403b05680ad00009402a016802d000000484a2059420000004840000902
  | 0, 1 => 0x61c68c1838d060000f403b05680ad0006fc6bf1d78daf0006e86b71d50dab00061c68c1838d0600061c68c1838d0600069c6ae1978d2f0000f403b05680ad
  | 0, 2 => 0x130934048926100013fd37b4dfa6bd0013fd37b4dfa6bd001309340ea9765000130934049fa63d001309340489261000171d7cc58baf1600139d36a49fa63d
  | 0, 3 => 0x2e7ee9dbe3ddc60028f683ba76d0ed00289682aa36d06d002862811a6050c0002862c95a6059c2002862811a6050c000171d7cc58baf160015155cc50aab16
  | 0, 4 => 0x4944ae116892f0004944ae100090200049402a116802d00040048410009020000800220140029003b6bb51ee976d0003b6bb51ee976d0002e7ee9dbe3ddc6
  | 0, 5 => 0x17097c45892f1200171d7cc58baf160017097c45892f1200170934058926100015955ee51eab3f00118116241c223900118116241c22390011011404082210
  | 0, 6 => 0x179d34859fa61400179c68c59f8d0600179c22a59f842d00179c20859f84040017897e659d2f3b00179d7ee59faf3f00179d36a59fa63d0017897e659d2f3b
  | 0, 7 => 0x28e283305400a9002802800a20504000179d7ee59faf3f00179d7ee59faf3f0017fd7ff5dfafbf00179d7ee59faf3f00179d36a59fa63d00179d36a59fa63d
  | 0, 8 => 0x2cf683bb6050c0002ce2cb7b7459eb002c96caeb36d96f002c02c84b205942002cf6cbfb76d9ef002c02c84b2059420028e2833a7450e90028e2833a6050c0
  | 0, 9 => 0x2cf6cbfa6050c0002cf6cbf15689af002cf6cbf15680ad002cf6cbf1400982002cf6cbf05400a9002cf6cbf1428986002cf6cbf0400080002cf683bb76d0ed
  | 0, 10 => 0x3df7dfff7efbff0039e3973e7c72f90039e3973e7c72f9002cf6cbfb76d9ef002efeebfbf7ddef002cf6cbfb76d9ef002cf6cbfb76d9ef002cf6cbfb6059c2
  | 0, 11 => 0x3f0bfc4fa97f52003df7dfff7efbff003df7dfff7c7bfb003fffffffffffff003fffffffffffff003febff7ffd7ffb003f0bfc4fa97f52003f0bfc4fa97f52
  | 0, 12 => 0x3fffb48ffff654003febff7ffd7ffb003fffffffffffff003fffffffffffff003f9ffeefbfff7f003f9ffeefbfff7f003f9ffeefbfff7f003f0bfc4fa97f52
  | 0, 13 => 0x39e397344822900039e397304000800039e3973e7c72f9003983962e3c7279003903940e287250003fffffffffffff003fffffffffffff003fffb7bffff6fd
  | 0, 14 => 0x39e3973e7c72f9003bebb73efd76f90039f797be7ef2fd0039e3973e7c72f90039e3973e6872d00039e397345c22b90039e397344822900039e397305400a9
  | 0, 15 => 0x3febff7ffd7ffb003fffffffffffff003f9ffeefbfff7f003f0bfc4fa97f52003df7dfff7efbff003df7dfff7efbff003de3df7f7c7bfb003d97deef3efb7f
  | 1, 0 => 0x3df7dfff7efbff003df7dff55eabbf003df7dfff7efbff003df7dfff7efbff003d03dc4f287b52003fffffffffffff003fffffffffffff003fffffffffffff
  | 1, 1 => 0x3f1ffccfabff56003f0bfc4fa97f52003f0bb40fa97650003febff7ffd7ffb003fffffffffffff003df7dfff7efbff003df7dfff7c7bfb003df7dfff687bd2
  | 1, 2 => 0x3f9fb6afbff67d003f8bfe6fbd7f7b003f9ffeefbfff7f003f9ffeefbfff7f003f9fb6afbff67d003f8bfe6fbd7f7b003f6bfd5fe97fd2003f0bfc4fa97f52
  | 1, 3 => 0x3fffffffffffff003fffb7bffff6fd003ffd36afffa63d003fffffffffffff003fffb7bffff6fd003febff7ffd7ffb003f9ffeefbfff7f003f9ffeefbfff7f
  | 1, 4 => 0x3ffea19fffd4c4003ffc23bfff84ad003ffc208fff8404003febff7ffd7ffb003febff75dd2fbb003febff7ffd7ffb003fffffffffffff003ffffff5dfafbf
  | 1, 5 => 0x3fffb48ffff654003fffb7bffff6fd003ffee8cfffdd46003ffea3bfffd4ed003ffea3b5df84ad003ffd36afffa63d003ffc68cfff8d06003ffc22afff842d
  | 1, 6 => 0x3ffffff4c92690003ffffff1c38d86003ffffff0400080003fffb7bffff6fd003fffb7bffff6fd003fffb7bfe976d0003fffb7b5dfa6bd003fffb7bffff6fd
  | 1, 7 => 0x3ffffff5dfafbf003ffffff5dfa6bd003ffffff5dd2fbb003ffffff5dfafbf003ffffff5c92f92003ffffff55eabbf003ffffff45c22b9003ffffff15689af
  | 1, 8 => 0x3fffffffe97fd2003ffffffe6872d0003ffffffb6059c2
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 195 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wireD_ok_all_192 : ∀ i, 192 ≤ i → i < 195 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 192 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 195 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32)) (range_split wireD_ok_all_48 (range_split wireD_ok_all_64 wireD_ok_all_80))) (range_split (range_split wireD_ok_all_96 (range_split wireD_ok_all_112 wireD_ok_all_128)) (range_split (range_split wireD_ok_all_144 wireD_ok_all_160) (range_split wireD_ok_all_176 wireD_ok_all_192))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 195 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 195 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 6
  | 4 => 50
  | 5 => 346
  | 6 => 1339
  | 7 => 843
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf793284fc0e2399b9a574e978336183e6709d6bc548d46b3
  | 4, 0 => 0xf7be5c88eb8c9068e3f0fd61ded398d0deb779c5db704edbda55f590d5fe9808cc065d91c82e61c7b9d053a6b8e09c38b6dbc72eb4a533c9b46822abb30d86d5afb1a656af9756aeae517d3eaacddcb4a975730da30e1247a2b518de99cf71f79898398198117d9b8f3726c08b241f598b12a2b08938141e7b4aa3f1773a1a726d9a47956993e06c688a5c4867ede5be5ed86c1450cc36814c43e1ca4200166c3f73d3833ecc5e5036d16a4e32346305173e753c10aa8ea31050db8401e5e6fb001d3ee3000830ab
  | 5, 0 => 0x2b50f04d2b38a3e3298f037d28bba7792819584927575f4f26cac02f250d5e3624ea1190234f1e2e2315996b22b06e1622a7a8fb215e43d4208651112039fdd7201ddecc1e2ff7751d0fe5cf1c73fc3b1b8989a61b81b9fa1a7c3dae1a51c65919f11dc319518e11191ec291175e189b16b6989c15f6728a1441a442140546401368cfb612d27a5f1270f9f8108e812e107262230eff6b500ea00da40e566fdd0de4fa420c1e4d650c070cc80bde0cfd0b4821240ab11106099701520960761e089a0a2808537da7072a527506be530f06711f870655007c061f3ac3061aa5a8030e8d6702d449ce023ee92f021d122b01e1e8b301b30ac40089f92200510c75
  | 5, 1 => 0x5b9ea06a5b9e80835a122fc85944ae06591d85f358c921ed58bbc779578fc58656be473e5692001e55c5bf5555b377c554f05d0554d9673354d303ce5431440a53e991cc52f97e2f52628915517d8346509bedc44f9ffe484f7a71f34f41a7694e77daf94e3dd0804e3002d64dcd827f4ccebaf34adad9e8492c69db46e168cc459e12e942ea14c142b1594c429c0e98421771343eedc1c13eed89273e6b84603e1221fe3cf2e2353c2cb77c3b903f9d39f97d6639259bc138cd6df43875e8f837f439713753c89536287075360d5e133521aa0133c2edd331d56fc2315d5d8a314f495030ee18a530e60d0330d594412d4ba9152cf41d7a2ce75eeb2c0359d9
  | 5, 2 => 0x8ac0b2588939c7d388ce1bd888359a4586bb7fd4861b4a9783e5cc1c83c724b083937cab811d9dc48106840180bc5ddc80a396f17ecd0da07dd81e197dd3ac147cfd810f7ca40c377b8789207a8b435e7a028f3679d907e279a9c3097994b0f17966815477078f6976691a9d766154a8763d7dbd7371638f733a3be47328a61f72a3eaae7207df0c712053e1708f253b6ff818bd6fbcb0ff6f9ac3566ee4b2b06d4fd45a6b213bd06a4e4f4469904ec9691cda3d6873b70d681cae5267c615e466f28c9d66d1f70a64215e8863d9effb63c1af1d63616d24634cace662854b9c61ef64306122afa5606933155fe30ca35fc596ec5f25ee9c5dc2758a5db291ba
  | 5, 3 => 0xbe26d406bc5afa28bbb3b5aabb74dca3bacc7519baad9d3dba5a7cd9b9d9e2b3b970b8a9b954999eb8d4b2f5b82f1098b7c1a8a9b56d1e14b496c7adb46b3cb5b3ed3aa2b368490ab35586fcb280d071b264b166b248268db1441e8bb1096179b08fc139b0203baab00d3c20af2c531caf1b89aaac146e79ab1679aaaa111ceda9c53c00a890d6b4a629c7b8a5fafbcaa4ebd164a3c6295ea376bd01a362c048a3394680a1d21ccba1ad85a8a06afe039ccae1b59ad628749a6af55a98ae5d4b95db7e3995095bb2938671099372a15992de39a892d1bbd19283396f91f33dbe91c82fb291ba1ff89145be7a904de49c8f3e09288d9c56ba8d7562318c0a83f3
  | 5, 4 => 0xee34757eee31f5d6ee192305ee09bea0ebed4b1aea76f9e3e8ca1a6ce881c883e7fdb8e4e69472d1e57182ede549ea9ee4fbc62fe3cf141ce340ab08e2a6a9b4e28877c0e20d235de1fa4a57e095f143e06728afdf0b4405dd9db31bdc4ce392dc41ce71db136fa9db0eb425d7e9990fd74dfad6d7127a8ed6c4bf1cd66f7a80d5ca74f4d3b0c1f8d371bbf3d36eb178d1dfbe43d1179472d08d79afcfb73839cf334909cdf23672cc108a06caca678bc9a5ba42c94b9e02c92b086fc8b4d9abc8a602c8c6bb9c42c67cb4afc5e610b9c5339db6c4ed0040c39deb8fc38c0b4fc33ab815c2e555ccc295c247c217649ac12a88fcbfaa4ddbbf7811b0be52424c
  | 5, 5 => 0xffd8004bffaa449bff956243fed4ebf5fb98abc5fb1cc455fa0be7d8f9d6a5e6f9d16995f94d3ac8f8dc6d01f8218788f7bd7acdf6c05b26f67b6e7cf4e40ad0f42c262ff4214117f4008e11f36f7469f28db48df2078e1bf0fa4db8f0f2178eeff8eae3ef1927d6
  | 6, 0 => 0xd47df450d3a262d0d31283a0d23ea8c0d0cf8c10cc5da7e0c95bc360c2a1a3b0bd8f1a00bc581e10b577c990a837d5f0a6c80af0a4a13170a280b1809bf016b09b7834a094b957109109c0508d38c9608c28abe08b6a5ca08a1f52b082a1dbb07957a08073e6337072f6d5507183318070b6e2706ad6fad068bb8c10686757b0670b57b0612365d05efd9fd05e4af240567fa51055fb027051cab0704dab32c0475b40a0458d4230438fa7d0436b171036ccaff03457857032dcf4702fbbdeb02f2e5b2028bce24027b432e026419aa023931360220bdc801e1834201d79f5c01b30ac401a61b81013916ef0084b00c007eb388007d1f41004c3e86001b863f
  | 6, 1 => 0x1946ccc4192a054c1922a38d190f14ae190d0e0418ce2c7618c54be618bc18ae1841966d180bfcf817bc9aca17a7105d17729eb2176c3e87175f7dac1748fd5016f1fadc16ed662a16bba89a169411ed168aa442166b39b0165bdebe15f9d19d15b01190154161b014a46d6214a1cfb5146dd678145be6f1141c2a4513ced8f513c0ad1d13ab2e5f138f3c1d136a82411341152f12ded9d712566747121b2bc211ea65d811e861ff1182c6e91167e0e0113c3e2d10fafe6d10ee966510ee709e108dfb001089ab521074823b1025b3c5101b2bde1008dbbe0fb57c4d0f8e768b0f8c00b20f7422410ea563de0e5c2def0e1ddc420de4fa420ddf15ec0d6a4e28
  | 6, 2 => 0x23ed20eb233e83e622c7731c22abcb4422ab06fd22a82f63228c5bfd225a76ca2239762221d6d25821b867b52142df012090380e206cf6d720583cea2056771b20512ac52039fdd72039d1b22027e330201ddecc1fe31a881f9c44651f1ebaeb1f0d383f1f09d1041eea4a6a1ed2a98d1ed2190f1ed041e21ec054711eb424951eae09521ea30aa91e740a581df000af1dd4c8111dbd2d6f1d5224a81d3625b71d2407091d04b3a81c97840d1c8ea6f71c7301d21ba8fd461b8989a61b7a5ef31b7184981b0c122d1af080381aed17821adf81c01adf21b51ad088991aa2b16e1a6de5641a4bbb151a2cecd81a28899f19c8962419c2d80519bab7be19524f05
  | 6, 3 => 0x3187c9f6318301a13170b920312d2bf3310e074930e5231c30dd7ceb30a104553092400b308487ca303cada13020be7a301e12733007fae52f4bd80b2f4082e62f364e4c2f2226bb2f2210022e717f782e70df342e3359162e2b45302d843b932d7eac952d6425af2d5cd03e2cfda1512cf920e02ce182462cdcac942c6bcc602c20cee52c1f78e42c07334a2b4cdf842b18f9ec2b07e8d52aa392212a03539a2970ed0c293a4a23290fe47b28f2496d28d62a6228a9681d28686d50285367de283f1c4d282d84df27f773d8273ac4ac2709954426b8bfe526b6427c26804281264570c02579079a2506309b248db16a246a73c424295ab6241a1c8a23fa4a17
  | 6, 4 => 0x40221f263fa021c53f960dbe3f7152583f4b285f3f4469d73e8fb1d63e7a10813e51fe3b3db47e413d58ffe73cc98e253ca49d893c8cf5fa3bf488c93bec59143bdafbff3bcd60b43bc2caa43bb2d2c93b901f663afb8d633ab24f0e3a94aa143a8b1d073a728eb639ac62e439a6d15b3982d494395c8367394fcac63922fce73899aedb385be21d3837a200382f5c613821731d37c7183d37ab7c5a375e3c9136db17c73664453f364134b43613b823360f1ba735fdbf99359c705f3544324d35389f97342cf89b33e9f55d33e0112733982dd3338a1e193376f8993345b80a32dc26f3329818b0325325a4324c535132344619321de2bd31f5d03d318ad8e1
  | 6, 5 => 0x4b2d2a544b0cf1054ae0c4aa4ada94f34aa656694a5305234a2e2e554a03b31949a4fa0f4965d1f7494d6eaf4935b1514926b5104922e340491687ee4911807a48e7cc2148d8e04448bcadee4890284e4858573a484290cf4821a6fa47ac8bfa47a969a6477294e6473b00e646a31a044698bcb6466b7963463514bc45e12de845cd2be04596277f45379532453591d24514ac37450f94b944f4c6ba44efaef644e3171544e281d044d4d4f5448b5842447f138f43e63bc343df8d02433fa33f43358d154326ac1e43063dc342bfc82842b0ef4042856e2f423b0fde421efd3341e2d434417ae7e7411f45b940d54bdf4090fe934068fc494049694740328494
  | 6, 6 => 0x5946e8c7592a4abf58d7e68458b4a54d588ad642586d653b5867f08457fa964e57e5f938578b36a3577f45725764c21c572871f6572807ea5708882856ae1f2956803d4a56713ef95659909c5621370d55b2bce855abb408557784d65528539554fc527354d7e45d54a4efa7549d984f5450ce9253abe5c15396465d531c30925316942a5286217852352cbc51fe031651e1ddd551da19ef51bf1e3051a3b2295148472e513adfe15123fc1650f8e2894f852c6d4f5a6fd74eb504874ea46b0e4e7332bc4e6b086f4d9a5d704d4bc4ae4d28a2c64cfa2ad14cdc74604cbb6c7d4c9ed9d94c9e5ede4c2a04e94c272b804be7f4694be198184ba69ee04b3f93de
  | 6, 7 => 0x6551d3c564e4df8964c8a390647d1d576415575463de931563b6134d6397fc7263163f9b6280cd0862564a4f623de1216226436761c51f9f61891ce261713b73615bc2d76145d39d612bbfca60fb0b7460ce7e4960ce46f960a02b8a5fb4db715fae7b465f7401d15f6f9e655f25ee9c5f16df6a5f0db5c25ee698a45e71f8f65e68b93c5e3446a55df820a75db6bf415db1d1185d9e8de65d8fa1b45d8023c65d6fd37f5d1c83465c92eaa35c8bf8425c7a379c5c52e2da5c13eed55c0aab315b9966485b40b6ca5b27aa8e5b197d165accf53e5ab2002b5a9806025a85e4375a75721d5a481ec65a47b8765a1089f759f9116059e4d22059af2fc25953d7a6
  | 6, 8 => 0x70f15046706fc19e6fd3bb1e6f6d0f5f6ec324d66eb409356e6dbd796df820006df384186db56fac6d93c94c6d69a7736d5d4dc16d113c856d041d796cf070c96c55d0e46bab9a0f6b2537d36aed43bc6ae6bb576ab0f7fc6a962b2469ef6d5469be6e3d69bdac7169afc4b969904ec96974537e6949a3b26949909f692b71e3691aedb569183bbd6904c44368f7917a68f3bf60689eda7668975075688b9a63687c0e71686021f6684fbf59684402eb68025c1d67fda5b667d44f0c67cb468867ac113b6784ef806764fb6a675a6f45670064a266e4cb6d66a1c10c669265f6665f25fd664a2e4d662e0f426606f81565ff6a2e65fb4213658d8575657b3878
  | 6, 9 => 0x7d1360dc7ce36dca7cb3fb687cb3b30f7c91203a7bb243c27b9e53b07b98d07a7b8acdea7ae56f737accb8797a4f4f7b7a1a3cad79bddd7379a958fd798ccf517988b4ed7975fb40797257b3792cb174789ffcfc789be7d6784a37a47828153f78249e1f77e66c4177e18fb277a2850277732a267752f080774e66a976fe8e6376e41f8576df530676d220ec76b2c08a76ad33d276903062767d73b37634616d75f88ee475f7d78c750a6ed474f9e88474b31bd774415c4d740adec073ab9b3373536d5d732194cf7304240872c6c33e72a1f8ea728f2aeb724a4b9171f73c7071ec648171a152de718e49e471846c12712d46227125bc217120155e711aed51
  | 6, 10 => 0x8a51c6a48a4ac63f8a28d8968a02d8f689ef8b8e89ee781289df2bd489befd4b89b4ca9c89a709ca8926cb37891e422e890b12da88fdc06b8882c86f882f47c98829c04887f329e78786dcb98779fbe08737a30986d3631f86cfb2ce864f2f868628ff09861497468604fe938538450985037d4084e60b0884bd5b5584574fee840206a983a79896838cb9c883386b8d8302b3d682f7a9aa82f711c78272603e82055ac281c10bc581316cf48103242c80f4170380f382ad80d3a05280b8c97c8073565a8037d70e801009e77fdb00407faa46a77f9ad7a77f70dbad7f477c067f16f3ad7ee6b2347eb554627dd824b97db284b47d77ddab7d347ede7d19a01a
  | 6, 11 => 0x9569f9cf956457209508f13e94efa0aa94b46c49946bc22293fafceb93d611bd93c669ee9372a159936a0d26935864a693546c8d9353153f934f2dc49328fb649309a0c392f9ae42924ad308915cc98d91523c48912e86b99129b3919112ca9d90fb4b278f8b65ae8f886b718f84df1a8f40cfbb8ef463db8ed333108e92f05d8e32681b8e1df7b78e0361b88dfb65878dd3f6e38d94caf68d7f28bd8d76345a8d612d218d370bb38d3330428cbfc9ad8cbae7338ca2be7a8c937fe38c8712ec8bf4bc308bea21d78be212a78b9aa2fb8b9167418b8bfdf48b84bd408b3305c98b2da3308af32bff8a862dfd8a7d46fa8a7a9db88a78343c8a7313b78a53e242
  | 6, 12 => 0xa10aac6aa0f13b23a0a4ea16a09573c0a0737177a0731e1ea068cacba04c3d73a03644d3a01537359ffc394e9ff68bcb9ef05be89edaeba19eaa44479e8e5a969e73e15c9e5b2f2f9e59eb029e5173959e2191eb9dfea99e9def1c189ddb005a9d68a9e69d6407ef9d620ee99d47d3639d00bb7c9ce2885c9ca61f269c9c72169c4c8c909c2aecef9c0635639bd087e19bc623109bb404629ba74b6c9b9499419b5baa0a9b27740c9b0a46379ac02de29a992eb79a31aaa69a158b9b9a0181f199b836349971633f996af89e993cbbb59909d91498dbb86e98b4446b9804149497fc608297efed03978b964f976de83c96e7d77e96dc14bf96d059a3967edfc8
  | 6, 13 => 0xadede252add88a87ad9e7681aca309afac902456ac77f2fbac2bcda2ac207a85ac0b24e0abdbea2eabb3ea56ab0112adaa9e82cdaa800584aa6e821aaa63b232aa0b6834a99d8786a977c481a9629ffba94ed732a8ea807ea866c8e8a8037771a7f04528a7eaa3c9a7b0e629a76b4f4da6877131a6768364a5f2af45a5d62380a5c841a5a5c4ec06a5c26085a57e47e7a51dfaf1a4eee44fa4de8b88a4d36ceca4c3d7bca4bc745ba4ae868da4a447efa454eee0a423a887a3b1e6d4a371f62ca36665cda35c53f3a34fd1cea319b09ea2fb2a69a2dee76ea2b12677a28a6812a2669114a259f743a1af46aea1ad3066a190249aa15def42a1554f4fa1499514
  | 6, 14 => 0xbae5c1d0baab3868ba52c07eba522d4dba47a138ba395bbeba321a16ba0707adba042ecbb9bd0b95b9936a33b970b8a9b8feb566b8c7e9b5b889fd9cb8571a25b7ec80c0b7d447e6b7c3fbc4b79bb9cdb749d50ab68b64efb650d6b6b62fce1db6270e3bb6187b80b5d54461b540c9c0b4f4f1c8b4c8726fb4abb72fb4081b57b3d88913b390f841b371a607b354e1c6b328f816b296db05b27020a8b2393d07b1f2c4cbb1b8e0f6b19c21f6b183e441b106867fb0f72b05b0cc2747b0b523e8b06d94bcb0499080b0167aacaffef67faff9baf9afd780a7af9770f2af757a9daf74b14daf47659caf0f6220aef48215aecc592faeb1faadadf7ea0aadee851d
  | 6, 15 => 0xc8bf4a13c8897092c85246a6c84bbe41c808bf5dc7f3b4e4c7e9128dc7cee8a8c7ac3b62c7733f8ec74cab47c73fbf3ec711fdfbc6fa2403c6eafab3c6e85493c64be26fc5dbc5b7c5cd3b79c576664ec52d6e65c50a2d2ec4f573e0c49d09bbc483e305c4679be7c4596798c423096bc3f570d6c3248b03c2ef53cbc284c8e8c237417bc14fc581c10fd85bc0f20695c0ddf788c0aefa8cc073f7a0c047eb3fc0079a52bffff596bfebdbfebfea1328bf899f73bf654938bf3fcb31bf26ce90becb0aa5be43fa5cbe3da4c4be3bf042be2499e6be14a030be014fb1bd70ed10bcf80b4bbce537febce4ffc7bcdc53d7bbaadf54bba80b1abb9554cdbb218c32
  | 6, 16 => 0xd4161a70d3ae2201d3934a9dd37f57c6d377f4bad308a324d2e13a4cd2bd81afd2b65212d2aec811d28f24f0d277150ad26551f5d25267c8d1e2be24d1ddd35fd110c9c8d0c2ed06d08e006fd02cbf9ed012d5cdd000bef7d000b71fcfe432e3cf93d6a0cf6ae6fbcf51676bcf4405d7cf27214dcef951f5ced026a6cec2ca99ce8e225cce6b0f7bce4e34aece46d685ce404a86ce3e72c4ce0223a2cde9f7c0cd54cf9acd2cc906cd286b2bcd235e40cce2cceeccdc6cc3ccb92b8ccc766c05cc3dbb03cc0fad05cb5387c3cad5d49ecab58ebaca77f1c2ca57cec8ca478972ca46bd5aca288e20c9d74c52c9cde932c9a9e27bc9603f70c93653c2c91ee96a
  | 6, 17 => 0xde83114dde29ad41ddfe05a2dde8bf08dd9db31bdd580b4fdd45fa46dd126af1dcc8f24bdcadea1cdc2e83c0dc240b61dbea5838dbcff3f7dba5c180db98c578db9447c5db6041fadb3264eddadf0d64dad423eedab1eebedaa29e8cda951939da6c3fcbda698e85da610e3bda38631bd9c43792d9ae7c6fd982c8fbd966a9f0d8ec8c0ad8e82218d8b0d3d3d8806edfd86832f2d85bd01cd854e6dad83ed9ddd813df49d80bf947d8078597d7f17e9ad7eecd68d7e5e446d79b3601d6cbda45d6a332b4d688de89d64dbfb4d646ed65d632e366d62bd4abd602f1e3d5b44c55d5b2dadbd57a8d8cd4f26931d4ee2432d4da1c51d48edc76d43f06d8d43a869f
  | 6, 18 => 0xeaae6125eaa32936ea2c176de9f31f08e9c4d5cfe9bfc200e985e137e963f38ee8b166ede8821dd7e84b73e1e84850bee83f8ab9e82f92fee7f98424e7d98cc0e7d08ee8e738f1a8e6dc5e54e68b4962e66d1b0ae64a1105e6352adae6163fdce5f93c5de5974b33e5782921e5535629e54f2f0ae54da7b3e542f83be53c6fd6e534d5b0e5116fb3e5059c48e4fb5c23e47dfe66e41d75bce41c4477e4177f7ce3de9226e3b9be23e3a7505fe331fad0e30f184de246bba8e243723be1d015a8e1cb28dee1c79f40e16bbef4e1631c54e0b0c46fe095f143e0551cf8e0524614e017b384dfd9d4d6dfabb64adf6bcf8edf5e7ba2df460b78def80f00deb9fbbc
  | 6, 19 => 0xf59c783ef51d4b8df503c4fcf4fbad49f4eb8451f4ac399cf4ac25ecf49e69cff4857ffdf476af49f4693521f403b010f3ea8deaf3c7c120f3bca324f3504142f34bcd0cf3487b4df323257cf3188c87f30b56e7f2d2cf3cf2be845bf25dce30f24e026ef1dfc445f1d54d41f1ca0bb0f1b74c4bf111a58af0c1c55bf06bbb9ff0250989efb44acbefa703a7efa50aa1ef9d80a0ef12d323ef0fd6f5eec3dc39eeb6c0aeee39e296ee138399ee091bd4ee066d8fede5e382ed759209ed557aeded0f2146ecf00028ece05157ec81e9fbec421900ec39337dec15bfe8ebed4b1aebeaa680ebd3d22febb7756ceb8cf1dbeb34bbdaeb06b059eaf74023eaeedf64
  | 6, 20 => 0xffca90a9ffabd484ff9ff7b5ff8b7608ff764527ff49e5b7ff2ee50eff0e9ab9fec4a47ffebb539efe7745c5fe0c8f60fdfbf995fde8a02cfdaefc54fd83067ffd63e9f9fd42f7a9fd224669fcfad091fccebbc2fcae0856fcab7a8bfc9f4a2efc02cecffbd78afcfb995e04fb350750fb30815ffafd6680faeb22b7fae495a2facfb439fac5e212fa56b6befa5383a3fa4eb4bdf9bb5deaf943fd5ff8f88c0cf89e2a03f84ec1d4f8356f53f8211d7cf7b6ee0cf7a13ecff760f6a9f746bf56f7389565f71d32d8f705f1c8f6cffb88f65c75ecf64cef05f63b5758f61649e1f6045146f59f4fabf59cc965
  | 7, 0 => 0x141f8fdd140ddc3213b478a212fd05a512c7ac7e126f593f126ac74e12374acd11f546a6116093e1111d5c6110eee49c10dfc44d10bcd6ce109989db108a8de8107ac064106602d20f970d4b0ecd7e060e532e160de1f81f0dd0f89d0d60e47c0d359d660d2c2e290cf6d6570cda57470cd4669f0c9500f20c56f7340bedd9ed0b8bbf6b0b19a1d30b198ec00aeb16150a5133e10a4a180909d69a710954eda1092808eb0907828d082f241e0801277907f0d02407cb403407852a5a0769545207540f0806e4120e05c078cc058c8cb804be9b5d0499b2c1046cf47e0346c6ec03320e780327c54502fbbdeb02cb099502c4093001c0cf2f00f26ece002f4827
  | 7, 1 => 0x241a19e723fc0e4423d4986c237a559e2373bfe12315feea22f2b390225227cd2238b79e220a9a9b21d460ea21a9023c216845b4214b27412140d9ce2136416c212bd532204508b51f96edc61f505e561f28e87e1eb180c41eaec2be1d42c60e1d0c61251cdca4e31c91f0b51c8d2d2f1c7f660e1b9b06e31b92f38f1ae554351a6beff41a52295d1a51558f1a4426601a2efa081a28899f19edd2a919e4b47719c2d8051983ef5b196926bf18ed5c0818b98c201867ad14184d71d418097fbf17c028151773f915175be9b21723715416ff67ae16ed244d169f5cd9169ad4dc1658ec5615dadce1159b56a615571efa14f312d414c25be714755aa71439cce4
  | 7, 2 => 0x377463e7375c328c372ddac836aa157735db239335a833393578c84e356e0b5e33c0c90033ac49493361156032db8bcc32c96d1e32ba0bc332b9d019325683a631c32ec331b30d7c31701ec5315f0dca3116eaad30a9414830a33131307f0a6530797d6f30452eee30187380300c253e2ff1212a2ff00c9c2fd35fd92ee5f83b2ea7d59d2dbb214e2d8044ba2d6782ad2d5cd03e2d54bb612cfda1512c4d451b2c33b3742ad2a9b42aa950482a9cb8fe2a7d9d152a339e2929e93d172990644b293de185292e66d9292c0d9728f2496d27d93e0027819342276f815f2755a8bf26f479f926c74c0626b6092925e407c624c4815c249d63ef24923197244d7067
  | 7, 3 => 0x4a0c99e049e52408492e513d48a30f4847c09368477294e64749554c4716cec6470ecdb246f3f1d646e757da46ce9687465f78f845d1eda1452bb7f64488eff6440fed9243fdcee443a4cbbe4307780a42a809fe424b4c73417604ab414c63494133469f412582f040fd5c89408d44063ff1a89f3fd89f2f3fd242ec3f643da43f521ef63ecd8cab3eca17bc3eb72f933e8587753e0800243da3a9703da141243d9f9c853d9cd9ed3d084ce73ce83b323cc117773ca49d893c79d3023c5cd0913c394efb3bcc4b8e3b6b92a33aa5adab3a1aa6c239c95bf0395780d438f32a20386f78c8386dc6753860df7e38495668382614fb380b1a5e37fc88ca37a8b67b
  | 7, 4 => 0x5faaa4325f938c875f3a646d5eec2d245e471a635d3edab75cf741575b8a9b545b1760205ab5abb15a910ab55a4482815a24f22f5a0f56b159af2fc258bcfd2358871ddb58652e3d571071d556cff38d56a6587656713ef95656782a564fc878562852a05619d07f55e7a0d655a960845541a4285516b86d5514da2a53fc1e2653d943355391b86c538ed0be533d435d532b31af52c780f052b23514526f455b52652dd551bbbb755164663950c1bb7d50ba5f8b509f8ca3509cfade5046c44250429db54fc5f4ae4fa888a84f4e6d214f1c75a54f01e97c4ed13bb34d5602a84cae6cf64c50a0f34c1021324bba97004b43cfa04b36c4a04b0d46544a258bc5
  | 7, 5 => 0x70f15046704ba833700149d46f9675c96f36b6b86f1f7e7a6ee55b736e160c566d97aec66cd46e566cb455396c96dad26c8deaf36c8cdfa26c33a3606bf5ec266bf2d3266bbf6b7e6b58cb236af4746f6aeac5db6a866f276a20792e6a0e5a806999900369904ec9697c39836941528868975075686021f6685bd80f682054d967af13ba67a3692b679e3ab8679b211f67360e8c6716b47367108e5267103ec5664b1a33655e0be164ede01564d6e24c64bb1a68644d15206438425e6430b85d63ff7f4763e020e463d8096f63716914630363cc62a89ff7626c61f9620d6f8d61b0ce8d619f6a45618d5a7e60965ffb608a602b604bbc7e60364b426013f455
  | 7, 6 => 0x868acfaf8646d6de85db428985cf5b43857f3777855c728484fccbd184689b4d84013fe783f3378c83b31a7d8397492683490ab082fc9636824f20f6824ebd7681a9d2f78197e12a813bcdaf812fe8bb8128f3f38112770580cb92077fdfe9057fbb0c1d7f82a65d7f1e4fa97e67abc27db0481d7d82bb8b7d55c27b7c40e7c27bdc910e7b84bff87b4367897ae964887ac3e1087a98c0657a9238007a5ac6337a51c304794886ac78e4f5a278d7caf177e48d25779b444e776a85b476e1ad9c76abcfae7673e45e75a337077596bf2d759045d87515aaed74e1c74f745985b3742c1b037414985b72c1bc447278be2072675a3b71e3fb2171801e44711403f8
  | 7, 7 => 0x98d247e097e4107297de4ccf97b3be8397a2ad889794217297941ecf9790a9e0977c745d9763186297181da9967edfc896250be595f9626495d47bb295d3ae3195cb9afe95a7016595546bd09542aab194ffe11f94ea215094acc9529492ddb293a06ffc935864a69353153f9298bfd3923c767591360aec911bcb6190dec3a28fe353b78faa1b9f8f9730f68f95124e8f66a91b8f0950aa8f0252678ef463db8ed4acb68ea1b5b78e6a85208e349d828dbaa4a18cbedd858cac4f718ca1ca418c5ba5cf8b9a7c8c8b3625d88b1d15ca8add292289b75f9f8911bc2488f2ca4188c8f860889ee77a87abe57287a84624878389bf877f470c8704d3d18695eaf1
  | 7, 8 => 0xab8e1314ab75d046aabb0592aa6baa8ba99d0106a96bd003a9536d8da92e1f67a9167547a8fdcabba8f48ae1a888922ba84de7dba7de7870a77db8c7a7420870a70cc526a61c3eeda5dd0329a5cfa42ba5c07eeda57263d1a54e664ba549f6c7a5157678a45bcc45a42a80b8a3dc3944a3d3d878a3bd12ada32c9765a3091510a304b735a2729855a26835d3a203df1fa1f4e361a1eb8460a1ea2ffda156df12a04f7c21a039bc459fb89e4d9f9b20929f36c9de9f33e81a9ee8d9bc9ee8568d9df24a1a9deb9d439dc6e8679d3b975e9ce2885c9bea8a5f9bca85189b87d20b9b237b579a80d3c49a31aaa69a02cdee99f9d8c399d4553f98fd6fd798e639c8
  | 7, 9 => 0xbd95ab3dbd541193bd4e9e51bc908cd6bb67486ebb5f66ffbb32f41dbaf2a1aebab4727abaa031c9ba53eca2ba322c81ba2b822db9fc0058b9c192a0b96ac126b940c30cb8db3bf4b806c79fb7f96484b7ba7b55b7794bf6b75d58fdb6e02c80b6498d71b5f481dbb5ec2866b5e0fc76b5d6d36bb5bdd37bb535655eb51da5ecb5111350b4659c05b40c0b47b3c7f7b0b35ff266b2c52d47b275c1e6b22b6cb2b1d8d9dfb1838f47b158ad0fb14a7c74b141b29ab0bd8805b0b06ff8aff87daeafe37ca7afabcd08aedcf6e2aeaf7316ae9fb3e9ae6ff2a8ae08364cadf62d26adf473f8adb8d1c0ad1f9a1cacf9e6a8ac584a90abf80939abb1a6e8aba7945f
  | 7, 10 => 0xd2c7c583d20f18d0d1e2be24d16516bdd130c429d11892ced0ab1f49d0774f61cff609b7cf54f589cedaf033ceca0d03ce904c00ce16f6e3cdef7705cd9702facd79adfbcccd458fcca5cfb7cbd6d1cbcbcb9f73cb884e68cb78c448cb5387c3cacb121cca1e5d15c9ad816cc972257ac93ee6dcc92fe007c90dcec6c8f91191c8bac5fac8a2587dc7fd48dcc7b80108c7abb727c77d5d96c6dc9e7ac66c1ee5c6579413c613a061c5af49adc5742e9cc52d073fc5164b1ec4cca2acc4782d84c3e57ed0c3827a75c2d474bfc2157f87c18ac36bc1522335c11b76cfc0edcc81c0a2a7aec04a8d0ec026c9e4c02126d4bfd6d0e9bf42ed9bbe769f18be620e8c
  | 7, 11 => 0xe9877a69e98254f0e892c0b4e7baf5ffe76e1fb8e7311744e72b167be6c3db03e62388c3e5685c65e50d18f3e4ee680be3cc9162e2760958e2182b15e0b0bd65e07b3ab3e042b81de010dfbadffd34dddf1c1212df1b03fddf0b1436deae0fc1de7c5035de6748a4de33e284ddce86eeddb2f137ddae2572dc64a835db27b5cbdae1e332dab6ff36da8a437ada5e734eda1ba67fda025fd3d9f67adfd99ad6ebd992242bd982c8fbd916e5cfd7fdd228d7c1c93cd7b87841d7000549d676da41d647465fd6363344d58f793dd519e096d5053b33d4b5a9d7d4b4a79ed4a0f089d48d31c6d45050ead428db12d4034cd6d3c303add3ba0645d35f5289d358ca24
  | 7, 12 => 0xfc4e4806fbadfa39fba0a51cfb6d2ecffaa3a2ccfa5ed6e4fa359d84f8ec2452f8dc5f91f8350b36f8037aa5f7f3cd67f7af6be0f7a272fef78cfa2ef77c0b91f6b22f67f687dafdf63e7977f4da989ff4b6683ef4643038f452118af38a0ecff303e5cdf2dc4118f29f8f19f29bf981f2894adcf26d989ff24622c7f1de1c4af1dccc71f1af9c79f198da04f179c596f13196a3f05ab396eeeb9e09eee28738eecba126ee9b0dd6ee18b783eda087bded98e6d4ed95a377ed03ec8bece046c1eccf062fec9f0221ec85e6b5ec663512ec4ae460eb7d2b56eb406b8feb1c83beeb05af72eacf38b1eaac3b0bea7e1bbfea5d0618ea36d74ae9f6ba3be9e3dfc4
  | 7, 13 => 0xff89d50dff652815ff33d146ff257e59fe09dc14fdf4a2a0fded189ffddc089cfdb187fafd210eb2fce97b37
  | 8, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c43bc065c02871debc1d1430b40748eeb03b1c5fa5d0888ea4234630a0e187958ff96af669904ec95df820a75d017f514e31041e481af57146d957713ef2c930358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2004020000000000c510200000000c510100000000c510100000100802000000020040200
  | 4, 0 => 0xc510100000000c510100000000000020000000080100000002004020000000200c020600000000c5101000003004020300000200c0206000000008010000000514c020500000000c510100000520412030000030080200000000000000000000000c5101000002004020000000000c510200000000c510200000000c510100000000c510400000000c5101000000000000100000000c510100000514c020500000000c510400000000c510100000000c5101000000000000100000000c510400000525002030000000080100
  | 4, 1 => 0x900000000c5104000005108120300000000c0103000003004020300000000c5102000000000000800000000c510100000000c51040000052041203000000000000700000000c510200000000c510200000000c51020000020040200000000010110500000000c51040000053041203
  | 5, 0 => 0xc5102000000000000000000000c5101000005304120b00000000c5105000005204120a000005308120b00000000c5102000005250020a000005010920a000005204120b00000000c5102000000000000200000510812030000000000005000003104020600000000c010a000000000000000000000c51020000000040100000005204120b00000000c5105000005010920300000424c020300000000c010300000000c010300000000c510400000000000010000000000001000005308420a00000000000070000000000008
  | 5, 1 => 0x400000000c510100000000000010000000101108000000000000000000000c010b00000000000010000000000000000002004020b00000000000010000000109105000000010110500000000c510100000204802060000000000000000005304120a0000000000005000000008010000000500c520b00000424c0203000000000000500000000c51040000042484203000002004020b000005204120a000000000000700000500c520300000000c5105000004348020b00000000c510200000420412060000000080100
  | 5, 2 => 0x530412030000042041206000004204120600000000c51050000050109203000005448420a000004204120600000000c510500000000c510500000410c12060000000109105000004204120600000000c510100000000c51050000000109105000000000000c00000310c020600000200c0206000000000000c00000000c5102000005308020b00000420c1206000000000000100000000c51040000000040100000000000000800000420c520600000424842030000000000000000000000000000000000000080000030040203
  | 5, 3 => 0x40103000000000610b00000400c52060000000080100000000000000800000200c020b0000000000005000004108120600000000000010000020040206000000010910500000000000010000000000002000005008520a000000000000c00000000000000000000000002000000004010a00000000000000000000000008000004204120600000500c520a00000000c510100000000c010a0000000000001000005304120a000000008010000000434c020b0000043041206000003208020600000000c51050000000000007
  | 5, 4 => 0x2000000008410d000000000000c000005308120b00000000c510200000000c510100000000c51020000000000008000000010910500000000c510400000000c5104000000000000a0000042041206000005010920300000000c5101000000000000c00000000c510200000424c020300000420c5206000000000000000000000c510400000200c020b00000000801000000050109203000000000000100000200c0206000000000000100000000801000000000000000000005204120a00000000c51020000000000000
  | 5, 5 => 0x5008520a0000000000000000005204120b000005108120b000000000000800000510c120a000000000000800000000c51010000000000008000005250020a0000020480206000000008010000000510c120a0000050109203000005448020a00000420c5206000002004020600000000c010300000500c520b0000000000004000000008410b000005204120300000000c5101000000000000c0000041081206000000000000000000000c5102000003004020300000000c510200000424c020300000430412060000000000004
  | 5, 6 => 0x424c020a0000000000001000000000000000000000c5101000004308520600000424c0203000000008410d0000000101105000005204120b000004248420300000000c510200000000c510200000000c5102000000008410a000000000e10b000000000000000000320c020600000200c02060000000000007000005304120a00000000c51040000000000007000005148020b00000000c5104000000008010000000000c0103000000000000000000000c010a00000320c020600000304c020600000000c51020000000000002
  | 5, 7 => 0x4248420a0000000000001000000000000000000200c02060000042041206000000000000c00000000c510200000000c510100000000c010a000003004020a000005108120b00000434c020b000005010920300000000c5102000005304120b0000000000008000000000000800000000c5102000003004020300000000c01030000030040203000000000000b00000320c020600000000000010000000000001000000008410b00000500c520a00000000c510500000501092030000042484203000000000000c0000042041206
  | 5, 8 => 0x5010920300000424842030000000000000000004108120600000000c510400000000c510200000000401000000000000002000004108120600000000c5104000000010110500000424c820a00000000c510200000000c51020000050109203000001008420600000000c510100000000000070000000000009000000004010a000000004010000000000c510500000000000010000000000000000000008010a000000000000000000500c520a0000010084206000005204120a00000000c510200000000000000000050109203
  | 5, 9 => 0xc510400000000c510500000000c5105000000000000c000005204120a0000000000005000005304120a00000320c020600000200c020600000000c5104000000004010000000000c51010000042041206000000000000c000005448020b000000000210b000003004020300000000000010000000000000000005108120a000000000000200000000c5102000005204120a0000000000008000005204120b0000000000007000002048020600000000c9105000000010110500000000c510500000304c020a000000000000a
  | 5, 10 => 0x53041203000000000000e000005250020a000000000000700000000c0103000000010110500000501092030000000000001000005204120b0000000000001000002004020600000000c51040000000101105000005304120a0000000000000000005108120b000000000000100000000c01000000000000004000000000000000000000c51010000000000000000004008520600000000c010a000000008410a0000043041206
  | 6, 0 => 0x5440220a000002048020b00000000c5102000000000000500000304c020b00000000000020000000000000000005304120a000000588020a000000000000c00000000000040000000000005000000000000d00000320c020a000000000000d00000504c820a000000000000d00000424c020a000001044020b000005108120a0000000000001000000000000500000000c51020000000000000000000000000000000000000000000000000007000000000000f000000180a20a0000000000004000000008410300000434c020b
  | 6, 1 => 0x4244120a000000000000c000004240220a000005108120b000000000000100000000c5105000004340a20b00000520c520b0000000000002000005110d20b000000000000400000424c120a0000000000004000004240620a000000000000200000000000000000000000001000000000000f0000000000008000000000000e00000000c5104000004248420a0000000109103000002048020b00000500c520a000000000000f000000000000c000000080e20a000002148420b000000010910a0000000101105000005108120b
  | 6, 2 => 0xa103000005304120a000000000210a000004244020a00000310c020b000000000000e000005204120b000003004020a00000000000040000000000001000000080e20b000000000000c0000000040103000000000210a000000000e10b00000000c0103000000080620a000000000000c0000000000004000000590920a000000010110500000434c020b00000500c520a00000000c510a00000404c020b0000000000005000000000000f0000000006103000000000e10a000005250020a000005010920a0000000000001
  | 6, 3 => 0xc5105000000008410600000320c020b00000058c820a000000180e20a000005448020a000005200e20a000005108120a000000000a10a00000500c920b000005304120a000003208420a000000000210600000314c420a00000000c010b00000424c520a0000000000008000004248420a000000000000000000000000000000000080106000000000000c000000180a20b000000000000f00000000000050000000109103000005204120a000005304120b000000000000f000001044020a00000434c020b000004248420a
  | 6, 4 => 0x200000000000000000000000003000000000210300000000c5101000005448020a00000000c51020000000000001000005108120a0000000000000000000000000a0000000000001000000000000700000000061030000000000002000000000e103000005108120b000002148420b000000000e10a000000000000d000000008410d000000000000800000000000050000000109105000005010920a000005108120b000000008410a000005040a20a000000004010a0000000000008000000000000d0000000000005
  | 6, 5 => 0x5204120a000005204120a000005210120b00000544c820a000004240e20a00000000c01030000000000000000000180e20a000005008520a00000314c420b00000000c51020000000109103000000000000500000000c5105000000000000000000000c0103000000000000c000005304120a00000500c520a000000010910300000000000050000000000002000000080620a000004040e20b00000001091080000000000005000004040620b00000000c0103000000000610b000002108020a00000000000030000000000000
  | 6, 6 => 0x4240620a00000000c0103000005110d20b000000000a103000005308120a000004348420b000004344020b00000000021030000000000000000000000000a000000008410b000005000620a00000000000050000000000008000004248420a000000000210a0000000000002000005204120a000005108120b000004240a20a0000000000005000000000000e0000000000008000005204120b00000304c020b000000000000f000000008010b0000000084103000004348420b0000000040103000000000e10a0000000000002
  | 6, 7 => 0x4240620a000005340a20a000000000210a0000000000003000005210d20b000000000000d000000004010a0000000084103000000008010a00000000c51020000000040103000000000e10a00000500c520a000005308120a000000004010300000001091030000000000002000004248420a000000010910a000004340e20b0000000002103000000000000800000404c820b000003208420b000000080a20a0000000101105000004240a20a00000504c420a00000000c51050000000000002000005448420a0000000000001
  | 6, 8 => 0xa1030000000000000000000180e20b000000000000400000500c520b0000000000008000005210d20b000000000000f000000000000d000005204120a00000000000030000000109105000000000000c000000280e20a000000000e103000004248420a00000324c820a00000000000000000000101105000000008110b0000000000000000000000000300000520c520a000005204120a00000000c5105000005204120b0000000000001000000008410600000000c5102000000000000a00000000000010000000080103
  | 6, 9 => 0xf000000000000c0000000000001000000280e20a000000000e103000000000a10b000005204120a000000000210a00000424c520a000000080a20b00000000000050000000000005000000080a20a000005110d20b000004248120a000004040a20b000000000e10a000000000a10b0000000000007000000000000c00000500c920a000000000000c0000000000007000000000000c000005308120b000000000000c00000000000050000000109103000005108120a000000000000500000000c910f
  | 6, 10 => 0x500c520b000000010910300000000000010000000006103000000008010b00000000000000000000000000000000008410a000002148420a000000000000c00000500c520a000000004010a0000000000001000000010910a000000000000a00000304c020a000000000e10b000000000000c0000000000005000005108120b000005440220a000005204120b000000000000500000000000020000000000000000000000000200000000000010000000000008000005448420a0000000000008000000000a106000000000000d
  | 6, 11 => 0x610a000001044020a0000000000002000000000610a000005108120a0000000000002000005010920a00000001091030000000000001000005204120a000000000000500000434c020b000000000610b000005204120b000004240e20a000004240a20a0000000000000000004248420a000000000000f000005010920a0000000000002000000000000300000000c910f000005108120a0000000000002000005244020a000000000000e000005304120b000005204120b00000000000040000000000001000000000000f
  | 6, 12 => 0x2104020a00000000c410b0000000000003000005108120a00000424c020a0000000000008000005010920a00000000000030000000000002000005110120b000003208420a000004248420a000000000000f000000080e20a0000000000001000000004110b000005308120b000000000000100000000c5105000004248420a000000000e10a000000000000c000000000a10b0000000000001000000000000500000510c120a0000000084103000000000000e000005108120a0000000000003000000000610b0000000000008
  | 6, 13 => 0x210b000000000000500000000c51050000000000005000000000000d000000590920a0000000000007000000000000c000005304120a0000000101105000004244120a00000000c5105000000000000100000000c0106000005010920a000000000000d000005000a20a000000000210a000000000000000000510c120a00000000c010a000001044020b000000280e20b000005108120a000002048020a000000000000c0000000006103000000000000300000000c110a000002048020a0000000000008
  | 6, 14 => 0x80e20a000000180a20a000000010010a000004040e20b0000000000008000000000e10b000000000000c00000544c420a00000001091050000000000001000000004010a0000000000008000005304120a000000000000000000000c510500000000000010000000000005000000000000a000005108120b00000310c020a000005304120b00000500c520b000000000000a0000000000005000000000e103000000000000d000004340a20b0000000109105000005108120b000000010910a000000000610a000000000000c
  | 6, 15 => 0x8000005010920a000000008110a000000000000b000000000000500000000c81030000000002103000000000000b000004248020a000000000610a000002104020b0000000000007000000000a103000005108120b000004248120a000003004020a000000000000500000000c5105000000000000100000320c020a000005108120a000004048520b0000000109103000000000210600000314c420a000000010910a0000000040103000000000000100000000000050000000000004000005110120b000000000000f
  | 6, 16 => 0x434c020b00000000000050000000041103000000000000c000002104020b000000180a20b000000000a10b000000000000700000500c520a00000514c020a000005204120a0000000000005000000000000c00000000000040000000000008000000000a10a000000000000d00000434c020b000005108120b000004040220b0000000000001000005304120b0000000000008000000000000500000434c020b00000500c520a00000000000050000000006103000005448020a00000434c020b000005008520b000000008110d
  | 6, 17 => 0x5000005204120a00000500c520a000000000000b000000000210600000000c0103000002048020b000004048420b00000000000050000000000000000004044020b0000000000003000005108120a000000000000500000000c010a0000000084103000000000210a00000304c020b00000000c5102000004240e20a000004240220a000005304120a000000080620a0000000040103000002048020a00000500c520a00000000c8106000000000000a000000008010a00000000c01030000000000002000005344020a
  | 6, 18 => 0xa10b00000000c5105000005304120b000005250020a000004340220b000000000000500000000c0103000000000000100000000841060000000000008000005210120b000000010910500000000c010a000000000000c00000434c020b000000000000800000000c810a00000000c0103000004248120a000005304120a00000510c920a000000004010a000000000000c00000000c9105000000010910a0000000000000000000000a103000004248420a000004040620b000000010110b000004244020a000000000000e
  | 6, 19 => 0x109103000000000000700000544c820a000005204120a00000000c510b000005204120b000000008010b00000000000080000000000005000005304120b0000000000004000004348020b000000000000f000004248120a0000000000001000000008110a0000000000000000000000e10a0000000000002000000000000b00000000c51030000000000001000005308120a0000000002106000000000a10a000005010920a0000000000001000000000000200000000000080000000000005000003004020b000003208420b
  | 6, 20 => 0xe10300000000c5105000005308120b000000000000c00000000c010a000000000a1030000000000005000005304120b000000000000100000000c010b000000000000b000000000a10a000005204120a0000000000002000000000000d0000000000005000000080620b000004240e20a000000180e20a0000000000001000000008110300000500c520b00000000c0103000000004010a000000000000100000000061030000000000000000000000210a000005304120a000000008110d000000000000c000005010920a
  | 6, 21 => 0x424c820a00000000c510100000000c510200000000000050000000000005000005210d20b000000004010a000000000000b0000000000001000000000e10a000004244120a000000000a103000005210120b000005308020a000002004020b000000000000200000434c020b000000000e10b000000080a20a000000000000d000000000000200000000c510200000000000020000000000000000004240620a0000000000002000000000210b000000008410b000000010910500000310c020a000000000e10b0000000000002
  | 6, 22 => 0x4000004040a20b00000000c0103000000000a106000000008010b000005308120a00000520c520a00000304c020b000000000000100000000c51050000000000001000000000000b000005204120a0000000040103000002104020a000000000610a0000000000001000000000000e00000000000020000000000000000005304120b000000000000c000000000000700000500c520a0000000000001000005440220a00000000c510200000434c020b000000180e20b000000008110b000000000e10b0000000000005
  | 6, 23 => 0x424c820a00000000021030000000084106000000000000a000000000000000000000000040000000000004000000000e10a000005108120b0000000000001000000000e103000000000000800000000c010a000005148020a000001044020a000000000000d000002148420a000000000000f000005110d20b0000000000004000004240220a000000000000100000000000050000000000008000005204120a000000008110a00000424c420a000000004110a00000324c820a000000000a10a00000434c020b0000000109105
  | 6, 24 => 0xc5104000000010110500000304c020a00000000061060000000000001000005204120a0000000084106000004248120a0000000000005000002048020a00000000c010a00000000c5105000005448420a000005048420a0000000000002000005204120b000000000000200000000c5103000000010910300000520c120a0000000000000000005204120b000005110120b000000000000f0000000000005000004248420a000004244020a000000008410b00000000061030000000000003000005010920a000005040620a
  | 6, 25 => 0x8000000000000000000000000070000000101108000000000000f000005108120a000000000000c00000000841030000000000001000000080e20a00000520c520a000005110d20b000005010920a000005308020b000000000000e000000008410300000000000080000000000004000000000000c000000000000700000000000080000000000001000005210d20b00000000c010b0000000000003000000080a20b000004340620b00000304c020a000000280e20a00000514c820a000000000000a000005304120a
  | 6, 26 => 0xd000000000000000000544c420a000000000000d00000324c820b00000000000000000000000003000000000e1030000000000002000005304120a000005108120a000000000000300000520c120a000005000e20a0000000000001000005308120b000005440220a00000520c520b000000000210b000004240a20a0000000006103000000000e10a000000000210300000500c520a0000000000007000000000000700000000c5102000004240e20a000000000000a0000000000005000000000000d0000000000008
  | 6, 27 => 0x434c020b000002048020a00000434c820b000004048420b000000008410b000004044020b000000000000400000404c020b000000010910500000000c5105000004248420a000000000210a00000000c51050000000000007000000008110b0000000000008000005108120a000000000a10a000000080e20a0000000084103000000004010300000000c010300000000c5102000005108120b0000000109103000000000000f000000280e20b000005204120b000000180a20a000004048420b0000000000001
  | 6, 28 => 0xa10300000000c510200000000c0103000000000000d000004240220a000000000000a000000590920a000005048420a000000000000c000000000000400000500c520b000000000000800000000c010a0000000109103000002104020a00000000000080000000000007000000000000d0000000000002000005304120b000004040e20b000000000000500000424c020a0000000084106000005010920a000000000000a000000008010b00000520c520a000000000000c000000000000500000000000030000000000000
  | 6, 29 => 0x5308420a00000000c110f000004340a20b000002008420b000000004110a00000000c810b00000520c120b000005304120a000000000000f000000000210600000424c520a00000000c010a000000000000300000000000010000000000000000000008410b000005204120a000005108120a000000004010a000000000000c000000000610a0000000000005000000180a20b000000000000a000000000000500000000000020000000000000000005304120a0000000000000000002148420b0000000000005000005108120b
  | 6, 30 => 0x4240220a000005204120b0000000000000000000000000a0000000000005000000000000200000500c520b000005448420a000005448020a0000000000000000000000a103000005108120a000005108120a0000000000000000000080e20b000003004020a0000000000001000000010910300000000c5105000000000a10a000005210120b00000000000010000000000001000005100e20a000002048020b0000000000005000000000000d00000000000000000000000008000004240e20a000001044020a0000000000007
  | 6, 31 => 0xe10a0000000000002000000180e20a000000080620a000005108120b0000000000001000000000a10b000000008410a000000000000700000500c520a000000000000500000000000080000000000003000003008020b00000000c5101000000000000500000000c510500000000000010000000000003000000000000500000314c420a00000424c520a000004240e20a0000000000001000005008520a0000000000007000000000a1030000000000003000005108120b000000000000f00000000000050000000000000
  | 6, 32 => 0x5001220a000000008510a000005304120b000000004010b000005304020a000000000000a000000000000a000000000000d000005308520a000000000000c000005304120b00000000000000000000000004000000000000700000000c9107000004248420a00000000021030000000000008000000000e10a000005108120a000005110120b000005204120a000000000000f000000000000100000000c5102000000000000c00000000c5102000000000000100000000c110f000000000e10a000005204120a000000000a10b
  | 6, 33 => 0x5448420a0000000084106000005304120a00000000c5105000000000000c000005210d20b00000000c81060000000000008000000080620b000000000210b00000000000000000000040103000000008410a000005308120a000000000210a00000500c520b000005308120a000005308420b000005204120a000000008010a00000000000010000000000002000005304120a000005304120b00000314c420b0000000000005000000000610a00000320c020a000000000000f0000000000008000003104020a0000000000002
  | 6, 34 => 0x5000000004010b00000000c410a000000008410a000002148420a000000000e10a000005204120b0000000000000000000000a1030000000000005000000000000f0000000000005000000000000f000000000000500000000c5102000000000000400000000c5102000000000000c00000000000080000000040106000000000e10a000000000000000000424c020a000000000e103000000010910a00000544c820a0000000000000000005448020a00000000000020000000000000000000004010a000000000a10a
  | 6, 35 => 0xc5105000000000e1030000000000003000000000000b0000000000004000000000000500000500c920a0000000000000000000000000a0000000006103000004340e20b000000000610a0000000000005000004040a20b0000000002103000000010110500000000000020000000000005000000000210b0000000000000000005304120b000000000000800000500c520b0000000000002000000000000500000544c820a000005008520b00000000c5102000005110d20b00000000c8106000005040e20a0000000000002
  | 6, 36 => 0xc0103000005241220a0000000000005000005440220a000004248420a000005304020b00000000000080000000000004000004240620a000005440220a0000000000001000005308520b000000000000c00000000000050000000084103000000000000e00000500c520b000000000e103000000000000200000000c810b00000000000050000000000001000005204120b000004040620b000000000e10a00000434c020b00000000411030000000000002000005204120a000004348520b000000010110500000324c820a
  | 6, 37 => 0x8010600000404c020b00000000000050000000000008000000000e10b000005108120a000000000000100000000000020000000000007000000000a103000000004110a000004240220a000000000000b000005308120b00000000c510500000000000000000000109103000005308120a000004244120a00000000c810b000005010920a00000000c010a000000000e103000000000000d000005008520a00000000000080000000000004000002108020a000000000000e000000000610a000000280e20a000000080a20a
  | 6, 38 => 0xd000000080a20b000004340620b000000010d10b000000000a10b000000000000800000000000070000000000002000000000000e0000000006106000000000000a000000000a1060000000000008000000010910a000000000000f0000000002103000000000000a000000000000800000000c5102000000000a10a000005304120a000001044020a000005204120a00000000c010300000000c5102000000000000b000000000000100000520c520a000000000000d000005110120b00000000c010a
  | 6, 39 => 0x5304120b000000280e20b00000001011050000000000002000005304120a00000000000050000000000002000000000000c000000000610b0000000000001000000000a10b00000434c020b0000000081103000005308120a00000434c020b00000000c5102000000000000b000000004010300000500c920b0000000101108000005108120a000000000000d000000008410600000000061030000000000001000005108120a00000000c010a000005204120b0000000000003000000000000a000000000210a0000000000007
  | 6, 40 => 0x5000002108020b00000304c020a000000000000d000005110120b000002048020a000000000610b000000000000a000000000000c00000000000000000000040103000000000000a000005010920a000000008010b000005448420a000004040220b0000000000004000005010920a000000010110b00000324c820b000005108120a00000001091030000000000000000000000000a0000000006103000000000000a00000520c520a00000000c010a000000000e10a00000314c420b00000520c520b000004248120a
  | 6, 41 => 0x544c420a0000000000005000000000000c00000500c520b000000000000d000005008520b000000000000f000005010920a000005304120a00000500c920a000000000000c000005348420a000000000210a00000000c0103000000000000f000005304120a00000310c020a000004040a20b000005108120b00000000000080000000000005000000000000500000000c5105000000000000e0000000000005000004048020b0000000000005
  | 7, 0 => 0xa10a00000000000030000000000004000000004010b000000000210a000000008110a000000000610a000000010d10b000000000000c000000000a10a000000010d10b0000000000005000000000e10b000000010d10b00000000c010a000000000000800000000c410b0000000000003000000000210a00000000c510b000000004110a000000000610a00000000c810b000000000000a000000010110b000000000000c000000000000200000000c810a0000000000001000000000610a000000004110b000000000610a
  | 7, 1 => 0x5000000008110a000000000210b000000000000500000000c010b000000000610a000000000a10b00000000c010a000000000610b000000000000500000000c510b000000008410a000000004110b000000000610b000000008010a000000004010a000000000a10a0000000000002000000000610b000000000a10b000000000000c000000000610b000000000210b000000000000d00000000c810b000000008110a000000000000f000000000210a000000004110a000000000000c0000000000005000000008110a
  | 7, 2 => 0x8410b000000000a10a000000000000500000000c110a0000000000002000000004010b0000000000005000000000000f000000000000f000000000210a00000000c110a000000008010a0000000000000000000000000300000000c010a000000004110a000000000210a000000010110b000000004110b0000000000000000000000000f0000000000002000000000000f000000000000a000000010d10b0000000000002000000010910a000000004110b000000000610a000000000a10a000000004110b
  | 7, 3 => 0xe10a000000008010b000000000000f000000008410a000000010110b000000004010a000000000210a000000008410b000000008410a0000000000005000000004010a000000000a10a000000008110b000000000000c000000000000300000000c810b000000000000500000000c110a000000008510b000000008110b0000000000008000000000a10a0000000000008000000000610b000000008110b000000000210a000000000000a000000000210b000000000e10b000000000210a000000000a10a000000000a10b
  | 7, 4 => 0x610a000000000e10a0000000000001000000000e10a000000000000800000000000070000000000002000000010d10b0000000000005000000000a10b000000000210a0000000000002000000000000d00000000000010000000000008000000008410a000000008010a000000000000f000000004010a0000000000005000000000e10b0000000000005000000008410a000000000000700000000c510a000000000a10a00000000c410a000000010910a000000000e10a000000008510a000000008110a0000000000007
  | 7, 5 => 0x10110b000000000000b000000010910a000000004110a000000000e10a000000000210b000000000000b000000008510a000000008510b000000000610a000000010110b000000000000200000000c010a000000008410b000000000210b000000000e10a000000000210a000000000a10a000000000a10b00000000c510b00000000c010b000000000e10b000000010d10b000000008510a000000000a10a000000008110a000000000000500000000c110b00000000c010b000000004010b0000000000003000000000a10b
  | 7, 6 => 0x8110a000000000000a000000004110a000000000000f000000010910a000000000000500000000000050000000000005000000008110b00000000c010b000000000a10a0000000000008000000000e10b0000000000005000000008110b000000000210a000000000000a000000000610a0000000000005000000004010a0000000000008000000000000c000000008410b000000004010b000000010910a0000000000005000000008410a00000000c010b0000000000005000000000610b000000004010a000000000a10b
  | 7, 7 => 0x4110b00000000000050000000000003000000000e10a000000008010b000000000000f000000000610a000000008510a000000000610b00000000000050000000000005000000000000c000000000e10a000000000a10b00000000c410a000000000000f0000000000002000000008010a000000008510a000000008110b000000000000f000000008010b000000000210b00000000c510b000000000610a000000008010b000000000000a000000000e10a000000000610a000000008510b000000000210b0000000000001
  | 7, 8 => 0x8510b000000000000a000000000e10a000000000610b000000000000f000000000000500000000c110b000000000000a000000000a10a00000000c010b0000000000002000000000e10b000000000210a0000000000005000000000a10a0000000000005000000008010a000000008510b000000010d10b000000004110a000000000000200000000c010a000000008010b000000010910a000000000e10b000000000610a000000008410a000000008510a0000000000008000000000000f00000000c810a000000008110b
  | 7, 9 => 0x4010a000000008510b0000000000003000000000000a000000000e10b000000000000b000000008410a000000008110a000000000000f000000000000b000000000210b0000000000002000000000000b000000000000f0000000000003000000000a10a000000000000b00000000c010b000000000610b0000000000005000000008510a000000000000f00000000c910a00000000c810b000000000000f000000000610a000000000000a000000000210a0000000000003000000000000200000000c910a000000000210b
  | 7, 10 => 0xc010a0000000000005000000000210a000000004110b00000000c510a000000000610a000000004110a0000000000002000000000610b000000008110b0000000000005000000000210b0000000000002000000000610b000000000000b000000000a10b000000000210a000000000000f000000000a10b0000000000008000000000610a000000000000000000000c110b000000000000b000000000000100000000c010a0000000000001000000004110a00000000c010a000000008010a000000000210b
  | 7, 11 => 0x50000000000003000000000210b000000000000000000000c510a000000000000a0000000000005000000008110a00000000c410b000000008110a000000000210b000000000e10b000000010110b000000000e10a00000000c910b000000000210a000000000e10b0000000000005000000008410b000000004010b000000000000f00000000000020000000000001000000004110a000000008010b000000000000a0000000000007000000000a10a000000000a10b0000000000005000000004110b0000000000008
  | 7, 12 => 0x4010a000000000000c00000000c410b000000008010a000000000000f000000000e10a000000000210a00000000000020000000000005000000000a10a000000000210b000000008010a00000000c110a000000000a10b00000000c010b000000000210a000000000000500000000c010a000000000210a0000000000005000000008510a0000000000003000000004110b000000000a10a000000008110a000000000210b000000008010a000000000e10a000000008010b000000000610b000000008010a00000000c810a
  | 7, 13 => 0x5000000004110a000000000e10b000000000000b0000000000002000000008010b000000000210b000000000000b000000000a10a000000008110b000000000a10b0000000000000000000000610a000000008110a00000000c110b000000000a10b000000010d10b000000000000a0000000000004000000008410a000000000a10b0000000000008000000004010a000000000000800000000c510a000000008410b000000004010b0000000000005000000008510a0000000000003000000008110b000000008410a
  | 7, 14 => 0xe10a000000004110b0000000000005000000000a10a000000008410a0000000000002000000004010a0000000000003000000000a10b000000000e10a000000000000a000000008510a00000000000030000000000003000000000610b00000000000010000000000001000000008410b000000004010b000000000e10a000000010110b000000010110b000000000610b000000008510b000000000210a000000008010b000000008110b000000008010a00000000c410b000000000a10a0000000000003000000000e10a
  | 7, 15 => 0x4110a00000000000050000000000002000000000a10b00000000c510b000000000000a000000000000a000000004110a000000008410a000000010110b000000004010a0000000000002000000010910a000000000e10a000000000610a000000010d10b000000000210a000000000000500000000c910a0000000000005000000000000a000000000210b000000000000f000000000610a000000000a10b000000000000f0000000000005000000010110b00000000c110b000000010910a000000000000b000000000210a
  | 7, 16 => 0xe10b000000000000f000000008410a000000004010a00000000c010a000000010d10b00000000000000000000000005000000000e10b000000000a10a0000000000003000000008410b000000004010b00000000c410a000000000610a000000004110a00000000c410a000000000210a0000000000008000000000610b0000000000005000000000610a000000000210a000000008410b000000004010b000000000a10a00000000000020000000000000000000000610a0000000000002000000000210b0000000000005
  | 7, 17 => 0x610a0000000000008000000000610a0000000000005000000000a10b00000000c010b000000000610b000000000210b00000000000030000000000002000000008510a0000000000005000000000000d000000000610b0000000000005000000008510b000000000610b000000008510b000000000e10a00000000c910a000000000e10b000000000000500000000c510b00000000c410a00000000c810a000000010910a000000000e10b000000000000b00000000c810a000000000000500000000c110b0000000000007
  | 7, 18 => 0xc410b000000008110a00000000c910a000000008510b0000000000005000000000a10a000000000610a000000010110b000000010d10b000000000a10a000000000e10a000000000e10a000000004110a0000000000002000000000e10b000000000610a000000000000a00000000000070000000000001000000004110b000000000a10b000000000210a00000000c110a000000004110b000000000610b000000004110a000000000610a000000000210a000000000000a0000000000004000000000610b000000000a10a
  | 7, 19 => 0xc010b000000000610b00000000c010b000000010910a00000000c010a0000000000005000000000a10a00000000c810b000000000210a000000008010b00000000c010a000000000000f000000000000500000000c810a0000000000005000000000a10a000000000610b000000000a10a00000000c110a00000000c910b0000000000000000000008510a000000010910a000000000000a0000000000002000000008110b000000010d10b000000000000f000000010910a000000008410a000000000610a0000000000002
  | 7, 20 => 0xa10b00000000c510a0000000000000000000000a10a000000000210b000000008110a000000004110b000000000210b000000000000500000000000050000000000001000000008510a000000008510b000000000000f0000000000003000000000000c000000000000b000000000210a000000000e10a000000000a10a000000008410a000000000000f000000004010a0000000000003000000000000d00000000c110a000000000610a000000004110a00000000c010a00000000c910b0000000000002
  | 7, 21 => 0xc510a000000000a10a000000000210a000000000a10b000000010110b000000000000b00000000c110a000000008010a000000008510b00000000c510a000000000a10b000000008010b000000008510b000000000210b0000000000003000000004010b00000000c010a000000000a10b0000000000008000000008510a000000008110a000000008010a000000000e10b000000000e10a000000000000c000000008110b00000000c010b000000008410a00000000c510a000000000210a000000004010a0000000000007
  | 7, 22 => 0x8010b000000000e10a000000008010a000000000000a000000000000c000000008110a000000008410a00000000c010b000000004010a0000000000002000000000000a000000000000f000000000e10b000000008510a000000008410b000000008510a000000010910a000000008110b00000000c010a0000000000000000000000000f00000000c510a000000008410b000000000e10a0000000000005000000004010b0000000000005000000000210b00000000000030000000000002000000000e10a000000000210a
  | 7, 23 => 0xe10a000000000000800000000c110b000000000a10a0000000000005000000000000a000000000610a000000008010a000000008110b000000000210a000000000e10b00000000000020000000000005000000000000f000000008110a000000004110b00000000c010a0000000000001000000000e10b000000000000c00000000c510b000000000000f000000000610a000000008010a000000000000b000000010910a000000010110b000000008510a000000000610b00000000c010b0000000000007000000000a10b
  | 7, 24 => 0x610b000000008010a000000004110a000000004010b0000000000000000000000000a000000010910a000000008010b000000000210b000000000610a000000000210a0000000000000000000000e10a000000008510b000000008110a0000000000005000000000a10a000000008510a000000000000f000000000210b00000000c510b0000000000001000000000210b000000000a10b000000010d10b000000008010b000000000000b000000000e10b0000000000002000000008110b000000000a10b0000000000002
  | 7, 25 => 0xc910a000000000610b000000000000b000000000000b000000000a10b0000000000003000000000000f000000000210b000000010110b0000000000005000000000e10b000000000210a000000000610a000000000a10b000000004010a0000000000003000000000210a000000004110a00000000c110b000000004110b000000008410a0000000000002000000004010a000000000610a000000008410b0000000000000000000004010b000000000000b00000000c010a000000000610b0000000000005000000008410b
  | 7, 26 => 0x8410b00000000c010a000000000000b000000004010b000000000210a000000000610b000000000000b00000000c810a000000008410b000000000000a00000000c410a
  | 8, 0 => 0xa000000000000b000000000000a000000000000a000000000000a000000000000b000000000000b000000000000a000000000000a000000000000b000000000000a000000000000b000000000000a000000000000b000000000000a000000000000b000000000000a000000000000a000000000000a000000000000a000000000000b000000000000a000000000000b000000000000a000000000000b000000000000b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 1 => checkCutEntry dom_221 roots_221 5 s ws hint
  | 2 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 3 => checkCutEntry dom_231 roots_231 7 s ws hint
  | 4 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 5 => checkCutEntry dom_223 roots_223 6 s ws hint
  | 6 => checkCutEntry dom_216 roots_216 7 s ws hint
  | 7 => checkCutEntry dom_227 roots_227 5 s ws hint
  | 8 => checkCutEntry dom_225 roots_225 5 s ws hint
  | 9 => checkCutEntry dom_189 roots_189 5 s ws hint
  | 10 => checkCutEntry dom_230 roots_230 8 s ws hint
  | 11 => checkCutEntry dom_228 roots_228 8 s ws hint
  | 12 => checkCutEntry dom_226 roots_226 5 s ws hint
  | 13 => checkCutEntry dom_229 roots_229 6 s ws hint
  | 14 => checkCutEntry dom_195 roots_195 5 s ws hint
  | 15 => checkCutEntry dom_193 roots_193 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_193 _ hc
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
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 4 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 4 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_16 : ∀ i, 16 ≤ i → i < 32 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_32 : ∀ i, 32 ≤ i → i < 46 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 14 32 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 46 → (Z 4) i = true := (range_split z_4_0 (range_split z_4_16 z_4_32))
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
private theorem z_5_176 : ∀ i, 176 ≤ i → i < 191 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 15 176 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 191 → (Z 5) i = true := (range_split (range_split (range_split z_5_0 (range_split z_5_16 z_5_32)) (range_split z_5_48 (range_split z_5_64 z_5_80))) (range_split (range_split z_5_96 (range_split z_5_112 z_5_128)) (range_split z_5_144 (range_split z_5_160 z_5_176))))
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
private theorem z_6_416 : ∀ i, 416 ≤ i → i < 418 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 2 416 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 418 → (Z 6) i = true := (range_split (range_split (range_split (range_split z_6_0 (range_split z_6_16 z_6_32)) (range_split z_6_48 (range_split z_6_64 z_6_80))) (range_split (range_split z_6_96 (range_split z_6_112 z_6_128)) (range_split (range_split z_6_144 z_6_160) (range_split z_6_176 z_6_192)))) (range_split (range_split (range_split z_6_208 (range_split z_6_224 z_6_240)) (range_split (range_split z_6_256 z_6_272) (range_split z_6_288 z_6_304))) (range_split (range_split z_6_320 (range_split z_6_336 z_6_352)) (range_split (range_split z_6_368 z_6_384) (range_split z_6_400 z_6_416)))))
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
private theorem z_7_256 : ∀ i, 256 ≤ i → i < 266 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 10 256 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 266 → (Z 7) i = true := (range_split (range_split (range_split (range_split z_7_0 z_7_16) (range_split z_7_32 z_7_48)) (range_split (range_split z_7_64 z_7_80) (range_split z_7_96 z_7_112))) (range_split (range_split (range_split z_7_128 z_7_144) (range_split z_7_160 z_7_176)) (range_split (range_split z_7_192 z_7_208) (range_split z_7_224 (range_split z_7_240 z_7_256)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 23 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 23 → (Z 8) i = true := (range_split z_8_0 z_8_16)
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77649__k10_aux
theorem PEqualNP.Outside.V_meta_77649__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027915483474048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77649__k10_aux.upper, PEqualNP.Outside.V_meta_77649__k10_aux.lower⟩
