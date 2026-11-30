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

namespace PEqualNP.Outside.V_meta_76825__k10_aux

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
def dom_57 : Nat := 0xaa000000aa
def goal_57 : Nat := 0xa800000080
def roots_57 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_59 : Nat := 0xaa000000aa00
def goal_59 : Nat := 0xa80000008000
def roots_59 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_147 : Nat := 0xf0f00000
def goal_147 : Nat := 0xe0800000
def roots_147 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_157 : Nat := 0xff0000000000
def goal_157 : Nat := 0xe80000000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_165 : Nat := 0xa0a0a0a0a0a0a0a
def goal_165 : Nat := 0xa0808080a080000
def roots_165 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_173 : Nat := 0xaa00aa00aa00aa
def goal_173 : Nat := 0xa800a800880080
def roots_173 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_175 : Nat := 0xaa00aa00aa00aa00
def goal_175 : Nat := 0xaa00a800aa008000
def roots_175 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_185 : Nat := 0xaaaa0000aaaa
def goal_185 : Nat := 0xa8a800008080
def roots_185 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_189 : Nat := 0xcccc0000cccc
def goal_189 : Nat := 0xc8880000c080
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_195 : Nat := 0xf0f00000f0f00000
def goal_195 : Nat := 0xe0a00000e0800000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_196 : Nat := 0xff000000ff
def goal_196 : Nat := 0xa800000080
def roots_196 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_197 : Nat := 0xff000000ff00
def goal_197 : Nat := 0xe8000000c000
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_201 : Nat := 0xaaaaaaaa
def goal_201 : Nat := 0xaa888080
def roots_201 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_209 : Nat := 0xf0f0f0f0
def goal_209 : Nat := 0xe080c080
def roots_209 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xea00e80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_217 : Nat := 0xffff0000
def goal_217 : Nat := 0xea880000
def roots_217 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_218 : Nat := 0xffff00000000
def goal_218 : Nat := 0xe8a800000000
def roots_218 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_219 : Nat := 0xffff000000000000
def goal_219 : Nat := 0xeaa8000000000000
def roots_219 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xaaa8a8a8aa888080
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xc888c888c888c080
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xa0808080a080000
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0a0e0a0e080c080
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xa800a800880080
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xea00e800ea00c000
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xe8a80000c080
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_229 : Nat := 0xffff0000ffff0000
def goal_229 : Nat := 0xeaa80000ea880000
def roots_229 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xea88c080
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xeaa8e8a800000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeaa8e8a8ea88c080
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_57
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (33, 35), (33, 37)]
def r1sG : List Nat := [3, 3, 5, 5, 33, 33]
def r2sG : List Nat := [7, 35, 7, 37, 35, 37]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5510999122695, 36296854931235, 3440353158435, 36305409352485, 5639342859045, 5510493832967, 3320062347015, 5519119288071, 5510999115527, 3320565794567, 3311470584583, 3320060519175, 5510997156615, 5510998991623, 36297324700423, 3440824886023, 3320563836167, 3311975736583, 36297324569863, 5519588926727]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb52dbf26
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a0000000a00000008800000088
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccccccc, 30)], [(0xf0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c, 2), (0xcccccccc, 30)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_57 roots_57 goal_57 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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
end S_57
theorem low_57 : Lower dom_57 roots_57 goal_57 4 := S_57.noCircuit
namespace S_59
def pairsG : List (Nat × Nat) := [(11, 15), (11, 43), (13, 15), (13, 45), (41, 43), (41, 45)]
def r1sG : List Nat := [11, 11, 13, 13, 41, 41]
def r2sG : List Nat := [15, 43, 15, 45, 43, 45]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14341586627343, 45127442435883, 12270940663083, 45135996857133, 14469930363693, 14341081337615, 12150649851663, 14349706792719, 14341586620175, 12151153299215, 12142058089231, 12150648023823, 14341584661263, 14341586496271, 45127912205071, 12271412390671, 12151151340815, 12142563241231, 45127912074511, 14350176431375]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x71c6f560
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a0000000a0000000880000008800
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccccccc, 30)], [(0xf0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c, 2), (0xcccccccc, 30)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_59 roots_59 goal_59 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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
end S_59
theorem low_59 : Lower dom_59 roots_59 goal_59 4 := S_59.noCircuit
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
namespace S_165
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (9, 25), (11, 27), (11, 43), (17, 19), (17, 25), (33, 35), (41, 43), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [3, 3, 9, 11, 11, 17, 17, 33, 41, 41, 49, 49]
def r2sG : List Nat := [19, 35, 25, 27, 43, 19, 25, 35, 43, 57, 51, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3371835790099, 53923500725011, 53889780095251, 53889645355795, 18705273269011, 12271413177107, 54087346500371, 53889778397971, 54052986755353, 54052215003929, 45118817643289, 45290616335129, 54087348990745, 53923367031587, 3475453974819, 45291253478179, 36495160457507, 3475318716707, 45127910894379, 3509679893299]
def xsM : List Nat := roots_165.map (· &&& dom_165)
def goalM : Nat := goal_165 &&& dom_165
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2b02ffc9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a000808080808080808
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c60000000000000031c000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf920000000000000e6d0000000000000b5c00000000000005bb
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_165 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_165 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_165 == dom_165) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_165 goalM u ys) : RunD dom_165 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_165 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_165 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_165 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_165 roots_165 goal_165 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_165 goal_165 := by
    have h0 : isConstB dom_165 goal_165 = false := by decide +kernel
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
end S_165
theorem low_165 : Lower dom_165 roots_165 goal_165 4 := S_165.noCircuit
theorem low_173 : Lower dom_173 roots_173 goal_173 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_57
theorem low_175 : Lower dom_175 roots_175 goal_175 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_59
theorem low_185 : Lower dom_185 roots_185 goal_185 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_57
namespace S_189
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (6, 7), (6, 14), (10, 14), (11, 15), (11, 43), (34, 35), (38, 39), (38, 46), (42, 43), (42, 46)]
def r1sG : List Nat := [3, 3, 6, 6, 10, 11, 11, 34, 38, 38, 42, 42]
def r2sG : List Nat := [7, 35, 7, 14, 14, 15, 43, 35, 39, 46, 43, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3345964533511, 46193080733191, 41829324497671, 6760986190599, 3462316369671, 46193078840071, 11021072928270, 46342747918094, 46360584661774, 3462451105315, 3462383480355, 3479564068651, 46227440479787, 46342747916078, 46342882659886, 12257889291822, 46342747925294, 41962015491847, 37409803142919, 11159031973639]
def xsM : List Nat := roots_189.map (· &&& dom_189)
def goalM : Nat := goal_189 &&& dom_189
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ea02f56
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cc000000cc000000c0c00000c0c00000888800008888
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_189 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_189 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_189 == dom_189) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_189 goalM u ys) : RunD dom_189 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_189 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_189 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_189 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_189 roots_189 goal_189 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_189 goal_189 := by
    have h0 : isConstB dom_189 goal_189 = false := by decide +kernel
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
end S_189
theorem low_189 : Lower dom_189 roots_189 goal_189 4 := S_189.noCircuit
theorem low_195 : Lower dom_195 roots_195 goal_195 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_147
theorem low_196 : Lower dom_196 roots_196 goal_196 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 6, 7)] (by decide +kernel) (by decide +kernel) low_57
theorem low_197 : Lower dom_197 roots_197 goal_197 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 42, 43)] (by decide +kernel) (by decide +kernel) low_59
namespace S_201
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (9, 25), (11, 15), (11, 27), (13, 15), (13, 29), (17, 19), (17, 25), (21, 23), (21, 29)]
def r1sG : List Nat := [3, 3, 5, 9, 11, 11, 13, 13, 17, 17, 21, 21]
def r2sG : List Nat := [7, 19, 7, 25, 15, 27, 15, 29, 19, 25, 23, 29]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3345964533511, 14315479566087, 23102915942151, 12116389207303, 18764931860243, 12167996183315, 23163112461075, 3345965324563, 23137207917331, 23137174625043, 3388949208339, 12150648801049, 18738993894169, 23163112593177, 23137342789403, 23180292069661, 18782076995335, 9986085422855, 5587837978375, 14306755940103]
def xsM : List Nat := roots_201.map (· &&& dom_201)
def goalM : Nat := goal_201 &&& dom_201
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8a055743
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa00aa0000000000a0a0a0a00000000088888888
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000000000f80000000000000cc40000000000000033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaa0000000000000af80000000000000cd50000000000000577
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_201 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_201 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_201 == dom_201) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_201 goalM u ys) : RunD dom_201 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_201 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_201 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_201 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_201 roots_201 goal_201 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_201 goal_201 := by
    have h0 : isConstB dom_201 goal_201 = false := by decide +kernel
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
end S_201
theorem low_201 : Lower dom_201 roots_201 goal_201 4 := S_201.noCircuit
theorem low_209 : Lower dom_209 roots_209 goal_209 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 13, 29)] (by decide +kernel) (by decide +kernel) low_147
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_157
theorem low_217 : Lower dom_217 roots_217 goal_217 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 26, 30)] (by decide +kernel) (by decide +kernel) low_147
theorem low_218 : Lower dom_218 roots_218 goal_218 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 38, 46)] (by decide +kernel) (by decide +kernel) low_157
namespace S_219
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59623561835838, 54108907320115, 59623646049075, 57407543588147, 64004579080499, 55225700202803, 54126121138995, 59585058257715, 59584990622517, 59632302371637, 57433313065269, 66229372664117, 66229406416181, 54126188508473, 54126154694201, 66194946011965, 54134744955709, 66220631208766, 66220631211326, 64030281773875]
def xsM : List Nat := roots_219.map (· &&& dom_219)
def goalM : Nat := goal_219 &&& dom_219
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x27840a8b16f621e3135343b8
  | 4, 0 => 0xe10825b3c7ea1984680c674b62e83a812d040a84214c67511b54102e
  | 5, 0 => 0xe10825b3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0000000000000f000000000000000cccc000000000000cc00000000000000aaaa000000000000aa0000000000000055550000000000003333000000000000
  | 0, 1 => 0xffcc000000000000ffaa000000000000ffa0000000000000ff00000000000000f0f0000000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc843497534a8534
  | 4, 0, 0 => 0x98534098514098304c98535b98535985325986535
  | 5, 0, 0 => 0x98534
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc000000000000000c0000000000000003680000000000000300000000000000000700000000000000000000000000000ff80000000000000c97
  | 0, 1 => 0xfe80000000000000f870000000000000f800000000000000f800000000000000c70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe720000000000000e400000000000000b690000000000000b4000000000000005bf00000000000005840000000000000a400000000000000496
  | 0, 1 => 0xfed0000000000000fff0000000000000ff60000000000000fc40000000000000e72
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_219 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_219 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_219 == dom_219) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_219 goalM u ys) : RunD dom_219 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_219 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_219 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_219 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_219 roots_219 goal_219 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_219 goal_219 := by
    have h0 : isConstB dom_219 goal_219 = false := by decide +kernel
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
end S_219
theorem low_219 : Lower dom_219 roots_219 goal_219 6 := S_219.noCircuit
namespace S_221
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 37), (9, 25), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (17, 19), (17, 25), (21, 23), (21, 29), (21, 53), (33, 35), (33, 37), (41, 43), (41, 45), (41, 57), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 9, 11, 11, 11, 13, 13, 13, 17, 17, 21, 21, 21, 33, 33, 41, 41, 41, 49, 49, 49]
def r2sG : List Nat := [7, 19, 35, 7, 37, 25, 15, 27, 43, 15, 29, 45, 19, 25, 23, 29, 53, 35, 37, 43, 45, 57, 51, 53, 57]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [12116455529735, 12116792519431, 23137812165383, 9968838838035, 10072387824921, 3311640839971, 45136165287205, 5536902350599, 3320230643463, 14435671545607, 5545089767175, 3354555259655, 12150649983759, 18748358079247, 18704803499795, 12141924133651, 3371835798291, 23103185171731, 23179990078231, 14384199705369, 3372240937747]
def xsM : List Nat := roots_221.map (· &&& dom_221)
def goalM : Nat := goal_221 &&& dom_221
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xec2bae2e42c74d751dc256ee1c41183908bc17b4
  | 6, 0 => 0x5e605c4a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa88888888aaaaaaaa00000000aaaa0000aaaa0000aa00aa00aa00aa00a0a0a0a0a0a0a0a08888888888888888222222222222222200000000aaaaaaaa
  | 0, 1 => 0xaaaaaaaaa0a0a0a0
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x86543260654315654321605432057654326
  | 6, 0, 0 => 0x654325
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fe01c70000000001fe00000000000001c1f0000000000000380fe0000000000001ce1800000000000001c70000000001fffe38000000000001ffff
  | 0, 1 => 0x1ffce18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff5bdf0000000001ff09140000000001e1f4a2000000000138afe0000000000095ce5900000000004a53cf0000000001b5ac30000000000000f6eb
  | 0, 1 => 0x1ffcf5d
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 9 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 9 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 9 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 5 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb369a1bb5e605c4a57efcba4
  | 5, 0 => 0xf7c60b5ce76c0702e485b15fcef65dffccde467ba4b38a289f43274498ac46c58fde83057f39e1b8758192a35e605c4a5cb37c435b1a3bce4f85b9324341173641a7d6c129a1cf9b1161fe3600e1cd8e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100000000000010000000000000
  | 5, 0 => 0x10000000000003000000000000100000000000050000000000005000000000000000000000000010000000000001000000000000100000000000010000000000005000000000000100000000000010000000000001000000000000000000000000010000000000004000000000000300000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_165 roots_165 4 s ws hint
  | 1 => checkCutEntry dom_173 roots_173 5 s ws hint
  | 2 => checkCutEntry dom_201 roots_201 4 s ws hint
  | 3 => checkCutEntry dom_185 roots_185 4 s ws hint
  | 4 => checkCutEntry dom_175 roots_175 5 s ws hint
  | 5 => checkCutEntry dom_57 roots_57 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_221 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_165 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_221 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_221 == dom_221) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_221 goalM u ys) : RunD dom_221 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_221 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
private theorem z_4 : ∀ i, 0 ≤ i → i < 0 → (Z 4) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 5 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 5 → (Z 5) i = true := z_5_0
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
theorem low_223 : Lower dom_223 roots_223 goal_223 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_189
theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 18, 19)] (by decide +kernel) (by decide +kernel) low_165
theorem low_225 : Lower dom_225 roots_225 goal_225 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 13, 29)] (by decide +kernel) (by decide +kernel) low_195
theorem low_226 : Lower dom_226 roots_226 goal_226 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 6, 7)] (by decide +kernel) (by decide +kernel) low_173
theorem low_227 : Lower dom_227 roots_227 goal_227 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 24, 25)] (by decide +kernel) (by decide +kernel) low_175
namespace S_228
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (6, 7), (6, 14), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 10, 11, 11, 12, 13, 13, 33, 33, 34, 36, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [7, 35, 7, 37, 7, 14, 14, 15, 43, 14, 15, 45, 35, 37, 35, 37, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [41833622020878, 6653643468046, 41829326327311, 12284312038159, 5519253507621, 48520885511973, 46356220479275, 14307226488327, 41962537558791, 36306049379591, 13216353562119, 46201015832078, 11017230945806, 12275237064462, 3479108985614, 37573064598286, 41962470319374, 12284163073806, 48435087420174, 12138285051150, 13375084241678]
def xsM : List Nat := roots_228.map (· &&& dom_228)
def goalM : Nat := goal_228 &&& dom_228
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xec19ac9c7bde9db2
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000c0c00000c0c00000aaaa0000aaaa0000333300003333
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x65432160654105
  | 6, 0, 0 => 0x654315
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fc0fc00000000000c38e3c00000000003341f3000000000003003000000000000c3d8f0000000000ccbe0c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff90a0000000000fe0fe00000000000ebaefd0000000000b757f70000000000a306f500000000005dfd9f000000000048a808
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 7 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
  | 4 => 3
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe4614f41c68e82397b86ccb6
  | 5, 0 => 0xddfd62dfd975ad84cb56f5069d60b0d98151f4be7f3856a26f36f0fe3c08d0233bc75c353b576e792c66de4114de6d04058fe465058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000000000010000000000000
  | 5, 0 => 0x200000000000010000000000000000000000000500000000000040000000000001000000000000300000000000020000000000002000000000000200000000000010000000000003000000000000300000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_189 roots_189 4 s ws hint
  | 1 => checkCutEntry dom_218 roots_218 5 s ws hint
  | 2 => checkCutEntry dom_196 roots_196 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 4 s ws hint
  | 4 => checkCutEntry dom_185 roots_185 4 s ws hint
  | 5 => checkCutEntry dom_197 roots_197 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_228 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_196 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_228 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_228 == dom_228) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_228 goalM u ys) : RunD dom_228 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_228 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_228 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_228 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_228 roots_228 goal_228 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_228 goal_228 := by
    have h0 : isConstB dom_228 goal_228 = false := by decide +kernel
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
end S_228
theorem low_228 : Lower dom_228 roots_228 goal_228 7 := S_228.noCircuit
theorem low_229 : Lower dom_229 roots_229 goal_229 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_219
theorem low_230 : Lower dom_230 roots_230 goal_230 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_209
theorem low_231 : Lower dom_231 roots_231 goal_231 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_219
namespace S_232
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 37), (6, 7), (6, 14), (9, 25), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 9, 10, 11, 11, 11, 12, 13, 13, 13, 17, 17, 18, 21, 21, 21, 22, 22, 24, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 19, 35, 7, 37, 7, 14, 25, 14, 15, 27, 43, 14, 15, 29, 45, 19, 25, 19, 23, 29, 53, 23, 30, 25, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45312260772615, 5713212941063, 48392270193927, 13250344457998, 39702966245646, 37397188650771, 30877528038679, 59468958348567, 3418879756057, 63961006805795, 24211202324773, 48404754209063, 12116155381511, 19972472770062, 28820140527374, 14457081500430, 66082586434318, 18812142234382, 24309801757966, 66044352212494, 23116524697863, 64030196966158, 12327263088135, 5587939826457, 23348349114169, 45291372690958]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 31
  | 6 => 143
  | 7 => 201
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x90e103564d06e495
  | 4, 0 => 0xeab3add9e287233ede93a5dab1101ec6afedcaa07f2cc11658806fc65035f4f43b52a255252dc8910b84a41a
  | 5, 0 => 0xffaa449bf8104be3f46bb158eec4242de5df71d5de67276cd163047fd0d2e0feccdf639ac87926b8c8373744c67cb4afb8c546d3b2e3b875a651912aa63b94d7a0a0bbaa9f5bdc868a640e4a77b834226f42bc3e6d1fc4d85dfaf9994451d5223fdc4f0b3e81b2b436e54b9a16bdea050784ed8803bbcf7b02316cac
  | 6, 0 => 0x616d20b061609c4c60c081b760273d5c6002e81d5a85e43758dd768e588ad64256c1f2db55f212e455abb4085561ef635528539552d5d4c551f858f9516e71ff4f8b1b0d4f5a6fd74e455e984d24cf014d08351d4ce69ba94a64fe6e4a19e0d645d63c984520d30e43cfd0224270df493cd54ec73b5bc3b438ab27093837a20037a5ab2f3582312930dd7ceb30a120d930341d6c2d7eac9528bcab8d24aa76dc245478e623a8da9423480b6d21f40ce01eaca2dd18917f941846813e1779933a17345874170d28fa165bdebe12ded9d71264f2e01182c6e910fafe6d108dfb000f0a2ca10e4c865508024c26070b6e2705d2cb9504f490800220bdc8014657c0
  | 6, 1 => 0xe9a06d57e542f83be0b0c46fdc530cc6d9d3059ed7bf8d9ad65f5cacd2b65212d03db7cacfa9f353c8bf4a13c8bd75f2c89b3aa8c85246a6c74e34aac70a26c8c310c119bf625b31be3da4c4b6dc7f86b696bc18b68b64efb6270e3bb5d9cc9cb4c8726fb2daff4aafedb434aecae8e0aeb1faadaea402e0ae7a07f8adce3011ad2c0b55a76b4f4da6bf7766a6768364a5ecf5e0a5bed7a8a39c6b8ea0c4f3239da56a379b5baa0a95225003935241a4914a5a3a8bb1328c8a7a9db889f2d53c89cec5d1896860d38577d885843a120c7fcae6e17fc490577ca473a97a636b4a7a028f36769030626f0092436ac1261e689eda76670627f365fdfdb165908675
  | 6, 2 => 0xff49e5b7fe9f3493fe6faf54fe452dc7fd6000eef995223ff85e0625f7ce2a05f6b5bc52f578abc3f4712702f3ea6d26efa703a7ed5e15c5ec9aa4e8
  | 7, 0 => 0x555e780a52c6dafb5264f3015046c4424ca3de694c8d80f44c8364a34c50a0f34b0d46544749554c46f3f1d646e757da452bb7f644efaef643cfd0224323f83b40f62fdf3fd89f2f3e0800243da3a9703da141243d32d0403cc117773c394efb3c153f903bcc4b8e395780d4386dc675376a4f693661bf2536209e1531701ec5313507a63092a0e22d6782ad2b53794828f2496d2880e0ed226d9e5f21f40ce020bd10b41feab86f1c02e4e51ae5543519e4b47719b15e6818b98c2018097fbf1803566017c2485d155b070714c25be71444561112a036a611c9fc59108cbea20e62c7b30d359d660b8daa5b07e6419707852a5a07540f0806c8af810499b2c1
  | 7, 1 => 0xa837e8f9a549f6c7a203df1fa1a94993a185d9499ce2885c9ca6bdbc9c08a19f9bea8a5f9bca85189ba44aeb9b4c7f4299f9d8c3976de83c956af0e49549597394213f909353153f92a935379244de83924276378d4f66ca8cb80d3c8c6c5e0d8c53b6888c0b847c8b9a7c8c8b3625d88b1d15ca8ac1d3288863d05b868acfaf861a5c8185b3ccb184fccbd184d0ab2d83b31a7d8284318981f06d127c1b05047bdc910e7a98c06576abcfae768e636575a33707748bed8271a8d4f07128b49770e422b06ee55b736bbf6b7e686021f6679e3ab8664a2e4d62a89ff760c081b76014a9d05fecffb25e62140358bcfd23571071d556cff38d567ab1f455b00d5b
  | 7, 2 => 0xf2feec90f0457ffeef2e9b0fee9b0dd6ee82c328edacebaced95a377ec58a0dbeb500845ea7e1bbfe72b167be5f93c5de27a972be1f09bdddbff73e2db2c04c2dae1e332dab6ff36d992242bd43a869fd428db12d358ca24d175aa0ed111535ad0c9d227d0bc3a17cea8ef3bcdef810bcd52d7cdcad7f953cab0ad57c9ad816cc98e47ffc972257ac90dcec6c8a2587dc8357a45c753aa54c613a061c5af49adc58557c3c2d474bfc1645d2cc060a091c02126d4bfa320febf75efa6be2c3e52bdf9dc12bb70a784baf2a1aeba53eca2b9c192a0b749d50ab5111350b19e29acb0b62913af99e6ccaf359018abb1a6e8ab7128a0aa70fe3da9536d8da8fc3611
  | 7, 3 => 0xff123350fee14d72febb539efdf4a2a0fda9c5a0f7fa7a3ef7af6be0f78cfa2ef61649e1
  | 8, 0 => 0xfe971ab2f92dd199f61649e1f56a71faee12c54deab44034d43a869fc708d5a6c68acfd0c0a94172b749d50ab158ad0fb03b1c5fa0e187959437159c8302b3d677cbd18269904ec962a89ff75df820a74e31041e44efaef6448b58423e51fe3b3d084ce7
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000003300330033003300303030303030303022222222222222220f0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffff00000000ffffffff
  | 0, 1 => 0x77007700770077005f5f5f5f5f5f5f5f55555555ffffffff55555555555555554c4c4c4c4c4c4c4c3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3333333333333333
  | 0, 2 => 0xa8a8a8a888888888a888a888a888a888a0a0a0a0a0a0a0a088888888888888888888888800000000880088008800880080808080808080807777777777777777
  | 0, 3 => 0xaaaaaaaa80808080aaaaaaaa00000000aaaa8080aaaa8080aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa00aa00aa00aa00a8a8a8a8a8a8a8a8
  | 0, 4 => 0xcccccccccccccccccccccccc00000000ccc0ccc0ccc0ccc0cc88cc88cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0b3b3b3b3b3b3b3b3aaaaaaaaaaaaaaaa
  | 0, 5 => 0xeaeaeaeac0c0c0c0eaeac0c0eaeac0c0eac0eac0eac0eac0ea00ea00ea00ea00ea00c000ea00c000e8e8e8e8e8e8e8e8e0e0e0e0c0c0c0c0cfcfcfcfcfcfcfcf
  | 0, 6 => 0xeeeeeeeecccccccceeeeccccaaaa0000eecceecceecceecceecceeccaa00aa00eeaaeeaacc00cc00ecececececececececa0eca0eca0eca0eaeaeaeaeaeaeaea
  | 0, 7 => 0xf888f888f888f888f3f3f3f3f3f3f3f3f300f300f300f300f0f0f0f0f0f0f0f0f0f0f0f000000000f0c0f0c0f0c0f0c0f000f000f000f000eeeeeeeeeeeeeeee
  | 0, 8 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcccfcccfcccfcccfafaf0f0aaaa0000f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f888888888f8f8f8f800000000
  | 0, 9 => 0xff88ff88ff00ff00ff880000ff880000ff80ff80ff80ff80ff33ff33ff33ff33ff0fff0fff0fff0fff00ff00ff00ff00ff00ff0000000000fcfcfcfcfcfcfcfc
  | 0, 10 => 0xffffc0c0ffffc0c0ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffc0ffc0ffc0ffc0ffaaffaaff00ff00ffa0ffa0ffa0ffa0ff88ff88ff88ff88
  | 0, 11 => 0xffffffffc0c0c0c0ffffffff00000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb3297184b3596184
  | 4, 0, 0 => 0x12a4223e716c4a5c88c2d89488e985b35a53030b29e2e4e7d6cca90b902d9ad295205b32911c30b66b4858816b50808902d6a1191205
  | 5, 0, 0 => 0xb129dae4e81ac509cf1c146b35a5486081ac3c5cad3a06ad297a94e81a53c4e88f9c6b15a522405dab5080f13a06ad4233c4e81abca78bd3a06b32a4224071acd694890186b15a84344818056788cf1a5b329e2e4e81a53c4e88f1d6
  | 5, 0, 1 => 0x2c5794890186ad2a0224051ac56a1093a06b159ca73455ac5695051206ad2a3224051ab4a908901f6b12a42e4481ac4a908901d6b15a84844818058ad290095016252238616b3c729cf1a6acf13a33c69ac56788cd156
  | 6, 0, 0 => 0xad2a33c4e80a380ad29e273c6980589480e0806c02c5795211206ad51e274680f380b0f138c040580569519e2718c02b4a783040060159e274034135894f13a03815ec5678e53a034e02c4a90890016b15aa3c4680abd8951de274071ec56789d1a034f62b5090f13a07
  | 6, 0, 1 => 0x162b394e80db00b15938c0609ab4a80f13a028e02546789d01c60129e2038200300ad2938c0601ab4a8af13a03cf62b50789d0137b15a53c4e64c380b15a5484029abca789d1203ce02c5694804036b15a541789d0380b159e0c1009ab5478e53a03cf62b4a908d1207
  | 6, 0, 2 => 0xb15a843789d0380acf138c0401ac56a8e53a02ae0252740701806b15a83c4e890380b15a4224009ac5694f16a740e02cd6952112060162b5446801b58ad41e27400dc058acf100804d5a53c669d01e7b15a9ca908903d894f14274071ec56a0f13a020e02c3c40704026
  | 6, 0, 3 => 0xb15a5434e808bd8ad29e344e81c058ac9d00304d625484e8901c70162544789d0300b15a5324481ac56789d0141ef62b4a4e8901870162b3c4680d35694f13a2407deb4a8cf13a032f6253c5c9d120701613a0380c1358ad29e274281ec5694fde2740f6253c4e8901d7
  | 6, 0, 4 => 0x129e203c200b58ad3de274051c058ad55ca718d5a53c4e9101e7b15a53c629d0380ad294a74079ac56a0f112028f62b4d789d0147016253c5c9d0358ad29e284051c03c4e80e0200d62b50789d00870162520100c0b00ad51e234079ac5694f12a028f6253b4e8901c7
  | 6, 0, 5 => 0x162b4a4480c300b09d0030405804a4e80f0302c02b4a40201806b15a53c4e80bbd694f13a03c15eb4a78e93a03cf62b4a76890147b15a53c4e805bd8ad2a4224051c058ad2a42218d5a546789d1a07b12a2bc4e80e3d8ad55ca74051c058788040202c02b4a8cf10086
  | 6, 0, 6 => 0xb329e274480e380b15a83c4021ac5795213a240e02c4a78d93a06b15a53c669d03d8ad51e234481ec56a8f11a028f62b4a789cd15701625484480e35694dd4a74079c058ad51e2318c02b4a8c9d12060162b4c78803358ad51e23400dc058ac8040304c02b4a40784036
  | 6, 0, 7 => 0xb15a5434480a380ac9d00304018058ad29f200ac02c56a09d0036b15a5484480cb80b15a5474481ac509cf13a028e02c4a78304016015a53c40344300acf101e100980568cf13a004d5a53c5e9d120700f13a03c080b00acf10080401ac5695093a028f62bca78890147
  | 6, 0, 8 => 0xb129e273861ac5694f139b28e02c56aae50086b35a53c4480a380b159ebc4021ac5694f13a02cf62b50788d0147b15a83c4e809380b15a50c100dacd695213a240f62b50789d01170162b4a529d0300b12938c0605805694f17a740c02b2740781826
  | 7, 0, 0 => 0xb15a53c4e80a0380162b4a78e93a07b15aa4a789d01580162b4a92f100870162b4a78e50087b15a548789d01980162b4a789c60370162b4a8ef13a070162b4a788d0087016253c729d0017b15a53c4e80a108b15a84a789d0148015a53c4e80c807016253c4e8d00170162b4a4e8901570162b4a78804077
  | 7, 0, 1 => 0x162b4a729d00370162b4a789d01070162b3c4e9900270162b4a4e8d00370162b4a789d0047015a53c6e9d01e7b15a543789d01480002c56948040360162b3c4e80a827b15a53c4e8901480162b4a4e8018270002c4a4e8018160162b4a789d00570162b4a789d10c7015a53c4e80a807b15a53c769d0198
  | 7, 0, 2 => 0xb15a548789d00280162548789d0017b15a53c4e890088b15a53c4e80a088b15a53e789d0088015a53c4e80f0270002c3c4e8010160002b4a8cf13a06000253c4e80f0160002b4a78804006016253c4e8901c70162b5494f100870162b4a789c60870162b4a789d2a07b15a53c4e804038016253c4e80e037
  | 7, 0, 3 => 0x162b54949d0037b15aaca789d0148015a53c729d01e7b15a548789d1a080162b50789d01470162b5594f138c7015a53c4e8d01e70162b4a78ed0087015a53c729d0007b15a53c4e80f0880162b4a78a13a070162b4a90f10087015a53c4e8d00070162b4a789d12070002c56788040260002b4a7880f086
  | 7, 0, 4 => 0xb15aaca789d00880162b4a788040670162b4a909d12070162b4a78d53a070162b4a788040570162b4a789d01a70162b4a789d00870002c564e8018260002b4a4e80f0360162b4b949d0037b15a53c4e8901980002b4a4e801806016253c4e80e087b15a64a789d0088b15a53c4e80c838b15a53c769d1a08
  | 7, 0, 5 => 0x162b4a789c60270162b48789d00270002c4a789c6016b15a53c4e801828016253c4e8018170002b4a789d00d60002b3c4e80f026b15a53c4e80c888b15a53c4e9901480002b3c4e8010060162b4a78804047015aa4a789d01e70162b4a789d30c70162b4a788901470002c56a0f13a060162b4a769d1207
  | 7, 0, 6 => 0xb15a53c4e8d00380162b4a78c93a070162b4a788900870162b4a7880a0870162b4a7cf10087b15a53c4e80a888b15a53c4e8900280162b5478e53a07b15a53c4e80a0280002c5694f06086016253c4e890017016253c4e80a0170162b3c769d00270162b4a788040370162b4a729d01570162b54789d1a07
  | 7, 0, 7 => 0x162b4a789d00a7b15a53c4e8d01e8b15a549789d0148b15a8ca789d0158b15a53c729d01480162b4a8af13a070162b4a78dd3a07b15a53c4e8d12080162b4a7880f0870162b4a92f138c7b15a53c4e8d01480162b4a78e538c7b15a53c4e9900880162bca789d12070162b4a789d18c7016253c4e9901c7
  | 7, 0, 8 => 0xb15a53c649d01580162549789d01c7016253c729d01c7b15a53c4e990198b15a53c4e8d00880002c5694f10086016253c4e8d01c70162b4a509d00370002c56aae53a060162b4a4e8900370162b4a4e80a0370002c4a7880e0860162b4c94f10087b15a53c4e804028016253c4e8040170002c56949c6036
  | 7, 0, 9 => 0x162b3c4e801827015a53c4e890007015a53c4e80a0070002c4a4e80e0360162b4a789d00e7b15a53c4e80a118b15aa4a789d1208b15aa4a789d01480162b5594f100870002b4a789c6006b15a9ca789d12080002c5695211206b15a549789d0088b15a53c729d00880162b5494f138c7b15aa4a789d0038
  | 7, 0, 10 => 0x16253c4e80a8170162b3c4e80f027b15a53c769d01480002c56949d0036b15a548789d01480162b4a78ed38c70162b3c4e8900270162b3c4e80a027015a53c4e8901e70162b4a7880c8870166b4a789d12070162b4a90f138c70162b4a4e8040370002c56789c6026b15a53c4e80a128016253c4e80c817
  | 7, 0, 11 => 0x16253c769d01c70162b4a788d01470162b3c4e8040270162b4a78990087015a53c4e80f0870162b4a4e80c8370162548789d01c70162b4a789d0117b15a53c4e8d01580002c3c4e80e026015a53c4e8040070162b4a789d0187000253c4e80e0060162b4a7880a887b15a53c4e80a8280002c56a8f11a06
  | 7, 0, 12 => 0x162b4a788040270162b4a4e80a8370162b4a789d01b70002c4a78804016015a94a789d01e7b15a53c4e991a08b15a53c769d0088b15a53c4e80a1380002c56789d0026
  | 8, 0, 0 => 0xb15a53c4e8d0380b15a53c4021ac5694f13a004e02c4a789d0016b15a53c4e9903d8ad29e274055ec5694f13a032f62b5594f13a070162b4a789d0358ad29e274021c05894f13a038d62b4a789d01e7b15a53c4e8903d8ad29e274051c058ad29e2718d62b4a789d0037
  | 8, 0, 1 => 0x162b4a78ed3a07b15a548789d0380b159e274009805694f13a03cc02b4a789d0006b15aa4a789d0380b15a527400dac569525e2740f62b4a78e53a07
  | 9, 0, 0 => 0x2c5694f13a06
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x325f3960000000003203381900f080003043011838f01800001c38603be098000e3cf8e7070f870001fc07e0ff007f000003ffe000ffff000000001fffffff
  | 0, 1 => 0x3e03f81f00f180003fffffffc71fe7003fe3c79fffffff003fe3c79fc41160000da0c686c40f67003e7ff9ff3fff9f003c63c19e3cff1f00325f39793bf098
  | 0, 2 => 0xe07000000000000ee07000000000038e0180000000000000e0700000000000000000000000000000e000000000000000000003ffffffffff1f8
  | 0, 3 => 0x1c386000000000001c386000000000001c00003b000000001c00003b0000000000380038ee98000000380000ee87000000380000ee80000000000038ee1f
  | 0, 4 => 0xda0c686c40f67000da0c680000000000d80c606c00f60000c00c006000f00000c00c006000f000001800600c0006000325f39793bf09800001c38603bee9f
  | 0, 5 => 0x19c3e60c0006000019c0600fb00600001803e00c0eee0000000380000ee8000000000000000000001800600f8ee7f0001800600c00060000fbcfee7c70fe7
  | 0, 6 => 0xdbcfee6c40f67000dbcc6803b0000000da0fe86c4efe7000da0fe8000ee80000c1cf866000f00000da0c686fcef7f000c00c00638ef1800019c3e60fbeeff
  | 0, 7 => 0x3003001800fe070033df3f79fbf0f8003203381900f0800031c30718f8f0780031c307000000000031830618c0f060003003001800f000000dbcfee6ffefff
  | 0, 8 => 0x3de3c786c40f67003de3c780000000003da3c69ec4ff670031df07003b00000031c30718f8fe7f0031c30718f8f0780031c30700000e070031c30700000000
  | 0, 9 => 0x3e03f81f00ff80003e00001f000000003e03f81f00ff80003e5ff97f3bff98003e3ff8ff07ff87003e03f81f00ff80003e03f800000000003de3c79efcff7f
  | 0, 10 => 0x3ffc061fff0060003ffc001fff0000003fc3ff1ff8fff8003fa3fe9fc4ffe7003f83fe1fc0ffe0003e1ff87f00ff80003e03f81f38ff98003e03f81f00ff87
  | 0, 11 => 0x3fffffe0c00060003fffffe0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12593140208010001211300912c080001049114830c010001259314932c09000063468a3070c860000ec03e06d003f000003dfe000bb7d000000001fdf77eb
  | 0, 1 => 0x3b13b41d92d1c0002f36ecb7871dc6002902841fdf77eb0029028414801140002d26ccb6851d4600167d79eb37cc9600146d59ea35cc16001259314932c090
  | 0, 2 => 0x14ed5be26dae3f0014a55aaa5dee2f0010c9134878e2390004a44aa24d2e2f0004a44aa00008040004004802002e000000800200482229003b5bb55db2d1d0
  | 0, 3 => 0x16fd7be068aa3d0016fd7be02088140016fc220b7f66ab0016fc200b7f44820016d97b4b7aeeb90016b57aab5feeaf001611780b12ee800014ed5bea7dee3f
  | 0, 4 => 0x2da6ceb6cd3f6f002da6cea0000804002d82ce16c83f69002da6ceb6803f44002d02cc16803f400029828614c833690012d933497ae2b90016fd7beb7feebf
  | 0, 5 => 0x3ffffff4e8bb7d003ffea61fff77eb003f93fe1fdaffe9003f13fc1f92ffc0003f12a41f9277c0003defdffefdff7f0039cb9754e8b379002fb6eeb7cf3fef
  | 0, 6 => 0x3ffffff6edbf7f003ffeeeab7f4c86003fb7febfdfffef003fb7feab12ee84003ffffff6a0bf54003defdffefdff7f003dcbdf5ef8ff79003fffffffffffff
  | 0, 7 => 0x3da7debeddff6f003bdbb75dfaf3f9003b13b41d92f3c00039cb975cf8f3790039cb9740208010003983961cd8f369003903941c90f340003fffffffffffff
  | 0, 8 => 0x3defdff6edbf7f003defdfe0208814003da7debeddff6f003fffb74b7fc492003defdffefdff7f003defdffcf8fb7d003defdfe26dae3f003defdfe0208814
  | 0, 9 => 0x3fb7febf92ffc4003fb4201fdf4482003f93fe1fdaffe9003f5bfd5fb2ffd0003f37fcbf97ffc6003f13fc1f92ffc0003f13fc00008800003defdffefdff7f
  | 0, 10 => 0x3ffea61fff77eb003ffc201fff4482003fdbff5ffafff9003fb7febfdfffef003f93fe1fdaffe9003fffffffb2ffd4003fdbff5ffafff9003fb7febfdfffef
  | 0, 11 => 0x3ffffff4e8bb7d003fffffe0208814
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wireD_ok_all_80 : ∀ i, 80 ≤ i → i < 90 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 10 80 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 90 → wireDOK i = true := (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32)) (range_split wireD_ok_all_48 (range_split wireD_ok_all_64 wireD_ok_all_80)))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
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
  | 4 => 8
  | 5 => 111
  | 6 => 635
  | 7 => 867
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc35cd5c2bbe216ecbb4d40a6876b19d47da25e477bdd5dc768cf076009c4206f
  | 5, 0 => 0x985ea42393d4d446935df523931b7a5f918f93a88b65993989a6ee76899b3d8088a8def3861f775381de74777fc490577fa0dce17da3ad6b7d4a16757a028f36787000f3762c3e5d7575d3e8742c623571a8d4f06cd3af3b69904ec9695c11bd68cf076064e54507640a19726399b0cb6178cddf604b7fac5b6df9d156d899a3535d82e44fdb69544e257cee4b29c4b94764459646c3c7c144a4ca48442e678d4134f9f440a295a03f181cdf3bdb8fc13a477a8b39062e863628707533f546732f4a7af72daa3e082bbcb1412a3dc6e029043e3126d8da98255e10552386abb222de102d1f25af211cfa54511787dcc4142dd24d05dcb26704f8614902b63eae
  | 5, 1 => 0xfb621535fb1edbe9f7168e06f6cf46d5f4af47f4f31cb94bed5e15c5ec7936b7ebf6128de7f9b9b1e7e8f3aee6600768e43f247ce2b2bcd4e29c160ce1c5e7a3e1854d08e0025c5add62d692d97abeb0d5dd20f4d19ccda8d1874aebd01ce610cc54d29bcb99452bcb1a631ac7330849c4270e36c2c750b6bebe9b13b86216a7b1fadc57af9f242faf60cee3af371650ad2c0b55ad041d7dac194df9aa268faea99ecdc2a2916d92a193dd33a0a941cd9ebcd55c9eb8fd089c981a1c
  | 6, 0 => 0x1b0c122d1ae55435197283231922a38d191cb5ea18bc18ae182690ff17e5a7ad17c2485d1798af2816e53d67169aceab169411ed1658ec5615f9d19d15b01190159b56a6146dd678143df38c141a49b21341152f13277ab8120456091117f30010f9c29310d6ef021096e6f2107eac71107e292e1042be7e0fb14d190ef87a470ea563de0e7b5b730e4d53920e29ee160debc1390d8687440d0ad67c0cbf98d00c76b2fc0c2a1a3b0bf759b40a183fcf09c80e50097f425507f0940f07e5086e07917b04073e6337071ebcc606c8af8106afa0d90661f08105eb793805e4af240567fa510496165b0436b17102d338cd016dcd9801271ba70104b42a006610b3
  | 6, 1 => 0x378bca193664ee0d3661bf2535bfff7d35389f9734d659423462b55c3428a0bd341a9a9d340c055d332b6cf031ceea5331c427d73157e380314fc4ae312ec5163092400b3023b7ec2ff3f7d72fae3fae2ed9546e2ceb381e2ce182462c42fb072bf0eb492b32a9b92a410c032967649128f2496d28ebeb2e28d62a6228992b9b2880e0ed2700dc1926b8bfe52620b926260bcdd723eaeaeb2275168c22488b2121d6d258218b094a2181ace6216f8e382165732f212ee1de2127288121237ca42086ec83203f2ac82039fdd71f8294af1f2d38701f09d1041ec054711e9742441df565bf1d9638b71d62fcac1d5a1b4b1d0839f91ce8b2cb1cb356241c47a89d
  | 6, 2 => 0x4b3060ba4a6281b749ee7a49496f5b49490ec1af48bcadee489483274858573a47e8ab4047398a30470b4f5746f3f1d646ccc4df46b816f9466a84624621c469461df00c45eb319d45dc9cc345c7c854453795324536c6aa44efaef644e31715448b584243fb4dfe43bcd98743b89a5d433fa33f4328f2a34323f83b418491fc410bb0474103154f40eb36814090fe93408d53e23fd129013fa021c53f9e967e3f55384c3e686bb03e51fe3b3e40098c3e354ada3da80a963d6b71c53d32797a3d084ce73ce410fd3cc98e253cc117773c904c443c394efb3bcc4b8e3b41294f3b2a790d3a8b1d0739fc28fb39f45ca4395780d439385a3238f0c1d4380892c3
  | 6, 3 => 0x651a057864ef0a7e649f79ed61a7f2f160605e1f6014a9d05fc7fb7a5fb4db715fae7b465f63a4c65f16df6a5ef5b1065eb20b5c5e7bfcba5e4217635df820a75df3c6e45da496675d470a605cfc81f05cc7f3d45cb8336e5c99dfdd5c52e2da5c0aab315b9966485b141d745ab2002b5a68458d5946e8c7592a4abf58d7e68458bcfd23581d1f79578e790157607d9f5745e0fb571071d556ef7b3656b21c845695158656498a45557784d654bb1162547c7bae5344c02b530b24bc5270f6e4512747d650a6c5dd50a2e52b502599394fb35b3f4f06e9054ef1dd984e7581dd4e4076434e31041e4df6d1214cd1cab54ca3de694c3ac3c24c1021324b830297
  | 6, 4 => 0x7fcf8a267fa881117f4c46bf7f31c35f7ed90fc17de26d157d1bcfb67ccba2397c1fa32f7b901b097b35a4047b3164647afac6a87af2a18d7a98c0657976ef16796fc6a8770282c076ec03677681c1b376583ef0762c3e5d748bed82746d8079738a87c772d87a3471d35f8e71a8d4f07128b4977032d0ab701c39856fd3bb1e6e62b4746e13b8366dc2c7166d5d4dc16d4f0de56cc659836c453e1d6bc738476bbf6b7e6b97f7d96b2f3d7f6b2864856af635436aeee7da6ac987926abc9c646aa02f9d69904ec968f3bf60686021f6685f3552684ea6b868353e5967c32a5967b86005671e79e566e015ce664a2e4d66145b6d6610a6ce65e5a9e9658d8575
  | 6, 5 => 0x97a3ebd5976de83c9709918896e4c097967edfc8966cf0ff95c62ad9956ad3289556de6894f20c5594603ffe9437159c9353153f934f2dc49309a0c392f9ae4292a2d2b29274a528919509529166afe9910e8f9a90d037819081efc68ff0a8ab8ee768878ed5e11c8e997c848e26e5f78d6004ce8cf0a16a8c764e5c8c5fd6378c0b847c8b4499f98b04dcb88ae6b1a68ad639ce8a9576cf8967b2fd895dfe5689149b30881a721687f0511687bae71d87a348c386a5a337852cab0a84aaecad84952cea83bf71ac831e58878302b3d682e41c918277192481f06d1281dc083d81db8c7a8182b75980f382ad80e86ade80e5759f80d42feb8073565a7fe457a9
  | 6, 6 => 0xb5f33b80b52fe6ddb5088a0ab4cc6c9eb3d1d119b34b2de9b2f9fb01b2e7a71eb193fd03b094f4e0b0499080b03b1c5fafecda51af0f6220ae4f39bdadcd0863abb1a6e8ab66b2a0aab36682aa6baa8baa4ba25ea8fc3611a8fa0dbca7b2ffc7a7454648a744aa91a6e386d1a57dc04fa55e128ca51dfaf1a50155e6a4e102aba44b4e85a3d38329a2e072faa258df4ea24d3e86a23ca965a204a732a0e18795a0737177a068cacba010042b9f6861d19f67cab99e99574a9e6a3a109e341bb39d8d66309d6407ef9cf064099c66e1d39c4f9bc39b751e6d9b52b2589a557ea49a31aaa69a1c8ce89a158b9b990154d498311a659811f11d97fc608297e41072
  | 6, 7 => 0xce46d685ce449887cd66305ecd4d4423cce31d9ccc54468ccc42fc48cbfe47a3cad7f953ca1620dbc9cde932c92eff1fc8dd4c28c8c1c799c8a2587dc840f805c80b3e80c74cab47c6fe3e7cc6fa342cc6e14c64c6bcc5edc5c9a184c531a405c52caadfc4d4be76c4359a57c406c3f6c3a6edddc3a4d847c38b53ddc353aa7fc2ef53cbc260275fc2440854c23be256c1ce592cc1438dfbc0a94172c060a091c0429fd7c03ea3a9bfdda1e4bfccba17bfb4dfb5bf5bba09bf3fcb31beb94159bd5d4066bd0264adbcf80b4bbc0e880fbbe7a43ebb245619ba47a138ba042ecbb9f702f7b9e5b3fab9713336b8d7c482b8750d6ab853a286b749d50ab73c469d
  | 6, 8 => 0xeab44034ea7e1bbfea2c176de9bd95f2e927bc4fe892569fe83f8ab9e7b160ece693d23ae604fcffe5f93c5de4ad51dce45de151e3507f23e335bed4e31753a7e244b55ee1fa81cde107e125e0a8bb7be07885e0dde8bf08dd881ad4dd580b4fdc5b1b28dbea5838db7c6105db657adadb5e9e9adaa29e8cda93a124da610e3bda5e734ed99b48e8d8a55fdad89baa02d87e019ad871e3f2d80bf947d7f17e9ad7e5e446d66253abd5cf0959d4ae00d2d44455f0d43a869fd2ce1507d2a899a4d23889ebd227a095d222218ed1fecb1ad1899338d0c9d227d0c2ed06d0631327cfd29977cfba4a1ccf93d6a0cf6ae6fbcf290deccf215bcdcea8ef3bcea355f7
  | 6, 9 => 0xfdf4a2a0fd9737c7fd82f821fd1304b1fd02d7c8fca2ea8cfba0a51cfba0428cfb8d1e6afb645333fb30815ffae1f4dcfad3ffe0facfb439fab47fa8f9bb5deaf895c760f82deeaef7d2af72f7b1d95df7998eaff7712f20f7638fc9f760f6a9f6e1cd84f6d37512f62b4b74f61649e1f60e6587f6045146f5f4fc2af58a272bf56a71faf4693521f43a4527f3498f0ef340190cf323257cf2e80e5df2df2f8ef2ccc65bf224517ef1fc65ebf1deac57f101fc6eef801857ef12d323eeb6c0aeeeb4623aee82c328ee2db852ee12c54dee0b492fed2e695fecafe3ececaefd5dec58a0dbebed4b1aeafba58b
  | 7, 0 => 0x147be17a14755aa7147387c8141f8fdd140ddc3213b478a2133606d912fd05a512c7ac7e128177ed126f593f126ac74e122bc8a911f546a611afac1a116093e1111d5c6110eee49c10bcd6ce10af5719109989db108a8de80f970d4b0f88aeee0f1c517e0edcd7070ecd7e060eccb7400e532e160de1f81f0dd0f89d0db6ae630db3a33c0d16e72c0cf6d6570c9500f20c041eab0b8bbf6b0b5d6d290b203b970aeb161509d69a71092808eb0907828d08cb2a3508719fb80801277907f0d0240790ca2a058c8cb8046cf47e0451cc9a0426a54103a5f4b30346c6ec0327c54502fbbdeb020fff7e01c0cf2f0185e19d0132a60a0122554d00f26ece002f4827
  | 7, 1 => 0x2563fe192547379b24f1d90e24c4815c24bad1af24ba3ed6244d7067242a74e0241a19e723fc0e4423d4986c23bebf2123937e8522f2b390225227cd2238b79e2232fccd220a9a9b2205790021d460ea21b4474221a9023c214b27412136416c212bd532204508b5201138cd1ed943511eb180c41eaec2be1e21c84f1dbf2e791da3c2791d43fbd41d42c60e1c91f0b51c7f660e1c1160c61bd38e271b9b06e31b6588df1b54b30e1a6beff41a52295d1a51558f1a4426601a3039c41a28899f19edd2a91983ef5b196926bf19570811194d07b41867ad1417c0281517a485a01742223f174164871703b38d16ff67ae169f5cd9169ad4dc167ebc1d15303b88
  | 7, 2 => 0x38f32a203860df7e38495668380b1a5e37fc88ca37a8b67b368f6cac35e8537e35db2393358f846f35895b043578c84e352b3a5934bd92e334bca48e33ac494933740dd1332ee49d32db8bcc32c96d1e32b9d019327c9e7a3265f79931c32ec331b30d7c315f0dca3116eaad30a9414830a6803d307f0a6530797d6f300d39e9300c253e2ffd69612ff1212a2ff00c9c2f57be142ee5f83b2ea7d59d2dbb214e2d7c3bfb2cfda1512ceb381e2cc710002cbbaac62c9d909e2b7a0cc62ad2a9b42aa9504829f7564d29e93d1729ac83962990644b293de185292e66d9292c0d9728a5bcb4280c081527d93e0027819342276f815f26c74c0626b609292639e611
  | 7, 3 => 0x4b36c4a04a1cb69d49e5240849dfd61949d837ae48be36e948a30f48482cc71147f7376147e5621747c0936847aec13b479295b9477294e6470ecdb246d9577146ce968746cd9c50465f78f84621c46945d1eda1455fb1d04541e84844aae862449d41de448b58424488eff644333198440fed9243fdcee443cb072842a809fe4298d5fc424b4c7341cd32dd41a234a6417604ab414c6349412582f0411da5b740fd5c89408d44063ff1a89f3fe16c1f3f1911403ef2c9303eca17bc3e51fe3b3d9cd9ed3d41059b3d0bb5b13d084ce73c5cd0913bbd9fd83ba453603b9517d93b8c25f93b6b92a33b41294f3aa5adab3a97ffb83a36cad539c95bf039559c2f
  | 7, 4 => 0x5dfdbd4f5df820a75db7a25f5d017f515c6c86d75b7badac5b1760205ab5abb15a910ab55a5fb9955a24f22f5a0f56b159428c4e58871ddb58652e3d57c4634856cdce4e56713ef9567057c4564fc878564cc3ef563d6c9d5619d07f55fdc57d5516b86d53ebb6ee53e3298153d94335538ed0be533d435d532b31af5310cae852e2f8d752652dd551bbbb755169512f5164663951529dc450c1bb7d50ba5f8b50a840dd509f8ca3509cfade506e3a1a50429db55015e3964f85907a4f4e6d214f2308104f1d7d8f4f1c75a54f01e97c4ef5be6c4ed13bb34e31041e4dcff4e94d2f3c8a4cfebf194cae6cf64c6505a34c1021324c02950f4b8b4c2a4b43cfa0
  | 7, 5 => 0x72675a3b71e3fb2171cfa26f71cce63971801e44711403f870821968706ffaba6f9675c96f653f376f36b6b86f321f156ebd78496e04382c6d97aec66d6ed5cb6ce0bd3b6c96dad26c8cdfa26c33a3606bf88c416bf2d3266bd02c766b58cb236b3d020a6af4746f6aeac5db6a866f276a801d6969da45856999900369904ec969415288690b0d3968f8c50e67e36ec267af13ba67a3692b6724e6de6722ad006716b47367108e52664b1a336608c413655e0be164f1090064bb1a686438425e6430b85d63ff7f4763d8096f63716914630363cc62125aeb6131850560bf4dc9604bbc7e60364b426013f4555ff63ef25faaa4325f6ce3e65eec2d245e471a63
  | 7, 6 => 0x852f6aa28507f4ca84d2c17584689b4d841693fa84135e9584013fe783f3378c83974926836cb1a683490ab0831991368302b3d6824f20f6824ebd7681d2870381a2fbbd814773118130b34b8129707a8128f3f38124f5e780d29a397fbb0c1d7f82a65d7f2d59fd7f1e4fa97e2a903d7dd7bdf57dcefbd27db0481d7d57e2b57c40e7c27c3a52057b84bff87b7c8fb07b4367897ae964887a7938dc7a51c30479ff8fe979fc07f6795af53878e4f5a278d7caf178101b4377cbd182779b444e776a85b4773a3b4c770282c07673e45e764d3db5764401fc7596bf2d75910ad3749a204b745985b3742c1b0373f742fa739f2b3973793d2472f58c2c7278be20
  | 7, 7 => 0x97a2ad8897941ecf977c745d97181da9967edfc8966e67f096292136960bbbd995f9626495a7016595546bd09542aab194ffe11f94ea215094e23c7194dbd1b494acc9529492ddb2948431fc9452b81d9437159c93a06ffc93080b4c9301e1e192bd4609928a057691ffdd07913e368f911bcb6190dec3a290943691902d5b0c8ff96af68f9730f68f95124e8f8b65ae8f66a91b8f0252678ed4acb68ea1b5b78e5c135a8dbf9f568d8425078cac4f718ca877188ae474e18a713de38a3f96dd895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc889ee77a87a84624878389bf877f470c86bb2776867440dc85db428985823cea857f3777855c7284
  | 7, 8 => 0xa888922ba86f1acca86c13e6a7de7870a70cc526a6ea9da8a64e8b36a61c3eeda5ef21d7a5dd0329a5c07eeda5938a8ba54e664ba54349f0a5312b42a52b97c7a4c9dd97a4c92733a42a80b8a4234630a3dc3944a3ac4ce7a37ea8d1a304b735a2729855a26835d3a258df4ea1f4e361a1ea2ffda12b7e51a10a5eb9a0e18795a0bdc985a0643912a04f7c21a039bc459f9b20929f36c9de9ee8568d9e60f45a9df24a1a9deb9d439d3b975e9cee05e09c31e4e49c26fc249b87d20b9b237b579b0132a19a8d182a9a80d3c49a7af97c9a31aaa69a02cdee99d4553f9972845b991cda3d98e639c898c8770b98a7fe43989ed46798440b2297e4107297b3be83
  | 7, 9 => 0xbc0e880fbb67486ebb5f66ffbb32f41dbab4727abaa031c9ba7a062eba47a138ba322c81ba2b822db9fc0058b96ac126b9653685b95ca379b940c30cb93140c9b8db3bf4b8b93da7b7f96484b7ba7b55b7794bf6b6e02c80b6b375dab5e0fc76b5bdd37bb535655eb4f2b450b41a71fab40748eeb3c7f7b0b37b151bb35ff266b34b2de9b275c1e6b1838f47b158ad0fb14a7c74b0b06ff8b03b1c5fb0316723b0049811aff87daeafe37ca7afabcd08af1d0a4eaeaf7316ae9fb3e9adf473f8ada97aa9ad1f9a1cac584a90aba98afbaba7945fab8e1314ab858806ab75d046ab2b8525aabb0592aa7319c3a99d0106a96bd003a8fdcabba8dc75baa8aceb64
  | 7, 10 => 0xd0ab1f49d0657b73cff609b7cf54f589cee4c42bcedaf033ceca0d03ce8e225cce16f6e3cd9702facd79adfbcccd458fcca5cfb7cbd6d1cbcb884e68cb78c448cb41d630caccec61cacb121cca965058ca94fea2ca93785dca2c216cc8f91191c8e27018c8bac5fac88323f1c82a4e78c7fd48dcc7b80108c7abb727c77e7691c74aa3c2c708d5a6c6dc9e7ac68acfd0c52d073fc4cca2acc43bc065c3e57ed0c3753fb4c2157f87c18ac36bc169a7a0c1522335c11b76cfc0edcc81c0a94172c09467eac08ae272c088584ac02871dec026c9e4c016ba9bbfeb7902bf942fc8bebd2cbbbe769f18bdb79b24bd95ab3dbd541193bd4e9e51bcc844cbbc1d1430
  | 7, 11 => 0xe50d18f3e4ee680be4386609e3cc9162e3963e6de337d007e2760958e07b3ab3e010dfbadffd34dddf5c7d15df1c1212df1b03fddf0b1436deae0fc1de9c7c68de7c5035de53bb01de2570bcddf5fcc6ddce86eeddb2f137ddae2572ddaadc85dd44ebefdd21c15add09d483dccedae9dc851221dc5b1b28db747efcdb4ac3addb3264eddb27b5cbdabcacbbda8a437ada5e734eda5a94e6da1ba67fda067d68d9f67adfd99ad6ebd982c8fbd916e5cfd7fdd228d7c1c93cd753c3f4d7000549d6363344d58f793dd519e096d4b4a79ed48d31c6d45050ead3ba0645d35f5289d2c7c583d2b37aa2d277431ed271ba71d20f18d0d1c37e0ed15e3226d0c3bd27
  | 7, 12 => 0xf4b6683ef46969daf4643038f452118af36e4cfcf3498f0ef303e5cdf303c3f4f2dc4118f29f8f19f29bf981f2894adcf26d989ff24622c7f2084b3af1de1c4af1dccc71f1af9c79f198da04f179c596f13196a3f071128bf05ab396efb5a3deeee8ad45eee28738eeca28f2ee18b783ee12c54deda087bded6973f8ece124ddece046c1eccf062fec9f0221ec663512ec4ae460ebeba476ebc5bbfbeb5881baeb406b8feb1c83beeacf38b1eac36ef1eab44034eaac3b0bea5d0618e9f6ba3be9e3dfc4e9d243d8e9877a69e8f3ed30e8dba282e8a9e5dbe7baf5ffe78c552be76e1fb8e7125d9fe703cb5fe6c3db03e6a45857e6527f1ce604fcffe5f2c308
  | 7, 13 => 0xff89d50dff652815ff33d146ff257e59fe971ab2fe5a0e72fe09dc14fdf7bd66fddc089cfdb187fafd76da79fc4e4806fc453af5fbcfa734fbadfa39fba0a51cfb8cf931fb3c38d9fb1f7172fab21684faa3a2ccfa359d84f9dd0963f9d0f0ddf9554771f92dd199f8efc2edf85d4df5f8037aa5f7e5a0b6f7a272fef779aaaaf56a71faf542c7dcf4c886ec
  | 8, 0 => 0xf9554771e5f2c308c43bc065c02871debc1d1430ba47a138b40748eea42346308ff96af68f8b65ae5d017f5146d957713ef2c9303ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8110400000000c010300000000c5103000000008110400000400c520300000000c010200000515002010000000084100
  | 5, 0 => 0x5404120400000310402090000000084100000002008120400000000811040000042041207000005244020400000000000030000053440204000001044020400000200812040000053440204000005250020400000100412040000000000004000000008110400000000c010100000314c420500000000000080000021484207000002048020400000534402060000052440205000005110120400000000811040000000081104000005444020400000530812040000000000003000005344020400000000841000000010041204
  | 5, 1 => 0x105101000005244020600000000811040000000000008000005150020400000000c010200000524402060000000081104000000010010800000524402040000000100108000005110120400000000c810900000520412060000000081104000000008410900000544402040000000081104000000008110400000511012040000053440206000000000000400000000000060000000081104000000000000300000314c4206000000010010800000000841000000021484206000000000000a00000204802040000042041207
  | 5, 2 => 0x54440204000000000000b00000000000080000000000008000005244020600000000841000000051500201000000008410000000544402040000000105101000005344020400000000000020000000081104000005344020500000001001080000031040209000005344020500000321002090000000081104000005110120400000544402040000010041204000000000000b000003110020900000104402040000053440204000000000000300000100412040000000081104000000010010800000000c51030000021484207
  | 5, 3 => 0x5344020600000540412040000051081206000000008110400000000c01030000000100100000005444020400000534402050000000000004000003208020900000204802040000010440204000000000000b000000008410c0000020081204
  | 6, 0 => 0x100000000000000000054041204000000004010500000000c0101000000000000d0000000100108000000000000300000000021040000000000002000000004010d000000000000d00000000061050000000002107000000000210500000000021040000000084100000000000000100000000061060000000040104000000000000a00000000000010000000000000000000000000e000000000e104000000000e105000000000000d000000000a1040000053440209000002048020400000000061060000000040104
  | 6, 1 => 0x21484209000000000a1050000000000004000000008410400000000c810900000000000040000000100100000000000210400000000000080000000000001000000008110400000001001060000000000004000000000000400000000000010000000041104000000000000400000000000010000000084104000000000000d000000008010400000000c4105000000000000800000104402040000000100104000000000e1040000000000006000000000000100000000c4106000000010010900000000000010000000002109
  | 6, 2 => 0x101104000000000000e000000000a10500000000c810900000000000040000054440204000000008410000000001001080000000000002000000008110400000000811040000053440209000000000000400000000c010a00000000841070000000100104000000010010100000000c4109000000000000400000000000060000000041104000000008110400000000000060000053440205000000000a10600000000c01010000000000008000000000210400000000851040000000101104000000000e1060000000006105
  | 6, 3 => 0x210400000000401040000000000008000000000000a000000000000a00000000061040000000100108000000008510600000000c41090000000006106000000000000b000000000000800000314c4205000000010010d0000000002104000000000000b000000000000300000000000000000000100106000000000000e000000000000b00000000811040000000000004000005344020500000000000000000000000001000000000e104000000000610400000000021040000000002104000000000000e0000000041106
  | 6, 4 => 0x81104000000000610600000000801040000000012105000000000000b000000000e106000000000000100000000c010100000311002090000000000001000000000210600000000c01080000000000006000005344020600000000c410600000000c5105000000000a10600000000000080000000000001000000000e10500000000000030000000000000000000000610600000001001060000000000009000000000000d00000000c810900000000121060000000084109000000000a10500000000c01010000053440205
  | 6, 5 => 0x610600000000c41060000000002106000000010110400000000000040000000040104000000000e10500000000000040000000100105000000010010d0000053440205000000000000100000000841040000000084104000000008110400000000000040000000100104000000000e1060000000006104000000000000700000000000040000032100209000000008410600000000000030000000040106000000000000b000000008110400000000000000000000012104000000000000b0000000002104000000000000e
  | 6, 6 => 0xa106000000010110400000314c42060000000000000000000001210400000000061090000000084106000000000a104000000000a1040000000081104000000000e10400000000000040000000006104000000000000b000000004010500000214842090000000081104000000010010d00000001001080000021484209000000008410000000000000040000053440206000000008010400000000061040000000000006000000000000d00000000021050000000081104000000000000300000000000060000000000000
  | 6, 7 => 0x534402060000000002106000000000000d000005344020900000000c0108000000000610400000000841090000000012104000000000000a0000000040109000000000000100000000000000000000000000000000000000800000000c01010000000100106000000000a10600000324c8205000000008110400000000000040000000081104000000000000b0000000000004000000004010400000000000040000000041104000000000e10500000000811040000000100105000000000000b0000000002109000000000000d
  | 6, 8 => 0x81104000000000000400000000c010100000000000040000021484205000000008410000000001081040000000084104000000000000100000001001060000000000008000000004010600000000811040000000084106000000000000e000000000000b000000000000800000000000060000000040104000000008110400000001001080000000000009000000010010d0000053440206000000000a104000000000000e00000000000010000000081104000000000000b000000008110400000000801040000050085209
  | 6, 9 => 0xe106000000008410000000000c010800000000811040000000104104000000000000d00000000811040000000084104000000008010400000000000060000032080209000000000000000000214842050000000000002000000000e10600000000061040000000041104000000008510400000000121040000000000003000000000a1040000000081104000000004010400000000c51060000000000000000000000e106000000004110400000000811040000000084106000000000000a000000000a104000000000000a
  | 6, 10 => 0x210400000000401050000020480204000000000000400000000c010800000000851040000000100100000000000000800000000c010100000314c4205000000000610900000000411040000000000004000000008010d000000000000b000005344020500000001001060000000085104000000000000e00000000c0106000000000000c0000000006107000000000a10400000000000080000000000008000000000000400000000000040000000006105000000000000e000000000000200000000021040000000000008
  | 6, 11 => 0x811040000000084105000000004010500000540852090000000000004000000004110600000314c42050000000000000000000000000a0000000080104000000004010600000000801060000000041104000000001210400000000000010000000000008000000004010400000104402040000000040104000000010010800000001011040000000002105000000000000b000000008110400000000c010100000000000040000000000004000000000210600000000811040000054041204000000000000e0000021484206
  | 6, 12 => 0x104104000000010410400000214842060000000100105000000000000d000000000000d000000008110400000000000060000000000001000000000000d00000000411040000000000008000000000a10700000204802040000000041104000000008010d000000000000b000000000610400000000c0108000000000000000000000811040000000000008000000000a104000000000000000000000000040000000040104000000000000400000540412040000000100108000005344020900000000811040000000000001
  | 6, 13 => 0x610900000534402060000000100101000000000210400000214842060000000000006000000000000d000000010510100000000000080000000084104000000000000500000000121060000000000008000000008010900000000841000000000100106000000000610900000000c41090000000080104000000000000400000000061040000000006104000000000000a0000000100106000000000000800000000000080000000000001000000000000d000000010010100000000000020000000000003000000000a109
  | 6, 14 => 0x411040000000081104000000008110400000000000030000000100104000000000e10700000000c41060000000000001000000004110600000000c01010000000000008000000000000a000000000e1050000000040105000000000a1040000000012109000000000000e000000000000d000000000e10400000000000050000000000008000000000000800000000411060000000000001000000008410400000000401060000000000008000000000000400000314c4206000000000000200000000061060000000012104
  | 6, 15 => 0x40109000000004010600000000801040000000000000000000000000b000005344020900000001011040000054085209000000000a10400000000401040000000000004000000000000c00000000811040000000000008000000000a1090000053440205000000000210600000000401040000000000000000000000000d0000000000008000000000e1090000000006105000000004010400000000801040000000000004000005344020600000000021040000000084107000000000000b0000000100108000000000000b
  | 6, 16 => 0x84106000000000000b0000000000008000000008010400000000811040000000040106000000000000d00000000000040000000000008000000000000900000000021040000000084109000000000000e000000000a1060000000000003000000000000000000000021060000000081104000000000610900000000000030000000100100000000004010400000000c010d0000000100101000000000000000000000000000000000000002000000000210400000000c4105000000000000800000000841060000000000008
  | 6, 17 => 0xc5106000000000e1090000000040104000000000000400000540852050000000000003000000000000900000001001060000000084104000000000000800000000411040000000080104000000000000600000001001000000000000000000003104020900000000061040000000000009000000000000d00000000841060000000000000000000000000900000000000030000000000008000000000000d00000000811040000000000004000005148020600000000000030000000000002000000000000b0000000041104
  | 6, 18 => 0xe10600000001001040000000000008000000000000000000001001000000000000006000000000a109000000008110400000000000060000000084105000000008510400000000000080000000081104000000008110400000000811040000000081104000000010010600000104402040000051500205000000000a10900000000000040000000000001000000000210400000001001000000000000006000005344020600000000000030000053440204000000004110400000000401040000000000004000000004010d
  | 6, 19 => 0x61050000000108109000000008110400000000000060000000084100000000000000b00000000841050000000006106000000000000300000000000080000000040104000000008410600000000021040000000012104000005344020900000000401060000000000004000000008510900000001001080000000000003000000000000300000000811040000000000004000000000000200000000000000000054085205000000000000a
  | 7, 0 => 0x7000000000000000000000000080000000000008000000000e1090000000000003000000000000400000000c410600000000401050000000006106000000000000d000000000a106000000010010500000000000080000000002104000000000e10500000000c910900000000000080000000000005000000000000800000000000080000000000003000000000000000000000000080000000000004000000000a1040000000006106000000008110400000000000000000000000000000000000e1040000000006106
  | 7, 1 => 0x121090000000000001000000000000500000000000040000000012104000000000210500000000c4106000000000000e00000000c010900000000021040000000006109000000000a105000000000000600000000061090000000000000000000008010400000000c5109000000008410600000000061090000000081104000000008010600000000401060000000006105000000000000d00000000061040000000000004000000000a10500000000000040000000000008000000000610500000000000040000000000008
  | 7, 2 => 0xd000000000000600000000061050000000000000000000000e109000000000a10400000001001090000000002106000000000000400000000c410900000000000010000000084105000000000a106000000000000e0000000000006000000000000400000000401050000000000001000000000000400000000000060000000000004000000000000100000001081040000000000005000000008410400000000c41050000000040104000000000000b0000000000004000000000000100000000000050000000000005
  | 7, 3 => 0x600000000c510500000000061040000000000006000000000000d00000000c910500000000000080000000000005000000000000800000000801090000000000001000000000000000000001001050000000000004000000000000500000000841060000000000006000000000000e000000000000a0000000040106000000010c1090000000000003000000000a10400000000c8109000000000000d00000000000040000000000004000000000000d000000000a1060000000000001000000000000d0000000000005
  | 7, 4 => 0x4000000010010500000000c010500000000000050000000100106000000000a1090000000006106000000000e106000000000000800000000000040000000000008000000000000a000000000000000000000121060000000000006000000000a10500000000000040000000100106000000000000100000000000080000000000003000000000000b0000000000001000000000000400000000121050000000000003000000000e10500000000000010000000084106000000000a10600000000000060000000000000
  | 7, 5 => 0x40000000084106000000000000500000000061050000000040106000000000a10900000000000000000000000006000000000000a00000000000060000000000004000000000000900000000c5106000000000000700000000021040000000006106000000000000d0000000000005000000000000400000000c01090000000000004000000000000800000000c910500000000021060000000000003000000000000200000000c0109000000000e10500000001041090000000000003000000000a106000000000000d
  | 7, 6 => 0x4000000008010900000000000080000000000006000000000210500000000c51050000000080105000000000e1090000000000000000000000e10600000000061060000000000006000000000000600000000000050000000012104000000000000400000000c010500000000c510600000000c410600000000000010000000002106000000000000000000000000040000000000009000000000000600000000811040000000100106000000004010600000000000000000000000009000000000000d000000000000d
  | 7, 7 => 0x1000000000000d0000000041104000000008510400000000000080000000012109000000000e10600000000000080000000000006000000000000d000000000000500000000000080000000000006000000000000100000000061090000000000006000000000000d000000000a104000000000000a0000000000004000000000a10500000000c51090000000000007000000001210500000000000080000000000004000000000000100000000000060000000000004000000008010900000000c91060000000000001
  | 7, 8 => 0xa10600000000c010500000001001060000000000004000000000000d000000000e109000000010010400000000000060000000000004000000000a10600000000c4109000000000000600000001001090000000000004000000010410400000000000040000000000009000000000000400000000c01060000000104109000000008010500000000000060000000104105000000000000d0000000000006000000000e10500000001001090000000000006000000010010500000000000060000000000001
  | 7, 9 => 0x4000000000000900000000000080000000000006000000000000a0000000104105000000000000400000000000090000000002109000000000000d000000000000900000000000080000000108109000000000000900000000c01050000000000004000000010c1090000000000001000000000000000000000c810900000000c4109000000000000600000000061060000000000005000000000000400000000c510600000000000000000000085109000000000000d00000000061090000000000001000000000000d
  | 7, 10 => 0x3000000000000800000000000040000000000008000000000000100000000000040000000000000000000000210400000000c510600000000061090000000000004000000000a10400000000061090000000000000000000000210900000000061050000000000009000000000a1090000000000001000000000a1090000000006104000000000000d000000000a104000000000000000000000c01060000000080106000000000e10400000000841040000000000006000000000e1090000000000000000000000e105
  | 7, 11 => 0x8010500000000061050000000000008000000000000600000000801060000000000006000000008010400000000c4109000000000000b0000000000000000000000000a000000000000400000000c4109000000000000800000000c410500000000c51050000000000006000000000e105000000000e10600000000000020000000000008000000000e10500000000c5109000000008410900000000c91060000000040109000000004010400000000000040000000000000000000000000100000000801050000000000006
  | 7, 12 => 0x30000000012106000000000000d000000000000500000000c4105000000008010600000000c5109000000000000e0000000000004000000000000500000000000010000000002105000000000000400000000000050000000000008000000000a10500000000000040000000000008000000000000800000000c01060000000000004000000010410500000000000010000000040104000000010010900000000000030000000000004000000010c105000000000000500000000c81050000000100104000000000e106
  | 7, 13 => 0x10010900000000000030000000006104000000000000900000000801040000000006104000000000a1090000000000004000000000000b000000000a104000000000610600000000000060000000000004000000000e104000000000a109000000000000d000000010c105000000000000000000000000080000000000000000000000a10500000000c81050000000000000000000000000a0000000084105000000000000400000000401050000000000006000000001210900000000c41060000000000003000000000e106
  | 7, 14 => 0x50000000002104000000000a106000000000000400000000841060000000040106000000000a105000000000e106000000010810900000000061040000000012106000000000610500000000c4106000000000000800000000000000000000000000000000000210400000000061090000000085109000000000210600000001001050000000002104000000000000400000000801060000000000005000000000a106000000000e1050000000100104000000000e109000000000000600000000000040000000080109
  | 7, 15 => 0xc510500000000000000000000084106000000004010600000000000040000000000008000000000000000000000c4105000000000000a000000004010400000000000060000000000004000000000000000000000021050000000000009000000000000700000000000010000000006106000000000000000000000000060000000000004000000000a10500000000000060000000108104000000008010400000000c8106000000000000500000000000080000000000009000000000210600000000000060000000000006
  | 7, 16 => 0x60000000104104000000000e109000000000a106000000008410900000000401090000000000004000000000000500000000c4106000000001210400000000061050000000000006000000000000100000000121090000000084105000000004010500000000121050000000081104000000000000300000000c510900000000000040000000000001000000000000400000000000050000000108104000000000000800000000c51090000000000006000000008410400000000000090000000000001000000000a109
  | 7, 17 => 0x80000000100106000000000000000000000061090000000006105000000001210600000000061040000000085105000000000a104000000000e1090000000000002000000000000000000000c5105000000000000400000001001090000000100109000000000e1060000000100105000000000e1090000000000005000000000000900000000121060000000100109000000000e1050000000000001000000000000300000001001050000000000006000000000000b000000000000000000001001050000000000006
  | 7, 18 => 0x60000000000006000000000a1060000000000008000000000e106000000000e105000000000000500000000000050000000100105000000000000e00000000000000000000000008000000000000a0000000000004000000000a10500000000000050000000000004000000000610600000000000000000000000006000000000000100000000061060000000108105000000000000100000000000030000000006106000000000000d000000000a10500000000c0109000000000000400000001001090000000012105
  | 7, 19 => 0x500000000c0106000000000000d000000000a10600000000021060000000080109000000000000600000000000040000000000004000000000000400000000c8106000000000a106000000000000600000000c810900000000061050000000108105000000000000300000000000060000000000005000000000000b0000000000006000000000000000000000c51060000000000001000000000000b0000000006106000000000000900000000c41060000000000006000000008510500000000c41090000000002104
  | 7, 20 => 0x10410900000000000060000000100104000000000000d0000000085106000000000000d0000000000005000000000000d0000000012105000000000e10600000000000030000000000006000000008410600000000000010000000040106000000000000d0000000000009000000000000900000000000060000000000005000000001210400000000c51050000000000000000000000000800000000000040000000000002000000000000000000000c0105000000000610900000000c010900000000811040000000000006
  | 7, 21 => 0x10410400000000000040000000000005000000000000a0000000000008000000000a109000000008010500000000000050000000002109000000004010900000000c0106000000000a109000000000000100000000000010000000000003000000000e10500000000411040000000100105000000000000800000000000060000000000009000000000000600000000000040000000000008000000000000300000000000010000000085104000000000a10400000000c5106000000000000b000000000a1060000000000004
  | 7, 22 => 0x400000000000050000000000006000000000000b00000000000000000000100106000000000000d0000000000004000000000000b00000000c010500000000000040000000000000000000000000d000000000e109000000000a1040000000084109000000000e10400000000c0106000000000000b0000000084109000000000000100000000401090000000000004000000000e1060000000000006000000000000600000000c910900000000000060000000000001000000008110400000000000090000000104105
  | 7, 23 => 0xe10900000000000040000000002104000000000000e000000000000400000000000060000000000001000000000000d0000000000005000000000000d0000000000008000000000000200000000000040000000006106000000008010600000000c41050000000000009000000000000500000000c510600000001001090000000000003000000000610900000000c01090000000000009000000000210400000000000000000000000009000000000000d0000000000008000000000000d00000001041050000000000000
  | 7, 24 => 0x8000000000a109000000008510600000000021090000000000005000000000e105000000000000d00000000000060000000002105000000000a10900000000801050000000000006000000000000800000000000090000000000004000000000a10500000000000040000000000004000000000e10600000000000060000000000006000000000000a00000000000060000000000007000000000000800000000c4109000000000000900000000801060000000080104000000000000600000000000080000000000006
  | 7, 25 => 0x84109000000000000800000000000040000000040109000000000000600000000000060000000084109000000000000d000000000000b00000000401090000000000009000000000000d0000000006109000000000000e000000000000600000000841050000000006105000000000000300000001001040000000040105000000000000b00000000000060000000000000000000000000d00000000000000000000080109000000000000d00000000021090000000000006000000000610400000000000050000000006104
  | 7, 26 => 0x401050000000000006000000000000600000000000040000000000006000000000000300000000841050000000000006000000000000a0000000100109000000000e10600000000061050000000000009000000010410900000000c410500000001001050000000012106000000000a1090000000006104000000000000d0000000100105000000000000500000000000010000000000008000000000000600000000000020000000104109000000000a1050000000104105000000000000400000000000080000000040104
  | 7, 27 => 0x8410500000000c01060000000000009
  | 8, 0 => 0x90000000000006000000000000900000000000050000000000006000000000000400000000000060000000000005000000000000900000000000040000000000006000000000000600000000000050000000000004000000000000600000000000050000000000004000000000000900000000000090000000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_230 roots_230 6 s ws hint
  | 1 => checkCutEntry dom_225 roots_225 6 s ws hint
  | 2 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 3 => checkCutEntry dom_209 roots_209 5 s ws hint
  | 4 => checkCutEntry dom_221 roots_221 7 s ws hint
  | 5 => checkCutEntry dom_229 roots_229 7 s ws hint
  | 6 => checkCutEntry dom_231 roots_231 7 s ws hint
  | 7 => checkCutEntry dom_219 roots_219 6 s ws hint
  | 8 => checkCutEntry dom_227 roots_227 6 s ws hint
  | 9 => checkCutEntry dom_228 roots_228 7 s ws hint
  | 10 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 11 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 12 => checkCutEntry dom_217 roots_217 5 s ws hint
  | 13 => checkCutEntry dom_226 roots_226 6 s ws hint
  | 14 => checkCutEntry dom_223 roots_223 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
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
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 11 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 11 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 31 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 31 → (Z 5) i = true := (range_split z_5_0 z_5_16)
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
private theorem z_6_128 : ∀ i, 128 ≤ i → i < 143 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 15 128 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 143 → (Z 6) i = true := (range_split (range_split (range_split z_6_0 z_6_16) (range_split z_6_32 z_6_48)) (range_split (range_split z_6_64 z_6_80) (range_split z_6_96 (range_split z_6_112 z_6_128))))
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
private theorem z_7_192 : ∀ i, 192 ≤ i → i < 201 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 9 192 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 201 → (Z 7) i = true := (range_split (range_split (range_split z_7_0 (range_split z_7_16 z_7_32)) (range_split z_7_48 (range_split z_7_64 z_7_80))) (range_split (range_split z_7_96 (range_split z_7_112 z_7_128)) (range_split (range_split z_7_144 z_7_160) (range_split z_7_176 z_7_192))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 25 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 25 → (Z 8) i = true := (range_split z_8_0 z_8_16)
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_76825__k10_aux
theorem PEqualNP.Outside.V_meta_76825__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613149507712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_76825__k10_aux.upper, PEqualNP.Outside.V_meta_76825__k10_aux.lower⟩
