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

namespace PEqualNP.Outside.V_meta_78375__k10_aux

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

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xee00ee0088008800ee00ee0088008800ee00ee0088008800ee00ee0088008800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f0000000000000f0f
def goal_43 : Nat := 0xaa88aa88aa88aa888800880088008800aa88aa88aa88aa888800880088008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_57 : Nat := 0x303000003030000030300000303
def goal_57 : Nat := 0xaaaaaaaaaa00aa00aa00aa0000000000aaaaaaaaaa00aa00aa00aa0000000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xeeaaeeaaaa88aa88ee00ee0088008800eeaaeeaaaa88aa88ee00ee0088008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeeeaeeeaeae8eae8eee0eee0e8e0e8e0eeeaeeeaeae8eae8eee0eee0e8e0e8e0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S27_pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 41), (10, 11), (10, 42), (33, 41), (34, 42), (35, 43), (40, 41), (40, 42)]
def S27_r1sG : List Nat := [3, 9, 9, 10, 10, 33, 34, 35, 40, 40]
def S27_r2sG : List Nat := [11, 11, 41, 11, 42, 41, 42, 43, 41, 42]
def S27_mpG : Nat := 0x3ff
def S27_pool6G : List Nat := []
def S27_xsM : List Nat := roots_27.map (· &&& dom_27)
def S27_goalM : Nat := goal_27 &&& dom_27
def S27_NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def S27_HT : Nat → Nat → Nat
  | 2, 0 => 0x58929795
  | 3, 0 => 0x3869959f2139d2cd
  | 4, 0 => 0x3869959f
  | _, _ => 0
def S27_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000a0a0a0a000000000f000000000000000c0c0c0c000000000a000a00
  | _, _ => 0
def S27_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0xb0b4b084
  | 4, 0, 0 => 0xb0b4
  | _, _, _ => 0
def S27_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S27_wireAt (i : Nat) : Nat := sprW (fld (S27_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S27_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireAt (fld ids 3 0) :: S27_stateWires n (ids >>> 3)
def S27_S (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWires (packed &&& 15) (packed >>> 4)

def S27_wireSAt (i : Nat) : Nat := if i < 6 then S27_wireAt i else 0
def S27_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S27_wireSAt i; (w, projBit S27_r1sG w, projBit S27_r2sG w)
theorem S27_wireDAt_eq (i : Nat) :
    S27_wireDAt i = (let w := if i < 6 then S27_wireAt i else 0; (w, projBit S27_r1sG w, projBit S27_r2sG w)) := rfl
def S27_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S27_wireDAt (fld ids 3 0) :: S27_stateWiresD n (ids >>> 3)
def S27_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireSAt (fld ids 3 0) :: S27_stateWiresS n (ids >>> 3)
def S27_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresD (packed &&& 15) (packed >>> 4)
def S27_SS (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S27_stateWiresD_eq (n ids : Nat) :
    S27_stateWiresD n ids = (S27_stateWiresS n ids).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S27_stateWiresD, S27_stateWiresS, S27_wireSAt, S27_wireDAt_eq, ih]
theorem S27_SD_eq (s j : Nat) :
    S27_SD s j = (S27_SS s j).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) :=
  S27_stateWiresD_eq _ _

def S27_htAt (s i : Nat) : Nat := fld (S27_HT s (i / 64)) 32 (i % 64)
def S27_idxH (s h : Nat) : Nat := bsr (S27_htAt s) h 3 0 (S27_NN s)
def S27_idx (s : Nat) (zs : List Nat) : Nat := S27_idxH s (hk 0 zs)
def S27_CN : Nat → Nat
  | _ => 0
def S27_CH : Nat → Nat → Nat
  | _, _ => 0
def S27_CV : Nat → Nat → Nat
  | _, _ => 0
def S27_chAt (s i : Nat) : Nat := fld (S27_CH s (i / 64)) 32 (i % 64)
def S27_cidxH (s h : Nat) : Nat := bsr (S27_chAt s) h 1 0 (S27_CN s)
def S27_cidx (s : Nat) (zs : List Nat) : Nat := S27_cidxH s (hk 0 zs)
def S27_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S27_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S27_cidxH s h
  decide (i < S27_CN s) && (S27_chAt s i == h) && S27_checkCutByIdx s ws (fld (S27_CV s (i / 32)) 52 (i % 32))

def S27_cutHit (s : Nat) (ws : List Nat) : Bool := S27_cutHitH s (hk 0 ws) ws

theorem S27_cutHitH_sound {u ys} (h : S27_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 S27_goalM u ys := by
  unfold S27_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S27_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S27_cutHit_sound {u ys} (h : S27_cutHit u ys = true) : ¬ RunD dom_27 S27_goalM u ys := S27_cutHitH_sound h

def S27_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem S27_symsG_ok : S27_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms S27_goalM == S27_goalM)) = true := by decide +kernel
def S27_ori (zs : List Nat) : List Nat := pickMin 0 zs S27_symsG zs (hk 0 zs)
theorem S27_ori_ok {u ys} (h : RunD dom_27 S27_goalM u ys) : RunD dom_27 S27_goalM u (S27_ori ys) :=
  pickMin_runD 0 ys h S27_symsG ys (hk 0 ys) S27_symsG_ok h

def S27_Z (s : Nat) := bar dom_27 S27_goalM S27_pairsG S27_r1sG S27_r2sG S27_mpG S27_SD S27_SS S27_NN S27_htAt S27_idxH S27_ori 0 S27_pool6G S27_cutHitH s
private theorem S27_z0 : ∀ i, 0 ≤ i → i < 0 → S27_Z 0 i = true := by omega
private theorem S27_z1 : ∀ i, 0 ≤ i → i < 0 → S27_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z2 : ∀ i, 0 ≤ i → i < 1 → S27_Z 2 i = true := span_ok (by decide +kernel : span (S27_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z3 : ∀ i, 0 ≤ i → i < 2 → S27_Z 3 i = true := span_ok (by decide +kernel : span (S27_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z4 : ∀ i, 0 ≤ i → i < 1 → S27_Z 4 i = true := span_ok (by decide +kernel : span (S27_Z 4) 1 0 = true)
theorem S27_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S27_NN s, S27_Z s i = true := by
  interval_cases s
  · exact fun i hi => S27_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z4 i (Nat.zero_le i) hi
def S27_RootG (s : Nat) : Bool :=
  scr dom_27 S27_goalM s S27_pool6G S27_xsM || S27_cutHit s (S27_ori S27_xsM) || found S27_SS S27_NN S27_idx s (S27_ori S27_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S27_rootChecked : span S27_RootG 2 3 = true := by decide +kernel

theorem S27_proper_failG : ∀ zs ∈ S27_xsM.sublists, zs ≠ S27_xsM → unorientedCov S27_pairsG zs = false := by decide +kernel

theorem S27_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 S27_goalM s S27_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S27_rootChecked s hmin (by omega)
  unfold S27_RootG at hr
  rw [scr_no S27_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S27_cutHit_sound hcut (S27_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S27_SD_eq (by decide +kernel) S27_ori_ok S27_cutHitH_sound S27_checked s hs _ hf.1 (Run.perm hf.2 (S27_ori_ok h))

theorem S27_noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S27_xsM ∧ ws.Perm zs := by
    refine ⟨S27_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S27_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S27_xsM
  · subst heq; exact S27_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S27_pairsG (by decide +kernel) hrun'
    have hbad := S27_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S27_noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_57 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S59_pairsG : List (Nat × Nat) := [(3, 11), (3, 67), (9, 11), (9, 41), (9, 73), (10, 11), (10, 42), (33, 41), (33, 97), (34, 42), (35, 43), (35, 99), (40, 41), (40, 42), (65, 67), (65, 73), (65, 97), (66, 67), (72, 73), (74, 75), (74, 106), (96, 97), (98, 99), (98, 106), (104, 105), (104, 106)]
def S59_r1sG : List Nat := [3, 3, 9, 9, 9, 10, 10, 33, 33, 34, 35, 35, 40, 40, 65, 65, 65, 66, 72, 74, 74, 96, 98, 98, 104, 104]
def S59_r2sG : List Nat := [11, 67, 11, 41, 73, 11, 42, 41, 97, 42, 43, 99, 41, 42, 67, 73, 97, 67, 73, 75, 106, 97, 99, 106, 105, 106]
def S59_mpG : Nat := 0x3ffffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 2 => 8
  | 3 => 164
  | 4 => 680
  | 5 => 1089
  | 6 => 413
  | 7 => 24
  | 8 => 1
  | _ => 0
def S59_HT : Nat → Nat → Nat
  | 2, 0 => 0xb5651236a9a1416fa918b6746aac37745a7fff2a5783b8dd156b65bf01ffed9e
  | 3, 0 => 0x3d4b28003c6c1ec23ad07bc139cde434381345ac36d8fd5936484f0535d502bc337609c12d82e5c22d1bc99e2cb74bf22c53e8022beba4152be67fa02af3aa842a9c2413295d92472905087d286b141e282a37a824db0b2124ce4be3248ae94b248aca7324697ee4221bd30a22151bf41b85cf0c1a6c546518770511166a305915a4b581159dd7d11379a8221287627512169c9a11d9df6b10a452480f881d950f712f9c0f5ab16e0f3cb9660f204af70dc96d180d4ced0b0b8b90710a4e26d109d57e0709a94ad309637e25083084780735379006ad048603ffe1e7037306f802ee79be02e914d20225c03801cc0386019ff4a900e76867009d28fb001c1019
  | 3, 1 => 0xa1fbbb53a14bcb8b9f2c4ecf9e7ec9159d60b1f39008dbe68f4e8e4e8f3319e48efea3ae8e1c0f168db3e01c8dac65cd8c2620008c17a75a88b9802d7f57380f7df3b36c7bcaed917b04a93573b8b49e732b3ab571edd11571ac20d5703396476dc82ee86aa344ad6a4841686880f17f672fc7e8670157ae656f88d064c24f47648e5ddf642a96da63c64c8963b8bc7d6358f0ce626e832162617fba621854cd5e731b365be687a35ab475605a91ff9859784c3858ca8d18584d7d4b5842021d579bfbe052bd59ec51e3599150e393a7500c97134e259ce94d0225124a6379bd49e9ab924840d50b44de98254080db5740232e473feeb8113fdfca893f2dd135
  | 3, 2 => 0xfff9621ef50805e1f3ecde37f3b86801ee02f50fed19ba18ecd14baae64e92a5e14d08b6e0f3df76e0d3aa38de8551e6de6f2907ddbb30b8dd822277d724ee92d1b93caece232fb0cbc52626c791228ac63db6bdc406ec60c0e88905bc564404b72bf328b5c87f32b4959ee9b46ecc8cb43a5656b3f5c228b2810eecafe12a6caca47c32ab76f4b1a70c74a1a342b4c2
  | 4, 0 => 0xe62437c0e312ba90dee8b730dcac7d90d5ee3210d24d5060d178de50ca7048d0bbd91950b7f3c270adcc1b80a62092b0a5d63ce0a4e26d10a3da5fe0a3553b10a1a546509ff146509ddc109094a55dd08ed147d08b89e4708a5e9b3084c8da6083a171e08393c5e082e6d1e081728b40735ad51072db62406c54789068ab70a06552c7705c81ba5058e09970588cc920577645504d96b4404ca535a04b8092a04aa12620456d37b0451344603dbf6da037d8b740340327d032ebbe60308964702fbd41e02f2ee4e02e183fc02c2198f01e643cb01b3f786011bde9d01013b7300f33fbf00ee7cae00e2f54b006e5516006bb02f0053e442003fcffc0020c2f2
  | 4, 1 => 0x1b1122551afd13761aedbe481ad712ad1ac337031aa9a6241a7935d619fa35dc197f6e2419718d11195d1cb81905446318c5a73b18ab1773186bb44818583bda181f06ef181c390c17ea90b917e93dfc17e499f617e0a6c917d5fe2c17be992d17ac30931775ed53176fd179174dab091713d6fc16cc2eeb16591391164715581534257015261dff14de618214c252e014a6aa2c142c0cf1140ebd31138c3dba134ce303132cd1cb13186ccd1310fd72129ecc64126fe8d012296b7e11fd197711d96d3311a5cc43114b5a1c110eb78210df46e0108141cb1080728f1014cea10fbc4fdb0f721e190f576f500ed893380ece114d0eb498050eadc5d90e83749d
  | 4, 2 => 0x2a37c6542a2c50532a1ce50d29ae2b9d2961252c2950024d28d2976e28802ef6286bc1722862605c284818ee28374b3c281e5cfd280fa73a273d9bed262105332604cef625cbd4e72549e6dc251107fd2503ff8624ffa77024f5dbd424e5c95024dc2f7724c8100824a02a5a24321af2235d0cd9234b95c422fd77e522c901af224ca6202222ddb22222c48621ea489921857b9a213061f520c9ebad20b48a4e2090725b206a4b3f2063f1ea1f342ca01eadd6401e80912b1e750be31e311ded1e1ffeca1e176fd91de6a52d1dbe794f1d75a9d61d5dc96b1d541b061d14ba8d1d12af5c1bb5f9fd1b9ee8741b6a723e1b59dc471b4de3d31b4c41281b2121e9
  | 4, 3 => 0x37f79f56379931373757d3af37474478373f74013712689936e9e0ea3685222a367dff52367bf99736791b0f36545cf23634216836320b3b3613a6a43516f7a0350ba9bf34fe054734b69d55348ecd533482271f346da328346d33d3346724ec343f2190343c167f3432aeb63407a04933ea9c0a334e3a47333d9aae32f0ff7232d09574324609093200310e31abac2c31a6d50131725ecb3115886230c7a63c30af1e8d30920677300ab1da2fb8da562f8fa15e2f7cb6652efe853b2ef1f63a2e77246c2d60007d2d5245572d4bab012d02a6ca2c5682b32c0ea8782bda32422b36d67d2aeffc092aef70cd2ad67f3d2ad588892aa209072aa083fb2a9ee278
  | 4, 4 => 0x4da814be4da7b6334d95f6744d2893c94cd2f7054c9e80cf4c95ee9e4c8d155e4c794c814bced9aa4b4f55fc4b26dd0d4b1033614afc29144a93ffcf49f636fe49d35c2e49c1c0c848b31f82485486d64724f3814721642a45f06f35455cd1c14548fbcd4538b6a144d15bb044497c68441892b24336510c42b6431d42a955e8416d35c24150492b41022da84098ab0b403b2bdd40290f4e4024890840232e473f3fce883f311a1a3ed0c2863e947b233e6993193e6004ed3dd558943d3717ee3d0ab4c73ca72a5e3c754b483c72b4283c0316193bb074053b9413f53b74c3c33a67e3393a6724b639a67397397dbd03391fd05338c656e1387b7a753837a089
  | 4, 5 => 0x628bace56236722761aa5a95619b595960b9e5d960a32fed60a31cef60a1e931608e6d5b602a2abd601775425f9d3a275f98856c5f8e68c35f7d7c705e24383c5defc2065d7430d85d65b2635cafaf685b9fc1605ac1be965abfea565a5e62f45a293b5e5a231d34599761ea5962ebb45911acd2590367a558f1ca3058bd53fa58ac99e75880fbe6585e6d8c57d76af757d35b9f578c3dc656bac20c55a5ca31551880a854bae21f545cd725545a60fe545a11265425eac854259af053cab8ac53beabb953a2836b524987ed51c82b85518c7aa151062b0f50b94ffd508dfc5e506de08350410d49501dc5cc4eff56474ec9e4eb4ebe749c4ea696bb4db7e3b4
  | 4, 6 => 0x7765c1fb774e907576d9987c763b91e5760e4b7d75c7e87d759372477546121c7505b6597501e55573b25c2a73b1206c731ee66b72cef7e2727dba09721d430871e3034d71563d6f714f81ee7106a1ad70da5f987011a42c7008b98c6f2e60a06f18d0c46efbf83e6ecc994e6ec81d8b6e507e7e6e1628586de1b2226d7cd5ac6d6f51196caf8b8f6c3b4e176c2283266c00f21d6af1a5856ac746de6ab7049169f69ac96960a60c693b4f1c6880f17f67c21c4e67643e1e6745cc7467215fb066dfdb7266bb91f4666e191766553ed1660c723865f6778865d48c7d65c943d1656877ff653be7be6538d15564f1cadb64bb850c649ba6c0634d0dce62b34108
  | 4, 7 => 0x9141961b912c71d790520dab9019c6c7900426d48f3102b68f2f5f7f8ef2fab78e58281e8dcb80c08dab16788c6fc7768c534f388c24a6ee8c1787438aa37c2a8a9495a78a8065f38a3940188886ea988830ca678813e54d86891fae868443fb867ad34285f1d9a985cc8e2484b259a083bfde9083b622408309db1a82921ca68254f2e081ca74c58199e0208152ee1f80bac3ae7ff196477fde43767fd0273e7f6bbcae7f4d38267e782c7a7e36494c7d3bb8ed7c7334c57bfae1bd7b46e01c7b3616067a5cd9917a3d55937a29164279c6e0dd79c27f1779b933d57990eb567971389778f3ce8078dbc119785c9ed07820a5eb77da933e77a590447794dd35
  | 4, 8 => 0xaf1953fbaf04f9a0aeecfe23aeab8411ae2ad820ae101527adee6af2ad7bd40cab8448b5a8b8a1a4a87f783aa8507bfca7a00b31a4f0f43ca4cf466ba48f06f9a431518aa3c94d66a31b56d4a2ade3dfa25631e1a2504a67a235e04fa1dec193a16ac844a13e75f7a0d654c6a08d12f3a0776679a050fbe2a03aed269f940b359f4c7bf09f3f89559f2c4ecf9f016d119ef816549d47af5b9d4021009d1d31f09d1339259d1054a79cebdf3d9c9aac0f9c13d54f9b68f10b9b4b49f29aea58439adaa2749aa4bf7d9a7e87449a652c179a2c64b39964298499620a71989e1b1e9784a170960e9f4a94801907941776aa93f5982192f0fa2a9201dac4917efdc3
  | 4, 9 => 0xd618d13bd4def35ad4c7c93cd457814fd440eb48d4230b19d13bb59fd0539689d04f09b9cfe17560cf729b84ceae9203ce30ea01caac04beca40b9bbca34bef9c99f5ce1c8e5b63bc8cbe9a4c745d497c743cedac6d86dd6c6ce0770c6b93ee3c684c8adc5f6ed23c5a231ffc4165156c3b553c6c3a0058cc267acc9c11e954ac0ea1f14bebcf343bca2705bb9ee45fab9cab155b8fd4236b7bfc052b7b4d3beb78b4a1cb7805d88b7425d10b6e52421b6bb6b61b6bb023bb6b0adebb685ffb6b604f370b5901c87b43824ecb39463c0b39268a4b32224d5b31d70abb30b7b50b2527590b217cc1eb14351a0b0d09ab2b0a31491b0844835b00b62a5af396fd6
  | 4, 10 => 0xffc52343fcc38f6afc1e6236fba3cc97f905e8b6f5cfb49ef3ecde37f3773063f160e631f0d464b7f08e0c5ced855d19ed0f6465ebf8db4aeb351aa4eb1ef1c5ead16ae6e780ba2be5951746e36a8f5be3260663e31e55e6e3154417e2934d84e23a8f3fe217c850e208dbe3e029f954dfe48644de69056cde41f28dddfbb6e6ddefa6eedd461d37dd3ffddcdbe0979bdb649283dac99b3fd9771f07d79334a9
  | 5, 0 => 0x91e2f1f0911377508ed147d08db2413086e8d54083def410819a58207f69deb07e52f4c07ce988707c4483807be4469079f3472079690810733c42306ebf4a706cca8040652960b064d5702064b7ea9063a193a0621ab7f05fb7c7d05adc12305a9cc6f055613d40524c07a0523b45f051e283d0500771004ef3e2904e9b20704cc00da04bf43360479ca5103c4956903b72cbb03afcb2503ad0d1d03a571380301695302c08e6302b998a602939f700293939201f174f401e643cb01c60f1801bba0b201a2760301a042980142b11e0128dfa901150eeb00a94aa400a6ede500a4ce970073a7c3007277af0059540b002828af002492fd001f0ffc000dabab
  | 5, 1 => 0x124f379011e9550911b0824d10e42cf910c544fb10c4b83110bd2ffc109e9b78109183a4106edd53104dc6b3103469831011d73510052d2410004adf0fcb21520fb9bdd10fac2dc50f96dc0a0f7d523e0f75eda70f6599470f5e918b0f4177710f1e442f0ee842170ee830370e8ab6e20e65a1df0e5d00aa0e312ba90e2d734a0e1a0d890dcbc4d60dcab63e0dc17a6b0d9df0600d5916490d3ff5530d2ce3370ce321a70cccc44c0ccad36f0c61d9970c46180b0c415f1f0c3f3e590c39a22a0c000e720bbbad360b6550160ae6c48f0ade70800adcc1b80ad810a00ac6cf1a0aa2aa020a568eed0a494df50a4557c109bae620099d0c53097ae51a095a2f5f
  | 5, 2 => 0x1bef37631bd56d751b9ee8741b96c3411b6c93991b6460c31b536bda1b4de3d31b3bfb801b05d30c1b02a1831a652a2a1a63f2321a2eac121a164f9719e8e4d519e1d9611921f6d318dc164918d1f6b318c34ef1188ed8bb187a40611848c1e8181f06ef17f30f6317ed84df17e0a6c91794a33f177c65c01729871e171b5c061711d1e916ff5a0f16ad277d168d89c71639c3361627a4a81626b556161f4fb615f6bd8015f010bb15b81bfb15b20aac1591fac41585ddc815810ba3157f41bb153835c21530486815068d6f14b3c59a144c76a914373e1a141cdddb13bb243b13b93e011398c6bd1366c15a1363120e134ce30313396227130f2b2812e2cf32
  | 5, 3 => 0x24e1769724c61ded24c30ff1248a06b72482b4c7247f44b62473e4702468ce22243f6e3a24101e0e23a321952381fdcd235fd07b235707ca234c655f2330bcab22dfb7a122df049b22dba7d322d6c8d222d55114228e64d822807674224c003e22187a7421fd734d21f82c2d21df866521c8fd1721bc271021ba6575219ff910215f645b215a5ff9214e17a8211024f920dbd5af20cc45d220be9b4d20a03f45208207d1207add602051b95c1fcf21931f68a2d61ed73b231e62a8a31e1a5ca11e18c1721de44b3c1d9fae121d75e34b1d5e91e31d5bb5b81d2ec9171d0975281cfa52e11c8f624a1c67edb81c615ed51c5e31131c3377821c2efe2c1c28ecdf
  | 5, 4 => 0x2c98b31b2c2cbb232c107a562c0ea8782bae4fde2b9321222b33ad732aef21782ae872cf2adf40f32ad9e55a2ad67f3d2a9d10f22a9318642a6e420d2a6860582a230cdd29e3eec629de89f929b9de1d29ae2b9d29906a3a297f46462961252c29501ec4293ed841292c51ab292aacfb291a591328f62ef828ec2d3328d7022d28b4414d28ab99ab288a6a372880df1b2852d3332805ee7f27b294112786db6b27772d8026fd85b626e8d4d426df8f1426cca35f2695b21d267d21e2266010ab2648abac2639be24260eacbf260829e925ef425225d3b3b3259bc7cd257ecb94257e5d122579aacf257992a725756ff9256d72af256415a4251c394a24fb78dd
  | 5, 5 => 0x3699b9b9365eb9813659fa8e363bcd09362a434b3610edea35e5120c35ce4467359a81293515263c34bf0e4134b69d5534af54373497f4c5347c129834627fc734474fcd343d04fc340855e933cfd408337059a8336fdbcf336e5093336bac5333588207334b37063331466433084bb03305aee13293aa1e3227a675321a01fd3200310e31cd8b3031a6d5013195ca08317a0c5a31214e8b30e96bfc30d46f6a30574333302733b83022ccfd2fe7a82b2fe0775b2fd0ce922fa480962f8b960d2f1a84da2f0e69052ed59e5a2ebf25342e9ac8a62e83f8572e6192da2e5260252e4867632e46c3c02d51bb4b2d216f512cfcd9f22ce6b3312cd4ba382c9a1058
  | 5, 6 => 0x433224ff4325fc8843089c3c42d9b2a542d9a5fb42c53fe342af1db34275414041d8284b41bf6d17411d364840feaae140ca34ab406b01ea40248908401878724002b97f3fd23fd33fce43493fa4282b3fa2c49e3f7167113f6fb1f53ed409773eb1c4063e7975693dbe06313db786543d9122b93d4085be3d0c0f883cd9dc993ccbe41b3cc0fc503ca72a5e3c72b4283c14a74f3b98dd0b3b6d05193b6b40973b6a7d8e3b617ec63b4d8cbe3b388ee33b375b253afeed403aca770a3abf9cb13aa5d05d3a87a08a3a7ca26f3a4820ec39de68eb39a9f2b5398eb0de395a3aa83919841d38f924873839772237b6b09b378d56dd377ab83137019d7d36c2704d
  | 5, 7 => 0x51231bd950994329508a23035089153450415b38500ce5024fedd7754f6584a34e7f63824e0895394db043e04d5979164cd2f7054cb2b4fc4c8911964bdab4394b929ee44b7c28534b5c489d4b51f6054ad0eac94aae57d24a9cfe744a97ca604a5db9c249f4900d49d5eef649c019d7499975a3497098164969944a495b9b3b4862be69485485cd483560d0481c225947ee4ff747d3679147c35314479e6eb04769f32c47454042471a361e47137f3246b8a14c46af24954684b7a84684af6a45f21f7b45c7c264459dc5604570838c454a44e944c4b99944c410f744a53b3f4495843b444d2ed243d50f3243b5e4a443ad05024396ab154395bc3e435dcc36
  | 5, 8 => 0x5bf80a3a5bbd63185bad3b7c5b5b6b595b4babc55b1a1af05ae07dc75a5f43e75a3de8cf5a1dbc8b5a16607b59a295d158f26f5d587bb2f95803b5ba580060b357d12ae157cf3f84577773a4576c4a53576336d85724436157146f8856f588e356ed222a56cfe40456a5ffbc5697b68b56718986566655725663405556627f1b565a9aaa55fdbe3755fc76be55ed9aba55deefec5525295c550d5b365506f4f5548aa772545a60fe54271b855422228353eb137653cab8ac53ba9fe453894074535dc1c9532eb9315322f03a5309977052ddae0e52d5213a527fecb852738030525d0acf5220c36c51ec4d36516a2335516035da5158ddfd514fef9f5141e77e
  | 5, 9 => 0x6b136bb06a98d26269fabd9769b2eb29693f430168d2cd7468905da4687fd381679e7de3678383bd676da0f5675fdbdb672b65a567215fb066ffe3bb66fd762466b0ba3a65a704a06588840e6510a80a64f8197c6459349b643d5c666424be656408e63063eb988b63cab39a638a15cd63835ffd636deb9f6297937662778e4f6254ce0b6248be386237d70961df9ffc6195b9f161544fff60a6758d6087586f606c9d49606200186059ef8e604d6c0d5fe9aac65f8e68c35f8bc0525f886b925f5ae9c75f4b3b745e7d6af35e54c2855e18bf0f5e0ee7345df0fec75dbf19a55d6edeef5d5423c95d53f76a5d07ffa35c62930b5c39a2e25c2e1cd55c203e23
  | 5, 10 => 0x7862dcd27819d63977c5619b77c31059779d1665778789c17753138b76a614137645002e75f78dc875e0993b75cfdef375c7e87d75bf2aed7569edf174efc8fc74a99c79749684b7748b091a746a8d2b74462e2273f5953273bb25217342c31c72b1451572af6efd7296ca04726f5960723ae32a722cfdf17228ea3b71a98cb97141f37e70f8e32a70e0d90c70c46cf470a16793707f1fb1704a0c38701596027000dabc6f962aea6f8f0f356f721a946f48be0a6f268ba56f1484716f0207776ef2156f6e6b7ea46e1628586da5ca896da279726d657b9e6cc014116c173dd46bfa311f6bc1e3cb6b6c7b346b6296066b50b0636b2e1fd06b1e4e286b19ee6b
  | 5, 11 => 0x874e236386b2584586ab2eb4862f52a985d8a2f4858ec7b48563aafb8544278d850fb15784d2ba678455c15e837165268362738782ad129a828fd55e81e6672f81ce565680e5a0fb809919cb8074ecc9805af895801077c98001eaf17fd22d867fa02a1f7f9492537f64b85f7ec6c1d27e92cc0b7e0431ea7dff3ec57df5469c7d8b9ae97d742b477d5724b37d155ac17d064f197d0284ae7cd1d8e37cc5d0197cb72daa7c695c6d7c345bab7c1b628c7c0c1b637c06b9f77c0244977bd7a52d7bd2ef407bbe3dfe7b7b56527b5334857b1ebe4f7b15883f7aedfcaa7aebb86a7ac61f717a5cd99179ad7ae17964e44d7950e2ed793e84de792cef9c7902e90c
  | 5, 12 => 0x988ec3239884edc1983ef944980654f997f69f2a97e1fb56975d524c974861699714e113970f49d696fb7c5096e06add96bcb31d95a1645a9563561f95395043952edfe994485bd19433906593ff1a2f93e384b493c1d9a993b4da689384ad79932a9c00931dde5c92b61ed292aefdde91d65cc591bbc63291337360911194d790cb0b3490b97d1b90981834903e5db58f0200bc8eea12c08ee56e178ed8ea798e9687ce8dfb802a8dc3471c8d7fa77c8d35c37d8cedf1fb8c83ddbb8c552f358c25bd648bd1ae3b8bc34c218bbdda0e8b3886858b300f848ac7132e8a8b4bf48a4b343e894c334b890d43e4889b27a38886702d88282ad788041347877d1a63
  | 5, 13 => 0xac20f656abecdb13abc8ac54ab80d9e6ab457204ab0c4bccaa4ffe54aa1f8865aa18a838a9a12c73a92ed1fca809799ba77466fca75672cba71dc6eba6f3574aa62a36b7a61253c8a5b18e30a576c35da4e1c7bfa491fbf3a446937fa40ea859a3f0a0e2a3318271a2a7fd9aa29fc035a296aafca204c968a1db468ba1db207fa1852c13a151343aa1145573a0b2f2eba08a5112a058be02a00910429ff21ea79fbda8719fbd1c229f4e52ec9f19dcb69e923f899e46491f9e2ec6819df2517c9d56e9dc9d47af5b9cf409a09cebdf3d9cb3ef929c927ff89c5e0c039be328029b3cb44c9a68385d9a392ea699e47eef9996bd26991ea8269905841298f197c5
  | 5, 14 => 0xc4b55dc3c4673f51c3edcaf3c3ea0426c2fd542fc2f15479c29c6280c21d942ec212e526c1de6ef0c12f94e1c0dbf814c0c4353dc094b08fc02f500dbf3e32adbf3bd711be95b9dbbe21fd2cbdd4a8b4bd72294abccc83f8bc0bc083bc05e68bb9b49614b7d56fd0b7bfc052b794670bb6fdb699b64a67ccb63e378fb586ed33b54f562fb50cfe2cb4a746d2b3abf1acb3798d25b3777b76b305d476b2d15e40b2cee306b2ac193db27caa54b2469fe4b204442cb15421a2b0e64aa2b0d97c9ab0ae655ab03d464fb0396d61aff467a3afed5af6afb8e4c0afa7f1dbaf74654eaf65f615af4ae0dfaf396fd6af05fa9fae5f4e56ae101527ae0acf8dacfd7152
  | 5, 15 => 0xe0420319e040ad1de03140cddf24d899de080ee5ddbcee5ddd09af82dce193bddc8c5f5ddc5a0f59dc26d7dddbd7d389db1aef52dac6d604da925fced9c528c8d990b292d98a6690d8ca19dbd8725455d8365272d813fac8d809efa2d7ae5c84d779e64ed742a277d6e3539ad5ca5be7d559dad5d4626e68d457814fd44fadbad3e0bbeed2a6b5e1d264ccfcd23f6645d1dffda1d18fa5dfd0e9f207d03ff354cf4c00e7cededde6ce181daecd8d6375cc77f3c1cc6b3a6bcb127946caa5f196ca78c3f6c94585cfc9373650c902c01ac85e01c2c805fcedc7d186b7c7cdd743c7c80174c7b14056c75cb671c6b93ee3c6b08153c6ae59b0c652b1afc4f6e870
  | 5, 16 => 0xffa814e3ff401807ff0ba1d1fee1beb2fd8a51ccfcb82c6dfc66967efb573eb7f9bf2d23f99fb2edf93852a0f87fa951f8541c96f82fdbcbf736ec1ff5a6efc8f5727992f4e70e10f4807bd4f476e444f43082e9f391da35f3878c28f35d63fff2ae23dbf1e12429ef93497cee7e4cc5ee4126afed855d19ed6de27eec88434eec3d06ecec1d3627ebd02fb6eb65d345eb2f5133eb2c61c2eafadafdea19b706e9f5e5f5e9b60c63e8f0966fe81d6b93e7ce1258e66efd80e65ecb27e656bb69e6224533e55dcbbde5295587e5177a92e4feb4a2e4ea0f0ee4b598d8e4aa91d7e45fd790e37f3ca5e35a7c99e350c168e2231576e19fcfb5e066c325e05e6f8a
  | 5, 17 => 0xffdc8b19
  | 6, 0 => 0x21fd734d20e448561fdde9791f2af62f1e9d275f1e20ee891d9e04871d5e91e31c67edb81be472c01b3f6d191aa3aabd19a1c61918d3f59818c34ef118b2a94b186f68901846a11f174fd23c165b42aa153cbe86140ca4f513d82ebf13cf406413364a4c13297935125ba8b410b399c40f75eda70f1734af0e65a1df0dff2c740de3b4520ce1e87a0ca92b880bb6c07f0b0c86d60aca758f0a48dfed0a26f76909ef5c5609ecbd9108703d10071f34a206fac5e806de2f1506bb017305cf024c05b6e5e305577bb3053e739b0523b45f0500771004ea953d04d813ab03eba2f103c01eef0360eb490258b88e023d9e8f01db3fec00cad2d000a6ede500799b80
  | 6, 1 => 0x3edf210d3eb9dc3c3e5805b93e2d48883d420d313d4085be3d3475283cbec1543ca72a5e3c491d853c3ead993c14a74f3b6d05193afeed403a3359f53a2993b1398eb0de3835a90e373e53cc373dab0536c5ef8036456420363ca69036176d453610edea35f81eff34f1ff90347ece893431ea543425da4c33def82333c1100033b0fe083338172432c820543293aa1e31980f4e3124529f30f0f62d30a8968030747ebd2f79e65c2ecf3edc2dbcadd42cfb5e002ceccb482a7909c028ec2d3328dae9e627bb51a1270119952693c8ef267d21e2260829e925ebf8ab25d3b3b325ae21052473e4702424a7ee23e8a01522f662f92286cb5a228076742210b13c
  | 6, 2 => 0x5a1fc49e59b804d0595416c25951f41d5803b5ba579d59c357207d3e5697b68b5691ec42568f155156863b5b53f86da953c284935309977052ffb4f052914b30525f21b1516035da50c73fc2508b5bec50415b384e2d64bc4e1c5c924d497fb74d09d42b4cfbfb8b4cb754344cb13f6b4c5708f34c34bf044b9021ea4a72ddf049f4900d497eb7bf48ec852c47d902ea4779b67847142dac46e39acb46b5725945ad278744f92fcf44e0d35444ac5d1e446f248b443e1d7443cb214b43966f034366069042dd052a42690921420f34a941f79a8d41d5498540feaae140f1e0bf40b1b8f4407df583404e21b5402c4a9e4002b97f3fa4282b3f4f2cce3f34daa3
  | 6, 3 => 0x7a7eaf227a46473e7a22b1a67922b6ad78939b8477f7868f77db90af778789c176a88ad775ba9f76753accb974d8202e746f1041733d29e173192a767282f506726f5960720fc3ff71bfa6ae717669b47141f37e709fee7a704a0c387024b061701f7b516fe91a006fcd41cb6faf51856f56dfe06f268ba56ec5896f6e81eba36d38c7b56d0701d16c96d8056b6296066b0a0a1a6a8c537669da14d3690743aa675fdbdb66cee7df65522447645eda746459349b643d5c666424be6563ff29d0638a10c56239aac76087586f604f66585f8e68c35f7b30805ede0da85d8899ff5d75ec445d6edeef5d5b82b75c96396e5c62930b5c2e1cd55bef0f395a430937
  | 6, 4 => 0xa8bbf077a89cd69ca8472779a7986011a6ed3247a66c0dd5a4774582a3131ca4a18c2ce5a15ecc029ff21ea79fbbbceb9f488b4f9e4f9ba39e1b256d9d7c86c49d016a589c3011cf9b716a089b4a7b9e99e8f0d89761f5ec9563561f9543578194f91d2492ea95088f3f9e1c8ed7c2e88e8401b68d0752488b2ccdb88974d432890bf9038838897d882d011f87a748aa86e319ea86430abd8639c7508544278d851f7a2c8396e9bd82f49faa827fa7b1809d8eaf806dfaa07fa02a1f7f0263e57eddde797dd41f9a7d0b423e7d064f197ce022447cc5d0197cb08f097be2be887bc564f97bbe3dfe7bac15047b5334857b2272e07b0fcc067ab325587aaa67c8
  | 6, 5 => 0xe5295587e4ea0f0ee43a3b2ce405c4f6e33e41e9e21ab158e01bb5f0dfcd9c6dde64a329dac6d604da925fceda4602b3da25ac38d9cde658d9c528c8d9997022d83e65d8d7ae5c84d779e64ed17e6b1ecdede77ccd395626cd28cd9ac9373650c805fcedc6d4e797c5322c0ac3cabcc6c3bc1b82c30bd4d2c2d0d8b6c2a2606dc212e526c18aa1e0c130e1c0c0d0b263c00d512fbff35b52bf89e6edbdb0ad45bd41bb79baf0a56aba28a513b8da10d3b699ec07b5f696b2b56c8625b3abf1acb3817287b305d476b2e87ba7b2bf1217b09589dbb093782cafed5af6afb1067ead9c0686acb8d900ac795c0eac0481a6ab82040cab5fa0f9a9df8108a93b9534
  | 6, 6 => 0xffdc8b19fde7e138fac7196bf941b01cf87ff874f78d2578f6a0f4def5a6efc8f59ba607f40b1667f3878c28f263fb97f1dad3e7f14b0e8cefca2091ec854977eb5b37bdeb2f5133ea89df34e8f0966fe842be3de7f7a6c3e71e3e76e6ede14ee6d20919e656bb69e5d81cefe55dcbbde5332ad8
  | 7, 0 => 0xe7f7a6c3e55dcbbde43a3b2cdac6d604d9cde658d9997022d7ae5c84c1a970c1b5a0fc5baa66b14d9e4f9ba39c087aac7de4eecd7ab3255872443a35717669b46eb661d96459349b5c62930b429d7f573c491d853645642032c82054260829e9
  | 8, 0 => 0xd9cde658
  | _, _ => 0
def S59_dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e08080e0e08080a0a0a0a000000000f0a0f0a000000000f000a000f000a000e0e0c0c0e0e0c0c0f0f0f0f000000000f0a08080f0a08080e000e000e000e00
  | 0, 1 => 0xc080c080c080c080a000a000a000a000c0c0c0c0c0c0c0c0e0e0a0a000000000a0a08080a0a08080f0f0c0c0f0f0c0c0f0a0c080f0a0c080e000a000e000a00
  | 0, 2 => 0xf000f00050005000f0a0f0a050005000f000f000c000c000a0a0a0a0a000a000f0f00000f0f00000f000f000f000f000a0a0a0a0a0008000f0a00000f0a0000
  | 0, 3 => 0xe0e00000e0e00000f000e000f000e000f0f0a0a000000000c0c08080c0c08080a0a00000a0a00000f0e0f0e000000000f0e00000f0e00000808080808080808
  | 0, 4 => 0xf000f00000000000e0e0e0e0e000e000f0f0a0a0c0008000f0000000f0000000e0e0e000e0e0e000c0c0c0c0c0c08080f000f000f000a000f0f0e0e00000000
  | 0, 5 => 0xa0a0a0a0a0a0a0a0f0f08080f0f08080e0e0e0e0e0e0e0e0f0f0a0a0f0f0a0a0e0a0c080e0a0c080f0a0f0a0f0a0f0a0f0f0a0a0c0c08080c0c0c0c00000000
  | 0, 6 => 0xa0a0a080a0a0a080e0c0e0c0e0c0e0c0a080a08080808080a0a08080a0a00000f0a0a0a0f0a0a0a0c000c000c000c000e0e0e0e000000000e0000000e000000
  | 0, 7 => 0xc0c00000c0c00000c0c0c080c0c0c080a0a0a0a0a0000000e0e0c0c0e000c000f000f000e000c000e0e0c0c000000000f0f0f08000000000f0008000f000800
  | 0, 8 => 0xa080a080a000a000a0a0a000a0a0a000a080a080a080a080f000f000a000a000f0a0f0a0c000c000c0c0c0c0c080c080f0f0000000000000f0a0f0a0f0a0000
  | 0, 9 => 0xc080c080c000c000f000a000f0000000e0a0e0a0c000c000f0f08000f0f08000a0a0a0a080008000f0f0a000f0f0a000f0a0a0a0f0000000e0e0a0a0e0e0a0a
  | 0, 10 => 0xf0f0c0c0a0a08080f0f0f000a0a0a000f0a0a0a000000000c0808080c0808080f0a0e0a0f000c000e0c0a000e0c0a000f0f0f000f0f0f000f0a00000f000000
  | 0, 11 => 0xc0c0c000c0c0c000e0e0a0a0c0c00000f0f0a0a0f0f00000f0a0f0a0f000f000f000f000e000e000f0f00000e0e00000c0c0c0c080808080f000f000e000a00
  | 0, 12 => 0xf0f00000e0a00000a0a0a080a0a0a000f0f0f000c0c0c000c0c0c0c0c0c0c000f0f0f00000000000a0a0a0a0a0a0a000f0f0f0c000000000f0c00000f0c0000
  | 0, 13 => 0xf0f0c0c000000000a0a0a0a0a0a08080a0a0a080a0a08080f0f0c0c0f000c000f000c000f000c000f0c0f0c0c0c0c0c0c0c0c0c0c0000000a0a0a0a0a080808
  | 0, 14 => 0xa0a0a0a0a080a080f000f000f0000000c0c0c0c0c000c000f0f00000c0c00000a0a0a0a0a0a00000f000f000c0000000f0f00000f0000000f000f000f000c00
  | 0, 15 => 0xf0f00050f0f00050f0f0f0f000005050f000f050f000f050f0f01010f0f01010f0f0f0f050005000f0f0f0f050505050f0f00000f0c00000f0f00000f0a0000
  | 1, 0 => 0xf0f05050f0f05050c0c0c0c0c0f0c0f0a0a0a0a0a0f0a0f0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0f000c000a0f0a0f0a0f0a0f0f0f0f0f00050005
  | 1, 1 => 0xc0c0c0c040404040f0f0f0f0f0505050f0c0f0c0f0c0f0c05000500050005000f050f050f050f050f0f0f0f0f0005000f0f0f050f0f0f050f0f0d0d0f0f0d0d
  | 1, 2 => 0xf010f010f010f010c0c0d0d0c0c0d0d09090909090909090f0f0f0f050504040f0f0f0f050505000f0f0f0f0f050f050f0f00000f0500000f0f0f0f0d0d0d0d
  | 1, 3 => 0xf0f0f0f0a0a0a0a0f0f0f0f0c000c000e0a0c000e0a0c000f0f0f0f0e0e0e0e0f0f0e0e0f0f0e0e0f0f0f0a000000000f0e0f0e0f0e0f0e0f0f0f0f01010101
  | 1, 4 => 0xf0f0e000f0f0e000e0a00000e0a00000f0f0f0f000000050c0c0c0d0c0c0c0d0f0f0f0f010001000c0c0d0c0c0c0d0c0a0a0a0a080808080a0a0f0f00000505
  | 1, 5 => 0xf0f0f0f0f0000000f0f0c000f0f0c000f0f0c0c0f0f00000e0c0e0c0c0c0c0c0f0f00000e0000000f0f0f0f0f000a000f000a00000000000f0f0f0f0e000000
  | 1, 6 => 0xf0e0e0e0f0000000f000f000f010f010c0c0c0c0c0c0d0d0f000f000f000e000f0f0f0f000001010f000f010f000f010f0f0f000f0f00000f0f0f0f0e000e00
  | 1, 7 => 0xf0e0f0c000000000f0f0f080f0f0f080e0e0e0e0c0c0c0c0f0a0f000f0a0f000f000e000f000a000a0a0808080808080a0808080a0808080f0c0a080f0c0a08
  | 1, 8 => 0xe0e0e0c0e0e0e0c0f000f00080008000f0f0f0f0a0a00000f0f000f0f0f000f0f0f0f0f0f0f08080f0f0808000000000f000f000f0008000f0f0f0f0f000800
  | 1, 9 => 0xf0f0f0f0a0000000e0c0c0c0e0c0c0c0a0000000a000000050a050a050a050a0f0f0a0a0f0f08080f0f08080f0808080f0a0f000a0a00000e0e0e0e0e0c0e0c
  | 1, 10 => 0xf0f0f0f0f0f00000a0f0a0f000500050f0f0f0f0f0a0f0a0a050a050a050a050f0f0f0a0f0f0f0a0f0f0a000f0f00000f0f0f0f0a000a000a000a0000000000
  | 1, 11 => 0xa0008000a00080008000800080008000f0f0f0f080008000f0f00000f0f00050c0d0c0d0c0d0c0d0a0a0a000a000a000f0a0f0a0c080c080f0f0f000f000f00
  | 1, 12 => 0xf0f0a000a000a000f0a0f0a0f080f080e0c0e0c0e0c0c0c0f0a0e0a0f0a0e0a0f0a0f080f0a0f080f0f0f0f0a0008000e0a0e0a000000000e0a0e0a0e0a0e0a
  | 1, 13 => 0xf0f0f000f0f0a000a0a0a0a050505050f0f0f0f0a0f0a0f0f0f0f0f0f0f0a0a0f0f00000a0a00000f0f0f0f0e0e0a0a0f0c0f0c0a080a080f0a0f0a0f0a0a0a
  | 1, 14 => 0xf0f0f0f0a0a0a000a080a000a080a000a0a0b0b0a0a0b0b0a0a08000a0a08000a0b0a0b0a0b0a0b0c0d0c0d0c0f0c0f0f000e000f000c000e000e000c000c00
  | 1, 15 => 0xa0a0a08000000000f0f0f0c0f0c0f0c0f0c0f0c0f0c00000f0f0f0f0f0f0f000f0f0f0c0f0f0f0c0c030c030c030c030f00000f0f00000f0f0f0f0f0a0a0808
  | 2, 0 => 0xc0d0d0d0c0d0d0d0a0a0a080a080a080f0c0f0c000000000f0f00000f0f00030a0a0a0a0a0b0a0b0a0a0a0a0a0a0a080f0f0f0f000000030a0a0a0b0a0a0a0b
  | 2, 1 => 0xc0f000f0c0f000f0f0c0f0c0f0c0c0c0f0f0f0f0f0f0c000f0f00000c0000000c0c0c0c0c0808080f0f0f0f0f0a0a0a0a0a0a0a0a0a08000f0f0f0f00050505
  | 2, 2 => 0xa0a0a0a0a080a000f0f0f0f010105050f010f050f010f050f000f000f000f030a0a0a0a0a0a0b0b0f0f0f0f0f0f0c0c0c0c03030c0c03030f0f0f0c0f0f0c0c
  | 2, 3 => 0xf0f0f0f050f050f0f0f0f0f000f000f0f0f000c0f0f000c0c0f0c0f0c0f0c0f0f0f000000000f0f0c0c0c0c0c0c00000e000e000e000c000f0f0f0f0c0c0000
  | 2, 4 => 0xf0f00000f0f000a0f000f00000f000f0f0f0f0f0f0c0f0c0f0f00000f0f000f0f0f08080f0f08000c0c08080c0c08000f0f0a0a0f0f0a000a0a00000a000000
  | 2, 5 => 0x50f050f050f050f00050005000500050000050500000505000000000f0f0f0f00000f0f00000f0f000f000f000f000f05050505050505050e0e0e0c0e0e0c0c
  | 2, 6 => 0xa0a0a0a00000000000f000f000a000a000a000a0000000000000f0f0000030300000303000300030003000303030303030303030000000005050505
  | 2, 7 => 0xd000d000d000d000f0d0f0d0f0d0f0d0d0d0d0d0d0d0d0d050505050f0f0f0f050505050500050005050505000000000f0f0f0f040404040505000005050000
  | 2, 8 => 0xd0d05050d0d050505050404050504040f0505050f05050505040504050405040f0f0000050500000f0f05000f0f050004040404040404040f0f0f0f0f0f0505
  | 2, 9 => 0xf0f0f0f0f0e0f0e00000005000000050f0f0f0e0f0f0f0e000005000000050001010101010101010f050f05050505050d0d0d0d050505050505050505050000
  | 2, 10 => 0xf000a000f000a00000000000005050f0f0f0f0f0f0e0e00000101000001010f0c0e0c0f0c0e0c0e000e00000000000c0008000c000800000f050f000f050f
  | 2, 11 => 0xf0f0e0e0f0f0a0a0e0e0e0e0e0e0000030302020303020200000e0e00000e0e0f0e0f0e0e0e0e0e0f0e0e0e0f0e0e0e0f0c0c0c0f0c0c0c0e0f0e0f0e0f0e0f
  | 2, 12 => 0x7070707000007070000070701010303010103030f0f0f0f0f080f0800070007000700070f0e0f0c0f0e0f0c000000000f0f0a0a000000000e0e0e0e
  | 2, 13 => 0xf0c0f0c0f000f000f0e0f0a0f0e0f0a00000f0a00000f0a03020302030203020f0f0808080808080f080f08080808080f0808080f0808080a0f000f0a0f000f
  | 2, 14 => 0x50f050f0f0f0f0f0f0f0a000000050f0000050f0f0f0e0c0f0f0e0c0f0f050f0f0f050f000000000f0a0f0a00000000000500050f0f0f0a0f0a0f0a
  | 2, 15 => 0xf0c0f0c0e0c0e0c000f000f000a000a00000f0f00000a0a000000000a000a000f0a0f0a0a0a0a0a0e0c0e0c0a000a000a000a00080008000200020002000200
  | 3, 0 => 0x50005000f000f01010101030303030f0e0f0e0f0c0f0c0f0f0e0e0f0f0c0c00000000050005000f000f000f050f050f0f00000f0f0505000f000f050f050f
  | 3, 1 => 0xf0f0f0f020202020f0f02020f0f02020f000f0a0f000f0a00000f0f00000f000a0f0a0f000f000f0f0c0f000f0c0f0000000f0000000f000202020202020202
  | 3, 2 => 0xf0000000f0f0f0a080f0f0a08050705070507050700000f0f00000c0c00000f0c00000f0c0f0f0f0f00000f000c0c0f0c0c0c0f0c0b0a0b0a0b0a0b0a
  | 3, 3 => 0xf0f0f000f0f0f0c0f0f0f0000000000000300030f0f0f0f0f0f0f0c00000003000000030f0f0f0f0000000f0c0c0c0f0c0c0c0f0000000a0000000a
  | 3, 4 => 0xf0f0c0c0c0c0c0c0f0f0c000c000c0000000000030f030f00000000000f0f0f0f0f0f0f0f0c0c0c0f0f0f0f0e0a0e0a00030303000303030005050500050505
  | 3, 5 => 0xf0f0f0f0000030300000300000003000f000f030f000f030000020200000202000f030f000f030f000f000c000f000c0f0f0c0f0f0f0c0f0505070705050707
  | 3, 6 => 0xf0c0f000c0c00000000000003030f0f0a0a0a0a080800000f0f0f0f0f0c0f000003000f0003000f0101050501010505000000000f0f0c0c0000000000000303
  | 3, 7 => 0xf0f00000f0f03030000000000000a0a0a0a0a0a0a0a0f0f000f000f000f0f0f0f0a0f0a0e0a0e0a000f000f000c000c0f0f0f0f0f0f000f0505050507070707
  | 3, 8 => 0x30003000f000f0f0f000f000f000f00000303030303030f000c000c000c0000000505050505050e000e000a000a0000000000030003000f000f000f000f0f
  | 3, 9 => 0xc000c000c000c0a0a000a0a0a000a0f0f0f0f000a000a0c0e0c0e0c0e0c0e000f000f000000000c0f0c0c0c0f0c0c000f0000000f00000a0f0a0f00000000
  | 3, 10 => 0xc0c0c0c0e0e0e0e00030003030303030a0a0a000a0a0000000500050505050500000000000a000a080808080800080005050505050f050f0a0a0a0a000a000a
  | 3, 11 => 0xf0f0a0a0a0a0a0a000000000303030300000f0f00000000030300000303000000000a0a00000a0a0f0f00000f0f0f000a0a0a0a0f0a0f0a0f000f000f0a0f0a
  | 3, 12 => 0xf000f00000000000f0f0000
  | _, _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x38200c60204820c180805981408033040181660a02820c0e0003180802003
  | 3, 0, 0 => 0x388541a144091200c0b40104c560e4010a808034260486c0640501424484000b800063309ac7e2f40990c1a0e4010b0242b401040644543a048506e40e810381b4170005e0640106400184098d89a0e4
  | 3, 0, 1 => 0x99c81a14417014242d4010483e3540101c002f40102866004379c07e2f4248481a0b40981400184011241a464209d8c82f4248340c464098486c4b401010640b4098681e0e4010407c0e4028401a0e4
  | 3, 0, 2 => 0x2084844734098480611409910840641c8e01a2f40989c4c18409954a80e416010060640996c1a4b401078381b41704806064389d8ea2f409854ea1440986864454318901a6240994c1a0e40985c1a144
  | 3, 0, 3 => 0x50480e06409814840e401090be374090b40e0640989c1e144099381a144010e01a3740900c0e064099601a0640901c0c0b40996cb20640102810064090300e2f40e810062f4098ec742f42b8487e064
  | 3, 0, 4 => 0x10205e0b43a1c0502f42b0901a064010b8000b4020700c1b4011ac7e374001241a463270340c464248345e4640200c1a06431890c82f4388481a114010101a0b4020340c0b40101006064010247e0e4
  | 3, 0, 5 => 0x91200e0640e848380b430980642f4289241a464100487e0b40985450774099101e064010b0000b43c89cea2f4128481a1b400008100b3209001a0e401010061840102424484170481a3d409120180b4
  | 3, 0, 6 => 0x98c4000b43889c1a6241704800064100483e184010907c464028901a464050b0000642e9701a464010101a3440e848441b40002810063098541a144050205e06401000600b4099a864144338481a4b4
  | 3, 0, 7 => 0x1010380b409848d2684098481a11409814100d4010901a664010401a4740e8480e2f4011409e0e42813c0c0e4208841a7340109064374010400018414848501b4099c01a11432890502f4170486c064
  | 3, 0, 8 => 0x3609c7e2f4248481a464378487e6e43889cea14401028100b405030102f4010904618401048bc0b4091780c0b43c09c1a1440101c102f4289241a0e40504c9a0e4251241a2f40986800184010480e064
  | 3, 0, 9 => 0x512010064050487e1140989c782f42d048b20640504810064028401e0e4000480e063010787e0b401120100b40901c5e064099c01a14405048a406401048100b40e8841a1b4098581a0e401048a40b4
  | 3, 0, 10 => 0x10487e6d40102854084010401e0e40803c0c0e4
  | 4, 0, 0 => 0x11e0240f17aaa02600068bd4047109034eea003889c1a144090c43e0d17aa102617068bd40002170005e8fc209d81a2f501028243f0a2a102672068bd4f471090345ea2c0900c1a0656b904246417a84c54050783955e130942c5ea1309034284b5
  | 4, 0, 1 => 0x104cec6417a80826125a8bd404780903428a02288905a18509afc240317aa60241f068bd50613090a0eead7738481a2f54f84c420d032814241f068bd4044c090d85ea132e3c01a2f50104cd63617a800041306b51004290903436a13090340cf45
  | 4, 0, 2 => 0x104c240d80284c6200178614000209120168023e25c1a2f50104c248617a84c24861781940a100903c5ea023f8481e2f51604838060daa082670068bd53413150341ca80080481a2f5028401a2f072a6826120e0bd40412240bc16a9f098481aee5
  | 4, 0, 3 => 0x1130080d17a84c000d1781940471091d428a13090c80c4554204c2a7517a984c012068bd40013188003080209848461853084c240d1ba809a61006839506130903428a0209848000b50104c3c2d0c28000a10068391082e138345ea9e288901a2f5
  | 4, 0, 4 => 0x116c3e0d17a80858120186144013020345ea9e098481b0955804c4e0d17a808942a06b3553410090345ea2e090b4622f50104c54ce07280854240691943a120e0bc36a022d0481aa15099a8240d0a280826121b02d404511c0345ea02098481a6d5
  | 4, 0, 5 => 0x86c30240d17a808a224320bd404130907028a0a028487e2f501028e03f17a84c24310682d42627130345ea02098481b0350104c540f072b5ce2123a8bd4262a078181caaf098841a2f501128ec0d17a8003a120e06d10813930345ea61099ac1a2f5
  | 4, 0, 6 => 0x104c240d1ba84c080d0303942612068186ea13139d45e145099341a2f072808267d068bd4046c090fc5ea121f8bc0c0b5099f41a2f03284c348d190bd426123b03428a0209aec1a2f501028250f17a87424040686d41412240bc0ca13151101a065
  | 4, 0, 7 => 0x10101a1c0da800264d06839004a6000345ea00090fc0c0b401064540d072808268d191dd4040a020c85ea10068bc0c0e5420b04e0d0da8001412240190f005090345ea8309848506e50104c080d05a9e8268d190bd40471091085ea9e160481a1b5
  | 4, 0, 8 => 0x9848a40d0328097c38068bd404135b0345ea0212034160e50104c001b0c2808263b068bd41449090345ea7a170481a2f5000401a0607227c260006819404100903c5ea100903c5e06530828243f17aa082612068bd50813630345ea0209848ea775
  | 4, 0, 9 => 0x4c00060c2210262706a1550813270345ea0216010062f5010b8240317aa4c2612068bd404d80983c5ea02588101a2f501220243f17a84db212140bd4de13380345ea13000bc0c1853f814240d17a808261216ae940419090348aa02080481a145
  | 4, 0, 10 => 0x424904e0d17ac202612068bd45c12168bc0ca02170481a7350104d780d0a2808321216861426120692c36b12378487e2f5098105a0d032a7826120685153e120f8340ca1322034640654204c4e0f17a808241c0306d40451248345ea51248345e065
  | 4, 0, 11 => 0x104cb65917a808e244068bd55e13000345ea13150141a0e5098481a0605a9e92212068bd40504090345ea027f04c642f50104de20d17a8005c121681902612040340ca13788345e0650907c5e060c2808ae121f8bd4262a188341ca0209910842f5
  | 4, 0, 12 => 0x98481af303284c0a120691541424068181ca008d8481a2f44204c2a0d0a29e858120686d4041309034c4a1309034c4065000483e060c200826150685142612188348aa0209810382f52e84c240d0a284c081c1781942643090345ea020901c5e0b5
  | 4, 0, 13 => 0x6b9c4240d0a284cb876068bd40a10090345ea028e84a382f5011fc240d17a9fc240d1781940413090ac5ea832d048502f54f04c243617a8082658068bd404130932030a0209848c814508048620d17a84c6c320303950813648345ea02098485a355
  | 4, 0, 14 => 0x4f828243f03284c90080681940471091d45ea020984a4414538848ea2f032a7c26120692d53013090b430a02099701a455011c51a3217a8082649068394265c068188aa13248340c0e509814242d0c28085c12069b940410090f85ea020900c0e2f5
  | 4, 0, 15 => 0x104c250717a84c0a0d1903940002098492a802098485ab950104c251a3728082424068dd404121681c5eafc318901a2f51887c000d17a8942612068bd4040a198485aaf7098481a0653d04c240f17a80858124e83540413020b430b01098481a2f5
  | 4, 1, 0 => 0x10101a2f05a808262a0683943419090345ea13150340c0e50104c540806aa0ca224140bd500130936c5ea027d890be2f5098481a377fa8081412038bd53e78090340ca57098481a065098481a067b29e826120685153c13380345ea02098141e0e5
  | 4, 1, 1 => 0x104cb62d0c2b5c26760685153813090c430a13028341e0e50104c243650a84ca612068bd42612068188aa00010101a0b46e84c240d0a28094e30068bd40413090708ca022e8481a4650104c243c17a974240d03119404134c80030a020984806145
  | 4, 1, 2 => 0x418b024280da84c24bd0302d43a2e090345ea12120340c0b516074080d0da808480d031194265c5e8341ca020200c1a2f54204cec7517a8742612110bd56613090345ea1d09a34642f55284c240d17a80826763a8bd426120181830a1309035ac2f5
  | 4, 1, 3 => 0x9814244806a8002726068bd1a2d2090345ea02020705e1b501028080d17a828080d1781953813090a142a132a848a82f5600b8240d17aa402612478bd426b7090345eadd098486c2f56b84c24750a2808260f0303940413590345ea02098497a0b5
  | 4, 1, 4 => 0x1440243f17a905fa12068bd53e10090340ca02388481e2f50104c800d07284c0a12018bd50813350c85ea02388481a855579c4247517a80004040e06d0041346be85ea022b0901a2f5013ecd63f17a9e82604068bd43a130f0345ea02098241a0e5
  | 4, 1, 5 => 0x3e048620d17a8082612940bd55e13150341ca02300481a375001401a060720090e04068bd4041302034e6a020996c1aa150148c240d0a29401a2f03039426050903502a02388481a1450104cb84f0729c4240d0a0194265c278181ca84098541a2f5
  | 4, 1, 6 => 0x289381a2f032a8c2612068bd404dc090345ea02099ac1a3754c1f0240d17a84c246b06845404ef120345ead7208481e2f5010b0241c05a9c424273a8bd40413093c85ea13093c85e0650104c660006a84c4e2406851404500903428a500903428065
  | 4, 1, 7 => 0x4c04d2e0d17a8083a040686d404122401c5ea02098481a115010901a460c28095600068bd494120681836a0216048441b500144920d17a00858123a86d42612278181ca200907c1a2f509a5c620d17a9e82612068bd404132203c5ea02289381a2f5
  | 4, 1, 8 => 0x1024243f17a8a42612140bd4241f068181ca0205048900b501028243f1ba8082612520bd4042e608345eb123a048502f5098541a2f0a280826e606839424040681836a0a09120182f50104e1c3217a80a4e12068bd40410458345ea02099c01a6e5
  | 4, 1, 9 => 0x5784c2a0d17a80a48123a8bd50613020a05ea0209a346414501224480d17a808201207839400027c8345e802350483e2f54184ce02817aa10f227068bd5040a090fc5ea00098541a14401348540d072800040a040bd004121f82c1ca130903502065
  | 4, 1, 10 => 0x1004c240d05a84caa04068bd53e130900c0ca020ca34642f505074241c17aabce212068514400a090fc5ea13270340c0e501144480f17a8485a310f861426120685142a02050b0002f5260481a06072808f812068bd4f812068bc0ca13358340c0e5
  | 4, 1, 11 => 0x8260d662028243f0302d414121f8181ca1309034960e501310240317a8082612069b942612069b80ca02170485a0b54184cb80d07280814137003940413040340ca0205000602f50134c480d232b542627068514c61309034c4a9a160481a1b5
  | 4, 1, 12 => 0x104c24a217a8742604068bd404138c8345ea021507c1a0e5388484e0d0a2808261213061404133e8705ea02080001a2f50e84c243e17a80854040686d404138a8345ea79828481a2f5010b8240017aa102612069b9404120f83830a830996c502f5
  | 4, 1, 13 => 0x104c240d89a8000412888bd0480d178188ca05080481a0e50104dd00d07284d1a05190bd59e13150341cac5098481a1450104dc60d0728095a04068bd4042a0803c1ca023c8481a775010b0240f0da8085c121b0bd534130903c5ea13168000c185
  | 4, 1, 14 => 0x1028543f0728094e24068bd508270f8345ea02920481a8550104ce11a17a808b45b068bd4c213468c85ea02170101a2f5010b0242d05aa282612068bd4042c0925836a00120340c46428974b80d17a808260f0d83940413020885ea0209810ea2f5
  | 4, 1, 15 => 0x104c240d8328b024310686d40413090b52aa13748481a0650104c24e005a88026121686140478150341cac0098481a2f5013ec483217a808262a06b515d8eb090340cb250989cea2f501490240d0a2a082627068bd424310187c5ea0a098c4002f5
  | 4, 2, 0 => 0x4f968240d032a1014271f8bd4042e090348cad1098541a2f5098340c0e46280a421206c8155413548345ea020907c1aa150104c540d6d28285812168194047f150341ca10090340c0e5098481af503284c3400068bd42612268341ca024d8487e0b5
  | 4, 2, 1 => 0x104c240d84aa10f027068bd400130903422918098481a1454204c4e0d312808261e068bd4fc13020345ead5099101a065098781a2f0329e8241f068bd50013090345ea02050101a0b5098481a2f08a944480d03119426e0708341ca135e0340c0e5
  | 4, 2, 2 => 0x10285412242b44261206a85504130903422a023e0001a2f5098485a3105a8082612018dd404130203428a024d8483e18561b08240d17a80826fd190bd42615068181ca02098498e1850104d703217a8082612728bd53e13468c80ca0209c501a2f5
  | 4, 2, 3 => 0x5784c247517a84c240d428195c413090345ea0205010382f5098201a2f0329f82612068bd4e227069d45ea7a050487e2f501040240d22a8742621068bd53413090348ca02098481b025421c44e7517a8640a12068bd404cb0903436aaf099101a2f5
  | 4, 2, 4 => 0x9814080d17aba8261206819426121b019bca13020c41a2f509848060605a8085c2a090b542612018181caaf170481a2f54a04c240d17a8095c04068bd40013040340c802650481a2f5010101a060dab5426050683940479091d45ea02098481a855
  | 4, 2, 5 => 0x5048bc2f032808200d0783950471090345ea0209ab0002f54904c2e0d17a8085a1f0006140413090b416a02170497a2f5098485a0605a8b824bd1781940413020f85ea02280489e2f54f040240d17ac782612068514a012278bc0cb1f098481a145
  | 4, 2, 6 => 0x11e0244217a80826b4068bd50813380345ea0209010381b5421c44e0d0a2808262a018394261206819bea02099c01a2f5099c01a2f03280858121902d51c13090345ea02098cca80e501028243f372808260d073314f413150341ca0205048bc2f5
  | 4, 2, 7 => 0x100c3e0017a8083a120e06d4d813138345ea020996c1a2f501028245217a84cb60d1781940413468c86ead1098a81ad05011fc24db17ac282612068f54de1309034dca02098481b1756bc6c240d17abb42612068194e212068181ca0243848382f5
  | 4, 2, 8 => 0x1490248617a8082697168614268d190181ca131b0c85e0654184c54280728081412040bd4040a094445ea02388a81a0e500008240717a008243f0302d43a120687036a020504890065099c44e0d0a28083c1f068bd404130a834eea51248481a2f5
  | 4, 2, 9 => 0x98481aa017a808200f17839624130903428a7b098481a2f50104c3c0d05a84c5427068514040a0f0fc5ea0205120102f5010b8242d03280858040682d440130f0345ea022d048b22f509b801a06072800e2273a8bd1f013090340ca0209b901a0e5
  | 4, 2, 10 => 0x4004c540d07284c1808068bd4001309035dc80a098481a115098481a2f772c582612068bd400020803c1c8130b0481a2f5
  | 5, 0, 0 => 0x7e00826123a8bd8041315048842f64d8742612068bd80451120345f31642008262a06839800af098345f2a500008240d17d7140413091d81a2f60104c240d17ea99ae7a098481a2f609848ec0d178198055f098481a2f64200826120e0bd80413090345ef46017682612068bd8041309037b22f6
  | 5, 0, 1 => 0x50b0240d1781982612068181c1860004c240d17e91404134b8345f4b60504c2432178199ae02250481a2f60104c247517cad8f413208481a2f60104c54126d8bd80013091101a0654204c2476068bd80451620481a2f60104c240d031158040a090b43e2f600048621f068bd53e02098841a2f6
  | 5, 0, 2 => 0x7e008a224068bd80413dd8481a2f66b904240d17ca9800840989cea2f50104c4e6b068bd80413ac8485a2f60104c4800068bd80471150481a2f60104c240d17e618042c090705e1b6010b82438068bd80413094701a2f60104c244d068bd8040a160481a2f60984a380d1781982612268345e066
  | 5, 0, 3 => 0x104c242d030618042c468481a1b6000082612430bd4041309035033560000858120e06d40413090345fbe60104c245e068bd83a13090345f2d609848bc0d1781993e1309034b20664184c240d1785180413090345f576010b8240d17cad9061315048502f601040240d178198f42c098481a2f6
  | 5, 0, 4 => 0x104c242d0685195e1309034502f64200826121686180413090c85e456d1abc2612068bd80083098481a14509849c00d1781980413020345f506098142012068bd9a2130909c1a2f6011fc2612068bd80413720481a2f609a3424321781980413b78901a2f6420082012068bd80413000345e1b6
  | 5, 0, 5 => 0x104e1c12068bd80413090345fb864f04c240d1781983a13090345f2a600008261217db14041338848ea2f60104c540d074b193e13091101a066e68082612068bd80413068c80c0e6010b024040686d9f661098481a2f60104c000d17ca58f413094f41a2f60104c241c17cb1908b1098481a2f6
  | 5, 0, 6 => 0x10b10e12068bdb7202098481a2f60102824271f8bd8040a098481a14600008242f98cad4042c090343731600008260006ca5400121781a632b50104c240d17d518042c098481a736850082612068bd80413090345fce6000082600068bd5ae41090345e7360004c000d1781940413090345fa86
  | 5, 0, 7 => 0x104eb612068bd80413090345f566760082604068bd80419090b41a2f60104c240d0a745800130913c5e06541808f212068bd82612188345e0e60104c6604068bd80002094a6632b54200826bc068bd804131503c5e0e6422782612068bdb1e02098481a2f66b904240d8d0bd95e83098481a2f6
  | 5, 0, 8 => 0x104c080d17839804120f8345f2960104c240d178dd80083090a05f2b50104c241e068bd8040a098485a0b6098497a0d030398049b098781a2f60104c240d17d318047109034642f6000481a2f95cdd40413151101a2f600008262a078394058e098481a2f609814240d178398f413a18481a2f6
  | 5, 0, 9 => 0x10282612000bd80413c68481a2f66b8082612069b98000205048902f5420082615068bd80013028481a0e50104c251c178619085d098481a2f60104c247517ca980413ad0481a2f60e84c5412068bd80413b50481a2f601040240d17cb1aaa02098481a2f60104d1a120685180413468c85f2a6
  | 5, 0, 10 => 0x99701a2f0303980002388485f31542008e2120685193e02098001a2f6013ec2612068bd9f613090345e0660104c540d07061800020907c1b295000082612068dd40002090fc5e0b5b20082612068bd80002099f41a2f501049c0a6068bd80413090b4312c60129c2600068bd800120f8345e065
  | 5, 0, 11 => 0x104c24c8068bd804130903429316000082012078bd40413090345f5060104c240d17f518040a098486c2f6098481a060737980082098481a2f50104c2452068bd8000217cc6552b5420082612320bd80419468481a2f6010b03a120686d80002080345e0e50104cb80d178398042e090345f2a6
  | 5, 0, 12 => 0x104cb812068518265c0903428066000485f3195cb140413468a8642f6098485a31068bdb2402098481a2f600008265c068394049b160481a1b60004cb80d0303940013000345f2c50104c240d17cd180413090345fc365784c2476068bd82612068bc0d3466b904240d190bd93c13090345f2c6
  | 5, 0, 13 => 0x7e008261206851b449e098481a2f60104c880d190bd8047f090345f2e60504c2431068bd80410090345e1860104c240f17cad8041309036d02f609848480d0303980413090345fd364c04c242d068bd82605090b41a2f6000082600178614042a080481a0e60104c240d17f1d9ae84388481a2f6
  | 5, 0, 14 => 0x83e0d17ca94040a09090642f60104c24480681990813138345e14600074240d17cad40413a28481a2f6760082612068bd9d813090345e0660104cec0d190bd8f402098481a2f60104c082d068bd8042e150481a2f63d04c240d1781993e020907c1a2f6160742604068bd80413090345f656
  | 5, 0, 15 => 0x1e826120681940413092185f3660104c240d17f55804130f8001a2f60104c54270683980413468c85f326928082612068bd9062c09848502f69284c240d178199087a098481a2f60e84c240d190bd804130909c382f6010b0240d0dcb59ae132e0481a2f60504c0a12068bd8040a099c01a2f6
  | 5, 1, 0 => 0x98481a2f0302d804130900c5e066420082612069dd80413090345e0e60021026270685142612068bc0c0e601028243f17ca58041302036a22f6000085c12168bd42612068bc0d886000483e0d17cb14040a098101a2f600104240d17cd140413090201a2f6011442600068bd80413090345f9d6
  | 5, 1, 1 => 0x814121fca550602098001a2f64204c4e0d178619080209848062f600008241f178614262a028481e2f68900814121f8bd8000a090fc5e0654004c5412068bd80413090345f7c60004c240d1792d4268d090c41a2f6098481a06074a58262a028345e0e60104c240d1782d8046c098481a2f6
  | 5, 1, 2 => 0x104c240d17e7d8c20a098481a2f60134c26120e0bd804134c8001a2f60004c540506839404130903502066010b8240d17d9980013090340c0b509a340a12068bd8f413090345f41600074261217cc54042c09034372a6012c42424068bd80413090345e6260004c240d0303958602170481a2f6
  | 5, 1, 3 => 0x104c6c32178398001306f205f2a50104c540d074b980002098481a6250104c240d17f598041309035e62f60104c240d17d9d80413097081a2f60104f8012068bd804d3098a81a0e63f04c240d17cb58000209810382f5011282604068bd80002468c85f2b501028480d17839805a9098481a2f6
  | 5, 1, 4 => 0x12202612068bd80413150341cde6011442612068dd804130909c5a18609848060d178198059e098481a2f6098485a311786180413090345f7d64f04e1812068bd80013090345f6050104cb62d068bd805a709848642f60104ce2120685193813090c41a2f6010402427068bd9ae84099d81a2f6
  | 5, 1, 5 => 0x142012068bd40413020345f31600008fe12068bd506020907c1a2f60004c242d188614042c150481a1b601144480d190bd80413090345fa560104d1a5c068bd8f413090345f2c609a34b80d178198c213468481a2f64d04c5412068bd9d89f098481a06609814240d17cc5804139f0481a2f6
  | 5, 1, 6 => 0x6b80826123a8bd80413150901a0e66884c240d030399ae0209a34642f67b8082612068bda246f098481a2f6015c02612068bd93c130909c1a2f64f84c240d0303980002050fc5f2a50134c2012068bd804130903c5f2a60104c253f068bd82612168345e0664f80814121f8bd80413240201a2f6
  | 5, 1, 7 => 0x115c2612068bd8045d090345e1b66ba1026123a8bd80413090345ef662e8481a2f0306d81413090345e06600028243f17cb140413092585f2d60104c240d0a4a980451099ac1a2f66b8082612110bd8000238848ea2f509848620d17cad804130900c5f2c60004c1a06074a940410090345f2e6
  | 5, 1, 8 => 0x8261206f4540413150341d2960104c2549068bd8042c09a34642f60104c240d17e1d82612068bc0d8760104c540d178398262a068bc0c0e60104c240d17d1980413bf8481a2f66b8085c12068bd804fb090901a2f60104c240d17f45804ad160481a2f60104c828d190bd93e023c0481a2f6
  | 5, 1, 9 => 0x10742604068bd906d1098481a2f600008262a0683940013150340c0e509a34240d178199080209848842f6011282612068bd8042e208481a2f600008243f17ccd4f413090345e1860104c240d0d91589413090345e066010b02612110bd80413150481e2f6098a8240f178198042c09848ea2f6
  | 5, 1, 10 => 0x104c2404068bd804130900c5e18609848080d1781990802388481a2f62884c240d030398049b098101a2f6421c4240d1781980002120345f975010b05c12068bd80413090905a1860104c2470068bd9aa023c0481a2f60104c54120685180413090345e456098481a2f03115938020996c1a2f6
  | 5, 1, 11 => 0x4184c240d0303993c13090901a2f60104c2599068bd8054d098481a2f601040240d17ca580451098481a6260004c244d068bd40419150481a2f60104c242d0d86195e13090345e0e692808f212068bd80487098481a2f64384c240d1781980413d68481a2f60004c240d0311553e13090b41a066
  | 5, 1, 12 => 0x8201206ca540413020345f2d60104eb212190bd80412120345e0b69c84c240d17ca580010090345e0650104c242d0c4a58042c098781a2f60000858120dcc550813138901a2f601028de121f8bd80413090345f8c6000481a2f9e4ad42612168bc0c1864f8282612068198041309034e6186
  | 5, 1, 13 => 0x4e4261206ca54040a620481a2f60104c240d17ef1800020903c5f2b50104c240d1f8518f413090345e8c668808262a0683980413090e01a2f63d04c2427068bd8260d190bc0c0e60104c240d0a74993e02098a81a0e6011f02612068bd80013090b40c185a01e82612068bd93c13090345e1b6
  | 5, 1, 14 => 0x104c080d17ca98041309034641460104c245b068bd80542098481a2f60004c540d074b14000209034292b50104dfa12068bd90813138345f2960004c1a320303940413090345f3360104d7012068bd82612068bc0d3364f84d1a120681993c13090345f29609814240d17ca9aec02098481a2f6
  | 5, 1, 15 => 0x1348240d1783980413094f47e2f60104c251c140bd80002080345f2a50126c2612068bd93613090345e0664f84c240d034c593e02080481a2f65784c242d068bd9aa02098a81a0e600210262706ca550802099101a2f6000081404068bd5342c098481a2f600278261206ca5404130909c062f6
  | 5, 2, 0 => 0x1144262a0683980413094705fcf600040240d17cb140413090345f3060104c540d1403982612068bc0d3060104c240d17ed980002098b4312a50114426120e0bd804512e8481a2f628974240d1781980581098481a2f6098a80a12068bd9ae02098481e2f64f80826121686180471090345e146
  | 5, 2, 1 => 0x6a8082012068bd9ae84098481a1464f27c2612068bd80013090340d3050104c25d7068bd80413468c85e0660004c242d0c4b140413090345fab60104c8212078bd80002388481a1450104c253d190bd80413090345e3466b80826120685180084098541a2f501474240d17ca980413150101a2f6
  | 5, 2, 2 => 0x10b02612078bd82612068bd420660104c240d17dd59080209a34642f60104c2436190bd8f413090901a2f6013ec2612068dd80471090345e18641808262a0683980002098485f6550102826125e8bd80413090345f2d60504c24bd1781992402098481a2f6098481a2f034b580413090345fc56
  | 5, 2, 3 => 0x104c240d17d8d82605090347e2f60104d321206915908af388481a2f60104c240d17ec593c13090345e4b6090b4621f068bd80413093801a0e60104ed212068bd80413090345e3d64204c240d17a8580413090345fa16011e51a12068bd804fb300481a2f60104c240d17a8595e13468481a2f6
  | 5, 2, 4 => 0x400082612068bd8260509034642f600014240d17cad55e13090345f3166aa102627068bd804130943c1a2f6d78082612068bd8044a090345e1b63d04c240d17ca582612240345e066013ec266b068bd80413090b43e1860104c240d17ca980413090345f956098481a2f034a980413090345f4e6
  | 5, 2, 5 => 0x1048080d1786d80510098481a2f60104d321216861804130900c5f2960104c240d17f0580413090345f94600008080d17cad4007a098481b2950004c2448068194042c098492c2f64f84c240d034c180499080481a2f60104c0a12078bd8007a098481a2f56b904240d1786180413090345f786
  | 5, 2, 6 => 0x13ec14121f8bd80413090981a2f64f808261206a85908710909c1a2f600008261201ca540413150481a2f60104c240d408bd8262a090345e066098481a811781980573098481a2f60004c240317819404120f8345e0e60104d1a3217cb1908510989c1a2f60104c240dc80bd96002098481a2f6
  | 5, 2, 7 => 0x8240d17e3140413358345e0e64f9e82612068bd93e13090340d2a66784c240d1783998a13090345e0664204c4e0d17cd98042e610481a2f66b8082670068bd80413150481a4660104c240d17ed580413168001a2f6098b4000d178198001309035020650e84c240d1786180002098105f315
  | 5, 2, 8 => 0x9a2c240d1781993e0209848062f600008f812068bd4011e098345fcb50997024bd068bd80413090345f9360104f0412068bd8007a09836532a54184c2415140bd85813090c41a2f601130240d1783980413090345f326618082612068bd82612068bc0d326001e8260d17ca9508c5098481a2f6
  | 5, 2, 9 => 0x481a2f034ad40413c28481a2f60104d1a00068bd82785090345e066015ac2612068bd8fc02098481a2f6010485a1f068bd8242d0f8345e066098486200068bd80002620345fc9500008260317ca940413090377a2f60104ec412018bd80413458481a2f60121c240d17ce180413090345f446
  | 5, 2, 10 => 0x104c240d17df98040a098481a3760104c240d17de58040a090fc5e0b601144480d178618040a090fc5e0e642008261206a15b3802098481a2f60004c1a81034a940413090345e6e60000827ca17ca94000209036532b5000481a0694cad40002438481b3850004c240317cb153e13150481a066
  | 5, 2, 11 => 0x104c5a001786195e13090345f2a6410282612068bd82759090345e0664200a4812068bd90802098481a1464204c240d0a019804130905c1a2f63d1442612068bd80413090345f7160104c2472068bd8041309034160e6000082612069b962402098481a6e60104c1212068bd80413090345f806
  | 5, 2, 12 => 0x418082612069dd80013090345f37500008262d0006140413090345f356098481a2f034d584013090b41a2f6001c4240d1781950613090a05f2960104d1a27190bd8001d098101a2f509a643412068bd9a61d098481a2f60104c240d17ced80413200481a2f60104c255e068bd80471090345f296
  | 5, 2, 13 => 0x104c240d17e1980413198485a0d6098481a2f0361980413090345f836000081a2f954ad6248309848502f6000345e06954ad5ae84098481a2f60004c240d94cdd40002098481b3b50104c240d17ee980002388481b2950104cb812278bd93e13090347e06600008240d0dcb54265c0913c5e066
  | 5, 2, 14 => 0x8480d1791940413090345eda6000481b2995cb140413150401a0e60104c240d17eb995e13150481a2f6016582612068bd938020907c1a2f6000481a2f95cb153e1309034640660132c2612068bd8009f090340d2b5100282612068bd800830984851295000081b29954ad40413095e81a2f6
  | 5, 2, 15 => 0x4c1a2f954dd40002388345f2a50134ca224068bd80413350485a2f60504c240d0302d93e02388481a2f60504c240d0303980413090345f2f6098481a2f034bd80413090345f486010b026120691980413095601a2f6098481a2f03625804131522c1a2f60104c242d0682d82612168340c0e6
  | 5, 3, 0 => 0x74261206ca540413090345f6d60104f6e12068bd80524098481a2f60104c080d178198000d17caa572c576009d612068bd89413090340c0e6424602612068bd80071090345f2c50e84c240d17ca580083098a05f2a5016982612068bd80013090340d2f58c04c240d17819b6802098481a2f6
  | 5, 3, 1 => 0x104d1a3217ca580002098345f5750104d160d190bd80413093181a2f60104c240d17d758042e090901a2f60104cfa12068bd8041309034281867e18c2612068bd80413ec0481a2f60126c241f068bd90802098101a2f60104dd212068bd80413730481a2f66a808e212068bd90013090345f2e6
  | 5, 3, 2 => 0x9848d60d17819b3402098481a2f60104cb812068398265c090340c0e600008268d194a55065109848502f60104c25cc068bd800af098485f315010285812168bd80413090b41c1860004d1a321781940413090345f72600008260d40cd542612068181d31601040240d178398041309035ea2f6
  | 5, 3, 3 => 0x4d8802612068bd80451120345e4666b8082621068bd804135e0345e0e64f808b412068bd8040a090fc5f33692a102627068bd80413068bc1c8c60104c244e068bd96002098001a2f6011c4240d17cd982612270345e06600074260d17ca940413150b41a0e60104c246b068bd80413090345fac6
  | 5, 3, 4 => 0x4f808268d190bd80002098781a2f54204c24270685180080098481a2f5010282612700bd80413b78a81a2f6928082615068bd80002098a81b2f58900826128d0bd9f802098481a6266a8082644068bd804120f8345f2a60104c080d17cb18040a098a81a0e6016fc2612068bd90813138345e0e6
  | 5, 3, 5 => 0x8260d074b940451318901a2f60004d1a3217cb14262a028481a0e6010b05c120e0bd80451099d81a2f60126c26120682da3c02098481a2f68f04c240d17819a3e02098481a2f6016102612068bdb0813090345e0660104ea612068bd8044a098a81a0e60126c14121f8bd804130a8345e0e6
  | 5, 3, 6 => 0x10a82012078bd804120f8345f4b64204c4e2d068bd80413150341d316010b43e00068bd80002098345f5050104c0152068bd80013138345f3650104edc12068bd8261206f205f2a609814240d178618268d090340c4564f04c240d17e959091e098481a2f60104c24040e0bd8042a0907c1a2f6
  | 5, 3, 7 => 0x104c240d428bd82612240301a2f63d04c240d1783982612068181d2a60104d1a60190bd8261206a07902f601028243f17ca980413090345fd060114426123a8bd8045109a34642f6420282627068bd80413090901e2f6012342012068bd8041309035420e60104dc612068bd80413090345fb26
  | 5, 3, 8 => 0x104c24031782d9d802098481a7360104c2403178398f602098481a2f60104c240d1785182612068bc280660104e9412068bd8041d09848382f64e0082612168619ae02098001a2f600008261206a1541413090b4622f6000082608068bd4007e098481a2f5011445c12068bd800130903679295
  | 5, 3, 9 => 0x8241f17cc55a613028481a2f60104c242d1782d80413150481a0e6098481a060d8618262a090340c0e600008261206851400130903428065015d02612068bd9d402098481a2f60104c8200068bd8040a150487e2f60148426120685180413090d85ede60104c240d0a4a580413138101a2f6
  | 5, 3, 10 => 0x104c540d074a98000209834292a56880826120685182612068fc0c0e64f8082612068518042c09034501b64d1442612068bd8f40a098481a2f66884c240d17b4183a1309034382f60000826121682d40013068be792a50104c2591068bd804d3098487c2f609814240d17cb990813138345f316
  | 5, 3, 11 => 0x9814240d17ca59aa02098481a1463d04c240d17cdd80413090345edf609849c0e1068bd93e13090340c18609af0240d1781980413350487e2f60104c240d17a3182612068bc0c8c60004c240d0a4b150602160481a1b6a00082612068bd80012068181d2b50104c240d17d858042c099f41a2f6
  | 5, 3, 12 => 0x104c240d17e6d90613090a05e0e60104c240d17cb982612068bc0d2e63d04c240d17cc5804d3098481a2f66984c240d1781980013028481b295768082612068bda4a8309848502f6011c4240d1783980002099c01a2f5890082670068bd908133889c1a2f66b904240d17cd180013090340c8c5
  | 5, 3, 13 => 0x104c540d073418040a16048642f60004c0a0d17ca94040a098481a6e6013ec268d190bd80413150347e0e60104c2547068bd80013090345f7254204c4e0d17ca98041309034293660104c240d17e81a1a02098481a2f6017182612068bd9d8d7208481a2f60104c240d42cd980413090341d356
  | 5, 3, 14 => 0x8904c240d17819804120f8345e0663d04c240d17cc1800130909c1a1456a84c0a12068bd80413097101a2f609e28240d1781980413090345f296098481a2f034a5908131509c1a2f64104c246b068bd8f613090345e8c6098484e0d1785182612068181d2f600008265b068bd40002150341d2b5
  | 5, 3, 15 => 0x104dc00d1783980413090345fb367c0082612068bd80413468c85e0e69280826123a8bd90402098481a2f61604c242d06819a9e02098481a2f6760082612110bd80413bd8481a0e6491e82612068bda2484098481a2f62884c2431068bd80002098481b2950004c240d034a562402098481a2f6
  | 5, 4, 0 => 0x4c1a0694ca940002098345f2a50004c1a2f034a940413b10481a2f64f84c240d034a59a202098481a2f66884c240d17819a3c13090345fcb6002104e0d17cad4000209a2c1a8c50000826e0068394040a091ac7e2f63d04c240d17ca990813138347e2f60104d160d17a3180002098d8642f5
  | 5, 4, 1 => 0x4200814121f8bd80413150141a0e60104c240d0302d8f613090345f2966a8082612068bd8041315048900d66a84c240d178198f413150481a2f601028243f178198261206a040d2a60004c240d94cb140413150341d2f60034426120681940410090341e2f60104c240d17ec18000209836532a5
  | 5, 4, 2 => 0x98481a2f034d98f413458481a2f60004c1b29954b14f413090347e2f6010285804068bd8041309037162f60004c1a2f954b14261206e2c5e0660027c260d034a940413150481a8160104c240d17ddd8007b098481b295010b02612168618007b098481a2f54204c240d030399ae41090345f316
  | 5, 4, 3 => 0x9848880d178198041309034280e6098481a140303980413150340c0e6010b02403068bd8007a098481b3a53d04c2417068bd80013090341d3c501028261e068bd8f413090345f3a642008e2123a8bd9aa9f098481a06601028243f17cb18007a09036532b5001e8240d17cad40413090345f366
  | 5, 4, 4 => 0x413091101a2f6
  | 6, 0, 0 => 0x4c240d17cb3c2cd70104c240d179cddae02098a8240d17b8000413094701a2f600008142c090345ec9f0104c240d2c8bdc0413090345e0698b800040a09848642f6010b02612068be54e02098485a0d17cb1c0002098a8242f98b0010613090345f2c60104c240d1783830e840104d1a12068bdc000209848ec0d17b0082641090345f2a7
  | 6, 0, 1 => 0x104c2427068bc1ce0209a34240d17cb1df8840104c240d17b8085813150481a2f7000082612700345ec83011442612068bdd3e0209848880d17b80004b1098481a2f600008268d090c85ec00010481a3217cad80413208a8240d17ba100413090345f3176b808261206c685ee020504c240d17cb1c0451098481a2817b808262a090341e2f7
  | 6, 0, 2 => 0x104c240d17839bce840104ce212068bdc0000010483e0d17a808264109034642f700008261217cc7b8c00011742612068bd8005d098481a2f033008262a028481a2f70104c240d17cc658ed70104c240d190bdc00d7010481a2f95b00004138e0345f2a600000041217cc656a00010481a2f95f75800000104c000d17a8013c02098481a2f6
  | 6, 0, 3 => 0x1e80413090345ec840104c240d17ca9cf402098481a2f94b800042c098485f3160104c240d1781a54e020504c2427068bdc0413090901a2f0738002612168c41a2f6000082612068be68c000104c821217cc580002090345f2bc4b0082612138b41a2f7010b02612068c85ee00010b0240d17cad800027d84c240d17b001ae02098485f316
  | 6, 0, 4 => 0x42008262a090345ee000000814121f8bd40002098481a0e94b008262a090345e067000082612068bc16c000104c240d1783980413090345e1895b8002612068bc0c0e6000082612068bf10c00928082612068bd80413468484e0d17b8082612068bc1d297001e804130903652d1e0104c240d17ca9c00ec0104c240d17b35c042c098481a2f7
  | 6, 0, 5 => 0x8240d1781a56c840104c240d1f8bdc0002098485a0d17b0002612168345e06600008260d1783a54cd10104c240d17839c0413090347e2f0338082612168345f2974f8082612068bc1ce027d9442612068bdc000209848060d17b0082612168345e1b70104c240d17caa58eec4f8082612068bdc04130909c1a2f98b8000013090340c0e5
  | 6, 0, 6 => 0x8262a068bc1cc02098481a2f0c4a9c00020504c240d94b008268d090345e1b7420082612068c85ee00010282612068bda24020504c240d17b808a21309034be2f7000282612068bc0cc0042008240d17cad80413150481a2f9638082612068c85e0670004c240d1783a58c020504c240d17ca5c041346848480d17b8000413090b41b296
  | 6, 0, 7 => 0x121c2612068be52f25418082612068bdc0002098b41a2f9530000413090345f37600008268d0903652c000104c240d1791593e02098485a0d17b808a213090345e0e7000000413150341ca000104d1a12068bd8041309034502f073800268d090345e066000089413090345ec000104c5412078bd80413090901a2f98b808268d090345f297
  | 6, 0, 8 => 0x10b02612068bc0ce02098481a3217cb1c0013090345e0698b0000412068be572c6000090e130903652c0001028260d17ca9800024384c240d17b0002612168345f2c64f8081413090345ee02098481a2f94cc5d0602098481a2f073808262a090345e187000082612020345ec0042008e212068bd80413090347e2f963b5d0802098481a2f7
  | 6, 0, 9 => 0x82612068be66c022884c242d068bdc0413090b43e0d17b8000413468345f2a600008260d190bc1cc026204c240d17ca9c00000104c242d0c2a7c0413468481a2f7420085813090345ee00000082012068bd4000209970240d17b000265c090345e066000282612068be58c02098484e0d17ca9c0002098485a2f0c300004130903653316
  | 6, 0, 10 => 0x1028de13090345ee00098a80a12068bd80013090345f3196320c040a098481a2f7000093613090345ec000104c1a2f98ca9804134c8485a0d17b8000412068bc312b64f8082612068be62e02288282612068bdc00004204c4e0d17a80005df098481a2f60004c240d17cb26ec02098a82427068bdc00004f04c240d17a800268d090345f2c6
  | 6, 0, 11 => 0x104c2427068c85ee0209904240d17861c0451098481a2f98b8000412138345f2b6000082612068bd42c0209a651a12068bdc0413090345f2ae4b8000413090345f2d60104c2427068fc5ee830104d1a12068bddae02098481a2f0c38082612120345f2a70104c5412068be5ce000104c240d17cc18045109a34240d17b809a613150481a2f7
  | 6, 0, 12 => 0x104c240d17cab96e02098a8240d17ca5c00003d04c240d94a8082612068a05f2b700000f413090345ea000169c2612068bd9f8022884c240d17b8000413091201a2f64f8082612068be60e003d04c240d17ca580002098481b299532710602098481a2f7000082612068be54c00098481a2f034a98041315048480d17b8082612068be532a7
  | 6, 0, 13 => 0x104c240d190bc36e0209a2c240d17ca5c0413090347e2f94b8000413090345f32600008240d17cafb6c00098481a2f954b180413090901a3217b8018a02098481a2f600008262d000345ec9f0104c240d17ca9c0002098a8240d94b20c0413090345f2b700008262a090345ec000104c240d408bd80013150481a2f033000000209848062f5
  | 6, 0, 14 => 0x41206ca656a00098481a321781980413090345f299d38000002090345f2b500000240d1781a56a830104c240d17f79c0002090b43e0d17b0082612068c85f29700008268b0903652c000104c540d17ca98000209835022f9530000413090347f29600008240d17ca656c000104d1612068bd93e02098a8240d17b8002612068fc5e066
  | 6, 0, 15 => 0x35c2612068bc0cc000104c1a3f17ca990802098481a2f0c3a7c0413090347e2f76b8082612068be52e000104eb212068bd80413090345e060c38010802098481a146418082612068be54ed50104c5412068bdc04fb0504c240d17b800041309036533a6420082612068bc28e000104c240d194a580451098481a2f953800262a090345f2c6
  | 6, 1, 0 => 0x826410903652c000104c1a3217ca9800004184c242817a8000002068be552b50004c240d1f8be58c006ba102612068bd93e02098481a3217b8013e02090345f2b60104c8212068be52e000004c240d17cdd400d70104c240d94b0000413090345f356000000471090345ea022884c5412068bdc00d70104c240d17b449ae02098481a2f7
  | 6, 1, 1 => 0x8276f090345ec008c0082612068bd80002288481a2f95b0089413090345e0e700008260d17caa6ac006b808260d17ca980413090345e189638000413090345f2f66ba7c0413090345ee000104c240d17e258040a098481a2f05b8081413090345e0e70104d1b05090345ee00098481a3217cb180000090345f2b9628082612168345e0e7
  | 6, 1, 2 => 0x826120681a52c840104c240d17ca5d06021604c240d17ba700413090b41a2f70104c240d1781a52e021604c240d140bdc000209848d60d17b008268d090b41a2f76ba0c0413090345ee0000008268d190bd4040a098485a0d17b8082612068bc1d31700008a213090be62c000104ef612068bd800000e84c240d17a8000413208345f2a6
  | 6, 1, 3 => 0x4227c0413090345ee02098481a2f074a9c0413090345f299638000413068bc0d2a60004c240d17cb3c0c020504c240d17ccdc0002098481b29a0b0082612168345f2b76b80826123b0345ee02098481a2f94d05c011e0104c240d17b008268d090345e4570021004130903652c00420082612068bd80084098481a2f0330082612138345e187
  | 6, 1, 4 => 0x104c240d1786252e000000826120685140413090345f3195b808a213090345e0670104c240d1786c30e02098a8240d17839c0002098481a2f0a33550802098481a2f7011442612068bf2ee024d8282612068bdc0084098481a2f9630000013090345f3c5004780413068be54c000104c240d94cb1800840104c1a2f9530093613090b41a2f7
  | 6, 1, 5 => 0x82612068bd18c02098485a0d17d2dc0002098345e189530081413150481a2f74f8082612068bc30e02098481a2f94a31c04130909c1a2f94b8000412068bc1d2b60104c240d17839a0e02098481a3f17839d0802098481a2f9b38081413090345f2a70000826120686252c000104c1a2f954b180013090345e060c30000413150481a0e6
  | 6, 1, 6 => 0x8278a090345ec000104c240d17ca580013090345e0694b0082612068bc1d2f7000081412068be56c000104c4e0d17ca980413150481a2f98b8000413090345f2e600009a613090345ec000004c0a12068bd40413090345f319538002612068bc312c6002102612138345ec000104c240d94a318000209af0240d17b00004130909c1b296
  | 6, 1, 7 => 0x260d1781a54a00688082612068bd8009f0104c240d17b0013e13090345e06600008260d17ca654c9f0104c240d17ca5c0002098345f2ae4b0082612168c41a2f70104c242d000345ee0000008261206ca540000098481a0694a8000412068be632b6010b02612168345ee00000082612068bd401120104c240d17b0000013090345e065
  | 6, 1, 8 => 0x104c240d1f8be54e004f808260d17ca980002098345f2ae5b0000413090340c0e6003540413090345ec840104c240d17839c0000098481b299628082612068bc0c0e7000002612068be58a000027c26120681940413150481a2f953808261206a045f2a700000041306ca654a00098481a2f94cb1800000104c1a2f9528013e02098481b296
  | 6, 1, 9 => 0x413091101a2f60104c240d17caa6ae84010282612068bdc0413150481a3f17b8081413090345e067000082612068bfc2c02098481a2f074b1c0002098481a2f9b33553e02098481a2f700008240d17caa56c000004c1a2f954b14009f098481a2f9630081413091ac1a2f7
  | 7, 0, 0 => 0x104c240d1786180413090345f2c6420082612068bd80413090345e0660104c8212068bd9ae02098481a2f60104c240d190bd80002090345f2b50104c240d1f8bd80413150481a2f60104c240d17ca980413090345f3160104d1a12068bd8040a098481a2f60104c242d068bd80413090345e0e6
  | 7, 0, 1 => 0x4c240d17cb140002098345f2a54f8082612068bd80002098481b295000082612068bd40013090345e0650104c240d17ca5804130909c1a2f6
  | 8, 0, 0 => 0x2098481a2f5
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 58
  | 8 => 49
  | _ => 0
def S59_wireAt (i : Nat) : Nat := sprW (fld (S59_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S59_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireAt (fld ids 9 0) :: S59_stateWires n (ids >>> 9)
def S59_S (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWires (packed &&& 15) (packed >>> 4)

def S59_wireSAt (i : Nat) : Nat := if i < 482 then S59_wireAt i else 0
def S59_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S59_wireSAt i; (w, projBit S59_r1sG w, projBit S59_r2sG w)
theorem S59_wireDAt_eq (i : Nat) :
    S59_wireDAt i = (let w := if i < 482 then S59_wireAt i else 0; (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl
def S59_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S59_wireDAt (fld ids 9 0) :: S59_stateWiresD n (ids >>> 9)
def S59_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireSAt (fld ids 9 0) :: S59_stateWiresS n (ids >>> 9)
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
def S59_idxH (s h : Nat) : Nat := bsr (S59_htAt s) h 12 0 (S59_NN s)
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | 2 => 6
  | 3 => 85
  | 4 => 327
  | 5 => 613
  | 6 => 177
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | 2, 0 => 0xe0d3aa386a48416867d800d25ab475604d02251203ffe1e7
  | 3, 0 => 0x7c4e49ad78654d7f75bc25b97358064f71f7a36a70141a8b6bdf99ac67643e1e654cdcb2608e6d5b57d35b9f53a9510350410d494c3bd6034ba772ff47f6dc3d450ed3144497ffb043014a2b40b26219407769e23d419b763d13f6803687f36c3645b7363572f89b3518567434289235308aa9e12f0938bf2d10539d2c00146d2b36d67d29f8ab152862605c2680f49c224ca62021957f381e5f889c1d12af5c1bb1bbdc1afd13761ad712ad1a9b588c19718d1118ab4edb17b901af14aae3d9131bdeac126fe8d01208ca4810df09e10d7c4c500d178de50a3b94bc09ddc1090963e15f075982c105a1fa720588e17b02c2198f011bde9d00db3d14004b09c9
  | 3, 1 => 0xe9c7cd15e31e55e6ddefa6eed47c62a5cb2cb9c7c2465297be7a9873be593513bca6c03bbae9563eb14351a0aba3bf44a37856f49c12fc0496c0cb7b9549b12993e48aec8d5b954e8b8cb29984b259a07f1fb29e
  | 4, 0 => 0x1f3237a31f28014d1ef38b171e5fcec61e328ee51d2ec9171d04ff701cfa52e11c2fcafc1c01821a1b9595b51a2eac12185e48fe17f30f6317edc70e17cb8a3c17bb8dce174fd23c171b5c0616eb5d7a16aa63a8168d89c71627a4a815d5706d148ee74b144b1d971251c330122e7b5e121712981132e99f10f92e6710c4b831105b38571037db620f6013970e65a1df0e40b8fe0d07ad6e0a9849060a41cc080a35ca56091c4dfe086e8d54083b3bc0067fde15064b7ea905a438d30554454b0553b65805244c5f0510245d04e8d84804b462120435765f03d94f71033b812602d01da302c08e63029c945901f0304801c850f201bbba1200f5ae1900477d9c
  | 4, 1 => 0x41114bd2409873af3ff283cb3faa747a3f6b0bec3f1964e53b3a12f53b059cbf3a2ff33639bad485397f042e39033e893746cc24372b344735fc11b034eb3b163475d98434293ba83415d70b336533903330bd5a3307156a3234532a317a0c5a31448eeb30c2dd4d3075d4932ffb47322e258d922dd324c22cf149bf2c561b792c445bba2c21a5432a73d3f429e1890029a9d6d92904fc7928ec2d3328e3863d28d43b572852d3332832276c2809cef427bb51a12786db6b2727fe9926e8d4d4263ce4f325ef4252257e5d122542adb02538b63924c04d512235da8f221b4e4320ab57ca209cd5be2010b6271ff74f991ff2e9261f6bac2f1f68a2d61f3735f9
  | 4, 2 => 0x65b4135064fa76f364f3a5b364dab70564c600bd6464bbd663ff29d063cab39a63a492a561fbdd2f606c9d495e593ea35e3010885dcbc6405d54d2945d18b66c5d0b772b5b60bab95b56df355a3518a15998a75659188e6858cbc3a658b924d3582447f9572960d95680ec38564c76025643305c54ef585554071f2353edc27453d934fb53b21eaa535d3396531b39855220ab1c503d7c604f9542b54eaf04b54d23cc464cb754344b9021ea4a5db9c249d1ff7f489288c6480d5ea747ecc5a84769cebd46e39acb46af24954673109046357c744567b17e44f92fcf44c4b99944c0f82d4357beb142af1db3429b48f64224b765421b367541c345b2417c13ad
  | 4, 3 => 0xa2a6930ca18115b4a14c9f7ea09453aaa00cd5b59ecaf9fd9ec63c8a9dee892d9b12afcf9b0a108c992ef8ba9784b0aa94bf982c94bb3f4492ea950892b61ed2921503609211a0238feb55928e3794e78dcacd788d8a4a568d55d4208b8c68a38b2ccdb889793a408872cafe87d05b7c8733a3fc844f69c883c9a4458226319681ce56567f8136b57f4cc07f7d0b423e7c13e8947bde812a7b7b56527b2272e07aedfcaa796a46637956e69f7869e09176d679c675814a3574f1d0047405c2df738e8ae772e8b62872d8226f71a41476716f9e406df9f0c76d3017416cc0dd516a527eb96962e693691794b26889e29968646c566829741f671e0b7b6706e49f
  | 4, 4 => 0xe7ce1258e71e3e76e5a727b9e441a21de35a7c99e2262b20e0d1d34ee05e6f8ae01e0a39d9d1225ed9cde658d9997022d8725455d718cea6d4753053d22d0758d178eea7d0e3fcb1d06c80eccd6c70fecc807a03cb5ed767cb33fb72cb2a6131c839173fc6d682fbc6d4e797c5312419c4a4b176c265b25fc008558abf624f4dbde63582bd738472bcb8b7f6bc23b6ebbb969529ba8d2e22ba0b3b6cb9c2bcf1b80552f4b7e9f2fdb7b57cc7b6894ae1b54f7c7fb4cb71ddb37345a9b305d476b2d15e40b1647ff9af26005aae5f4e56ae5a0892a8f73af8a8c2c4c2a8bfbbfaa6d2e804a6d1bcdba58d6070a4ef7aa6a434ca20a40053eaa3a4a3a7a3702d71
  | 4, 5 => 0xfc16c2a2f6ceb411f37e870bf3488be5f1f9501ded29b337ea73672c
  | 5, 0 => 0x1225716912044d3f11b3afd711b09dec117f39a1116ceec8114445ca110d07e810f92e6710c7b79c106505a4105b3857100aee610f265ebe0ee5acda0dff2c740dc3f30d0ceb1cc50c3bc0f10b9f5da30b5cb5b40b0c86d60a26f76909f2813309ef5c56096dd8f90965f47709301b790816324507b4670e077c4af5067688700661e3f1064b03560642123a06168d20060a280105ec3cf105244c5f04f8946d04e468d004e145ba04acd09a0499b08804732ef70469ec950449a565043eb8c10427fd0d03eba2f103b3c82e0380565c030d7e1002d84d6801ef2bf1019f641d016436420151731500fb9a9600f54c27005dca950029545f0023d121000a06f1
  | 5, 1 => 0x249c258f23d61b57235ce89622fa363d227ffec4221b4e4321bea0e8215cfd132151014420e9980f20c8492d209cd5be20452c5d20350243201549391fb34c4a1f6e7ecb1f60d5da1f397b551f2c5fa41f28014d1f203fe81e2257821df0813e1dede14c1dd0d4741d9ba8c31d67328d1d54aa5d1d1229ec1c0f87cd1c07b1e01b9f79821b5423c81b18c12f1b08f2821ad28aa61ad24ae51ab6fc061a8285d019ab5a5a194337fc18c610261879ab05184d277f184534cf1818b149174fd23c1744f9081728a53b171a0b58158d306014db0593147ad7e0144944c5142343dd140ca4f513d82ebf13b5e62d137c5d5612eed62a1270421d1259e79f12445fbc
  | 5, 2 => 0x3b3a12f53a0f178b39aa5db03958571f39521b0f394ad9723948ee8138cc515437791942370da526369cb856369b00e436737b993665e412364ebfbb36456420363f980635e3306635d625a135cf5d9a3553bc153541e0023525be92345f6ad8343af7e23438409a343434c233bbc5b9333c4e0232c82054323b204a31ffbd7131e7d4933097609c303ce1cb2fca8bff2f8acd502f51b17b2f43d62d2ecf3edc2e2dd56a2e0669a72dfc222d2d8655ec2d6e864b2d33f0e62c561b792c4954e92c3cb3a32c120cb82bd864aa2b2f229b2b1636332929dd902832276c27c6b02027c499a727bb51a1276337ed27191a71262bd12125ae2105254769b62505a7ce
  | 5, 3 => 0x5079304c4fae83034fa431ae4f9542b54f359bbb4e58940a4dbe912b4d9bd8424d67620c4cc28b944cb754344cb13f6b4c7cc9354c58902f4bbb3dd54b9021ea4afacda24ac6576c4ac3a9a24aaf41954aab6a7d49f423294993558047db574a477b3f484779b67846e39acb464b6b5e461a3a9e455c1a7e44f92fcf44e0d35444de4f1644ac5d1e44953c204429567f43cb214b436b9c5d42a02378429d7f57426909214263324b42528c47420fed044201496d41ba0da6418cf78941114bd23fedbd4f3fd0a4033f7a4cc83f4e42683f22b0e33e71e90c3e4889123e2d48883df8d2523df617283d9cefe73d5d07343cc51a7d3c8f0a6d3c7429823c491d85
  | 5, 4 => 0x64e1276064c98118644fba95641b445f63ff29d063d52b4463207d0862fdfd4962ec06d261c6a59a6163f9be61442df6610fb7c0604752e85f7b30805f46ba4a5ef3b7505ebf411a5ea9e44d5e593ea35e32cfad5de66db25dbaaa145d8899ff5d8633de5d4cee555d4b3d575cdaabc45c08756d5bc598ad5b6cb5d65a70cf4a5a4549875998a75659659b185948c09858cf7928587cb76f585c55065827ded05775e0b65723a908571cdceb56b237d45680ec38566be29955ec6b3054d7ca3254b5612f54a353fc53e47cc653c4ebd45390759e532bf0b2525a601c52312b7251fca74e51dcf71451ba07c051ae4fe551843fad516e992e50d6e0a550893122
  | 5, 5 => 0x75fdc82875f944c475c979bf7595bc23754068ca74f3688073df308273c7500473aaba4c7360b7c9731a22a97308582172443a35720fc3ff720dccba72022c4071a41476717669b4712dfd38710777e870f9870270f008f870e59b8970d301b270b125537098afb16faed7f86f7c2f026f3526d06f04df2c6eb661d96e8b9af66e81eba36e738c306e5063c36e3f15fa6de248006d55e6536c512ac06aee9b956aebf00c6ac7447e6a8afa4d6a4d533369e08768693bb353691794b2690743aa688a4337687b605c68771e4c6863e893683b64c967f1a65867ba269767822ad166fd4c00661586e86612698f65e110b265d619b665d025d6654996e764fa76f3
  | 5, 6 => 0x8b569ce28b2ccdb88abeb0d38a6da5078943f221890f7beb890bf90388dd93de88d782cd88a865598838897d879ace8c8777971286a584b28650e26f863e3df586215b388603c7f4850ed7f784bcac27848835f1839e9f6b8396e9bd834e48138312c4f6825a22198226319681c4ffbd8199b3ec816b667e80b58b9d801f6b3b7f84ec9a7f721ff17ec9abe97e7e55567e57d0067de4eecd7dc7c1f27dbfdc477d691a697d16dc837d0b423e7bd0d0767bc3e44e7b34638a7b2272e07ab5c13b7ab325587a7eaf227a6043c87a2bcd927a238ea87a0e53877a08ccf879815c14785b170877f7868f776eb153773d3a93773a3b1d771887df7708c45d769965d7
  | 5, 7 => 0xac35ea3bac0481a6ac017405ab9ff3c1ab760548ab483671ab2e8496aa66b14daa3d1ce2a98d4900a95ed1f8a8f73af8a82b4ddea75db0c7a6dbf5bca50854b6a434ca20a3e9d741a37e55d6a349dfa0a2a6930ca20b775ca18115b4a1514c88a0c391879f9f2ecc9e4f9ba39e1b256d9ce2b56a9ca3da419c73e7e29c087aac9b0a85e39ae15edf9a6f41ba98c371dc98274cc7976db28c96f6908e967f6d8d962eec739599228c94a0ad6094683cf793c575a5933850359324ab7292ea95089291cc2b91d90a4b9114f0d090ce0c13909995dd908c6bf19057d0bc8feb55928fdb7b888d8a4a568d2dace28d224cc78d0752488cd2dc128c8cc1428c2bc611
  | 5, 8 => 0xdd0c6589d9cde658d9997022d982c006d896af32d83e65d8d7aa12b6d799f0a8d625f4c6d48bd08bd4575a55d19a345bd1413c6bd132d49fd0fe5e69cd6c70fecb76964fcb5ed767cab996c9ca92c12fc9bcbb87c85ab289c6d4e797c6aa22adc52f98edc51c36d0c496a6dec492d637c4293586c3f27fb1c3bc1b82c37e33a1c2d0d8b6c1a970c1c076a798c04fc375c04f3f07c04c4413c025bec3bd91d30bbab1339eb9894ffab93bf20ab7e9f2fdb6b6ba96b644f579b5f40c49b5b7966fb5a0fc5bb56c8625b2f930eab25a81f6b23eda43b23d25deb224b645b07aeb46aff3317fafe57026afd90651afb0f9f0afa4901baf95088faeb07200ac384dbd
  | 5, 9 => 0xfff0c024fdec5242f984f828f78d2578f758af42f5e7a3e9f5b32db3f55518caf3488be5f25a6a32f225f3fcf054872af02a8798ef6212d0ebee7d5deb6d6f30eb5b37bdeaa131f6e95454bce85e4cdce7f7a6c3e78f63e2e71e3e76e48a58cde43a3b2ce40675c7e405c4f6e3f0e5c4e30be048e2c3246fe15d9ed3e13512cae0f56412e0c0eddcdf695d6bdee26b5fde5d1ca6
  | 6, 0 => 0x4a8977dc4a356e2e499b79be497c309a47db574a466244b443ac830e429d7f574266a41841aebd46401f83213f7a4cc83cedb9ac390fe9413541e002346cb6d034008d163368918c33420c3c30ae20842ddb3ebe2a9e780429c3cc5c28d2ecf925427ab11f60d5da1e70955a1e2257821d9ba8c31d2104fe1d1d6a6b1ab6fc061aa9b2a718f752691879ab05184d277f181c33881613edbd158d7229154505ad1505833a144c45a612cd6a4e1259e79f12187a2311b3afd71043be280fe3021d0f9ba0d90f265ebe0ec6137d0e9b36570b9933460a4a61d409efc23d072cb5b6071b67a806768870065ee535064b035604732ef7039238f5005dca95000a06f1
  | 6, 1 => 0x862b260c856cf94483f33a2a83e4051583473b2c7fb962d07de4eecd7db078977c29434378d97c4d78c14cda776eb153773d3a9376a0deb775c979bf75a7b2d8757ac96b74e2dcb173df30827248fff672443a35712dfd38710777e870f9870270e59b8970d301b26ee866986eb661d96e738c306e3f15fa6d26e1596ca145a16bda2909695c3cd168771e4c67822ad1661b5020661586e865c07936654002cb64ab78dc644fba956304a164628eafc161442df660cf7a13608a2ff75ef3b7505dbaaa145ce3772359c19c1b58e3025158d4030756d708ea53c4ebd453a0804e527fa13551fbff104e7db9c24e1750384d9bd8424c7be7d04b4bf04d4aa33a80
  | 6, 2 => 0xf9383616f5e7a3e9f2711580e40675c7e0f56412e00cd392dfe0b822d785fad8d4bf7162d48bd08bd132d49fcfd3312ccc15c595cb2ddfa1c9553251c825f06dc1a970c1c174fa8bbfb5c62fbdc56636bbb2cd3bb5a0fc5bb4d30621b0222e61ad05eaa2ac35ea3baa66b14daa323b17a98d4900a7426320a6758051a674cf80a37e55d69f14fd1f9ce982d49cd850779c087aac9b97b95398c371dc9467fe60941b727d92423bb690e9a9088c0eaf388943f22188c4a755885143a187392b54863e3df5
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | 2, 0 => 0x100c0201000003008020100000200402010000010080201000003008020100000100c0202
  | 3, 0 => 0x100c0201000003008020100000000c0102000003004020100000100c020200000200c020200000000401020000030080201000000008010000000100c02020000030040201000002004020100000000c010100000100c020200000200c0201000003208420000000100c0202000003004020100000300402020000030040202000003008020200000300402020000020040201000000004010100000200c02010000032080200000003008020200000000000000000032080200000000004010200000000000020000030040202
  | 3, 1 => 0x3004020200000200c020100000300402010000030040202000003004020100000200c020200000320802000000000080101000003208420000000000c010100000200c820000000320842000000020040201000003208420000000300802020000021080200000003208020000000200c02010000032084200000003004020200000320802000000032080200000003004020200000000000000000030080201000000004010200000100c020200000200c02010000032080200000002004020200000320802000000030040202
  | 3, 2 => 0x1000003208420000000000401010000020040202000002004020100000100c020200000300402010000000080101000003008020200000200c020200000300802010000030080202000003008020100000300402010000030080201000002004020200000100802010000030040201000002108020000000300802010000010080201
  | 4, 0 => 0x401020000000040101000000004010200000000c0101000000000000200000000801020000000000000000000008010000000000000020000000040101000000000000000000000801010000000084100000000004010200000000801010000000000001000000000000200000000401010000000000000000000000000000000000c0102000003004020100000000000020000000000001000000008010000000000000000000000000002000000008010000000000c010200000000000010000000000002
  | 4, 1 => 0x2000000000000200000000c010200000000c810000000000000000000000080100000000000000100000000801000000000000000000000008010100000000c810000000000801010000000000000000000004010100000000c010100000000000000000000000001000000000000100000000c0101000000008010100000000000000000000000001000000008010000000000801020000000000001000000000000000000000c010200000000000010000000000002000000004010100000000841000000000084100
  | 4, 2 => 0x8010100000000c01010000000084100000000008010000000000000010000000000002000000008010000000200402010000000080101000000004010100000000000000000000000002000000000000100000000c0101000000000000200000000c010200000000c010200000000801000000000000002000000008410000000000c810000000000000020000000000002000000000000000000000c0102000000000000000000000c0101000000008010100000000801010000000000001000000004010200000000c0101
  | 4, 3 => 0x20000000000001000000000000100000000c01010000000000001000000000000200000000c0102000000004010200000000c010200000100c020100000000c010100000000000020000000000000000000008010100000000801000000000080100000000008010100000000c0102000000000000100000000c01010000000000001000000004010200000000c0102000000008010100000000000010000030080201000000000000000000000c0102000000008010000000210802000000000000001
  | 4, 4 => 0xc0102000003004020200000000000010000000040102000000008010000000000000000000000000000000000000000100000000000000000000000002000003004020200000000c010100000000c8100000000000000100000000000010000000000002000000000000200000000c0102000000000000000000000401020000000000002000000000000100000000c0101000000008410000000000c010100000000c0102000000008010000000000c0101000000000000100000000000010000000000000
  | 4, 5 => 0xc0101000000000000200000000c8100000000008010100000000c01020000000080100000000000000100000000c01010000000080100000000000000100000000c0101000000000000000000000000010000000000001000003008020100000000000000000000080102000003004020200000000000020000000000000000000000000100000000c01010000000000002000000008010000000000c010100000000c8100000000000000200000000c01020000000080100000000008010100000000801000000000000001
  | 4, 6 => 0x8010100000000000000000000000000000000000000000000000000000000000080100000000004010200000000c810000000000c81000000000040102000000000000000000300802010000000084100000000008010100000320802000000000080102000000000000200000000801010000000040101000000004010100000000c01020000000000002000000008010200000000c8100000000008010100000200c020100000000c8100000000000000000000000c010200000000c810000000000000010000000000001
  | 4, 7 => 0x100000000c0101000000008010100000000801000000000080101000000004010100000000c0101000000008410000000000c0102000000004010100000000c010200000000000000000000000000000000000000200000000c010200000000000010000000000001000000000000000000000801000000000080101000000000000100000000c010100000000c01020000000000000000000000000000000000c810000000000801000000000000001000003004020200000000801000000000000000
  | 4, 8 => 0x20000000000000000000000000100000000c010200000000401010000000080102000000008010200000000801020000000080102000000000000100000000c010100000000000020000000000001000000000000200000000000000000000080100000000008010000000000000000000000040101000000008010100000000c0101000000000000100000000c010100000000801020000000080101000000004010100000320842000000030040201000000004010100000000c010200000000000000000000000000
  | 4, 9 => 0x801000000000000000000003008020200000000c0102000000004010200000000c0101000003008020200000000401020000000000001000000008410000000000000000000000000000000000008010000000000c010200000000000000000000000001000000008010000000000801020000000080102000000000000000000000801000000000000001000000000000100000000c0101000000004010200000200c0201000000000000000000320802000000000080101000000008010000000000c01020000000040102
  | 4, 10 => 0x8010000000000000010000000000000000000008010000000000000000000030080201
  | 5, 0 => 0x200000000c010200000000c0102000000000000200000000000010000000000002000000000000100000000000010000000000002000000000000200000000000020000000000000000000000000200000000000010000000000000000000000000100000000000020000000000001000000000000000000000000010000000000001000000000000200000000c81000000000000000000000000000200000000000000000000040101000000000000100000000c010100000000000020000000000001
  | 5, 1 => 0xc010100000000000000000000000002000000000000100000000c0102000000000000000000000000010000000040101000000000000200000000801000000000000000000000000000000000000000010000000000000000000000000100000000000020000000000001000000000000200000000000010000000000001000000000000100000000000020000000000000000000000000000000000000020000000000002000000000000000000000000000000000000001000000000000000000000000020000000000002
  | 5, 2 => 0x200000000000000000000000000000000000000100000000000020000000000000000000000000100000000c01010000000000000000000000000200000000000000000000000001000000000000100000000c010100000000c01010000000000001000000000000100000000000020000000000000000000000000200000000c810000000000000010000000000001000000008410000000000000000000000000000000000000000100000000000000000000000002000000000000100000000000010000000000001
  | 5, 3 => 0x40102000000000000100000000401010000000000001000000000000100000000000000000000000001000000000000000000000000020000000000001000000000000000000000000000000000000001000000000000000000000c010100000000000010000000000001000000000000200000000c810000000000c0102000000000000200000000000010000000000000000000000000000000000000000000000000002000000000000100000000c01010000000000001000000000000000000000000020000000000001
  | 5, 4 => 0xc01010000000000001000000000000200000000000010000000000002000000000000000000000000010000000000002000000000000100000000000010000000080102000000000000100000000c0102000000000000100000000000000000000000002000000000000000000000000020000000000001000000000000100000000000010000000000000000000000000200000000000020000000000001000000000000200000000000010000000000001000000000000200000000000020000000000002
  | 5, 5 => 0x20000000040101000000000000100000000000010000000000001000000000000200000000801010000000000000000000008410000000000000010000000000001000000004010100000000000000000000000002000000000000200000000000010000000000001000000000000000000000000010000000000001000000000000200000000000000000000000002000000000000200000000000010000000000000000000000000000000000000020000000040101000000000000200000000000010000000000000
  | 5, 6 => 0x2000000000000000000000000000000000000000000000000000200000000000000000000000002000000000000200000000c010200000000000020000000000001000000000000100000000000020000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000008010000000000000010000000000002000000000000000000000000000000000000001000000000000200000000c81000000000000001000000000000100000000000020000000000002
  | 5, 7 => 0x40102000000000000000000000000000000000000000000000008010200000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000c8100000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000200000000000010000000000000000000000000100000000401020000000000002000000004010200000000c0101000000000000200000000000010000000000000
  | 5, 8 => 0x10000000084100000000000000100000000000010000000040102000000000000100000000c010100000000000020000000000000000000008010000000000000020000000000002000000000000100000000000020000000084100000000000000000000000841000000000084100000000000000100000000c010100000000000000000000000000000000000000000000000000010000000000002000000000000100000000000020000000000000000000000000000000000000000000000000000
  | 5, 9 => 0x1000000000000100000000c010100000000000010000000000002000000000000000000000c8100000000000000000000000000020000000000000000000000000200000000c0102000000000000100000000000000000000000000000000000000100000000c010100000000000020000000000000000000000000000000000801010000000000002000000000000100000000c01020000000000002000000000000200000000c01020000000000002000000000000000000000000000000000080101
  | 5, 10 => 0xc01010000000000000000000000000200000000000000000000000002000000000000000000000000010000000000000000000000000000000000000020000000000002000000000000000000000000010000000000002000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000002000000000000000000000c01020000000000002000000000000100000000000000000000000002
  | 5, 11 => 0x100000000000000000000000000000000000000000000000801000000000000000000000000000000000000000010000000000000000000000000200000000000000000000000000000000000000200000000c0102000000008010100000000000010000000000002000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000c01010000000000001000000000000000000000000010000000000002000000000000200000000000010000000000002
  | 5, 12 => 0xc010200000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000002000000000000200000000000000000000040102000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000100000000c0101000000000000100000000000000000000000000000000000000000000000000020000000000001000000000000000000000000010000000000000000000000000200000000c01010000000000001
  | 5, 13 => 0x1000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000200000000000010000000000001000000000000000000000000010000000000002000000000000000000000c0101000000000000100000000000000000000000000000000000000000000000801000000000000001000000000000000000000c01020000000000001000000000000000000000000000000000000001000000004010200000000000020000000080102
  | 5, 14 => 0x10000000080100000000000000100000000000000000000000002000000000000000000000000020000000000001000000000000100000000000000000000000002000000000000000000000000020000000000000000000000000000000000000020000000000001000000000000100000000c01010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000
  | 5, 15 => 0x2000000000000000000000c01020000000000000000000000000100000000c0102000000004010200000000000000000000080100000000000000000000000000020000000000001000000000000000000000000000000000040102000000000000100000000000020000000000000000000000000200000000c010200000000000000000000040101000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000c810000000000000000000000000000
  | 5, 16 => 0x1000000000000000000000000010000000000000000000000000200000000801000000000080100000000008010000000000000000000000000000000000004010200000000000010000000000001000000000000200000000000000000000000000000000000000200000000c01020000000000001000000000000000000000000020000000000001000000000000000000000c8100000000000000000000000000000000000000001000000000000000000000c0101000000000000000000000000000000000000001
  | 5, 17 => 0x200000000000000000000000000000000000000200000000801000000000000001000000000000000000000000010000000000001000000000000100000000c010100000000000000000000000000000000000000100000000c010100000000000000000000000002000000000000100000000000020000000000000000000000000000000000000010000000000000000000000000200000000801000000000080100000000000000200000000000000000000000002000000008010100000000000000000000000000
  | 5, 18 => 0xc010100000000000000000000000000000000000000000000000000000000000000002000000000000200000000000000000000000001000000008010000000000000000000000000000000000008010000000000000000000000080101000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000801020000000000002000000000000000000000000000000000000000000000008010000000000000020000000000001
  | 5, 19 => 0x1000000008010000000000000000000000000000
  | 6, 0 => 0x1000000000000100000000000010000000000002000000000000100000000000010000000000000000000000000200000000000020000000000001000000000000100000000000020000000000002000000000000200000000000010000000000001000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000200000000000000000000000002000000000000100000000000020000000000000000000000000000000000000010000000000001
  | 6, 1 => 0x20000000000002000000000000200000000000020000000000002000000000000000000000000010000000000002000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000200000000000010000000000002000000000000200000000000000000000000001000000000000100000000000000000000000001
  | 6, 2 => 0x10000000000000000000000000000000000000000000000000001000000000000200000000000000000000000000000000000000200000000000010000000000002000000000000000000000000020000000000001000000000000000000000000010000000000002000000000000200000000000020000000000000000000000000200000000000000000000000001000000000000200000000000020000000000001000000000000000000000000020000000000000000000000000200000000000000000000000000
  | 6, 3 => 0x1000000000000000000000000000000000000002000000000000200000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000
  | 6, 4 => 0x100000000000010000000000002000000000000000000000000010000000000002000000000000200000000000000000000000000000000000000000000000000010000000000002000000000000000000000000020000000000002000000000000200000000000010000000000000000000000000200000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000
  | 6, 5 => 0x10000000000000000000000000100000000000020000000000000000000000000200000000000000000000000002000000000000200000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000
  | _, _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) 32 (i % 64)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) h 11 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem S59_cutHit_sound {u ys} (h : S59_cutHit u ys = true) : ¬ RunD dom_59 S59_goalM u ys := S59_cutHitH_sound h

def S59_symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem S59_symsG_ok : S59_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms S59_goalM == S59_goalM)) = true := by decide +kernel
def S59_ori (zs : List Nat) : List Nat := pickMin 0 zs S59_symsG zs (hk 0 zs)
theorem S59_ori_ok {u ys} (h : RunD dom_59 S59_goalM u ys) : RunD dom_59 S59_goalM u (S59_ori ys) :=
  pickMin_runD 0 ys h S59_symsG ys (hk 0 ys) S59_symsG_ok h

def S59_Z (s : Nat) := bar dom_59 S59_goalM S59_pairsG S59_r1sG S59_r2sG S59_mpG S59_SD S59_SS S59_NN S59_htAt S59_idxH S59_ori 0 S59_pool6G S59_cutHitH s
private theorem S59_z0 : ∀ i, 0 ≤ i → i < 0 → S59_Z 0 i = true := by omega
private theorem S59_z1 : ∀ i, 0 ≤ i → i < 0 → S59_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 8 → S59_Z 2 i = true := span_ok (by decide +kernel : span (S59_Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3_64 : ∀ i, 64 ≤ i → i < 128 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3_128 : ∀ i, 128 ≤ i → i < 164 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 36 128 = true)
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 164 → S59_Z 3 i = true := (range_split S59_z3_0 (range_split S59_z3_64 S59_z3_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_64 : ∀ i, 64 ≤ i → i < 128 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_128 : ∀ i, 128 ≤ i → i < 192 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_192 : ∀ i, 192 ≤ i → i < 256 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_256 : ∀ i, 256 ≤ i → i < 320 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_320 : ∀ i, 320 ≤ i → i < 384 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_384 : ∀ i, 384 ≤ i → i < 448 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_448 : ∀ i, 448 ≤ i → i < 512 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_512 : ∀ i, 512 ≤ i → i < 576 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_576 : ∀ i, 576 ≤ i → i < 640 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_640 : ∀ i, 640 ≤ i → i < 680 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 40 640 = true)
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 680 → S59_Z 4 i = true := (range_split (range_split (range_split S59_z4_0 S59_z4_64) (range_split S59_z4_128 (range_split S59_z4_192 S59_z4_256))) (range_split (range_split S59_z4_320 (range_split S59_z4_384 S59_z4_448)) (range_split S59_z4_512 (range_split S59_z4_576 S59_z4_640))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_64 : ∀ i, 64 ≤ i → i < 128 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_128 : ∀ i, 128 ≤ i → i < 192 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_192 : ∀ i, 192 ≤ i → i < 256 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_256 : ∀ i, 256 ≤ i → i < 320 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_320 : ∀ i, 320 ≤ i → i < 384 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_384 : ∀ i, 384 ≤ i → i < 448 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_448 : ∀ i, 448 ≤ i → i < 512 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_512 : ∀ i, 512 ≤ i → i < 576 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_576 : ∀ i, 576 ≤ i → i < 640 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_640 : ∀ i, 640 ≤ i → i < 704 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_704 : ∀ i, 704 ≤ i → i < 768 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_768 : ∀ i, 768 ≤ i → i < 832 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_832 : ∀ i, 832 ≤ i → i < 896 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_896 : ∀ i, 896 ≤ i → i < 960 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_960 : ∀ i, 960 ≤ i → i < 1024 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_1024 : ∀ i, 1024 ≤ i → i < 1088 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_1088 : ∀ i, 1088 ≤ i → i < 1089 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 1 1088 = true)
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 1089 → S59_Z 5 i = true := (range_split (range_split (range_split (range_split S59_z5_0 S59_z5_64) (range_split S59_z5_128 S59_z5_192)) (range_split (range_split S59_z5_256 S59_z5_320) (range_split S59_z5_384 (range_split S59_z5_448 S59_z5_512)))) (range_split (range_split (range_split S59_z5_576 S59_z5_640) (range_split S59_z5_704 S59_z5_768)) (range_split (range_split S59_z5_832 S59_z5_896) (range_split S59_z5_960 (range_split S59_z5_1024 S59_z5_1088)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_64 : ∀ i, 64 ≤ i → i < 128 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_128 : ∀ i, 128 ≤ i → i < 192 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_192 : ∀ i, 192 ≤ i → i < 256 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_256 : ∀ i, 256 ≤ i → i < 320 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_320 : ∀ i, 320 ≤ i → i < 384 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6_384 : ∀ i, 384 ≤ i → i < 413 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 29 384 = true)
private theorem S59_z6 : ∀ i, 0 ≤ i → i < 413 → S59_Z 6 i = true := (range_split (range_split S59_z6_0 (range_split S59_z6_64 S59_z6_128)) (range_split (range_split S59_z6_192 S59_z6_256) (range_split S59_z6_320 S59_z6_384)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z7 : ∀ i, 0 ≤ i → i < 24 → S59_Z 7 i = true := span_ok (by decide +kernel : span (S59_Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z8 : ∀ i, 0 ≤ i → i < 1 → S59_Z 8 i = true := span_ok (by decide +kernel : span (S59_Z 8) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 8) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z8 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 5 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S59_noCircuit

def S63_pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (3, 11), (3, 67), (4, 5), (4, 6), (9, 11), (9, 13), (9, 41), (9, 73), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 37), (33, 41), (33, 97), (34, 38), (34, 42), (35, 39), (35, 43), (35, 99), (36, 37), (36, 38), (40, 41), (40, 42), (44, 45), (44, 46), (65, 67), (65, 69), (65, 73), (65, 97), (66, 67), (66, 70), (68, 69), (68, 70), (72, 73), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (96, 97), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [1, 2, 3, 3, 3, 4, 4, 9, 9, 9, 9, 10, 10, 10, 12, 12, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 40, 44, 44, 65, 65, 65, 65, 66, 66, 68, 68, 72, 74, 74, 74, 76, 76, 96, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def S63_r2sG : List Nat := [5, 6, 7, 11, 67, 5, 6, 11, 13, 41, 73, 11, 14, 42, 13, 14, 37, 41, 97, 38, 42, 39, 43, 99, 37, 38, 41, 42, 45, 46, 67, 69, 73, 97, 67, 70, 69, 70, 73, 75, 78, 106, 77, 78, 97, 99, 102, 106, 101, 102, 105, 106, 109, 110]
def S63_mpG : Nat := 0x3fffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | _ => 0
def S63_wireAt (i : Nat) : Nat := sprW (fld (S63_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S63_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireAt (fld ids 1 0) :: S63_stateWires n (ids >>> 1)
def S63_S (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWires (packed &&& 15) (packed >>> 4)

def S63_wireSAt (i : Nat) : Nat := if i < 0 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 0 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S63_wireDAt (fld ids 1 0) :: S63_stateWiresD n (ids >>> 1)
def S63_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireSAt (fld ids 1 0) :: S63_stateWiresS n (ids >>> 1)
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
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 1 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 5, 0 => 0x8166842f
  | 6, 0 => 0x8166842f
  | 7, 0 => 0x8166842f
  | 8, 0 => 0x8166842f
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 2 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 0 → S63_Z 5 i = true := by omega
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 0 → S63_Z 6 i = true := by omega
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 0 → S63_Z 7 i = true := by omega
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 0 → S63_Z 8 i = true := by omega
private theorem S63_z9 : ∀ i, 0 ≤ i → i < 0 → S63_Z 9 i = true := by omega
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
def goalR : Nat := 0xeeeaeae8eee0e8e0eeeaeae8eee0e8e0eeeaeae8eee0e8e0eeeaeae8eee0e8e0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_78375__k10_aux

theorem PEqualNP.Outside.V_meta_78375__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78375__k10_aux.upper, PEqualNP.Outside.V_meta_78375__k10_aux.lower⟩

