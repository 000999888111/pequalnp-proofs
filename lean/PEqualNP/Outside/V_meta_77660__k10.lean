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

namespace PEqualNP.Outside.V_meta_77660__k10_aux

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

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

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
  let z := ((w ^^^ (seed * 11400714819323198485)) * 13787848793156543929) &&& 18446744073709551615
  let y := ((z ^^^ (z >>> 29)) * 10723151780598845931) &&& 18446744073709551615
  (y ^^^ (y >>> 32)) &&& 4294967295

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 16918030114510907392
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def pairs : List (Nat × Nat) := [(3, 11), (3, 19), (5, 13), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (12, 13), (14, 15), (14, 30), (14, 46), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (1, 11), (1, 13), (1, 19), (1, 25), (1, 41), (2, 11), (2, 19), (2, 22), (2, 38), (3, 15)]
def r1s : List Nat := pairs.map Prod.fst
def r2s : List Nat := pairs.map Prod.snd
def mp : Nat := maskP pairs.length
def initWires : List Nat := roots_63.map (· &&& dom_63)
def goal : Nat := goal_63 &&& dom_63

def NN : Nat → Nat
  | 4 => 36
  | 5 => 219
  | 6 => 1123
  | 7 => 852
  | 8 => 45
  | 9 => 1
  | _ => 0

def wireBlock : Nat → Nat → Nat
  | 0, 0 => 0xffccffcc00000000ff00ff0000000000fafafafa00000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa000000005555ffff0000000055555555000000003333ffff0000000033333333000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff000000fafa0000fafa0000f0f00000f0f00000eeee0000eeee0000cccc0000cccc0000aaaa0000aaaa0000555500005555000033330000333300000f0f0000ffff00000f0f00000f0f000000ff0000ffff000000ff000000ff0000000f0000ffff00000000ffffffff00000000ffff000000000000fff0fff0
  | 0, 2 => 0xf000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aa00aa00aa00550055005500550033ffff0033ffff003300ff003300ff00330033ffffffff0033003300330033000f000fffffffff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffcc0000ffcc
  | 0, 3 => 0x5050f0f05050f0f05050505ffffffff0505050505050505030303030303030300ffffff00ffffff00ffffff0000000000ff55ff00ff55ff00ff00ffffffffff00ff00ff55ff55ff00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff0000000000ff00aa00ff00aa00ff0000ffff000000ff000000ff000000fa00fa00fa00fa
  | 0, 4 => 0xfff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff000000000f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a05ff05ff05ff05ff0505ffff0505ffff
  | 0, 5 => 0x3333ffff0000000033333333ffffffff33333333cccccccc3333333333333333333333330000000033330000333300003300ff003300ff0033003300330033003232323232323232303030303030303022222222222222221f1f1f1f1f1f1f1f11ff11ff11ff11ff1111ffff1111ffff11111111ffffffff1111111111111111
  | 0, 6 => 0x55555555ffffffff55555555aaaaaaaa5555555555555555555555550000000055555500555555005555000055550000554455445544554455005500550055005050f0f05050f0f0505050505050505044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff3333ffff3333ffff
  | 0, 7 => 0x999999999999999988888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff557755ff557755ff55775577557755775555ffff5555ffff5555ffff00000000555555ff555555ff
  | 0, 8 => 0xaa88aa00aa88aa00aa0aaa0aaa0aaa0aaa00ff00aa00ff00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00a000a000aa00aa0088008800aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a800a800a800a800a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 0, 9 => 0xaaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa0000ffffffffaaaa0000ffff0000aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 0, 10 => 0xafaf0f0fafaf0f0faf00af00af00af00aaffaaffaaffaaffaafaaafaaafaaafaaabbaabbaabbaabbaaaaffffaaaaffffaaaaffff00000000aaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8
  | 0, 11 => 0xcc88cc88cc88cc88cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0f0f0c0c0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbb00bb00bb00bb00afafafafafafafaf
  | 0, 12 => 0xccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc0000ffffffffcccc0000ffff0000cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0
  | 0, 13 => 0xe0c0e0c0e0c0e0c0ddddddddddddddddcfcfcfcfcfcfcfcfcfcfcfcf00000000cfcf0000cfcf0000cdcdcdcdcdcdcdcdccffccffccffccffccff00ffccff00ffccccffffccccffffccccffff00000000ccccccccffffffffcccccccccccccccccccccccccccccc00cccccccccccc8888cccccccccccc0000cccccccccc00cc00
  | 0, 14 => 0xeeccaa00eeccaa00eecc0000eecc0000eeaaeeaaeeaaeeaaee00ee00ee00ee00ee00ee00aa00aa00ee00aa00ee00aa00ecececececececececcceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaea0000eaea0000eac0eac0eac0eac0ea00ea00ea00ea00e0e0e0e0e0e0e0e0
  | 0, 15 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeeececececeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000eecceecceecceecceecceecceccceccceecceecccccccccceecceecc00000000eecccccceecccccc
  | 0, 16 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000fffffffff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000f000f00000000000
  | 0, 17 => 0xf3f3f0f0f3f3f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ffff0000fffff0f0ffff00000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0
  | 0, 18 => 0xfaf0faf0f8f0f8f0faf0faf0f0f0f0f0faf0faf000000000faf0f0f0faf0f0f0faf0aa00faf0aa00faaafaaafaaafaaafa00fa00fa00fa00fa00fa00aa00aa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f300000000
  | 0, 19 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafafafafafafa0000fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaa00fafaaa00fafa0000fafa0000faf0faf0faf0faf0
  | 0, 20 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff00aa00aa00aa00ff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefe00000000fefe0000fefe0000fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfccccc
  | 0, 21 => 0xff00ffff00000000ff00ff55ff00ff55ff00ff00ffffffffff00ff00ff55ff55ff00ff00ff00ff00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00
  | 0, 22 => 0xffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff00ff88ff00ff55ff55ff55ff55ff55ff55ff00ff00ff55ff00ff55ff00ff50ff50ff50ff50ff44ff44ff44ff44ff33ff33ff33ff33ff11ff11ff11ff11ff0fff0fff0fff0fff05ff05ff05ff05ff00ffffff00ffffff00ffff0000ffff
  | 0, 23 => 0xffccffccfcccfcccffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc000000000ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00
  | 0, 24 => 0xfffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0fff00000fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0f0f0fff0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffee00000000ffee0000ffee0000ffccffccffccffccffccffccffcc0000ffccffccff00ff00
  | 0, 25 => 0xffff0033ffff0033ffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffc00000000fffc0000fffc0000fffafffafffafffa
  | 0, 26 => 0xffffaa00ffff0000ffffa800ffffa800ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8800ffff8800ffff5555ffff5555ffff5555ffff0000ffff3333ffff3333ffff3333ffff0000ffff3030ffff3030ffff1111ffff1111ffff0f0fffff0f0fffff0505ffff0505ffff00ffffff00ff
  | 0, 27 => 0xffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffa000ffffaa00ffff8800
  | 0, 28 => 0xffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafaffff0000fffffafa00000000fffffaf0ffff0000fffff3f3ffff0000fffff0f0fffff0f0fffff0f0ffffa000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffff0000
  | 0, 29 => 0xffffffff00ff0000ffffffff00330033ffffffff000f000fffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff000000000ffffffccffffffccffffffccffff0000ffffffcc00000000ffffffc0ffff0000ffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00
  | 0, 30 => 0xffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000ffffffff88008800ffffffff55555555ffffffff55550000ffffffff33333333ffffffff33330000ffffffff30303030ffffffff11111111ffffffff0f0f0f0fffffffff0f0f0000ffffffff0c0c0c0cffffffff05050505ffffffff00ff00ff
  | 0, 31 => 0xfffffffff0000000ffffffffeeeeeeeeffffffffeeee0000ffffffffe0e0e0e0ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa800a800ffffffffa0a0a0a0
  | 0, 32 => 0xffffffffffff0000fffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffcc0000ffffffffffaaffaaffffffffffaa0000ffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffcfc0000fffffffffafafafafffffffffafa0000fffffffff0f0f0f0fffffffff0f00000fffffffff000f000
  | 0, 33 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | 1, 0 => 0xf80000001f19fffb000000001f01ff0087c0000018e7efff0000000018e1e0fcffc0000006dfdffff80000000619d0fb87c0000000c60fe7ffc000001f39ffff780000001f39f018ffc0000019e7ffff07c0000019e62f04ffc00000071fffffffc00000071e1f03ffc0000000ffffffffc0000000fe00ffffc000000001ffff
  | 1, 1 => 0x3e00001ff0087c0031fa001efff0000031c0001e0fcffc000dbe001dffff80000c3c001d0fb87c0001ba0000fe7780003e44001f01807c0033c20002f04ffc000e3e001ffffffc000e3e0001f03ffc0001fe001ffffffc0001fe00000ffffc00003e001ffffffc000001fffffff000000001ffe0000000000001fe1fffc
  | 1, 2 => 0x1c01c00e000fcffc1bc1be0de00fff8003003c01800fb87c18c1ba0c600e77800700440380018ffc1cfffe0e7ffffffc1cc1fe0e600ffffc1cc1c3fffffff07c1cc1c20e60004ffc03c03ffffffffffc03c03e01e0003ffc003ffffffffff000003fffffe0000ffc003ffe001ffff000003ffe0000000f80003e3c001fffb
  | 1, 3 => 0xffce30e3e7181f03ffce30e05fffffff780e30e04718100007c20c2021060f00ffc1ffffe0ffffff0001ffffe0000000ffc1ffffe0fff0ffffc1fc1fffffffffffc1fc1ffffff0ffffc1fc1fe0fe00ff87c1fc1fe0c600e70001fc1fe000000087c1fc1ba0fe00e70001fc001ffe00000001fc0000fe000087c1cc1fa0e600ff
  | 1, 4 => 0xffcffcffe7fe1fffffcffcffe7fe1f07ffce3fffe71fffff000e3fffe0000000ffce3ce3ffffffffffce3ce3e71e1f03000e3ce3e0000000000e3c001ffe0000000e3c00071e0000f80e30e3c7181f03000e00e007001f00ffcc3cc3e61e1f03f80c30c3c618100387c00c03a0060f03ffcffcffe7fe10ffffce33ffe719ffff
  | 1, 5 => 0x33cfffe0000000fff3cf3c3ffffffff833cf3c2619d0fb07f3cf3c39e62f040033cf3c200000000033cc0019e60000003203e01901ff000032032019002f0007f1cf1c38e62f040031c31c18e0200407c18c1820c60f04fffe7fe7ff3e3f03fff3ff3ff9fe20fffff243fff921fffffff243241fffffff0032432419202000
  | 1, 6 => 0xfffe73e45fffffff87fe73e440c60fe7783e73e45f39f018003e73e440000000003e73e01f39f000003e70001f380000783e33e05f19f018003e03e01f01f0000030431c1821e0fc003043041821e018780c30c04619d018fffffffffffe3f07f83df3dfdef830077ffffffc7ffe3f04fff3ff3ff9fe2ffffff3cffff9e7ffff
  | 1, 7 => 0x80324327992020e380000003800000e300000003800000000000000000000000000000000000000000000000000000e07ffffffc7fffff1c7fcdbcd866dfdf1cfffe7fe7ff3fff1b87f04f07b827ef1bfffffffffffff0fffffffffffffff0ff7ffffffc7ffff01cfffe73ffff39ffff003e73ffe0000000fffe73ffff39f0ff
  | 1, 8 => 0xf0087c00c03a0060f03000003e00001ff00000000001f01ff000000000000000f0000000000000000000000000000000000000000000000000000000000000000008001801b80c000e70000000000000000780fb0f847d810e40001801800c000e400018018000000000001800000c000000000000000000000
  | 1, 9 => 0x18c1ba0c000e480018c1ba00000e378018c1bbf39f01800018c1ba000000000018c1800c60fe480018c0380c60fe300018c0000c60f0000018c1800c600e480018c0380c600e3ffc18c001fffffff00018c001ffe000000018c0000c6000000018c00000000008001801b80c00fe70001801800c00fe48000000380000fe3
  | 1, 10 => 0xffcfbce3e7de1f03000e00e007001f00ffc1fc1fe0fe0fff87c1cc1fa0e60fff87c1cc1fa0e60fe7ffc18fffe0c7ffff00018fffe0000000ffc18c1fe0c60fffffc18c1bbfffffff87c18c1ba0c60fe700018c1ba0c60f0000018c1ba0c600e400018c1ba0c6000080018c1ba0000fe300018c1ba0000f0080018c1ba0c000e7
  | 1, 11 => 0x800c00c38601d0e3000c00c00601d000000c00c000000000000c000006000000800000038001c0fb07c20c202107cff80000031c0001e0fc0000000018e1e0fc000000000001c0f8000000000000000000000000000000000000000000000000000000000001c00087f3cf3fb9e62fe70032032019002f00ffcfbcfbe7de1fe7
  | 1, 12 => 0x800c30c3c001c0fb000c30c3c001c0f8800c30c3c00000e307cc30c3d9e62f04000c30c3c0000000000c30c00619d0f8000c30c00619d000800c30038619c0fb000c30000619c0f8800c3003861800e3ffcc30001fffffff000c30001ffe0000000c300006180000000c300000000000800c00c38601d0fb000c00c00601d0f8
  | 1, 13 => 0x1c0f8f83e73e7df39f0fbffce3ce3e71fdffb000e3ce3e0000000000e3c00071e0000f80e30e3c719d0fbffcdfcdfe6ffd0ffffcdfc1fe6fe00ffffcc33ffe619ffff000c33ffe0000000ffcc30c3dffffffff80c30c3c619d0fb000c30c3c619d000800c30c3c61800e3000c30c3c6180000000c30c3c601d000
  | 1, 14 => 0xc300006180f00000c30000618000087cd8cdba6c7dfe7000c00c00601df00000c00c000000f00000c000006000f00f80db0dbc6d9d0fff80c30c3c619d0fb87c18c1ba0c7cfff87c18c1ba0c60fe700018c1ba000000087c18c1ba0c60fe700018c0000c60000000000000001cff8000000000001cf000001801800c1c0fc
  | 1, 15 => 0x30000018000000ffcdbcdbe6dfdfff000dbcdbe6de0000f80dbcdbe6d9d0ff000dbcdbe0c1c0fcf80dbcdbe619d0fb87cdbcdbe0c60fe7000dbcdbe0000000f80dbcc3c6dfd0fb87cdbc1ba6de0fe7000dbc0006de0000f80c30c3c619dffbf80c30c3c619d0fbf80c30c3c619d0fb000c30c3c0000000f80c30c3c619d0fb
  | 1, 16 => 0x31c31c00c000e40031c31c000000000031c31c000000000031c30018e1e0f80031c30018e1e0000031c01818e1c0fc0031c00018e1c0f80031c01818e000e4fff1c0001fffffff0031c00018e000000031c000000000000031831818c1e0fc003003001801e0f80031831818c1e0e4003003001801e0000030030000000000
  | 1, 17 => 0x33cf1c19e7e0fc0033c33c19e1e0fcfff1ff1ff8ffe0ff07f1cf1c38e7e0fcfff1c3fff8e1fffffff1c3ffe001ffff0031c3ffe0000000fff1c31c1fffffff0031c31c18e1e0fc0031c31c18e1e0000031c31c18e000e40031c31c18e000000031c31c1801e0f80031c31c1801e0000031c31c00c1c0fc0031c31c0001c0f8
  | 1, 18 => 0x31c31c18e1e0fc0031c31c18e1e0fc0031c31c000000000031c31c18e1e0fc0031c00018e00f0087f18f1bb8c7efe7003003001801ef000030030000000f000030000018000f008031c31f98e1e0ff0031c31c18e1e0fc0031c31c18e1e0fc783ff3fc5ff9f0fc07f3cf3c39e7effc0033cf3c38e1e0fc0033cf3c20000000
  | 1, 19 => 0x3df0001ef80000003dc3dc1ee1f0fcf83c33c3de19f0fb003c03c01e01f00087f1cf1fb8e7efff0031cf1fb8e600008031cf1fb8e1e0ff0031cf1fb8e1e0fc87f1cf1fa0c60fe70031cf1fa00000000031cf1c18e7e0fc0031cf1c18e1e0fc87f1cc1bb8e60fe70031cc0018e60f000031cc0018e600000031c31c18e1effc
  | 1, 20 => 0x3e00c01f01d000003e00001f000f00003e000000000f00fffe00001fffffff003e00001f000000003e000000000000fffdffdffeffffff003dffdfe0000000003dfc001efe0000003c03c01e01ff00f83df3dfdef9f0ff003df3dfd8e1e0fcf83df3dfc619d0fb003df3dfc0000000003df31c1ef9e0fcf83df0c3def9d0fb
  | 1, 21 => 0x3e03ffe0000000783e03e45f01ff18fffe03e01fffffff783e03e01f39ff18003e03e01f01ff00003e03e01f000f00003e03e01f000000003e03e01801ef00003e03e01801e000003e03e00601df00003e03e00601d000003e03e000000f00003e03e000000000003e03001f01ef00003e03001f01e000003e00c01f01df00
  | 1, 22 => 0x87ff8c1bbfc60fe7003f8c001fc60000003f83f81fc1ffe4803e03e39f01ffe3003e03e01f01ff00783e73e45f39ff18003e73e45f01ff00003e73e01f39ff00003e43e41f21ff18783e33e05f19ff1807ffcffc3fe7ff04003e43e41f21ff00fffe3fe3ff1fff03783e33e05f19ff00fffe03ffff01fffffffe03ffe001ffff
  | 1, 23 => 0xf83e33e3de19f0fbf83e33e3c619d0fb003e33e3c0000000003e33e01f19ff00003e33e01f01ff00f83e30c3df19d0fb003e30001f180000003e03e01f01fff8003e03e01f01ff00003e03e000000000003e03e01f01ff0087ff8ffbbfc7ffe7003f8ffbbf01ff0087ff8ffba0c60fe7003f8ffba0000000003f8fe01fc7ff00
  | 1, 24 => 0x3fcfffa0000000003fcc001fe60000003fc3fc1fe1fffc003fc3fc1fe00000003fc3fc1f01ff00003fc3fc18e1e0fc003fc3fc00000000003fc3e01fe1ff00003fc31c1fe1e0fc003fc0001fe00000ffffbffbffdfffff003fbffbe0000000003fbc001fde0000f83e33e3df19fffb003e33e3df180000003e33e3df01ff00
  | 1, 25 => 0x7fffc1c3ffe0004fffffc001fffffff003ffc001ffe0000003ffc001f180000003ffc001f000000003ffc0018e60000003ffc0018e00000003ffc0006de0000003ffc0006180000003ffc0000c60000fffffc000001ffff003ffc0000000000f83ff3ffdff9ffff003ff3ffc0000000003ff0001ff8000087ffcfffbfe7ffff
  | 1, 26 => 0x3ffc001ffe0000003ffc001ffe0000003ffc181ffe00e4003ffc181ffe0000003ffc001ffe0000803ffc039ffe00e3003ffc001ffe0000783fffe45ffff018003fffe45ffe000007ffff3c3ffe2f04003fff3c3ffe0000003fff1c1ffe2004003fff241ffe2000fffffce3fffe1f03783ffce05ffe1000fffffc1ffffe00ff
  | 1, 27 => 0x3ffcdbe0000000f83ffcc3dfffd0fb003ffcc3dffe0000f83ffcc3c619d0fb003ffcc3c0000000003ffcc01fffd000003ffcc01ffe0000003ffc001fffc0f8003ffc001ffe000087fffc1bbffe0fe7003ffc1bbffe000087fffc1ba0c60fe7003ffc1ba0000000003ffc001ffe0f00003ffc001ffe0000003ffc001ffe0000
  | 1, 28 => 0x3fffe000000000f83fffdfdffff0ff87ffff1fbfffefff003fff1fbffe0000003fff1fa0000000003fff1c1ffe0000003fff3c3ffe0000003fff1c1fffe0fc003fff1c1ffe0000003fff1c1ffe0000003fff1c18e1e0fc003fff1c00000000003fff001fffe000003fff001ffe0000fffffcdbffffdfff003ffcdbfffe0000
  | 1, 29 => 0x3fffffe0fe000007ffffffe0e60004ffffffffe01e0003ffffffffe001ffff003fffffe0000000003ffffc1ffffffc003ffffc1ffe0000003ffffc00000000f83fffe3dffffffb003fffe3dffe0000003fffe3c0000000003fffe01ffe000087fffffbbfffffe7003fffe01fffff00003fffe01ffe0000003fffe01f01ff00
  | 1, 30 => 0x3fffffe0c00000003fffffe0000000803fffffe00000e3003fffffe0000000003fffffe0000000783fffffff39f018003fffffff38000007fffffff9e62f04003ffffff9e60000003ffffff8e02004003ffffff9202000ffffffffe71e1f03003fffffe71e0000f83fffffe6181003783fffffe7181000ffffffffe0fe00ff
  | 1, 31 => 0x3ffffff8000000ffffffffe6dfdfff003fffffe6de0000003fffffe0c1c0fcf83fffffe619d0fb003fffffe6180000003fffffe601d000003fffffe6000000003fffffe001c0f8003fffffe000000087ffffffe0c60fe7003fffffe0c60000003fffffe0000f00003fffffe0000000003fffffe0000000003fffffe0c000e4
  | 1, 32 => 0x3ffffffffe0000003fffffffe1fffc003fffffffe00000f83fffffff19fffb003fffffff18000087ffffffffc7ffe7003fffffffc60000003fffffff01ff00003fffffff000000f83ffffffef9f0ff003ffffffef8000087fffffff8e7efff003ffffff8e60000003ffffff8e1e0fc003ffffff8e00000003ffffff801e000
  | 1, 33 => 0x3fffffffffff00003fffffffffe0fcf83fffffffffd0fb87fffffffffe0fe7
  | 2, 0 => 0xbbc000001ffef76f8ac000001f84f725bbc000001ffef76fa08000001cf0e26cbbc000001ffef76fb9400000167ad16b9bc000000bce7767a8c000001430f32d20000000143080088ac000000984772502800000098426049bc00000030e77271b400000030e1503b9c00000007a736f31000000007a004a88c0000000007325
  | 2, 1 => 0x8cc003f120017b25ccc003fde0017bb5c080039cc00162b4ccc003fde0017bb5c84002cdc00151b18cc00179a0007ba540000284400100100480013020002a048cc0006120007b250c40006120001901c8c0000cc00073b54000000cc000009088c0000000007325bbc000001ffef76f330000001ffe844aaac000001ff4f76d
  | 2, 2 => 0x6000e00cc07000d87100f40ec07a00da7100f40ec07a00da1100940a804a00c26000600440300018ccc003fde0017bb54000000cc0000090bbc000001ffef76f0000000000000000bbc014021ffef76f11001402000a0002ffc003fdffffffff770003fdffff8cdaccc003fde0017bb5440003fde0010890ccc003fde0017bb5
  | 2, 3 => 0xc40006120001901bbc000001ffef76f00000000000000000602082021040c00fdc0f7ffe07b7bff4400f7ffe00108907100f68ec07b00dafbc0f40edffef7ff7100f40ed47a80da7100f40ec07a00da5100f40ec04a00d24000f40ec00000903100f40a807a00ca3300f4021ffe844a3100f402007a004a7100f40ec07a00da
  | 2, 4 => 0x7f46fc6fe37e1ddb1f461c63230e1d03dfc61fffe30f7fb744061fffe0010890bfc61c633ffeff6f1f461c63230e1d0304061c632000080033061c021ffe844a13061c02030e04021f461c63230e1d030e46086123041d011f461c63230e1d0319441443020a11031f461c63230e1d037100f40ec07a00daccc003fde0017bb5
  | 2, 5 => 0x44130bfde0010890bfd309303ffeff6fbd530930367ad96b0693093029842e04041309302000080002130800098404008ed30bf129857f250693093029842e040693093029842e0400910110088022040693093029842e041f461c63230e1d037100f40ec07a00daccc003fde0017bb5bbc000001ffef76f0000000000000000
  | 2, 6 => 0xfbe862845ffff77fdbe862844bcf7777602862845431801840286284400100102028628014318008202860001430800860286284543180180028028014018000e0a8639cd431e2bc602862845431801860286284543180181fd71d732b8e3f0719d515530a8a33070693093029842e047793fd3ee9fe2edeced30bfde9857fb5
  | 2, 7 => 0x9944944b824a51e39944944b824a51e30004944b8000008011049402024a0042884400410200512180008008804040e066bb6bb47db5ae1c66bb6bb47db5ae1c7f6e7ee7773f9d1b7f6e7ee7773f9d1b7128f68ed47b80da6028628cd43180986028628454318018ece863fdf431fbbd442863fde00108906028628cd4318098
  | 2, 8 => 0x9fd79d732bce7f679fd71d732b8e7f278ed70bf12b857f258ed709713f84ff258ed709712b847f258497097128806a248c570971220059210417097120000800021708000b84040099d5955b8aca73e788d501510a8073258091811888c062e48091811888c062e400118118800000800011800008c000408091011008806224
  | 2, 9 => 0x84979d7ba8c06ae49d579d7ba24a59e324179d7bb430888804179d7ba00008809fd79d7babce7fe79fd79d7babce7fe79fd79d732bce7f6793979d1a8bce66e69b579c4b8bce55e3bbd79c021ffef76f33179c021ffe844a13179c020bce044200179c02000000009fd79d7babce7fe78ed78979abc47fe59fd79d7babce7fe7
  | 2, 10 => 0x1f579c632bce1d438ed709712b847f25ffd7fd7febfe7fffffd7fd7febfe7fff9fd79d7babce7fe7dfd79fffebcf7ff744179fffe0010890dfd79d7febce7ff7bfd79d7bbffeffef9fd79d7babce7fe79fd79d7babce7fe797979d7babce6ee617179d7babce0cc29fd79d7babce7fe78ed79d7bab847fa59dd79d7baaca7be7
  | 2, 11 => 0x996c96cb964bd1e3886c02c11601d121002c02c100010000002c000016008000f96cf6cfd67bd1fbe62aeaacf575ccf8e0a8e39cd471e2fce0a8e28cdcf1e2fce028e28cd471c0f86028e28cd47180d84028e28cc00100902028e00014708048802802801401c0209fd79d7babce7fe78ed709712b847f259fd79d7babce7fe7
  | 2, 12 => 0xf96cf6cfd67bd1fbe02cf6cfd471c0f8d96cf6cfc24b51f342acf6cfc9852694402cf6cfc0010090f96cf6cfd67bd1fbb96cf6c3167bd16bf96cf6cfd67bd1fbf12cf68ed67bc0fab96cf44b967ad1ebbbecf4021ffef76f332cf4021ffe844a312cf402167a804a002cf40200000000f96cf6cfd67bd1fbe86ce2cdd671d1f9
  | 2, 13 => 0xe0b9e39cdcf1e2fcf96cf6cfd67bd1fbff6efeeff77fddfb442efeefe0010890332efc02177e844af96cf6cfd67bd1fbf96cf6cfd67bd1fb712cf40ed67a80dafdecf7fff67bfbff442cf7ffe0010890fbecf6cfdffff7fff96cf6cfd67bd1fbf96cf6cfd67bd1fbf96cf6cfd67bd1fb712cf6cfd67b80dac86cf6cfd601d1b1
  | 2, 14 => 0xbffffd733ffeff6f333ffc021ffe844a9fff9ffbbfcfffe78eff0bf13f85ff258eff0bf12b857f258eff09713f84ff25f9fdf7dfdefbf3fff9fdf7dfdefbf3ffffffffffffffffffdfffffffebcf7ff7443fffffe0010890bffffd7bbffeffef333ffc021ffe844aeeffebfdfff5fffd8eff0bf13f85ff25e0b9e39cdcf1e2fc
  | 2, 15 => 0x3900001c808000ffffffffffffffff773fffffffff8cdafdfffffffefbfbffe4bffffffcf1eafcfd7ffffff67bd9fbdfffffffebcf7ff7443fffffe0010890fb7ffecfdfffd5fbbffffd7bbffeffef333ffc021ffe844afffffffffffffffffdfffffffefbfbfffd7ffffff67bd9fb443fffffe0010890fb7ffecfdfffd5fb
  | 2, 16 => 0xc0b9e39cc8c162f4c0b9e39cc88162b44039e39cc0010090e0b9e39cdcf1e2fca0b9e3901cf1e26ce0b9e39cdcf1e2fce039e28cdcf1c0f8a0b9e1189cf0e2ecbbf9e0001ffef76f2039e0001cf080480039e00000000000e0b9e39cdcf1e2fce0b9e39cdcf1e2fc80b983989cc1e2e480b903901c81e2240039039000010000
  | 2, 17 => 0xe2bbeb9cddf5e6fce0b9e39cdcf1e2fcf1b9f79edcfbe2fee0b9e39cdcf1e2fcecf9e3fdfcf1fbfdccf9e3fde0017bb54439e3fde0010890fbf9e39cdffff7ffe0b9e39cdcf1e2fce0b9e39cdcf1e2fce0b9e39cdcf1e2fc6039e39cdcf180d8e0b9e39cdcf1e2fcc0b9e39cdc81e2b4e0b9e39cdcf1e2fce039e39cd471c0f8
  | 2, 18 => 0xecffebfdfef1fbfde4bfebfdfcf1eafc443febfde0010890e2bfeb9cdff5e6fcaeffe9713ff4ff6d9fff9ffbbfcfffe78eff0bf13f85ff258eff0bf12b857f258eff09713f84ff25f9fdf7dfdefbf3fff1bdf79edefbe2fee8fde3dddef1f3fde0b9e39cdcf1e2fce6bbebbcfdf5eefce4bbebbcfcf1eafc443bebbce0010890
  | 2, 19 => 0x313df4021efa804ae8fde3dddef1f3fdf9fdf7dfdefbf3ff88fd03d11e81f325ffffffffffffffff773fffffffff8cdafdfffffffefbfbffe4bffffffcf1eafcdfffffffebcf7ff7443fffffe0010890f3bfff9edfffe6fee0bfff9edcf1e2fcbffffd7bbffeffefbffffd733ffeff6f333ffc021ffe844aeeffebfdfff5fffd
  | 2, 20 => 0x8a7f0ac11f85d5218eff09713f84ff258eff09712b847f25bbff08001ffef76f023f08001f848400003f080000000000ffffffffffffffff443fffffe0010890333ffc021ffe844a8eff0bf13f85ff25f9fdf7dfdefbf3ffe0bdf7dfdcf1e2fcf97df7dfd67bd1fb403df7dfc0010090f1bdf79edefbe2fef97df6cfdefbd1fb
  | 2, 21 => 0x443f0bfde0010890ceff0bf57f85ff35bfff0bf13fffff6faeff0bf13fb5ff2d8eff0bf13f85ff258eff0bf13f85ff25063f0bf13f858c008eff0bf13f85ff2584bf0bf13c81ea248eff0bf13f85ff258c7f0bf13601d9218eff0bf12b857f25043f0bf1200108008eff0bf13f85ff2582bf0b901f85e6248eff0bf13f85ff25
  | 2, 22 => 0x9fff9d7bbfceffe7133f9c021fce84428eff8bf9bfc5ffe59fff9ffbbfcfffe79fff9ff33fcfff67eeff6bf57fb5ff3dceff6bf57f85ff35aeff6bf13fb5ff2deeff6bf57fb5ff3deeff6bf57fb5ff3d8eff0bf13f85ff258eff0bf13f85ff259fff1ff33f8fff278eff0bf13f85ff25ceff0bfdff85ffb5ccff0bfde0017bb5
  | 2, 23 => 0xfdfffffffefbfbfffd7ffffff67bd9fb443fffffe0010890bffffff33fffff6f8efffff33f85ff25fb7ffecfdfffd5fb333ffc021ffe844aeeffebfdfff5fffdceffebfdff85ffb5443febfde0010890aeffebf13ff5ff6d9fff9ffbbfcfffe78eff9ffbbf85ffa59fff9ffbabcf7fe7043f9ffba00108809fff9ff33fcfff67
  | 2, 24 => 0x443fffffe0010890333ffc021ffe844aeeffebfdfff5fffd663febfdfff58cd8ceffebfdff85ffb5e4bfebfdfcf1eafc443febfde0010890aeffebf13ff5ff6de2bfeb9cdff5e6fc223fe8001ff48448ffffffffffffffff443fffffe0010890333ffc021ffe844affffffffffffffff773fffffffff8cdaceffffffff85ffb5
  | 2, 25 => 0x333ffc021ffe844abbfffc021ffef76f333ffc021ffe844a333ffc021ffe844a023ffc021f848400333ffc021ffe844a203ffc021cf08048333ffc021ffe844a313ffc02167a804a133ffc020bce044288fffc0200007325003ffc0200000000ffffffffffffffff443fffffe0010890333ffc021ffe844affffffffffffffff
  | 2, 26 => 0x373ffd733ffe8c4abbfffd531ffef76fb3bffd1a9ffee6ee333ffd1a9ffe84cab3bffd121ffee66ebb7ffc4b9ffed5ebbb7ffc431ffed56b733ffe865fff845a733ffe865fff845a37bffd323ffeae4e373ffd323ffe8c4a33bffd121ffea64e333ffc021ffe844a3f7ffc633ffe9d4b333ffc021ffe844a733ffc0edffe84da
  | 2, 27 => 0x443fffffe0010890fb7ffecfdfffd5fb733ffecfdfff84daf97ffecfd67bd1fb403ffecfc0010090bb7ffec31fffd56b333ffec31fff844af33ffe8edfffc4fa733ffe8edfff84dabffffd7bbffeffef373ffd7bbffe8cca9ffffd7babce7fe7043ffd7ba0000880bffffd733ffeff6fb7bffd733ffeee6ebf7ffd733ffedd6b
  | 2, 28 => 0x43ffff320010800fbffffdfdffff7ffffffffffffffffff773fffffffff8cda443fffffe0010890773fffffffff8cda773fffbeffff8cdaf3bfff9edfffe6fef3bfff9edfffe6fe733fff9edfff84dae0bfff9edcf1e2fc403fff9ec0010090b3bfff921fffe66e333fff921fff844affffffffffffffff773fffffffff8cda
  | 2, 29 => 0x753fffffe07b08da443fffffe0010890553fffffe00b0892ccffffffe0017bb5443fffffe0010890ffffffffffffffff773fffffffff8cda443fffffe0010890ffffffffffffffff773fffffffff8cda443fffffe0010890773fffffffff8cdabffffffbbfffffefbffffff33fffff6f373ffff33fff8c4a8efffff33f85ff25
  | 2, 30 => 0x443fffffe8c108d0c4bfffffe8816ab4dd7fffffe24b59f3553fffffe24b08d2cc7fffffe20159b1643ffffff4318898643ffffff431889846bfffffe9852e94463fffffe9850c9044bfffffe8812a94443fffffe00108905f7fffffe30f1d93573fffffe30f0c925d7fffffe20b1993443fffffe0010890753fffffe07b08da
  | 2, 31 => 0x443ffffffc818890ffffffffffffffff773fffffffff8cdae4bffffffcf1eafcfd7ffffff67bd9fb753ffffff67b88dacc7ffffff601d9b1443ffffff6018890e43ffffff471c8f8643ffffff47188d8dfffffffebcf7ff7573fffffebcf0cd2ceffffffeb857fb5463fffffeb850c90ccffffffea817bb5c4bfffffe8c16af4
  | 2, 32 => 0x773fffffffff8cdaeefffffffff5fffd663ffffffff58cd8ffffffffffffffff773fffffffff8cdadfffffffffcffff7573fffffffcf8cd2ceffffffff85ffb5463fffffff858c90fdfffffffefbfbff753ffffffefb88daffffffffffffffff773fffffffff8cdae4bffffffcf1eafc643ffffffcf188d8c4bffffffc81eab4
  | 2, 33 => 0xfffffffffffffffff7bfffffffffeefeff7fffffffffddfbffffffffffffffff
  | _, _ => 0

def stateBlock : Nat → Nat → Nat
  | 4, 0 => 0x83cd422c3f400000001db4d4ef3508b500000001db674e222c86500000002034c9173508b5000000000082d173508f400000001db6755b38886500000001db6b9173d0a65000000000083d35350754000000000083dc82ec8b4000000000076d353bcd4400000000004d4d422c004000000000045cd423c00400000000007213a3508b4000000000080d353508b4000000020f4c9173508b5000000020f45cef3508f5
  | 4, 1 => 0x1db6bd172ec8b500000001db6f9173bc8f5000000020f6c9172ec8b5000000000083d17350744000000019d450d42908b500000001db675263888b50000000000805353508b4000000000083cd423c4a4000000000083d253508b400000001db6753c2dc90500000001db721b22ec8b5000000000083d353508b4000000000083d3522c5c4000000000083d173508f4000000000083d1723c5c400000001db4d5323508b5
  | 4, 2 => 0x1db4d52b3508b500000000007e9353508b400000000006051735099400000001db721323508b5
  | 5, 0 => 0x76d9d56d17350a660000083d9d45cd42908b60000083dc856cd42d8a66000000020f3509422c4a500000001db6c9173c0a650000076d9d56d45388a66000000020f5f0d42984a5000000020145cd42508b50000076db245cd42608b6000000019d56d17330a650000076dc84acd42988b6000000020f675353508b5000000020f56d353506d5000000020f45cd42648b500000001d160117350a6500000001db6c9353508b5
  | 5, 1 => 0x1d456d17350a6500000001d963501350a65000008099d438d42988b60000076daf4ed173508b6000000020f56cd42644a5000000020f565173509950000076d9d56d262dc8b600000001db4d4d430c8b50000083d5b45cd42dc9960000083db24ed173508b6000000019556d17350a650000076d9d514e22988b60000076d9d45cd42808b6000000019d4e9173508b5000000020f7215b2eca65000008099d450d42988b6
  | 5, 2 => 0x76d9d56d452dc906000008499d56cd42d8a66000007cddb675172ec8b6000000020f56d17328a6500000001d956d173506d50000076d2b45cd42508b600000001db67535350755000000020f56d34350a6500000809b756cd42dca6600000001db4c5173508b500000001fa45cd42508b500000002034c5173508b500000001db4c51722c5c500000001db674bb22c835000000019d56d173509d500000001db7219d2ec8b5
  | 5, 3 => 0x1db5e5173508f50000076d9d45cf429885600000001db6f9173bca65000007c59d45cd42988b600000001db674e022c7e50000076d9d4e5173508b600000001fa675173508f5000000020f56cd42983f5000007515b45cd42dca6600000001db4d5313508b5000000020f56d173509b50000076d9d4bcd42988b600000001db45cd422c405000000013145cd422c1250000083d5b45cc92dca6600000001db6755b45c7f5
  | 5, 4 => 0x1db6751723c5c500000001173509422c005000000020f45cd42988f5000000017c45cd4298005000000019d56d172985d5000000020f56d35350a65000000020f76d353508b5000000020f5b9173508b5000000020f4d4d4298365000000020f4d5173508b5000000020f56d352985c500000001db674d422c3f5000000020f76d173508f500000001db4c4d422c4a500000809c645cd42988b6000000020f675172ec8b5
  | 5, 5 => 0x1db4d5063508b500000001db675353508b5000000019d4d9172ec8b500000809db674b722c7e60000083dc8450d42988b6000007cd9d45cd42788b600000001db6753522c5c5000007edc645cd42988b600000001db5e5173509950000076d9d5fd5b2dca6600000001db675173508f500000001db675173048b5000000020f56d25350a650000076d9d56d173887e6000000020f4d4d42988b500000001c656d38350a65
  | 5, 6 => 0x20f5f1173506d500000001db6a5173d0a6500000001db675172ec75500000001db45cef35094500000001d260517350a6500000001db675253508b50000076d9d56d173d0866000000019d45cd423c1250000076d9d45cd42908b60000076dc856cd42d8a66000000020f74917350905000000015b45cd426400500000001db6f91730c8f50000076d9d45ce222c7e600000002075f117350a65000000020f5f1173508f5
  | 5, 7 => 0x20f52d1735099500000001d956d17350a650000076d9d6093c2dca6600000001db721313508b5000006755b450d4298a4600000001d945cd429836500000001d956d172985c500000001f4675353508b500000001db675032f89050000076d9d45cf422c8660000076dbe56d173bca660000076d9d4f1173d0a66000000019d4d4d422c125000000020156d35350a65000000020f45cef350a65000000015b45cd4298135
  | 5, 8 => 0x1db674df22c7e500000001ca45cd42988b500000001c956d172985c500000001db45cd423c225000008499d450d42988b600000001d945cd42988b5000000020f5c1173508b5000000020f7213b3508b500000001db674b722c86500000001db6755b298635000000019d56d173506e500000001ca56d17350a6500000001db674d423c4a500000001db4c5172ec8b50000076dbe45cef2988b6000000020f45cd422c725
  | 5, 9 => 0x1db639173508b50000076d9d4f117350906000000000083d353508b40000076d324c5173508b6000008099d56cd42d8a6600000001fa56d35350a65000000000083d173508f4000000020f45cd430c8f500000001db674ec3807e50000076db2675172ec8b600000001db4d4d422c22500000001c956d17350a650000076db145cd42988b6000000020f45cd425075500000001db67517350745000000020f56d3b350985
  | 5, 10 => 0x20f5ad17350a650000083d173bcd42988b600000001db675172ec8b500000809c656cd42dca660000076d173bcd42508b60000076dae45cd42988b6000000020f4c5173508b500000001db6755b350765000000020f60917350995000000020f56d173507050000083d5b45cef350a6600000001d956cd42984a5000000020b5f117350a65000000020f5ed17350a65000000020f45cd42608b500000001db675292ec835
  | 5, 11 => 0x20f45c9422c5c500000001364c5173508b5000000020f60917324a650000076db245cd425c8b6000000020f5f1172985c50000076d9d4c9173508b60000076d9d45cef3508f6000000020f539173509450000076d9d499173d08b6000000019d45cbb22c12500000001db6751722c625000000020f45cd422c7c500000001c856d3a350a650000076dc745cd42988b60000076d9d56cb722c866000000020356d35350a65
  | 5, 12 => 0x76d9d45cf32988b600000001db4c5173507550000076dc86c93b3508b600000001db674bb22c4a50000076d9d56d452e8a6600000001db6755b2e8a6500000001db675262dc8b5000000020f56d353508b5000000020f45cd42508b5000000015b45cd4298235000000020f45cd4298295000000020f5f117350a65000000015b4d4d429800500000001db45ce33508b50000076dc8450d42988b6000000020f56d173508f5
  | 5, 13 => 0x20f675173508f50000076db045cd42988b600000001db6755b35084500000001db6755b45c785000000020f4d4d42508b5000000020f56d17350995000000020f45cd426436500000001db45cbb22c2250000076d9d45cbb22c886000000020f56d172645c50000083db245cd422c7e6
  | 6, 0 => 0x76d9d56d17350a26000006755b45cd4298026001db6757e56d172dca670000083d9d56d172eca660000076dc656d173506d6000006755b45cd42980660000076d5b51d17350a660000076d9d45cd422c2c6002016755b45cd42988b70000076d9d350ae2984a60000076d9d45cd42982e60000083d9956d17350a660000083d5b45cd42981a60000076d173508b1f82260000076dd25e517350a66001db6755b45cc92dca67
  | 6, 1 => 0x6755b45cd429c0960000076d9d45ce82988b6000005e55b45cd42981260000076d9d380d42988b60020276d9d45cec350a67000008095b434d42982260000076d9d45cd4298336001fc76d9d56ce0350a670000076d9d56d173509b60000076d5b4c4d42984a6000008219d54d172985c6000006755b4ed363508360000076d9d45ca61703660000076d5b40cd4298226000008099d56d14350a66000006755b45cd42983e6
  | 6, 2 => 0x8219d54d17350a66000008219d45cd42983860000076d9d45cd4298366000006755b481172985c60000076d9d45ceb350a66001db56d173b8d42988b70000076d5b3506d1282260000076d9d539172985c6000008099d56cd42984b6001db6755b515173d0a670000076d9d56cd42983f60000083dba56d17350a660000076d9d56d172985c60000076d17350a61d42260000076d9d56d17350a860000076d9d56d0a350a66
  | 6, 3 => 0x83ddb56d35350a660000083d6e56d17350a660000076d9d56d17350a66000006753b45cd422c126000006755b380d42981260000076dbe56d172986060000076d9d599173506d60000083db656d17350946000007495b45cd42980060000076d9d56d13350a660000076d9d45cfe3b07e60000080d9d56d17350a660000076d9d56d17320a660000076d9d45cf42f8a660000083d5b4d517350a660000076d9d4a5172eca66
  | 6, 4 => 0x76d9d45cec3506d60000076d9d5d11722c5c60000076dc856d063506d60000076d9d56d22298566001db6758256d452dca670000083d9d56917350a660000076d9d56d173507360000076d9d551172985c60000076d9d5b1173508b60000076d9d45cd422c3d60020f76dc845cd42988b7000006755b48117350a660000083d9d45cd42982c6000007e99d56cd42984a60000077d9d45cd42983660000076d9d53917350a66
  | 6, 5 => 0x675172985c0d81260000083d7c56d17350a660000076d9d56d172ec6d60000076d9d55117350a66000006755b45cd42985f60020267517350cb2988b7001db56d173d4d42988b70000076d9d514b72983660000056d17350a62500060000076d9d56d173506b60000076d9d48d173508b60000076dbe45cc3298366001db6755b499173508b7001db6754545cf42988b70000076d9d45ca622c5c60000077d9d56d17350a66
  | 6, 6 => 0x6755b4b517350a66000006758956cd42984a6000006755b45ca6170126000006755b45ca6170006000006755b45cd41b4216000008419d56d17350a36000007e95b45cd42982260000076d5b45cd42985260000083d5b45cd42508b60000076d9d45cd42988b60000076d9d56d452dca660000083d9656d17350a660000076d7956d17350906000007ed9d56d17344a660000076dbe56d1730ca660000076d9d5d1173508b6
  | 6, 7 => 0x76d7c52d17350a66000006755b45cfa32ca660020276d9d56cd42dca670000076d9d4d5173508b60000076d9d55917350a66000007859d56d17350a66001db56d3145cd42988b70000076d9d56d352985c6000007cd9d54d17350a660000076d9d45cd42983960000076d9d56d17304a660000083d5b45cd42981660000076d7956cd42984a60000067517350a60d81260000067517350a60d8006001db67517350a627c8b7
  | 6, 8 => 0x76d9d5b9173508b60020276d9d56cb72987e70000076d9d45cd41b42c60000076dbe45cc32988b60000076dd256517350a66000006755345cd4298016000006755b45cd42982860000076d9d53517350a66000006754e45cd4298126000007d19d56d172985c6000006755b45cd42981260000076d9d4d4d4298366000006755b45cd4298006000007bd9d56d17350a660000081dd256d17350a66000006758456d17350a66
  | 6, 9 => 0x76d9d5a9173508b60000076d9d56d1734ca660000083d9445cd42983660000083dd252d17350a66000006755b45cdc350a6600000675172988b17012600000805c856d06350a660000076d9d4ecd422c4a60000076d5b4d506350a660000076d9d56d35350a660000076d9d57117350a660000083d9456d172985c6001db6755b45ce2350a670000076d9d514b72988b6000006755b4d9172eca66000007d19d45cd4298366
  | 6, 10 => 0x809c656d0d350a66001db6755b45ce73508b7001fa6755b45cd42988b70000076d5b45cd42982a6000006755445cd42981260000076d9d45cd428c8b60000076d9d45cd42988f60000076d5b4ed313508360000076d9d45cec3507e6000007a59d56d17350a66000007b19d56d17350a66000006752d45cd42988b6000007658956d17350a66000006255b45cd4298226000007d19d56d17350a66000006757656d17350a66
  | 6, 11 => 0x83d9d56d17348a660000083d9d609172f8a660000076db256d17350946000006799d56d173506d60000076d9d56d24350a660000067517350a622c1260000067517350a622c006000006755b45cfe3e07e60000076db656d17350726000006755b514b7298126000006f95b45cc3298126000006757445cd422c1260000083d9456d17350a660020276d9d350b72988b70000076d9d56d1c350a660000076d5b45cf730ca66
  | 6, 12 => 0x76d3b45cd422c226001db6753b45cd422c8870000076d5b380d429822600000001db4c5173508b5001db6755b45cd4298a470000076d9d45cd42403660000076d9d45cea350a660000076d9d4d4d42988b6000006755b52117350a660000083db256d17350a66000007759d56d17350a660000081d9d56d172985c60000076d9d2985c128366001db67517388d42988b70000056d17350a92982260000076d9d56d172405c6
  | 6, 13 => 0x1ee76d9d45cd42988b70000076d9d56cd42bca660000083d9d5a917350a66001db6755b515173509070000076d9d56d173509060000076d5b45cd42981c60000076d9d56ca61704a6000006755b45cd42984c6000006755b45cf83506d6000007d19d45cd42988b60000076d9d609172986160000076d9d56d25350a66002086755345cd42dca670000081d9d45cd42983660000083d9d63501350a660000083dd256d173506d6
  | 6, 14 => 0x76d9d56cd42984a60000076db252d17350a660000083d9d5f117350a660000076db245cd42508b6000006755b4d4d42981260000076d5b418d42981660000076d9d490d42988b60000076d9d45cd42f8906002026755b434d4338a670000083d9445cd42988b60000081d9d56d17350a66000008219d54cd42984a6000007195b54d17350a660000076d9d350a61283660000076d9d45cd42ec8b60000076daf56d17350a66
  | 6, 15 => 0x7455b45cd432ca660000083dd256d173509960000076d9d4c101350a660000076d9d4a117350a660000076d9d45ce1350a660000076d9d5f1173508f60000078d9d56d17350a660000083d9d45cd42508b60000083db245cd42988b60000083d9d4a517350a660000076dd252d173506d60000076d172985c0d82260000083d5b45cd42506d60000076d9d538d42984a60000076d9d45cd42fc8b60000076d173d4ec350a66
  | 6, 16 => 0x1db7215b45cd4344a670000076d17350a60d82260000083d9d56d171b45c60000076d9d56d17368a660021283d9d56cd42dca670000076d9d641173508b6001db6755b380d42988b70000083d9d56d173f87e60000076daf45cd42988b60000076d9d45cd42408b60000076d9d56cd42e0a66001db6755b4f0d42dca670000076d9d45cd8350a66000007d19d56d35350a660000076d5b45ca61702260000076d9d2988b1704a6
  | 6, 17 => 0x76d9d350a622c4a60000083d5b45cd42986060000076dbe56cc32984a60000076dc856d31350a660000076d9d5d0d422c4a60000083d9d45cd41b43660000076d9d56d173509a60000076d9d5a9171b45c60000076d9d550d42984a60000076d9d609172f86d60021276d9d45cd42988b700000675825f5172f8a660000076dd267517350906000008215345cd42982260000081d9d45cd42988b6001db6755b45ce82988b7
  | 6, 18 => 0x1f376d9d45cd422c7e70000076d5b4c5172eca660000083d5b45cc32985c60000076d9d5a9173506d6000006755b45cd42401260000076d9d5a1173506d60000083d9d56d17350a56000006755b2985c1281260000083d9d56d173506d60000083d5b45cd42987260000076dd252d173509960000076d9d635013506d60000076d4e45cd42982260020f8099d45cd42988b70000076dd956d17350a660000076d5b45cd4298226
  | 6, 19 => 0x76d5b45cd42981760000076d9d56cb72988660000076d8356d17350a660000076d5445cd4298226000006755b350a6128126000006755b350a61280060000076d9d45cef350a660000076d9d5f1173506d60000072d9d56d17350a660000076d9d4c0d4298806000006757e56d1732ca660000076d5b45cd42981e60000083d17350c3298366000006755b53117350a660000076d172988b17022600000674d42984a0d8126
  | 6, 20 => 0x83d9d45cd422c6d60000076da756d17350a66000006755b45cd42980f60000056d173506d088216001db6755b514b72983c70000076d9d56cb72983c60000076d9d5c9173508b60000083d7056d17350a660000083dc856d3b350a660000076d17350a622c2260000076d5b514b72982260019d5d95b45cd42dca6700000809c656d17350a660000076d9d4a5173506d60000076d7445cd422c2260000083d5b45cd430ca66
  | 6, 21 => 0x76d17350c32508b6000006755b45ce5350a660000083d9456cd42984a60000076d9d56d17398d460000083dd260917350a66000006755b45ccb2980560000045cd4298360881260000076d9d45cd425c8b6000006755b45d07350a66000007d19d56cd42984a6000006755b350b8298126000006755b370d42984a60000083d9d56d173509960000076d9d56ce73508360000076d9d56cdf350a660000056d172985c088126
  | 6, 22 => 0x7799d56d17350a660000076d9d56d173509260000076d9d56d04350a66000006757d56d173506d60000076d9d4ecd420c3660000083dc845cd42983660000083d17350c32988b6000007d99d56d17350a660000076d9d56cd42e4a660000056d17350a60881260000076d9d56d3b20c5c600000674d42988b1281260000056d17350a60880060000083dc856d172985c60000076d5b45cd42501960000076d9d45cd42a88b6
  | 6, 23 => 0x83dc856d17350a66000007d59d56d173506f6000006755b45cd42985160000076d5b4cd173509460000076d9d37cd42988b6001db6755b45cd42dc90700000675364a517350a660000076d5b4d4d42982260000083da856d173506d60000076d9d45cd422c726000006756a45cd41b41260000076d9d52d173509960000076da556d172985c60000076d9d45cd422c656000007319d56d17350a660000056d173e0f5350a66
  | 6, 24 => 0x76d9c56d17350a660000081d9d56cd42984a60000076d9d45cd42984160000076da556d17350a660020076d9d56cd42dca67000006758c56d17350a660000076d9d49d17350a66000007ed9d56d1732c6d60000076d9d56cd42404a60000083d9b56d17350a66001db6755b514b72988b7000006755b45cd6350a66000007d15b45cd4298226001db6f95b45cc32988b70000076d9d56d3b350836001f076d9d56cd42dca67
  | 6, 25 => 0x20f56d35350a65000007d59d56d172705c6000006755b4d9173506d60000076d9d45cd42983060000078d9d56cd42984a6001db6755745cd42988b70000076dc645cd42983660000076d9d5c1173508b60000076d9d3b0e0350a660000076dc86753b3508b60000082d7956d17350a66000007999d56d172985c60000076d9d56d173508e60000076d5b45cd42982060000076dc656d172985c60000045cd42988b088126
  | 6, 26 => 0x76d5b45cd42402260000076d9d56d212985c60020676d9d56cd42dca67000007999d56d17350a660000076d5b2985c1282260000076d9d4ed172ec8b6000007d59d45cd42703660000076dc656d17350a660000076d8e56d17350a660000076d9d45cd42988d60000076d9d4ecd422c8360000083d9d45cd422c7e60000083dc845cd42988b6000007658d56d17350a66001db6755b448d42dca670000076d9d609032f8a66
  | 6, 27 => 0x76d9d45cd42507560000083dc856d14350a66000007d59d56d173509c60000083d5b4fd17350a660000083dd156d17350a660000083d9d56d03350a660000081d5b45cd4298226001db6755b45cb72984370000076cd42984a0d82260020f67517450d42988b70000076d5b4c5173508b60000083d5b45cd4298216000007edc656d17350a66000006755b45cf93509c6001db6757f56d17350a670000076d9d56d3b350986
  | 6, 28 => 0x7899d56d17350a66001db6755b45cfb350a670000076d9d56d452986460000076d9d56d3b350776000006755b4ecd420c126001db6752e45cd42988b70000076d9d56d21350a660000083d9d45cd42987560020276d9d45cd422c7e70000076d5b350a6128226001db6755b45cd42ec8b70000076d9d404d42982560000076d9f56d17350a66000008059d56d173506d60000083d5b45cd42989860000083d5b45cf5350a66
  | 6, 29 => 0x2026755b45cd4344a670000076d5b45cf6350946000007d59d551173509c60000083d9d56d15350a6600000001db675173508f50000076dc645cd42988b60000076d9d4cd173508b60000076dc8418d42983660000076d9d5a8d41b44a60000076d9d59917350a660000076d9d56cd420c3d60000076d9d45cd430c8f6001db6755b490d42988b70000076d9d45cec2985c60000076dc856d062985c60000083d9d56cd41b44a6
  | 6, 30 => 0x76d9d56d3d2dca660000076d9d56d1733ca66001f376d9d4ed173508b70000076d9d56d17350ab60000083d5b350c32984a60000076d9d45cbb298366000007d59d45cd42708b60000076d9d45cec350a660000083d5b4c517350a660000083dc356d17350a660020276d9d4c0d42988b70000076dc856d06350a66000006758b54d17350a66001db6755b45cd42d8a670000076d9d56d16350a660000076d9d45cd4298536
  | 6, 31 => 0x76d9d59117350a66000006755b45cf1350a66001db6f9b245cd42988b70000076d6a45cd41b42260000076db245cd4298876002027cd9d45cd42988b70000067517350a60d82160000076d9d56d172eca660000083d5b45cd41b42260000083d9e56d17350a66000007195b45cd429812600000001db675353508b50000076d9d56d173786560000076d5b45cfe3d47e6000006755b45ca61702160000076cd42988b128226
  | 6, 32 => 0x76dc8418d42988b60000056cd42984a0881260000076db645cd4250366000007b99d56d17350a660000076d9d4dd173508b60000076d5b45cf53506d6000006755b45cd4298216000008099d56d0d3506d60000076dd156d173506d60000076d9d56cd42985460000076d9d56d033506d60000076db656d172505c60000076d9d56d173506960000082d9d56d17350a66000006757d56d03350a660000076d314a517350a66
  | 6, 33 => 0x7e99d5f117350a660000083dc856cd42984a60000076d9d45cbb2988b6000006755b45cd4314a660000076d9d45cd42985960000076db653917350946001db6755b45cef350a670000076db656d1735094600000805c856d17350a66000006755b3e0e0350a66001db6753845cd42988b70000076d9d5ed17350a660000076d9d45cd41d46d60000076d9a56d17350a660000076d9d45ca61702c60000076d9d45cd42608b6
  | 6, 34 => 0x76d825e5172f8a660000083dc556d17350a660000076d5b4c5173506d60000076d9d56d1729862600000675173b0d4298126000007215b418d42981260000076d9d56917350a660000083d5b45cd42987c600000675173c4d42988b6001db6758a45cd42988b70000076d9d45cb12985c60000076d5b45cd4310a660000076d9d45cd42982c60000076d9d609173509960000076d9d56d173507060020f76dc856cd42dca67
  | 6, 35 => 0x2026755b350cb2dca67000006799d45cd42983660000076d9d56cd42384a60000083d5b45cd42981460000076d9d45cd42983560000076d5b350b9298226001db6755b45cd425c8b70000076d17350aa22c226000007b99d45cd42988b6000008359d56d17350a66000007ed9d56d172985e60000076d9d4c5173508b60000076d9d5e101350a66000006799d56d172985c60000067517350a622c2160000076d9d54117350a66
  | 6, 36 => 0x79d9d56d172985c600000821d156d17350a660000083dd256d172985c60000083dd056d17350a660000076db645cd42508b60000076db956d17350a660000083d7956d17350a660000083d5b45cd431ca66001db7195b45cd42dca670000076d9d59d173506d6001db675824f117350a670000076d9d45cb722c7e6000006755b45cbb2981260000076d5b45cd42984860000076d9d45cd42c4a66000006758d62501350a66
  | 6, 37 => 0x7a19d56d172985b600000675173e0d4298366000008099d56cd42d4a660000076dd245cd42983b60000083d5b45cd42982460000076dc656cd42984a60000056d17358d4298226000008259d56d17350a660000076d5b4ecd420c2260000083dd245cd42983660020f56d17350c32988b70000083d5b45cd4324a66000006755b45cf82985c6000006799d56d17350a660000083dad56d17350a66001db675173bcd42988b7
  | 6, 38 => 0x76d9d5ad17350a660000076d4b45cd42981460000079d9d56d17350a660000083dd256d17350a66000006755b45cd4298716001db6755b37cd42988b70000083d9756d17350a66000006755f56d17350a66000007fd9d56d17350a660000076d7c5e517350a660000076d5b45cd4298156000007e99d56d173506d6001db6755b350b72989f7000006755b45cd4298046000007559d56d17350a660020267517434d42988b7
  | 6, 39 => 0x56d17350c42981260000083d17350a62503660000067517350a60b01260000083ddb5f117350a660000076dd252d172985c60000076d9d45cd41f87560000083d5b45ca62505c6001fb7cd9d45cd42988b70000076d9d45cd422c8660000083d9d4ed173508b6000006d95b45cd42501260000083d9d56ce0350a660000056d364c517350a66000006755b45cf8350a66000007d59d56cd42704a60000083d5b45cd42981b6
  | 6, 40 => 0x76dd252d17350a660000083d5b45cd42989460020276d9d56ce0350a670000076d9d5dd17350a66000007d1b656d173509460000076d9d45cd422c7c60000076d17350a62342260000083ddb45cd42508b6000008499d56d14350a660000076d5b46917350a66000006799d45cd42988b60000076db656d3535094600000001d956d17350a650000076d5b45ce3350a66000007899d56cd42984a60000076dc856cd42984d6
  | 6, 41 => 0x76d7956d173506d6000005f57956d17350a660000076d9d4a9173508b6001db67517350a622c857001db6755545cd42988b700000675173e0d42988b6000006758956d173506d6000007d55b45cd4270226000007715b45cd42982160000076d9d3b0d42984a60020f7215b45cd42988b70000083d9d45ca61703660000083dd245cd42988b6000007ad9d56d17350a66000007019d56d17350a66000006755b45cd42980b6
  | 6, 42 => 0x6755b46517350a66000006755b45cd42981060000076d9d5a9172985c60000076d9d56d17348a660000076d9d56cbb2984a60000076d9d609172f8a660000076d5b45cd42983260000083d9d56d172985c6000006755b45cfd350a660000076d9d56cfe3807e60000076d9d56d23350666000007599d56d17350a660000076dab56d17350a660000076d9d635012985c60000076d9d56d262dca660000076d9d5a5173506d6
  | 6, 43 => 0x76d9d60917324a660000076d9d56ce03506d60000083d9d56d17350a660000076d9d5f1172985c6000006755b350a6128216000006755b434d42980360000076d9d63501350a660000083d17350a62508b60000076d9d56cd42984e60000076d9d539173509460000083da656d172985c60000076d9d45ced3508b60000076d9d56d0c350a660000076d9d56d173f8796000007959d56d17350a660000083d9d45cd4298366
  | 6, 44 => 0x56d172985c0882160000083d6156d17350a660000076db656cd42504a60000076dab45cd42988b60000083da656d17350a660000076d9d56d173508f60000076d9d45c9422c5c6001db6755b4cd173508b70000076d9d4a5172985c60000076d173b0d42982260000076d9d5a917350a66000007ad9d45cd42988b60000083d9d53917350a66000006755b4e10d350a660000076d9d5a117350a66000007e9c856d17350a66
  | 6, 45 => 0x76d17418d42508b60000083d5b45cd42984760000076d9d45cd42508b60000083d9d55117350a660000076d9d45cd42982960000076d9d4a517350a660000076d9d350a61282c60000076d9d56cd42984660000083d5b45cd4298936000007494b45cd42981260000045cd4298360882160000076d5b45cbb298226000006758a56d0d350a660000076d9d5f117350a66001fb67517434d42988b70000083d9d45ca622c5c6
  | 6, 46 => 0x6757d56d172985c60000076d9d56d173f87e60000076d9d45cd42788b60000076d9d5d517350a66000006515b45cd42980060000083d9d45cd42988b60000076d9d56d171f85060000056d17350a60882160000083d9d56d452dca660000083d5b4d4d42989460000076d9d56d353508b60000083dbe56d1730ca660000076d9d45c6d1703660000083d9d5d1173508b60000076d9d45cfe1f83660000083ddb56d17350996
  | 6, 47 => 0x20f8099d56cd42dca67000006799d56cd42984a6000007455b45d0d350a66001db7215b418d42988b70000076d9d58917350a660000076d9d56d173c8a66000008219d54d173506d60000076d9d45cd41b43660000076dbe5f11730ca66002026755b350b72d4a670000076d9d56d1f2985c6000006757d45cd4298366000006758245cbe2981260000076d9d56d171b45c6000006753b4d9173508b60021276d9d56cd42dca67
  | 6, 48 => 0x1db6c99d45cd422c7e7001db721b245cd42988b70000083dd256517350a660000083da856d17350a660000076d5b45cdb350a66000006756a45cd42981260000076d9d539173506d60000076d9d56d17350a560000076d9d56d173506d60000076d9d56d173c0a66000006757d56d17350a660000076d17350a60b0226000007f55b45cf5350a660020f7495b45cd42dca670020276d9d45cd42988b7000006758d404d4298126
  | 6, 49 => 0x6757c45cd42981260000076d9d45c8b1b45c60000076d9d45cfe22c7e60000076d9d634d42984f60000076d9d45cd422c6a6000006755b45cd4298266000006755b3e0d42984a6000007619d56d17350a660000083d9d56d35350a660000083dd256cd42984a60000045cd42988b088216001db6755b45cbb2988b70000076d9d56d1f350a660000083d5b45cd42989960000076d9d56d2e350a66000007ed9d45ccb298366
  | 6, 50 => 0x1db67517350a622c89700000675173509422c1260000081dd252d17350a66000008055b45cd42989460000076d9d45cf22988b60000076d9d45cd42643660000083d9d45cd428c8b6001ee6755b45cd42988b7000006752945cd4298126000006755b4d9172985c6001db6755b45cfc350a67001db6757745cd42dca670000076d9d45cd42983760000083d9d56d1734ca660000076d9d56d172645c6000007ed9d56d1732ca66
  | 6, 51 => 0x6758054d17350a660000076d9d4ed173507560000083d5b350a62504a60000076d9d45cd422c6d60000076d9d45cf02988b60000076d9d45cb222c5c60000076d9d56d452dc6d6000006757d45cd42988b6000006755b45cd42983a6001db6755b45cb722c7e70000076d7956d03350a660000083dda56d17350a660000076dbe56d1730c6d6000006753645cd4298366000006795b45cd42982260000076d9d551173506d6
  | 6, 52 => 0x8059d56d172985c6000007d19d45cd42508b6000007a99d56d173506c6000008459d56d17344a660000076d9d609172f8906000006755b45c6d170126000006755b4d917350a660000076d5b45cd42989560000057d5b45cd4298226000006755b45cfe1f81260000076d9d4b8d42988b60000076da956d17350a660000076d9d4d4d42508b60000076d9d56d3b2ec8360000076dd252cd42984a60000076d9d56d17350996
  | 6, 53 => 0x6755b4e917350a660000083d9d56d173509060000076d9d608be2984a6000006755b45cd42989660000076d9d45cd422c7960000076d9d56ce92dca660000083d9d56ca61704a60000076d9d56d173d07e60000076d9d45cd42c88b6000008059d45cd4298366000007ed9d45ccb2988b600000675173506d0d8126000006755b45cd42980d60000076d9d45cbe2982760000056d173e0d42982260020f6755b45cd4298a47
  | 6, 54 => 0x83d9d56cd42984a60000076da945cd42988b60000076d9d56d353506d60000076d9d45cd42648b6000006755b45cd52980a6000008059d56d17350a660000076d5b3d4e0350a66001db6755b45cd422c8670000083d9d350a612836600000001db675172ec8b5000006755b45cd41b4126001db6755b45cd4298a070000076da156d17350a660000076d9d45cd422c426000006755b45cd41b40060000076d9d45cd41d42c6
  | 6, 55 => 0x675173508b1b4126001db6753c45cd42988b70000076d8245cbe2982260000076d9d5f0d42984a60000083d9456d173506d60000083d5b45ca61702260000076d9d45cf422c7e60000076d9d45c8b1f85c60000076d5b45cee350a660000056d17350c3298006000007a59d56d173506d6000007d19d56d173506d6000006758156d17350a660000076d9d5a8d42984a60000083d5b50517350a66000006753645cd42988b6
  | 6, 56 => 0x56d17350a62541260000083d5b350a61284760000076d9d56d032985c60000076d9d3509422c4a6000008059d45cd42988b60000076d9d4a4d42984a60000076db756d17350a660021283d9d45cd42988b7001db6755b55cd42dca670000076d6056d17350a660020f7215b45cd4344a670000083d17350a60d8226000006755b45cd42641260000076d5b4d4d430ca660000056d1945cd42982260000076d3b4c5173508b6
  | 6, 57 => 0x83d5b45cd42982260000083d9d350a622c4a60000076d9856d17350a660000056cd42984a0882160000076d9d40cd42983660000076d9d45cd422c7e60000076d5b45cf52985c60000076d8d404d4298226000008099d56d0d2985c60000076d9156d17350a660000083dc856cd42dca66000007d15b45cd430ca660000076d9d56cd42986760000076dd156d172985c6000007cd9d45cd42988860000083db856d17350a66
  | 6, 58 => 0x76d173b8d42988b60000076dd156d17350a660000076d9d56d2c350a660000083d9d5a9173506d60000076d9d56d03350a660000076dc86755b2eca66000006757d56d173509060000076d9d56c6d1704a6001db67517450d42988b70000076d9d56cfe1f84a60000076d6a45cd42982260000076d173d4d42983660000076d9d45ca61d45c6000008099d434d429836600000821d154d17350a660000076dd145cd4298366
  | 6, 59 => 0x7215b45cd42980060000076d9d45cd4298756000006755b45cd42700760000083dc456d17350a660000076d7a56d1730ca660000076d9d5d1173507560000076d7c45cd4298226000008159d56d17350a66000006758f56d17350a66001eb6755b45cd42988b70000076d5b45cf5350a660000081d9d56d173506d60000076d9d3506d1283660019d5f55b45cd42dca67000008099d56d0d350a660000076dc856d14350a66
  | 6, 60 => 0x83d17350a622c2260000076d5b45cc32981860000076d9d56d172985760000076dac56d17350a66000006795b45cd42981160000076d9d56d17390d460000076d9d56cd42984460000076d5b36cd42984a60000076d5b4c5172985c6001db6ad5b45cd42988b70000076d9d56cd41b44a60000076d173509422c2260000076d9d56d1e350a66000006757d56cd42984a60000076d2945cd42982260000076d9d56cbb298836
  | 6, 61 => 0x76d5b4c517350a660000076dd145cd42988b60000076d9d4b0d42988b60000076d9d40cd42988b60000076d9d56d11350a660000076d9d499173508b6000007ed9d56ccb2984a60000076d5b45c6d170226000007e95b45cd42989460000076d5b45cfe1f82260000081d5b45cd430ca660000080d5b4c517350a660000076d9d56d15350a660000076d9d56cd42c04260000076d9d45cd42b8a660000076d3145cd4298366
  | 6, 62 => 0x76d5b45cd41b4226000007e99d56d172985c60000076d9d3508b1b44a6000005f55b45cd42982260000076d9d51917350a66001db67517350a622c8a700000675173508b1f81260000083d5b46d17350a66000000020f5f117350a650000084d9d56517350a66001db6755b45cd42dc9970000076d173d4d42988b6001db6c99d4ed173508b70000076d173506d0d8226000008099d434d42988b60000083d7c45cd430ca66
  | 6, 63 => 0x83d9d56d3b350836000007ed5b45ccb2982260000076d9d56cdd298436000008219d56517350a660000056d173d4d42981260000076da356d17350a66000007455b45cd4298126000006755b40cd4298126000007659d56d17350a66000007e99d45cd4298366000006755b4d8d42984a6001db67517438d42988b70000076d9d45cd42988c6000000020f45cd42508b50000076d9d56cd42644a60000076d9d59d17350a66
  | 6, 64 => 0x76d9d56d1739c7e60000083d5b45cd4308a660020076d9d45cd42988b70000083d17350a60d8316001db6755b514b72984a7000008059d56cd42984a6000006755b3506d1281260000076d9d3508b128426000007f59d56d17350a66001db6755b4e0d42dca670000067517350a61d41260000076d3145cd42988b6000007c99d56d17350a66001f076d9d45cd42988b7000007e99d56d17350a660000076d9d57917350a66
  | 6, 65 => 0x76d9d45cd422c2b6000006758956d172985c60000076d9d4ed293508360000056d3645cd42982260000083d5b45cd42983160000076da456d172985c60000076da756d173506d6001db6758a56cd42dca6700000675173e0ec350a660000076d5b45cd42642260000076d173508b1b4226000007195b45cd42989c60000076d9d56d172c85560000076d9d45cf42987b60000076d9d56117350a660000083d5b45cd430c6d6
  | 6, 66 => 0x7e19d56d17350a660000076d9d5bd173508b6000007c99d45cd42988b6001db6755b51517374a670000083dc656d17350a660000076d9d45ce73508b6000007e99d45cd42988b6001db6dd5b45cd42dca670000076d7945cd4298366001db67517448d42988b7000007e9be56d1730ca66000006758945cd42983660000076d5b45cd42984060000056d3145cd42981260000076d7956d172985c60000076d9d45cd42b0366
  | 6, 67 => 0x76dc856cd42d0a66000006759256d17350a66000006fd9d56d17350a660000076d9d5a517350a66000008055b45cd42982260000076d7956d17350a660000067517350a6230126000007d59d56d17350a360000076d9d56d34350a66000006758956d17350a660000056d173506d0881260000076da456d17350a66000006795b45cd42980060020676d9d45cd42988b70000076d5b4d531350a660000076d9d56d17350ac6
  | 6, 68 => 0x83dc856d173506d60000076d9d380d4298366002026755b434d42dca670000076d9d56d17328a66000006755b4dd173509c6001db7455b45cd42dca670000076d9d56d172ec8b6001db6752b45cd42988b70000083d5b350a6128226000000020f56d173509950000076d9d3508b1f84a60000076d9d4ed1722c5c60000076d9d56ce02985c60000083dcf56d17350a660000076d9d56d033509060000076d9d54917350a66
  | 6, 69 => 0x76d7945cd42988b60020f6755b45cd42d8a670000083d9d56d16350a660000076d9d350a61d44a6001db6755b4e517350a67000006758945cd42988b60000076d9d56d173a0a660000076d9d4ed173508b60000076d5b3d4d42984a60000076d9d56ce0350a66000006755b45cd4298086001db6a55b45cd42988b70000076dd156cd42984a6000006755b45cd42a4a66002126755b45cd4344a670000076dc256d17350a66
  | 6, 70 => 0x83d9d45cec350a660000076d9d56ce02987e60000083dc856d06350a66
  | 7, 0 => 0x1db6755b45cd4298657001db6755b350b02984a7001db6755b52cd42984a7809db6755b45cd4338a68001db6f99d56cd42984a7001db6758245cd4298367001db6755b45cd4298607001db6755b4ed17350837001db6758256d172985c7001db6755b45cd42a8a67001ed76d9d56d17350a67002076755b52d17350a67001db56d17350c3298947001db6755b50d17350a67001db56d17350a60881270020f8219d56d17350a67
  | 7, 1 => 0x20f6755b45cd42985c77eddb6755b45cd4298058001db6755b45cd41b46a7001db6755b45ca61705b776d9d6095b51517350a68001db6758256d17350a67001db6755b45cc32985c7001db6755b45cd42980770020f76dc856d17350a67001db6758d56cd42984a7001db6755b45d063506d7001db6755b45cd422c7e70000076d9d45ca6170366001db6755b45cd4298727001db6755b45cfe3506d776d9d56d17350b72984a8
  | 7, 2 => 0x1db6757056d17350a67001db7219d56d3b350a67001db6755b45cd42985b7001db6755b45cd4298757001db6755b45cd430ca670019d56d17350a60480c7002026755b45cd432ca67000008219d54d17350a66001db6754545cd42983670000076d9d45cd4298366001ea76d9d56d17350a67001db6758656d17350a67001db6758245cd42f8a67001db6755b515172985c70000076d9d56d172985c6001db67517350c3298367
  | 7, 3 => 0x20876d9d56d173506d7001db6755b4ed172eca670020a76d9d56d17350a67001db6755b45cd42989f7001e076d9d56d17350a67001db6755b4ecd42988370020f6755b45cd42987e7001db6758245cd42988b7001f776d9d56d17350a67001db6355b45cd42982270000076d9d53917350a66001db56d4b45cd4298227001db6755b51517350a670000076d9d56d17350a66001db6f95b45cd4298227001e076d9d45cd4298367
  | 7, 4 => 0x76d9d5d1173508b6001db6755b45cd4298197001db67517350a622c757001db7219d45cd4298367001db67517350c32988b7001db6755b45cd42982d70000076d9d55117350a660020f6755b45cd4344a67001db7219d56d172985c7001f576d9d56d173509c7001db6759456cd42984a7001db6755b45cd429ca670000076d9d45ca622c5c6001db56d17350a6128227001db67517350a60d82d7001db7499d60917350a67
  | 7, 5 => 0x1db67517350a620c367000006755b45ca6170126001db7215b45d06350a67001db6755b45cfe3507e7001db7219d56d17350a67001db6755b45cd42f4a670019d6095b45cd4298127001db6754545cd42988b7001db6755b45ca620c5c7001db6756556d172985c70000076d9d45cd42988b6001db6a19d56d173506d70000076d9d56d452dca66002016755b45d06350a67809db6755b45cd42987e80000076dbe56d1730ca66
  | 7, 6 => 0x6755b45cd4298006001db6d59d56d17350a67001db67517350cb2983670020f6755b54d17350a670020276d9d56cd42dca67001db6755b45cd4298837001db6756556d17350a670019d56d17350c3298127001db6755b45ccb2985c7001db6515b45cd429822776dbe6755b45cd42988b80000067517350a60d8126001db6755b4cd17350a67001db6755b45cd4298877001db6759b56d17350a67001db6755b45cd41b45c7
  | 7, 7 => 0x7d19d56d17350a660020f6755b45cd4298227001fb6755b45cd432ca670019d56d17350a7298127001db7219d45cd42988b70000076d9d56d35350a66001db6755b45cd41f86d7001db6755b50117350a67001db6755b45cd432ca670019d56d17434d42989c7001db7059d56d17350a67001db6758056d17350a670019d56d4545cd4298127001f56755b45cd42989c7000006755b45cd4298126001db6755d56d17350a67
  | 7, 8 => 0x1db56d173f8f5350a67001db75d9d56d17350a670020f6755b45d0d350a67001db6755b4fd17350a67001db6755b4dd17350a67001db7459d56d17350a670000083d9456d17350a66001db67517350a622c837001db6755b404d42dca67001db6755b45cfa350a67001db56d17350a60881d7001db6758856d17350a67001db6755b45cd4298217001db6755b45cd42987b70020f7d59d56d17350a67001db67517350a622c877
  | 7, 9 => 0x76d9d56ca61704a6001db6755b45cd42987770019d56d17350a620c127001db67517350b7298367001db56d1735cd4298227001db6758256cd42984a7001db67517350cb2988b7001db6755b45cb72985c7001c86755b45cd4298127001db6755b45cd4298277001db6755b45cd42986c776d9d6095b45cd42dca680000067517350a622c126001db6755b45cd4298987001db6758256d17350907001db6755b45cf5350a67
  | 7, 10 => 0x1db6755b45cd4298917001db6755b350c32984a7001db56d17350aa298227001db6755b45cf6350a670021276d9d56d17350a67001db6755b4c517350a670000081d9d56d17350a66001db70d9d56d17350a67001db6755b45cd42dca67001db6755b4ed173508b70000076d9d350a61283660019d5755b45cd4298127001db6755b54d173506d70000076d9d56d17350906001db6755b45cd4300a67001db67517350a622c7b7
  | 7, 11 => 0x20f76dd256d17350a67001db6755b45ca6170367001db6755b45d0d3506d70000076d5b45ca6170226001db6755b45cd42986f7001db6095b45cd4298227001f576d9d56d173506d7001db6755b45cd41b4227001db6799d56d17350a67001db6d95b45cd42989470020f8099d56d17350a67001db6755b514d42984a70000076d9d56cd42984a6001db6755b45cb72987e77dddb6755b45cd42dca680019d56d17350cb298127
  | 7, 12 => 0x2086755b54d17350a67001db6755b45cd4298367001db56d4545cd42982270020f6755b45d01350a670000076d5b45cd4298226001db6755b45cd42988870000076d9d350a622c4a6001db6755b45cd4298867001db6d99d45cd42983670020f6755b4ed17350a67001db56d17350c3298227001db67517350b72988b70000076d17350a60d8226001db6d99d56d172985c7001db6756356d17350a67001db6755b45cf8350a67
  | 7, 13 => 0x1db67517350a6270367001db6755b53917350a67001db7159d56d17350a670019d56d17350b7298127001db6755b45cd42987c70000076d9d5a9173506d60020f76d5b45cd4298947001db6755b45ca62705c7001db67517350be298367001db6d99d53917350a670000083d9d56d173506d6001db6d99d56d17350a67001db7219d56cd42984a776d9d56d4545cd42983c8001db6755b45cd42983c7001db6755b45cbe2985c7
  | 7, 14 => 0x20f76d9d56d172985c70000083d5b45cd430ca66001db6755b45ca622c5c70020276d9d56d173506d7001db6755b45cde3506d7001db6755b45cd42989c70019e6755b45cd4298127001db6755b4a917350a6776d9d56d17350cb2dca68000006755b350a6128126001db6755b45cd4298147001db6755b45cd42f8a67001fe76d9d56d17350a67001db6755b350a620c4a7001db6753b4a517350a67001db6755b45d02350a67
  | 7, 15 => 0x1db7215b45cd4298227001db6755b55117350a67001db6755b45cd4324a67001db6b59d56d17350a670021083d9d56d17350a670020f76d9d45cd4298367001db6755b350cb2984a7001db67517350a622c367001db7499d56d172985c70000076d17350a622c226001db7419d56d17350a67001db67517350a622c887001db6758d45d01350a67001db6757956d17350a67001db6755b45cd431ca67001db6755b45cd4298667
  | 7, 16 => 0x20f7ed9d56d17350a67001db56d17350a620c227001db7499d56d17350a67001db6759756d17350a67001db6757e56d17350a67001db7359d56d17350a670020f76d9d56d17350a6776d9d56d4545cd42988b8001db6755b45cd42988b7001db6755b45ced350a67001db6757456d173508b7001db6755b45cd42d4a67001db6755b45cd4298247001db7499d45cd429836776d9d56d17350c32988b8001db6d99d45cd42988b7
  | 7, 17 => 0x1db6755b55d17350a67001db56d17350cb298227001db6755b45cd4298497001db7455b54d17350a67001db67517350a6250367001b66755b45cd4298127001db6758556d17350a67001db67517350a62708b7001db6755b45ca62505c7001db6755b45d013506d70019d56d17350a60d81270000056d17350a6088126001db6755b3f8e0350a67001db67517350be2988b7001db6755b45cd42981b7001db6755b4ed173506d7
  | 7, 18 => 0x1db6755b45cd42989e7001db6755b350b72984a70019d56d17350a627012776dc86755b45cd42988b8001db7499d45cd42988b70020f6755b45d14350a67001db6757156d17350a670020f6757456d17350a670020f76d9d45cd42988b7001db56d17350a60882170019d56d17350be298127001db56d17418d4298947001db6755b45cd4298947001db6755b45cd42980570000076d9d56d3b3508360000083dc856d17350a66
  | 7, 19 => 0x1db6757356d17350a67001db6755b45cdd350a67001d26755b45cd4298127001db6999d56d172985c7001db6755b45cd4298507001db6757d56d17350a670020f6755b45cd42981270020f6755b45cd42980070019d56d17350a622c127001db67517418d4298367001db6759356d17350a67001db675173f8d429836776d9d56d17350a622c838001db6755b45d062985c7001db6755b45cfe2985c70019d56d3b4d917350a67
  | 7, 20 => 0x76d9d56d17350a622c7b8001db6755b45cfe2987e7001db6755b45cd42986a7000007d59d56d173509c6001fb76d9d56d1732ca67001db6755b45cd5350a670021176d9d56d17350a67001db56d17350b7298227001db6756356cd42984a7001db6755b45d06350a670020476d9d56d17350a67001db6755b45cfe350a67001fb76d9d56d173506d7001db7399d56d17350a67001db67517350a62508b70000076dc656d17350a66
  | 7, 21 => 0x19d56d17350a62501270019d56d5345d0d350a670021376d9d56d17350a670020f6755b45cd4298a37001db67517350a61b4367001db6755b350a6128367001db6755b48d173506d7001db6a99d56d17350a67001db6755b4f517350a67001db6ed9d56d17350a670000076d5b350a6128226001db6756156d17350a67001db6755b53d17350a67001db6999d56d17350a67001db6755b45ca61b45c7001db6755b52917350a67
  | 7, 22 => 0x1db6755b45cd429809776d9d56d17350b72989c8001db6755b4d917350a670020876d9d45cd4298367001db6755b45cd42f0a67001db6f99d56d1730ca67001db6755b45cd42986d7001db6755b45cb22985c7001db6755b45cff350a67001db6755b45cd4298477001db6757456d173506d70020876d9d56d172985c776d9d56d17350be2dca68001db6755b56517350a67001db6755b45cd4298937001db6d99d56cd42984a7
  | 7, 23 => 0x20876d9d56d17350a67001db6755b350a62704a7001db6755b45cd42980370000076d9d45cec350a660020f6758d56d17350a670000076dc856d06350a66001f46755b45cd42989470020f6755b52d17350a67001db6755b350be2984a70020f6f99d56d17350a67001db6751d45cd4298367001db67517418d42988b7001db6755b45cd4298827001db6755b45cd4338a67001db675173f8d42988b7001db6755b4d4d4298947
  | 7, 24 => 0x76dd26755b45cd42dca680000076d9d56d172eca66001db6d95b45cd4298227001db6755b45cd42984270020176d9d56d17350a6783ddb6755b45cd42dca6876d9d56d17350b72988b8001db6755b45cd42987970020f6755b45cd42984a7001db56d17350a60d8227001db6755b45cd41b4127001db6755b45cd42c8a67001db6755b47517350a6776d9d56d17350b72d4a68001db6755b4e117350a67001db6755b45ca6170587
  | 7, 25 => 0x1db56d17350be298227000006755b45cd4298216001db6755b51117350a67001db7499d56cd42984a70019d56d17354d4298127001db6755b45cd4298997001db67517350a622c6d7001db6a19d56d17350a67001db6755b45cd42985870020f76d9d56cd42984a7001db6758a56d17350a67001db6755b350a622c4a7001db6755b45cd42987d70019d56d17418d4298127001db67517350a61703670019d56d173f8d4298127
  | 7, 26 => 0x19d56d17350a61b4127001db67517350a61f83670020f6759456d17350a67001db6755b45cd41b46870000076db656d17350946001db6755b350a6128497001db6755b45ca61f85c70020876d9d45cd42988b7001db56d17350a6270227001db6755b45cd42980e7001db6755b4c117350a67001db6756a56d173506d7001db6cd9d56d17350a67001e476d9d56d17350a67001db6755b45cf4350a67001db6755b45cd42985c7
  | 7, 27 => 0x1db7495b45cd4298227001db6755b45cd42987e7002026755b45d0d350a67001db6758756d17350a6776d9d56d17350a622c3680020f76d5b45cd4298227001db6755b52d173506d7001db56d17350a622c227001db6f99d56d173506d7001db6755b45d03350a67001db6755b350a62504a70000076d9d45cd42982c60019d56d17350a6048097001db7699d56d17350a67001db6755b54517350a67001db56d3b4c517350a67
  | 7, 28 => 0x76d9d56d17350be2988b8001db6899d56d17350a67001db6755b45cd4344a67001db6755b45cd42984d70020276d9d56d0d350a67001db6755b45cd41b44a7001db6755b45cd4298647001db6753045cd42988b7001db6756d56d17350a67001f376d9d56d17350a67001db675173d0d42988b7001db67517350a622c5c7001dc76d9d56d17350a67001db56d17350a60881b7002086755b45cd4298127001db6758d56d173506d7
  | 7, 29 => 0x19d56d17350a60480e7001db6755b50517350a67001db6755345cd4298367001db67517350a622c7e7001db6755b45ca6170567001db6755b418d42984a7001db6755b3f8d42984a70019d56d17350a6170127001db56d17350a6250227001db6755b54d172985c7001db6755b374d42984a7000006799d56d17350a66001db6755b514d42dca67001db56d4b45cd430ca67001db6f95b45cd430ca67001db6755b45cd4298017
  | 7, 30 => 0x19d56d17350a61f8127001db6755b350a6128477001f576d9d45cd4298367001db67517350a60d8227001db6755b45cd4298567001f576d9d56d172985c7001db6759456d173506d7001db6755b45ca6170227001db6755b54d17350a67001db6755b45cd4298387001db6755b49917350a67001db6755b55517350a67000006755b45cf8350a66001db6755b45cd42980a7001f376d9d45cd42988b70000083dd256d17350a66
  | 7, 31 => 0x1fa76d9d56d17350a670020876d9d56cd42984a7001db6755b350b7298837001f576d9d56d17350a67001db67517434d4298367001db56d17418d42982270000076dd252d17350a66001db6755b45cd4298227001db56d173f8d42982270000083d5b45cd4298946821db6755b45cd42dca68001db6755b350a61b44a7001db6755b45cf9350a67001db7219d56cd42dca67001db6755b45d0d2985c7001db6e19d56d17350a67
  | 7, 32 => 0x20f6755b45cd430ca670020c76d9d56d17350a67001f576d9d55117350a670000083d9d45cd4298366001db6757a56d17350a67001db67517350a60d8347001db6755b350a61284270000076d9d609172f8a66001db7119d56d17350a67001fb6755b45d0d350a670000083d9d56d172985c6001db6d19d56d17350a67001db5855b45cd4298227001db6755345cd42988b7001db6755b45d0d350a670020f6758256d17350a67
  | 7, 33 => 0x20276d9d56d172985c70019d56d5345cd4298127001db6755b45cd4298187001e476d9d56cd42984a7001db6755b45cd42982b7001f576d9d45cd42988b7001db6755b350a61704a70020f6755b51517350a670000083d9d56d17350a66001db6755b45cd42983470019d56d17350a60480a7001db67517350a622c2270000076d9d63501350a66001db67517364d4298367001db56d17350a61b4227001db6819d45cd4298367
  | 7, 34 => 0x1db6755b45cec350a670000076d9d5f117350a66001e876d9d56d172985c7001db6758956d17350a67001db6756f56d17350a67001db6755b45ce7350a6776d9d56d17418d42988b876d9d56d173f8d42988b8001db6757c45cd430ca670020276d9d45cd4298367001db67517434d42988b70020e76d9d56d17350a67001db6755b45cd9350a670020876d5b45cd4298227001db6819d56d17350a670000076d9d5a917350a66
  | 7, 35 => 0x1e876d9d56d17350a670000056d17350a6088216001db6755b350a61f84a7001db6755b45ce0350a67001db6755b4ed172985c7001db6755b45cd41b465776d9d56d17350b7298648001db6755b45cd42982570000076d9d45cd42508b6001f56755b45cd42981270000076d9d4a517350a660020276d9d56d17350a670019d56d17350a6088127001db6755b45cde350a67001db6755b489172985c7001db6755b46d17350a67
  | 7, 36 => 0x1db6755b45ca6170557001db6755b4f917350a67001db6899d56cd42984a7001db67517404d42983670000076d9d56d171b45c60000076d9d56d173f87e60020f7219d56d17350a67001db6755b48917350a67001db6753b45cd4298367001db6755b45d012985c7001db6758256d173506d70019d56d17434d42981270019d6097d56d17350a67001db56d17350a61702270000083d9d45cd42988b6001db6755b46117350a67
  | 7, 37 => 0x76d9d56d173506d6001db67517350a60d82c7000006757d56d17350a66001db6755b45cd4318a670020276d9d45cd42988b7001db6755b45d01350a67001db6755b45cd430c6d7001db6755b45cd4308a67001db6755b45cd42984370020f6755b45cd4298837001db67517350a60d8317001db6755b52517350a670019d56d17350cb2989c70000076d9d45cd41b4366001ea76d9d56d173506d7001db6755b4ed17350a67
  | 7, 38 => 0x1db6755b54cd42984a7001db7199d56d17350a67001db6755b45cd4298117001db6755b45cd42982c70020f6755b45cd432ca67001db6755b45ca61705a7001dc76d5b45cd4298227001db6755b45cd4298457001db6f59d56d17350a67001db6755b45d00350a67001db6755b45cd429855776d9d56d5345cd42dca68001db6755b45cd4298317001db56d17350a61f8227001db6755b45d10350a67001db6755b515173506d7
  | 7, 39 => 0x76d9d45cd422c6d60019d56d1845cd4298127001db73d9d56d17350a670020876d9d54d17350a670021076d9d56d17350a67001fb76d9d56d172985c7001db67517404d42988b7001db6755b45cd42985a776d9d56d3045cd42988b876d9d56d173d0d42988b8001db6755b45ce9350a67001db6755b45d05350a67001db6753b45cd42988b7002026755b45cd4298127001db6755b45d08350a67000007ed9d56d1732ca66
  | 7, 40 => 0x19d56d17404d4298127001db6755b45cd42983d7001db6755b45cd420c6d776d9d56d17350a622c7e8001db56d5345cd4298227001db6755b434d42984a7001fb76d9d56d17350a670019d56d3b45cd4298127000006755b4d917350a66001db7219d56d173506d7001f576d9d56cd42984a776d9d56d17434d42dca68001db6755b45cd4298807001fb76d9d45cd4298367001db6755b350a61282270000076d9d56d17350996
  | 7, 41 => 0x1db6755b45cd4298817001db6757445cd42983670019d6358956d17350a67001db7215b45cd430ca67001db6755b50917350a67001db6755b515172dca67000008059d56d17350a660021283d9d56d17350a67001db675173f8ec350a67001db7219d56d06350a670020f6755b45cd42dca67000006755b45cd41b4126001db6757456d172985c7001db6755b4f117350a67001db6757856d17350a67001db6756c56d17350a67
  | 7, 42 => 0x1db6755b45ca6170127001db56d17434d4298227001fb76d9d45cd42988b7001db6755b45d14350a67001db6755b45cd42b4a67001db6757456d17350a670019d56d17350a6048117001f576d5b45cd42982270000083d9d56cd42984a6001db67517350a622c807001db6755b45cd42984f7001db6755b45cd432c6d7001db6759956d17350a67001db6755b45cd42981a7001db67517350ad298367001db6755b48d17350a67
  | 7, 43 => 0x76d9d45cd422c7e6001db6758256d172f8a67001db6755b45cd4298127001db6755b45cd4298007001db6755b4d517350a67001db6755b45cd41b46c7001db6755b45d0f350a670020276d9d56cd42984a7001db6755b45cd42981f7001db6e99d56d17350a67001db6755b45cd42984b7001db6758256d03350a67001db67517350a60d8127001db6755b45d0b350a67809db6755b45cd42dca68001db7495b52d17350a67
  | 7, 44 => 0x8099d56d0d350a66001f476d9d56d17350a67001db6755b4ecd42984a70000076dd156d17350a660000076d9d56d03350a66001db6758d56d01350a67001db6758b56d17350a67001db6755b45cd42cca670020f6d99d56d17350a67001db6756e56d17350a67001db6757445cd42988b7001db6755b45cd42983b70020f6755b45cd4298367001fb6755b45cd42981270000083d5b45cd4298226001db6d99d56d17350947
  | 7, 45 => 0x20f6755b45cd42989c7001db6758d56d172985c70000076d9d56cd41b44a6001db6755b45cd4298a370020f76d9456d17350a67001db6755b52d172985c7001db6f99d56d172985c70020276d5b45cd42982270000076d9d45cd42987560020f6755b45cd42f8a67001db6755b404d42984a7001db56d1b45cd4298227001db6755b350a6128437001db6756a56d17350a670000076d5b45cf5350a66001db6755b45cd42dc6d7
  | 7, 46 => 0x1db6755b52d17350a67001db6f99d56d17350a67001db6755b45cd42508b7001db6755b4a517350a67001db6755b45ca61704a7001db6759656d17350a67001db6755b45cd4298617001db67517350a60d82f7001db6758d45cd4298367001db6755b350a6128457001db6757c56d17350a67001db6754b45cd4298367001db6755b45cd42986870019d5d15b45cd4298127001db6f99d45cd4298367001db67517350a622c127
  | 7, 47 => 0x19d56d173f8f8350a67001db6755b45cd42984a70020076d9d56d17350a67001f976d9d56d17350a67001db56d17404d42982270020f7499d56d17350a67001db6755b45cd4298167001db56d3b45cd42982270020f6755b45cd42988b70000076d5b4c517350a66001db6755b45cd42982f7001db6758d56d17350a67001f076d9d56d17350a67001db67517350a6128367001db6f19d56d17350a67001db6755b45cd42c0a67
  | 7, 48 => 0x1db6754b45cd42988b7001db6755b45cd42fca67001db6f99d45cd42988b7001db6759456d172985c7001fb76d9d56cd42984a776d9d5e15b45cd42dca68001fa6755b45cd430ca67809db6755b45cd42988b8001db6d99d56d173506d77eddb6755b45cd42dca68001db6755b45cd41b43670000076d5b45cd41b4226001db6755b45cd42eca67001db74d9d56d17350a670020776d9d56d17350a6776d9d56d4545cd42984a8
  | 7, 49 => 0x1db6755b45cd4298907001db6755b45cd41b4667001db67517350a622c4a7001db7195b45d0d350a67001db6755b45cd42706d7001db6755b45cd4298a17001db6755b45cd42d0a670020676d9d56d17350a67001db6755b45cd42f86d7001db6759445cd4298367001db7499d52d17350a67001db6755b45cd4334a67001db6758d45cd42988b70020f6755b45cd4298947000007e99d56d17350a66001db6755b45d12350a67
  | 7, 50 => 0x1db6c99d56d17350a6776d9d56d17350a620c4a8001fb76d5b45cd4298227001db6755b45cd422c6d70019d6355b45cd4298127001db6755b45cd42985e7001db6757456cd42984a776d9d56d17404d42988b8001db6755b45d09350a670019d56d4b45cd4298127001be6755b45cd4298127001db6097956d17350a67001db6755b45cf7350a6776d9d56d3b45cd42988b8001db6759056d17350a67001db6759456d17350a67
  | 7, 51 => 0x21383d9d56d17350a67001db5d15b45cd42982270020f76d5b45cd430ca67001db56d17350a60881a7001db6755b350a6128127001db6759445cd42988b7001db6755b45cd42981d70021183d9d56d17350a670000076d7956d17350a66000006758956d17350a660019d56d5345cd432ca670020f6755b45d06350a670020f6755b45cfe350a670019d56d17350a6128127001db7499d56d173506d70020f76d9d56d173506d7
  | 7, 52 => 0x19d6515b45cd4298127001db6755b45cd7350a670019d56d17350a60882170000076d9d4ed173508b6001db7499d56d173509970000076d9d56ce0350a660020f6755b45cd42986d7001db6755b45cd4340a67001db6755b45cd42987a776d9d56d17350a622c808001db6757256d17350a670020f6755b56517350a67001db6c99d45cd42988b7001db6755b45cd42506d7809db6755b45cfe350a68001db6755b45cd42980c7
  | 7, 53 => 0x7eddb6755b45cd42988b8001db6755b45cd4298977001db56d17350a60881f7001db6756a45cd42986d7
  | 8, 0 => 0x1db6d99d56d17350a67001db6755b45cd42983670000076d5b45cd42982260000076d9d56cd42984a6001db6755b45cd42dca67001db6755b45cd432ca67000006755b45cd4298126001db6755b45cd4298837001db7219d56d17350a670000076d9d45cd42988b6001db6755b51517350a670000076d9d56d17350a66001db6755b45cd430ca670000076d9d45cd42983660000076d9d56d172985c6001db6758256d17350a67
  | 8, 1 => 0x1db6755b45d0d350a67001f576d9d56d17350a67001db6755b45cd4298227001db6755b54d17350a67001db6755b45cd42987e7001db6755b45cd42985c70020876d9d56d17350a67001db6755b45cd42986d7001db6755b45d06350a67001db6755b45cfe350a67001db6755b45cd4298947001db7499d56d17350a670020f76d9d56d17350a67001db6755b45cd42988b7001db6755b45cd42989c7001db6755b45cd42f8a67
  | 8, 2 => 0x1db6759456d17350a67001db6755b45cd42984a7001db6758d56d17350a67001db6755b52d17350a67001db6f99d56d17350a67001db6755b45cd4298127001db6757456d17350a67001fb76d9d56d17350a670000076d9d56d173506d6001db6755b45d01350a67001db6755b4ed17350a670020276d9d56d17350a670000083d9d56d17350a66
  | 9, 0 => 0x76d9d56d17350a66
  | _, _ => 0

def hashBlock : Nat → Nat → Nat
  | 4, 0 => 0xe5c23ad9e55cf3c7e148fa1ddcb1e9abdc636939d71fbdcbd36604bdcfbba611bade0c98b8bbecbcb0e9ede6aee3be91a96a4d16a85fc51aa2e6539f9b1e4bae949fb2b58c697ed7870f176283a41a3d7f9da3217d018e9779946c116d894b285f3830304cd3344b2f94ed6b2910f3f41d48d3ce1bafc84716d81087169cf428
  | 4, 1 => 0xfdeb8884f7cd8393eaf03d2ce6790450
  | 5, 0 => 0x2119fb0420326def202eed041fbf7b761f03dad11df1c8911caf1bf91c118b351bbfdf511b463aba175e3dff11ee1f3c11a72c481140605c0fd0e0ce0f1464fe0e1745970d85bb960a5fa46e0a5c7e9809508add07e0967107cd1ce20782e3cd07022d1504aae88a03ec7a8f0333adb00229527a01b582a500feb8b900957c47
  | 5, 1 => 0x52af310851f4185851f3322c4f7c12c44ed5cdb94d5e467a4599793b453863534531e07b42755d2741da2490400bfe823f2b59673efb007e3c8559f43aef34c63a9a7430375c0619362a2b5134e14f5c330ec08c320867943121cb7f30b09a9d2e0fdee92d77b3382bea62a32afb2bb627fe41bd26a08fb62417379622d0b087
  | 5, 2 => 0x72ab6c19727c3ee8712b189d70bfe2e96f23f4926e6bb2106d02cd6d6ccbf4746c6ea4076c36fcfb6bf845716bea77306b76bd366ac25ff46989f7fa68979b70667ed3f663b1cc7b6305fe8361226ac55fa0a1945f7c6f2f5e1cc9a85dfa9b6f5bf4b1165a54db055a02fdb45838330c5798d03154d3942f5346e83b532fbcbe
  | 5, 3 => 0x90c710fe9061dd418eb75c958dd015c98cfc19d78cda1f288ae86bc689a5dcc88991d3e08806a490877bf3ed86f99c2b83ff8c2e83feb55b8333328d8326cec6831e1f36811fcba6811dda8d80f0135b7ed7bd217e768cef7df91bc57d7b92b77cce4cce79a835a678b9f960785928b47505002574cfe8bf73deddab73dafd86
  | 5, 4 => 0xb07d029caf03577caee3be91aa69af1daa5014daa8663431a85fc51aa6450086a58714e7a4e17a74a3ff55eba32d05dca28c9438a1a62a38a04a6a029ec8c3ba9e6e42aa9dc3c6c59db394619d7b5c749c20563d9a6f660c99a02ea6993570cd9715b3cf94727c57942b9b0593b63dfa9354266892716c3591897cb890dec08d
  | 5, 5 => 0xdd872c26dc2a7ddfdb9363e7db89d175daf7ca70da7090deda35747fd9b44329d8174af9d3fb9b3cd02289e3cedda7facde1846ccdccde41cc9e7590cc4878e5c8396d03c2c97d19c2784df6c1e02873c0865de7be81309cbe2f2200bd51d68abacde944baa4b0d1b8bbf44eb7bdbe38b7af19f2b6a42b94b5506f5fb46e1fec
  | 5, 6 => 0xfcafb439f92d7f66f8e046baf8ca2843f7fe4790f7a7f9daf4203bc1f3fb64f9f3ea6f73f22e885fee7d7f9fee51fabfec1d3fcfeae72e83e9d42eede8bd0282e8a5aa7be7265a38e46c8052e3009da1e2ed0219e28f5cf6e0713bebe02d9e09df9282bbde6c85cadde886db
  | 6, 0 => 0x700557d06ad0da606517e74063bfc6606308fc10608e27c05a58e690576c0c70572a4e7056c44cd05517ccc0543122f05161603050ac2600506dc3304eb530404dc9e7a04a2ef4f03ee221a03c86d5c03c4d3a103bfb6e803b4f0a803774e9002e74517026d6aab025b8ba801cc441801658064012fea7b005623fc001dda4b
  | 6, 1 => 0xeb57a460e934c0d0e1745970df8dbd90db1c0e10d45e7bb0cb15be50c5067890c40a8a90bec30000bb7d0050b9abe150b7bd94c0b05e68c0aed8ba30aec17950acaee470ab1fb740a8f877e0a14a55b09c8283609b449ed09a320dc095f026f08ea49d308d8239f08d0e3aa08a845b8089dd41c084d71fc07b7e0530744b99d
  | 6, 2 => 0x1699634915f9fdac15bde1df158d4a1c153690b3151a1cc314860c10145f74c5144a7d19142bb6e213f541ba139c423212f686b912e5ac6a12ab5ce7126c2a391182f8db117bf7c7114bb8a410f2af111095e4091072de78102cfde51013d8a11012946b0fd7c57c0f8ed8270f8e16d60f3eac350f145a580ee46c200ed873ea
  | 6, 3 => 0x1e61a6081e4997d31e1888cb1ded5b5c1dd6cb9c1dc09f211da6ae621d9b7e0b1d1a18fe1ca8ef141c8327ce1c2e35a21c2a12251c12d4c41bf825201bb5482f1b616fdd1b43bfe51a2121621a0671be19dff95919705f10193b906418a8ef8718895f621824ce6217e732de179ab34a17817280176b846c1724004b16f56942
  | 6, 4 => 0x2524795e2515f5a424b67a9524ae90f3249f84a1242eaa2d23d88a4d23d16f8a23441cb72314ef8622fe985222c4c73322288ea121f4bba921c3c93b21b9255e21931bc621589387213420b8213189162121d9be2107e00a20e949c920db98e0205bc1301fc771fc1f9a92dd1f8d316d1f7fe3391f6c5ebf1efd1b8f1ebb69a6
  | 6, 5 => 0x2b36c5df2ad44cbb2aa4d28c29d1fd2c29cde62829a81ba8298d6c04298691b029771bad296a802428a74d912878b688283e38ae282611962797465f2786df0727867638275173e5274ec3ed271c7e3f2710976226fab685269e7eda268965c7265e1aa626173731260cfda0256ef8a8256b81af256af5f12540e3772531687c
  | 6, 6 => 0x313017a931241e0330ebd70330e1def030ca86e9301780542ff9b5132f6dda392f51ba862f4e6c422f3ae3b32f0f3d8d2ee2d3be2eb498062e9f450d2e3c5d1a2df8a5962de7b0102db18a9e2d77b3382d66fd6c2d42c8d02d3188492d2278512d1297492ce7f1be2cdbb0df2cc2e4a42c71f6fa2c36176c2b6858cf2b51156e
  | 6, 7 => 0x398df05c38b8ae693893776c37c0fd9a37b7c51f37737ddd375fbf3037508cc036f57a8936a9cd6036a4057636992d063646318a363454e1360aceaf35ae917d3573268e354f9a1a34c12b0a34b25b5734983ccc3484c6b633db6ef3330fa1dd32f12e29324bc179323c561f3226cf3e31f1a82331eb6875316681b93161327a
  | 6, 8 => 0x3f80af593e85e81c3e7fe1423e68c6673e514a393df3d9913d8b1c853d67da0b3ce92b133cc9c13e3c8b39d23c8422743c5279b73c4e054a3c49deea3c35cf673c2cccc23c129e813c02262f3be0d5e03bdbe8d23bd102143bc4be273bb06ed43b6ebb453ad80fb43aa7243f3a7fa0ee3a3f53543a3e8d663a20eb1f3a073dde
  | 6, 9 => 0x4841812947ae646d47746c714710611f46f673d446dbc43046cbb2e446b69f8d467d8f7e457cdd5f457110d345547a4644dc429344d17545442e73ea436eb5bb435eb0d3430a1cd342ea8f3142e14b86424dd42f41f715d141920325417d0259417b97aa4177712b412056c54094b990405b8aed4036b75b3f9ae8583f9a5c9a
  | 6, 10 => 0x502e6a454fdfc5d14f9a19a54eeca5fa4eb569394ddb61394d95ebc74d7094164d0929de4c9cc46e4c2a71854bfb65984bf7e8f94be36b194bc6e88c4ba438654b8920754b84c9f14b8080364b63105c4a9f80944a88288d4a5414344a38df4449ce216b49a7e565496a49e149494df349395f70489f41e348788045486400ac
  | 6, 11 => 0x5648444556435ba956394e4855d86e5655d4715754e26c6054a5293f549806895486091f547740e4546498cc545f9155540ec00553d1ebdc538a1aa2537d532853680cc553637e8f5331ea23532b6d635308896f52c0862c5271897751efb04e51a61ec1511da9e05116d60d5103fc9f5102fa3c50ced2ca50a055cc5091ba68
  | 6, 12 => 0x5f7c6f2f5f7b3b805f76f3895f58c5a15ebba0275e8139505d90323d5d38aefd5ced43945ccdf1245cc37dfd5c48ea5e5c2b77025bf2b61a5b9e7edb5b2b32ab5b0f4852599837165990a21959883180596cceb259610d0258b946d458504fb9582667e0579109be577d7d6a56ebb68a56c3fa7a56ba4ad756904788567be8d1
  | 6, 13 => 0x653eaa8f65166bc764f4acfb64e80c8964aa8af4643f1a2563bf6d2263997dad636e7f78631b8120630074f962d3a0ce62be6ba962b7303a627e67bb62614411624d9dec622381bb61c9b43161c25bd9617ccc16616f4790616ceee26117f0566115b33a60f27652609dd053606442406055cd1060496b6e5fa6b9cc5f8d43b9
  | 6, 14 => 0x6cd4abf66cc3a6a66c6ab1806c203f5a6bf845716b2579216b1b5d416b1717406a3d2c7d6a04789a69f27e7169dd80dd696430b4695ca415692563de68d778a168cb4ba968bfde4368985f54687680d4681394ce67a58b2e679cf3366781c9c167074da966f63d9166ef437a66a08853661ac87d65fdddd665e91ffd65a7304c
  | 6, 15 => 0x75ce0ada7564ea7574a3adeb7464628974229cb573f81ad773ab57f57310fe9472feaead72c5a4a1729b3d9c727c3ee87226387271d17bf971b9a4937103c65c70d24f967080a1e570276bee6feeb8ee6fbfe1a36f89407b6f0235c66ed615906ec7d29e6ea2cd9d6ea15b736e9ed5596da591206d9fc2346d9294466d1fbdcf
  | 6, 16 => 0x7daaf00c7da4253c7d1e875f7cd013687cbb78257c5a27147c5474a57b98f8c17aca8a717abc053f7a4ea1077a3cabeb79773e447939e9d0790dcbf278e8efb678ac5e2478798ad778113aa877e983c777c4b3c8779ca4cf7733160e7732aec4769fff777674a28f76348ea8761f8746761eef90760c926675eeefde75eb7cd7
  | 6, 17 => 0x83b35cfb839d5bc8838757f9834e02a3832ed05b832935c482f955d78214d16b81f70c9281dbbc6581cd990a81c7a25781b3c03981aba86681409ed98101699f80d3c98a80c501bc80bd472180bb3a81805962d68022229f7fbb6fb07f7658987f7273407f6330a27ec9db1b7e973cc17e873d6d7e66699b7e3d31287e28185f
  | 6, 18 => 0x894a9e2b891d192288fa246d88b4422088aaef548873d14d886ecd8d885bfd5088135e8b8807bbb687fa4b38875ba840872b65c0872519e186fda5ec8661fd70861e873c861cc3b986160854860cce2985a6818c8587e14b85859ff685663a7a852fd5cd8523ebac84fec75584d6852c84944bda8467dbbe84434c9683b86f9c
  | 6, 19 => 0x901a8a0790119026900a8ab38faa47028e7db0b08e52600f8e1fdcc48d7d27108d5d1e8f8d2cfd5b8d1c46078ce5e2638cc32e7d8ca4d73b8c508df28c2880b58bd1ed5a8bb5aaff8b97f8b78b8f79cf8b7bcd988b5d33188b4a83d98b1b5dbc8b1145148ac0a7d98aac94b48a655cac8a4e88678a40306e8a0d57c38a0470b8
  | 6, 20 => 0x977b1479973575af96e5957696e0dce396d3bb6d96b260069694c2399677c3fe9663b1f59631f68795de8ed195cd84cb959d029a9593588094ac1ae99479fedb93f7222b93994e3f9388edcc92e7028492c296a19276285192758d559239a8b89212cd72920ce1cd9132a2ac9096a2b09061dd41902b335990272ca09026907c
  | 6, 21 => 0x9f2be43e9edb56e69eceb45f9e904ac79e8ef7059e4cacc99de7d6459da6d70a9d7197c99d4cc3809d10325e9d0fedfc9c75bc349c5fbaac9bc918f39b46f6469af3532b9ac0fedb9abaf6c09a7f57179a6cdf8b9a1cddf39a12f1f2995542e4994a204399102e1098ff7d7198f4bbef98a31f85986e64ca97bf0ad6979eae3c
  | 6, 22 => 0xa6c84b29a6bea6e1a6991df8a644b8e4a627dd4da5f25e98a5e31e64a5d3c93da5cbeca7a57a6f71a52e6ef8a4941597a469b388a409bc42a3897cf1a362cbafa33cbb96a3394813a2f4d9b8a2b0a850a289a3d9a1810732a11fac7da0a41f02a078ed1da0592c93a034683b9fa0e14b9f8fe2b29f5523ed9f4a32869f320947
  | 6, 23 => 0xaecff793ae80fad8ae784451ae351fe5ae067046add41612ad77d192ad3c6ac9ad1676f6ad1209e4ad0b0785acf6cbffaba02b39ab4ab767ab28593aab247a0aab05189daaf9000ca9f2dfcca9144833a8ef6788a8dc3d2aa8d4838da8b62d11a89ea1a6a896f82ea80500a9a7db6f13a7c2f94ea7acd80aa77141f3a6e104f1
  | 6, 24 => 0xb58d0988b5584032b50688d7b4b36524b48604f7b44094c1b400b832b3f6a2c9b3cc5e4eb2eb5ac6b2c3b5dcb2a74920b2847900b24e3343b226e5efb21bae55b215fff6b2078ac6b1d94886b1d925d4b1ce2be3b1b7b581b1855735b0da945db0c428e2b0c00f3fb07e8a18b00a5470b0085d9dafa75f46af7f4893af6b238b
  | 6, 25 => 0xbb35a508bb1b1b2abaf52f36bad1b1adbacd980abac3f872ba941629ba8c12e3ba7631a8ba5f46edba3e96f4b9f8f70cb9d0e396b9425225b8a830e4b83a2d67b8284b3ab81c6b3eb81c32b3b81b946bb7e19eddb7b8bc18b7b2254db77fce53b775abdeb7509ec3b74fc71db6fee7fbb5d12fafb5cd646cb5c708b6b5a36c6e
  | 6, 26 => 0xc1d910fac181f5b1c178beeac150cc87c1138e18c0da67c1c0b123dbc048d0aec03d69edbfc93c72bfb0f539bebfb80fbea1084fbe9adbd2be27ee3ebe1e6c34bdd78910bdc2bbd8bda2898abce3c65cbcd01f45bcce04adbcca103ebcb279edbc9e74bfbc7c4d52bc346ebabbff0766bb96c7e7bb8a0085bb530322bb407a31
  | 6, 27 => 0xcc54fef3cbe660b6cb9ff4f6cb659d39caeb1bf9cad859e7ca565979ca3361fdca1dff61c9152f86c8c41a7cc7edc6c2c79fb972c7904932c714b875c6d79909c62a9556c60c9031c5c1d2d1c54e02fcc4dfb6f5c350fa8bc306ef88c2e5e050c2a2d73dc2784df6c2477628c23fdce6c23f7ff7c230f600c22cc684c21cdb27
  | 6, 28 => 0xd051cb62d0381e21d026b5b5d0120e08cfffed44cfacd378cf765009cf6aed48cf0c59fecefece76ceef0d48ced62fc4ceaef228ce79aab1ce797797ce5115bbce35c733ce1a87d8ce0e39e2cdf4feefcd5e8356cd4e3f8fcd47a6cccd42a89acd1a7988cd14e3a3cce43b8accca0d49ccc3c777ccaa3bd3cc766a2ecc6eacd2
  | 6, 29 => 0xd6f9731fd6ca5af9d6664e5bd65f7cbbd5e23c5ed59af5d9d58cd345d5867211d54c7f2fd529a30cd4efc184d4e9396ad4984bc0d4966f8fd485cb79d45efcffd42b882cd3f31c2cd3b54369d398ba4ed387ab5dd3696125d331cb6ad2a6985ed2641258d254e103d1b77f3ed168036bd150e97ed0fe0d60d0a6c4dcd06b5e13
  | 6, 30 => 0xde1063d6de00a4f7ddc2cc34dd953428dd9278fbdd6dc4f8dcff4d65dccdce6adc831341dc7c170fdbd1a26cdb93dc54db68d092db5e9e54db1189b4da88a5bdda5f542dda2c9f33da2b19c8da1ad2eada0096b1d94ec03cd94af18fd92a0cdad896f25bd8396a11d82009d9d81c34fbd807c749d7da6b0fd775759bd7394054
  | 6, 31 => 0xe747b650e7268371e6ac244de68abbdbe6730ecae600c4fde5766972e50af8a3e4b1cc60e430bb48e425f135e37e9a5ee3466e4ee3009da1e29c5b28e2770861e2473fe5e23f07e6e22d92a4e201a11be1d84293e1668f32e13020bee0ce3769e0713bebdf7274a9df585fa8defd4a4fdedebb11debf81ccde935444de567757
  | 6, 32 => 0xee7c3637ee6e6d73ee6b6089ee4d2741ee4915f1ee456adeee31ad3cedfc70daed63a734ecc39134ec54c8b0ebc5d40aeb8886a5eb2c9224eb283a89eb10e3f7eafb3415eae827bbead38e7aeac157d8eab43049eaacdb82e9a3571fe98cd6f7e92fe1b0e8e7e13fe84da83fe81deca1e7ec5062e7e2a899e7b87961e7a3f116
  | 6, 33 => 0xf571b900f52a7272f50b27cdf4f1caf1f4d4118ef4ce312ef4c9bb94f489dfbcf4491af4f3e7deeef3ca8d2bf3bedc59f376d37bf33073f9f30e0dc5f2d57ae2f263d112f217f9ccf1f9d92df1dc1266f1cf5f1ef1c8b224f1c6022cf15f8c43f1467315f10d7994f0c53415f06020d5efc40a05ef93b11cef54bfb3ef4dbcc9
  | 6, 34 => 0xfedbb9f9fe5730fcfe4a030efe263bf0fdf6f718fdf567b9fc9f84dbfc758e93fc4ba27bfc2e739bfbc49862fb9551f2fb4efd23f9e541ccf9e09d35f92c9c7ef8f52790f8a6b582f89db0f0f879cfb3f8650eb1f80b01a3f8010fb7f7e4071df7adac59f7a7f9daf708b46ff6fc1d18f6b50220f6ae1bd1f63aecaff6097dfe
  | 6, 35 => 0xff8d8458ff6e7e57ff564421
  | 7, 0 => 0x84376a7080e473607cb98e00748af4306dd4ec906c5f6c206830f88065ea41005814f5c055ab4bb054345320535953905161603050ff182050c120404fc2879046a9c7a041f7421041aff7303dd227803d8c8b8033e38a9021e6873020163fc014c8547012a6b0600f93fee00e42f0400c71ae30087b3ad0056b4f700316703
  | 7, 1 => 0x1226db861207f82e12066cf311a7bf64116f6074113680f110fcf2de10d37f8d10bfc7190f81eac70ed873ea0e42357f0e2e9d9e0e1745970dfffec40de7a25b0dd15f9b0d66a1c20cc220be0c531cba0bfc81030b2f6f1c0b0c93f80acaee470aa6df850a8f877e0a8e56a50a2f14e9090b11b608b52c23089dd41c0874c2ea
  | 7, 2 => 0x1a28e5b21a2121621a0ff1cd19e733cf19e0c49c18e0778218494408183c266918373250183719541824ce62181e897617e732de17d016db179ffe471724004b16f56942167bf5551660a58516590683160a09ce15e017b8158d4a1c156aaba414675321142db812133299fc12d96c7212ab5ce712675a051258599f124de990
  | 7, 3 => 0x2540e37724a1ba812491a031245cb9b823ee4d672314ef8622f2676122ecac2222eb24de22835c872054da1f1fe4aefc1fb1eae41f9ae6641f9a92dd1f913c211f7fe3391f6a299a1f6366c51ee177431e1888cb1db0a3cb1db08acf1d7fce491d71b3631d59d0081c13324d1c12d4c41bb40ddf1b9221171b298a151a38eb2a
  | 7, 4 => 0x2ff9b5132f96dd172f33f1112ea76cf52e9f7cb12e21d7b92cf8ada92cb5b9932b6411e22b43f4a12b0abcfc2adddc3929a81ba82981a05429793814293fb0a32937aaa6291f81f8288ce79b28808ce0285d646628430b4b283e38ae27be2c9627a0ef50279cf766270a3a6c26bba31e266c2125260bcde425a47178259fa9e2
  | 7, 5 => 0x3ac884e63a9ed7c43a825c1e3a20eb1f394ce31038490dc53799e5fb36972f04365e24f8363f322a36292e90358a7e953573268e356f35ca34d7ac90346e722433cee782335861fa32ad8209329f462f327db107326052f5323c561f323b4df4322f2b0e31fe505431eb68753114896730d6ebc630ca86e930c89683301956af
  | 7, 6 => 0x44767649446135ab445d821343b27854430ed8ef42e14b8642d259564284c2e7425d64334235c69d417b97aa4174984a413ca59340e6eb5440cf934d406bb0d14053b0084018493f3fb1b4a13fb195153f9a5c9a3f8967143f80af593df5cf2d3decda313dc5adf93d7f98063c3cb3d93c129e813bfb26cf3bf1179d3bdde252
  | 7, 7 => 0x4b63db9f4b160bdd4af428974a9626434a8af0cc4a80015d4a4705d54a25d20a49ae88ab49a7e56549a54e804996efdf4958f2b9491e204d48febad148a0268d488e4dfb486400ac48341ea8481ea3134814320647fe346247e1723e477e461447030a5546f673d446e682fa45e5224c4553ccc0450c84c244e9583244a072ba
  | 7, 8 => 0x5473b085546e3be15423f4895405df1053aa107d52f7e590521fe6b3520bbd2d51b85d1b51a70998519b9685511da9e050765cbd4ff2ab174fc1010c4fbb227c4fae3ac94f33bace4f27fa264ee304304ec470664e2f6bc04e07bf764dc4e82a4dad90234da89e9a4c7e2b034c49d1c74c436fab4ba03c0d4b92cb8f4b822115
  | 7, 9 => 0x60d5755d60b2ee2260ab476c60a8b2b5603ab23a5fb7952f5f8b0cbc5f705d185f30dd695f0ea3ce5f02a8f65ed770a05d46ee575d1cf06c5ce5bd3e5bc109d85a8b906a598b0c05598181a859770f28593582f1590df85558bc84e9584588a85815484157ef382857686f925760fbc75731ce96572ec0cc5690478856484445
  | 7, 10 => 0x68b51bdc68af30a06861b109684ad5eb67e2a43267742a36673ad5a3671c6f9f6719ba56670d341166f63d9166d1c86a66b689756622243065f0f0d065ac255865a21870659f3975651eb59564f4acfb64dc778564a41137646f0df163b24211634cf894629661e762605c54625f2eb961a3af4c6157e45a613f57616117f056
  | 7, 11 => 0x6f79f83b6f5a15596f38a1186ed615906eb6428c6e9ed5596e5b6c766d768d446d4103436d3456896cf655376ca3eab26c95e7146c82a8476c6cb7846c2f78856c1d73226c1619d96c031b556bf23a226bae49666b73ef6a6b6a624b6b5ca9106adc67a56a5727386a3afd2b6a0086c069fd07c369e9d60f69646cfe68d07941
  | 7, 12 => 0x7768394f7733160e76b95f0d7683db1d76275e7d75e6b39a7577eb167571a62b75664f807563a06d7555a7d77509711a74b7b40e7419af2d740449c673e27bff733fdf9d7310fe9472f7af4d72c9a69e728a05a2721fa4ed71c5759a71ac3eb6719bb1ca719b60427180813f70d61a8b707e13507061b73e7041183c6fecde05
  | 7, 13 => 0x80ab1129804584167ff6e7ed7fdd0d107fae93cb7f8ad6797f6c01c77f30a7267f29cb0c7ef8c7d17e8daf8d7e873d6d7da0c0687d9177637d8ed9967d075d707cedaf917cbdc5fd7c8e27cd7bd3269c7b98f8c17b7fd5807acc129b7987810679814b65794cfd1778aa74eb786a0d47785037fe781cee5f77aeff5b778c07df
  | 7, 14 => 0x8ad04a5d8aad38cc8aa24a628a530ce189ffeda789f242de89bb0fb0890f552588b4e59988b09700880ecf19872519e186d566a186546ac98612340e85b6e9fe857b6cd884d7728c84b33cdc841e1d0a83bed6908391264d82e0578482b7fdb68202991181c922f281bc8826819990aa8197d09d8144180f80fd458180abb70f
  | 7, 15 => 0x96f1847896d5d93296576cce94ed02b0944dbaba941978ea93f7222b93ea4bb993e245bc93994e3f9391ddb292c6434292af85ef92878d9f925c075891e9961291c8d15c91b3082f9165449790628da08f795f228f7391358e839c508e70da3e8e2a087b8e1115a88e0675968cc632a28ca4d73b8c7a2a2f8bd6abbd8b8f79cf
  | 7, 16 => 0x9ff84e4d9fad55c19f8586a99f78cf569f14e6d59efa8b7b9ee7e8d69ee60c669eceb45f9e4e780c9dfd77759df7d4849de7d6459d8922389ced794e9cd6d5429cb3efcb9c93e5cb9c6307359b46f6469b3b23d49ac6b9f39a2587959a1cddf399f7fd12997bf426995542e4985900559854df6d9837914697d578d3977d658a
  | 7, 17 => 0xa8c701dea8b62d11a7a1650da79f900fa794cdb6a7177fc5a6f83cfba6b785d2a6991df8a6704ff6a5f25e98a571bfc8a56d98ffa5674ebba4767442a466b7c0a45ed751a409bc42a34d9063a320ea05a2b0aa6aa26162c2a22cac73a1f57945a1eef7aea1ea01afa1e3019ea142f557a110e051a0fd0f3ea05e935ba034683b
  | 7, 18 => 0xb0c428e2b0884115b07e8a18af8a6984af7f4893aefa264daea9644eae80a812ae6fcbf9ae681293ae59d82fae0c4b75ad990892ad3c6ac9ad3b39f0ad0e3f31ace4ad62ac632c3cac335383ab726834ab4ab767aaf9000caa983364a9efe5bda9868118a980b4d2a972da0da958c619a92d3b43a90f1ee2a8dc3d2aa8cb6523
  | 7, 19 => 0xbad1b1adba4eb269ba469c28ba03f95eb9d38204b97d5a86b907af18b8d6630ab840bf77b74549e7b721d281b71ccc1fb71bc7fcb6f50d0eb69a8b28b5a36c6eb585e972b567df75b542b186b40fff2eb3a293a6b35cf18fb31ae7a0b2cf532db2ca5329b2a0db4ab25e1eddb241edf2b1e19648b1c89b19b16d18acb0db80e9
  | 7, 20 => 0xc409706dc4065bc7c3cf6d1bc37610e9c36085eac3584f52c350fa8bc3351fcfc31dfeb2c2eec478c2e699d6c2477628c214a865c1d8d7ebc1cabdb8c0ab4509c07d7393c070761ac05d8716bfdbcea2bfad1f7ebf3159cabef6cc01be918c77bcca103ebc8da7e7bc48e3a7bbed5e4abbe38c40bb6f0de8bb462cb0bb407a31
  | 7, 21 => 0xcfacd378cfa59fb4ced39df4ceb8ee50ce860bfacdb7a047cd64f450cccda0bfcc6c4ceacc40c60fcc39f72dcc365c88cb4bdfdbca1f7a66c989a53fc97fe3ecc95a2c79c9588fd6c90454ccc856898dc855f747c78e19e0c6c5feccc67019b3c62a9556c5f1150bc5c5b52cc5980829c564c46fc4fe00bbc4ce392ec48df258
  | 7, 22 => 0xd8b5a32ad8856249d82009d9d7936723d77743c5d745ad01d7037646d6f4d6cbd6ca5af9d69c9114d6560744d5e9cec3d5cbacf0d5bd29fcd4efc184d4dc0e59d485cb79d479ee8ed46a2028d3f31c2cd387ab5dd3709806d2549b14d240dc97d22c0712d22bcc64d19ba2abd17c3e71d0cfb807d07a1947d051cb62cfe8e7e0
  | 7, 23 => 0xe0ecc05de0e44302e0c605afe0a6dc44e07d3d50dfdf68eedfc6b5f9de915634de64feebde1063d6de01a701ddfed3c4ddd51fcedd5c84e9dd2dce39dcc3932adcbf1e7cdc7ce7c1dc21dfb9db7b2059db6ad187db3333a1db03280cda79e8e8da7715abda2b3424d9927e03d9376063d9264351d9116726d8f529a8d8e126bf
  | 7, 24 => 0xeb70c052eb4d09d8eaf1cbcdead62392eaab17ade999aa51e969458ee922eb2ee8920597e84efaece847114ae8197a18e80c5c8fe7e93d5ee7b87961e6fff0c9e6cca747e6a37f4de68a708ce65d478ae652acf8e5e2a32fe59db4cde5080a54e4217b95e30eb178e2c52c8ae2473fe5e1ff3257e1af0fdae1756136e0fb9b09
  | 7, 25 => 0xf9191fd1f91130e3f79d0bc3f68117bef62f7eebf5e441d0f5872369f5267cb9f4ce312ef3e7deeef3c4dcabf34dd0aff3169d81f2679048f1d4dd71f0b4a2c1f0807215f07da136f079e304f05a736eef82210aef15517aeee9fad7ee9070d9ee4850abee426bc2ee003507ed7ce259ecdfc67deca489bdec69b2b2ebd6b905
  | 7, 26 => 0xfe8d168dfe0944b4fdef63edfd8784effd5a064bfd1c65aefd061c30fc758e93fc512ec0fc2e739bfc21d113fbcb6b58fb8895c5fb79d6ccfaecc4d2faa144d7fa8dfae0f9deb1e1f9b9a8eaf9ac21d6
  | 8, 0 => 0x97d578d394ed02b093ea4bb98e2a087b80458416778c07df6f79f83b6b6a624b629661e7625f2eb95731ce964f27fa264e07bf764dad902347fe346245e5224c4174984a4018493f3f9a5c9a3573268e322f2b0e22eb24de1f9a92dd1db0a3cb19e0c49c1824ce620e2e9d9e0e1745970bfc81030a8f877e089dd41c06c5f6c2
  | 8, 1 => 0xebd6b905e0e44302ddfed3c4dcbf1e7cdc7ce7c1ced39df4c78e19e0bef6cc01b0c428e2aefa264dad0e3f31a571bfc89eceb45f
  | 9, 0 => 0xe174597
  | _, _ => 0

def wireAt (k i : Nat) : Nat := fld (wireBlock k (i / 16)) 64 (i % 16)
def wire (i : Nat) : Nat := if i < 532 then wireAt 0 i else 0
def wireDecorated (i : Nat) : Nat × Nat × Nat :=
  if i < 532 then (wireAt 0 i, wireAt 1 i, wireAt 2 i) else (0, 0, 0)
def projOk (i : Nat) : Bool :=
  wireAt 1 i == projBit r1s (wireAt 0 i) && wireAt 2 i == projBit r2s (wireAt 0 i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_0 : ∀ i, 0 ≤ i → i < 48 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_48 : ∀ i, 48 ≤ i → i < 96 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 48 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_96 : ∀ i, 96 ≤ i → i < 144 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 96 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_144 : ∀ i, 144 ≤ i → i < 192 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_192 : ∀ i, 192 ≤ i → i < 240 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 192 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_240 : ∀ i, 240 ≤ i → i < 288 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 240 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_288 : ∀ i, 288 ≤ i → i < 336 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 288 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_336 : ∀ i, 336 ≤ i → i < 384 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 336 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_384 : ∀ i, 384 ≤ i → i < 432 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 384 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_432 : ∀ i, 432 ≤ i → i < 480 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 432 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_480 : ∀ i, 480 ≤ i → i < 528 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 48 480 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allProjOk_528 : ∀ i, 528 ≤ i → i < 532 → projOk i = true :=
  span_ok (by decide +kernel : span (projOk) 4 528 = true)
private theorem allProjOk : ∀ i, 0 ≤ i → i < 532 → projOk i = true := (range_split (range_split (range_split (range_split allProjOk_0 allProjOk_48) (range_split allProjOk_96 allProjOk_144)) (range_split (range_split allProjOk_192 allProjOk_240) (range_split allProjOk_288 allProjOk_336))) (range_split (range_split allProjOk_384 allProjOk_432) (range_split allProjOk_480 allProjOk_528)))

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

private theorem wireDecorated_eq (i : Nat) :
    wireDecorated i = (wire i, projBit r1s (wire i), projBit r2s (wire i)) := by
  unfold wireDecorated wire
  split
  · next hi =>
    have h := allProjOk i (Nat.zero_le i) hi
    simp only [projOk, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]

def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wire (fld ids 10 0) :: stateWires n (ids >>> 10)
def stateDecorated : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDecorated (fld ids 10 0) :: stateDecorated n (ids >>> 10)
def stateBits (s i : Nat) : Nat := fld (stateBlock s (i / 16)) 84 (i % 16)
def SS (s i : Nat) : List Nat := stateWires (stateBits s i &&& 15) (stateBits s i >>> 4)
def SD (s i : Nat) : List (Nat × Nat × Nat) := stateDecorated (stateBits s i &&& 15) (stateBits s i >>> 4)
private theorem stateDecorated_eq (n ids : Nat) :
    stateDecorated n ids = (stateWires n ids).map (fun w => (w, projBit r1s w, projBit r2s w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateDecorated, stateWires, wireDecorated_eq, ih]
private theorem SD_eq (s i : Nat) :
    SD s i = (SS s i).map (fun w => (w, projBit r1s w, projBit r2s w)) := stateDecorated_eq _ _

def htAt (s i : Nat) : Nat := fld (hashBlock s (i / 32)) 32 (i % 32)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (ws : List Nat) : Nat := idxH s (hk 0 ws)
def pool6 : List Nat := [66010328468237, 15432255674637, 7735825869069, 9956475088395, 40720703104809, 58489872913939, 28626428759307, 28707713256214]
def noCut (_ _ : Nat) (_ : List Nat) : Bool := false
def blocked (s i : Nat) : Bool := bar dom_63 goal pairs r1s r2s mp SD SS NN htAt idxH id 0 pool6 noCut s i

private theorem blocked_0 : ∀ i, 0 ≤ i → i < 0 → blocked 0 i = true := by omega
private theorem blocked_1 : ∀ i, 0 ≤ i → i < 0 → blocked 1 i = true := by omega
private theorem blocked_2 : ∀ i, 0 ≤ i → i < 0 → blocked 2 i = true := by omega
private theorem blocked_3 : ∀ i, 0 ≤ i → i < 0 → blocked 3 i = true := by omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_4_0 : ∀ i, 0 ≤ i → i < 12 → blocked 4 i = true :=
  span_ok (by decide +kernel : span (blocked 4) 12 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_4_12 : ∀ i, 12 ≤ i → i < 24 → blocked 4 i = true :=
  span_ok (by decide +kernel : span (blocked 4) 12 12 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_4_24 : ∀ i, 24 ≤ i → i < 36 → blocked 4 i = true :=
  span_ok (by decide +kernel : span (blocked 4) 12 24 = true)
private theorem blocked_4 : ∀ i, 0 ≤ i → i < 36 → blocked 4 i = true := (range_split (range_split blocked_4_0 blocked_4_12) blocked_4_24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_0 : ∀ i, 0 ≤ i → i < 12 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_12 : ∀ i, 12 ≤ i → i < 24 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 12 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_24 : ∀ i, 24 ≤ i → i < 36 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 24 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_36 : ∀ i, 36 ≤ i → i < 48 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 36 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_48 : ∀ i, 48 ≤ i → i < 60 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 48 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_60 : ∀ i, 60 ≤ i → i < 72 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 60 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_72 : ∀ i, 72 ≤ i → i < 84 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 72 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_84 : ∀ i, 84 ≤ i → i < 96 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 84 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_96 : ∀ i, 96 ≤ i → i < 108 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 96 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_108 : ∀ i, 108 ≤ i → i < 120 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 108 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_120 : ∀ i, 120 ≤ i → i < 132 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 120 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_132 : ∀ i, 132 ≤ i → i < 144 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 132 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_144 : ∀ i, 144 ≤ i → i < 156 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_156 : ∀ i, 156 ≤ i → i < 168 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 156 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_168 : ∀ i, 168 ≤ i → i < 180 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 168 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_180 : ∀ i, 180 ≤ i → i < 192 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 180 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_192 : ∀ i, 192 ≤ i → i < 204 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 192 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_204 : ∀ i, 204 ≤ i → i < 216 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 12 204 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_5_216 : ∀ i, 216 ≤ i → i < 219 → blocked 5 i = true :=
  span_ok (by decide +kernel : span (blocked 5) 3 216 = true)
private theorem blocked_5 : ∀ i, 0 ≤ i → i < 219 → blocked 5 i = true := (range_split (range_split (range_split (range_split (range_split blocked_5_0 blocked_5_12) (range_split blocked_5_24 blocked_5_36)) (range_split (range_split blocked_5_48 blocked_5_60) (range_split blocked_5_72 blocked_5_84))) (range_split (range_split (range_split blocked_5_96 blocked_5_108) (range_split blocked_5_120 blocked_5_132)) (range_split (range_split blocked_5_144 blocked_5_156) (range_split blocked_5_168 blocked_5_180)))) (range_split (range_split blocked_5_192 blocked_5_204) blocked_5_216))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_0 : ∀ i, 0 ≤ i → i < 12 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_12 : ∀ i, 12 ≤ i → i < 24 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 12 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_24 : ∀ i, 24 ≤ i → i < 36 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 24 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_36 : ∀ i, 36 ≤ i → i < 48 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 36 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_48 : ∀ i, 48 ≤ i → i < 60 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 48 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_60 : ∀ i, 60 ≤ i → i < 72 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 60 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_72 : ∀ i, 72 ≤ i → i < 84 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 72 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_84 : ∀ i, 84 ≤ i → i < 96 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 84 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_96 : ∀ i, 96 ≤ i → i < 108 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 96 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_108 : ∀ i, 108 ≤ i → i < 120 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 108 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_120 : ∀ i, 120 ≤ i → i < 132 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 120 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_132 : ∀ i, 132 ≤ i → i < 144 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 132 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_144 : ∀ i, 144 ≤ i → i < 156 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_156 : ∀ i, 156 ≤ i → i < 168 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 156 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_168 : ∀ i, 168 ≤ i → i < 180 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 168 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_180 : ∀ i, 180 ≤ i → i < 192 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 180 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_192 : ∀ i, 192 ≤ i → i < 204 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 192 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_204 : ∀ i, 204 ≤ i → i < 216 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 204 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_216 : ∀ i, 216 ≤ i → i < 228 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 216 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_228 : ∀ i, 228 ≤ i → i < 240 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 228 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_240 : ∀ i, 240 ≤ i → i < 252 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 240 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_252 : ∀ i, 252 ≤ i → i < 264 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 252 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_264 : ∀ i, 264 ≤ i → i < 276 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 264 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_276 : ∀ i, 276 ≤ i → i < 288 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 276 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_288 : ∀ i, 288 ≤ i → i < 300 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 288 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_300 : ∀ i, 300 ≤ i → i < 312 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 300 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_312 : ∀ i, 312 ≤ i → i < 324 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 312 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_324 : ∀ i, 324 ≤ i → i < 336 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 324 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_336 : ∀ i, 336 ≤ i → i < 348 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 336 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_348 : ∀ i, 348 ≤ i → i < 360 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 348 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_360 : ∀ i, 360 ≤ i → i < 372 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 360 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_372 : ∀ i, 372 ≤ i → i < 384 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 372 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_384 : ∀ i, 384 ≤ i → i < 396 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 384 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_396 : ∀ i, 396 ≤ i → i < 408 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 396 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_408 : ∀ i, 408 ≤ i → i < 420 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 408 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_420 : ∀ i, 420 ≤ i → i < 432 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 420 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_432 : ∀ i, 432 ≤ i → i < 444 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 432 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_444 : ∀ i, 444 ≤ i → i < 456 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 444 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_456 : ∀ i, 456 ≤ i → i < 468 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 456 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_468 : ∀ i, 468 ≤ i → i < 480 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 468 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_480 : ∀ i, 480 ≤ i → i < 492 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 480 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_492 : ∀ i, 492 ≤ i → i < 504 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 492 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_504 : ∀ i, 504 ≤ i → i < 516 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 504 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_516 : ∀ i, 516 ≤ i → i < 528 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 516 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_528 : ∀ i, 528 ≤ i → i < 540 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 528 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_540 : ∀ i, 540 ≤ i → i < 552 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 540 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_552 : ∀ i, 552 ≤ i → i < 564 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 552 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_564 : ∀ i, 564 ≤ i → i < 576 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 564 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_576 : ∀ i, 576 ≤ i → i < 588 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 576 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_588 : ∀ i, 588 ≤ i → i < 600 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 588 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_600 : ∀ i, 600 ≤ i → i < 612 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 600 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_612 : ∀ i, 612 ≤ i → i < 624 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 612 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_624 : ∀ i, 624 ≤ i → i < 636 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 624 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_636 : ∀ i, 636 ≤ i → i < 648 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 636 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_648 : ∀ i, 648 ≤ i → i < 660 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 648 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_660 : ∀ i, 660 ≤ i → i < 672 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 660 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_672 : ∀ i, 672 ≤ i → i < 684 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 672 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_684 : ∀ i, 684 ≤ i → i < 696 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 684 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_696 : ∀ i, 696 ≤ i → i < 708 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 696 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_708 : ∀ i, 708 ≤ i → i < 720 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 708 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_720 : ∀ i, 720 ≤ i → i < 732 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 720 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_732 : ∀ i, 732 ≤ i → i < 744 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 732 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_744 : ∀ i, 744 ≤ i → i < 756 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 744 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_756 : ∀ i, 756 ≤ i → i < 768 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 756 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_768 : ∀ i, 768 ≤ i → i < 780 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 768 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_780 : ∀ i, 780 ≤ i → i < 792 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 780 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_792 : ∀ i, 792 ≤ i → i < 804 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 792 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_804 : ∀ i, 804 ≤ i → i < 816 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 804 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_816 : ∀ i, 816 ≤ i → i < 828 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 816 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_828 : ∀ i, 828 ≤ i → i < 840 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 828 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_840 : ∀ i, 840 ≤ i → i < 852 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 840 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_852 : ∀ i, 852 ≤ i → i < 864 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 852 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_864 : ∀ i, 864 ≤ i → i < 876 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 864 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_876 : ∀ i, 876 ≤ i → i < 888 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 876 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_888 : ∀ i, 888 ≤ i → i < 900 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 888 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_900 : ∀ i, 900 ≤ i → i < 912 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 900 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_912 : ∀ i, 912 ≤ i → i < 924 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 912 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_924 : ∀ i, 924 ≤ i → i < 936 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 924 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_936 : ∀ i, 936 ≤ i → i < 948 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 936 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_948 : ∀ i, 948 ≤ i → i < 960 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 948 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_960 : ∀ i, 960 ≤ i → i < 972 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 960 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_972 : ∀ i, 972 ≤ i → i < 984 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 972 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_984 : ∀ i, 984 ≤ i → i < 996 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 984 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_996 : ∀ i, 996 ≤ i → i < 1008 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 996 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1008 : ∀ i, 1008 ≤ i → i < 1020 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1008 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1020 : ∀ i, 1020 ≤ i → i < 1032 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1020 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1032 : ∀ i, 1032 ≤ i → i < 1044 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1032 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1044 : ∀ i, 1044 ≤ i → i < 1056 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1044 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1056 : ∀ i, 1056 ≤ i → i < 1068 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1056 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1068 : ∀ i, 1068 ≤ i → i < 1080 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1068 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1080 : ∀ i, 1080 ≤ i → i < 1092 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1080 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1092 : ∀ i, 1092 ≤ i → i < 1104 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1092 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1104 : ∀ i, 1104 ≤ i → i < 1116 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 12 1104 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_6_1116 : ∀ i, 1116 ≤ i → i < 1123 → blocked 6 i = true :=
  span_ok (by decide +kernel : span (blocked 6) 7 1116 = true)
private theorem blocked_6 : ∀ i, 0 ≤ i → i < 1123 → blocked 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split blocked_6_0 blocked_6_12) (range_split blocked_6_24 blocked_6_36)) (range_split (range_split blocked_6_48 blocked_6_60) (range_split blocked_6_72 blocked_6_84))) (range_split (range_split (range_split blocked_6_96 blocked_6_108) (range_split blocked_6_120 blocked_6_132)) (range_split (range_split blocked_6_144 blocked_6_156) (range_split blocked_6_168 blocked_6_180)))) (range_split (range_split (range_split (range_split blocked_6_192 blocked_6_204) (range_split blocked_6_216 blocked_6_228)) (range_split (range_split blocked_6_240 blocked_6_252) (range_split blocked_6_264 blocked_6_276))) (range_split (range_split (range_split blocked_6_288 blocked_6_300) (range_split blocked_6_312 blocked_6_324)) (range_split (range_split blocked_6_336 blocked_6_348) (range_split blocked_6_360 blocked_6_372))))) (range_split (range_split (range_split (range_split (range_split blocked_6_384 blocked_6_396) (range_split blocked_6_408 blocked_6_420)) (range_split (range_split blocked_6_432 blocked_6_444) (range_split blocked_6_456 blocked_6_468))) (range_split (range_split (range_split blocked_6_480 blocked_6_492) (range_split blocked_6_504 blocked_6_516)) (range_split (range_split blocked_6_528 blocked_6_540) (range_split blocked_6_552 blocked_6_564)))) (range_split (range_split (range_split (range_split blocked_6_576 blocked_6_588) (range_split blocked_6_600 blocked_6_612)) (range_split (range_split blocked_6_624 blocked_6_636) (range_split blocked_6_648 blocked_6_660))) (range_split (range_split (range_split blocked_6_672 blocked_6_684) (range_split blocked_6_696 blocked_6_708)) (range_split (range_split blocked_6_720 blocked_6_732) (range_split blocked_6_744 blocked_6_756)))))) (range_split (range_split (range_split (range_split (range_split blocked_6_768 blocked_6_780) (range_split blocked_6_792 blocked_6_804)) (range_split (range_split blocked_6_816 blocked_6_828) (range_split blocked_6_840 blocked_6_852))) (range_split (range_split (range_split blocked_6_864 blocked_6_876) (range_split blocked_6_888 blocked_6_900)) (range_split (range_split blocked_6_912 blocked_6_924) (range_split blocked_6_936 blocked_6_948)))) (range_split (range_split (range_split (range_split blocked_6_960 blocked_6_972) (range_split blocked_6_984 blocked_6_996)) (range_split (range_split blocked_6_1008 blocked_6_1020) (range_split blocked_6_1032 blocked_6_1044))) (range_split (range_split (range_split blocked_6_1056 blocked_6_1068) (range_split blocked_6_1080 blocked_6_1092)) (range_split blocked_6_1104 blocked_6_1116)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_0 : ∀ i, 0 ≤ i → i < 12 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_12 : ∀ i, 12 ≤ i → i < 24 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 12 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_24 : ∀ i, 24 ≤ i → i < 36 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 24 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_36 : ∀ i, 36 ≤ i → i < 48 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 36 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_48 : ∀ i, 48 ≤ i → i < 60 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 48 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_60 : ∀ i, 60 ≤ i → i < 72 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 60 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_72 : ∀ i, 72 ≤ i → i < 84 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 72 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_84 : ∀ i, 84 ≤ i → i < 96 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 84 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_96 : ∀ i, 96 ≤ i → i < 108 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 96 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_108 : ∀ i, 108 ≤ i → i < 120 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 108 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_120 : ∀ i, 120 ≤ i → i < 132 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 120 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_132 : ∀ i, 132 ≤ i → i < 144 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 132 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_144 : ∀ i, 144 ≤ i → i < 156 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_156 : ∀ i, 156 ≤ i → i < 168 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 156 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_168 : ∀ i, 168 ≤ i → i < 180 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 168 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_180 : ∀ i, 180 ≤ i → i < 192 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 180 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_192 : ∀ i, 192 ≤ i → i < 204 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 192 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_204 : ∀ i, 204 ≤ i → i < 216 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 204 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_216 : ∀ i, 216 ≤ i → i < 228 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 216 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_228 : ∀ i, 228 ≤ i → i < 240 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 228 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_240 : ∀ i, 240 ≤ i → i < 252 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 240 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_252 : ∀ i, 252 ≤ i → i < 264 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 252 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_264 : ∀ i, 264 ≤ i → i < 276 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 264 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_276 : ∀ i, 276 ≤ i → i < 288 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 276 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_288 : ∀ i, 288 ≤ i → i < 300 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 288 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_300 : ∀ i, 300 ≤ i → i < 312 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 300 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_312 : ∀ i, 312 ≤ i → i < 324 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 312 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_324 : ∀ i, 324 ≤ i → i < 336 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 324 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_336 : ∀ i, 336 ≤ i → i < 348 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 336 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_348 : ∀ i, 348 ≤ i → i < 360 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 348 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_360 : ∀ i, 360 ≤ i → i < 372 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 360 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_372 : ∀ i, 372 ≤ i → i < 384 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 372 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_384 : ∀ i, 384 ≤ i → i < 396 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 384 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_396 : ∀ i, 396 ≤ i → i < 408 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 396 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_408 : ∀ i, 408 ≤ i → i < 420 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 408 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_420 : ∀ i, 420 ≤ i → i < 432 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 420 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_432 : ∀ i, 432 ≤ i → i < 444 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 432 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_444 : ∀ i, 444 ≤ i → i < 456 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 444 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_456 : ∀ i, 456 ≤ i → i < 468 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 456 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_468 : ∀ i, 468 ≤ i → i < 480 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 468 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_480 : ∀ i, 480 ≤ i → i < 492 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 480 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_492 : ∀ i, 492 ≤ i → i < 504 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 492 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_504 : ∀ i, 504 ≤ i → i < 516 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 504 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_516 : ∀ i, 516 ≤ i → i < 528 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 516 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_528 : ∀ i, 528 ≤ i → i < 540 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 528 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_540 : ∀ i, 540 ≤ i → i < 552 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 540 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_552 : ∀ i, 552 ≤ i → i < 564 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 552 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_564 : ∀ i, 564 ≤ i → i < 576 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 564 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_576 : ∀ i, 576 ≤ i → i < 588 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 576 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_588 : ∀ i, 588 ≤ i → i < 600 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 588 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_600 : ∀ i, 600 ≤ i → i < 612 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 600 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_612 : ∀ i, 612 ≤ i → i < 624 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 612 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_624 : ∀ i, 624 ≤ i → i < 636 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 624 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_636 : ∀ i, 636 ≤ i → i < 648 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 636 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_648 : ∀ i, 648 ≤ i → i < 660 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 648 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_660 : ∀ i, 660 ≤ i → i < 672 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 660 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_672 : ∀ i, 672 ≤ i → i < 684 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 672 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_684 : ∀ i, 684 ≤ i → i < 696 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 684 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_696 : ∀ i, 696 ≤ i → i < 708 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 696 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_708 : ∀ i, 708 ≤ i → i < 720 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 708 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_720 : ∀ i, 720 ≤ i → i < 732 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 720 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_732 : ∀ i, 732 ≤ i → i < 744 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 732 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_744 : ∀ i, 744 ≤ i → i < 756 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 744 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_756 : ∀ i, 756 ≤ i → i < 768 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 756 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_768 : ∀ i, 768 ≤ i → i < 780 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 768 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_780 : ∀ i, 780 ≤ i → i < 792 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 780 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_792 : ∀ i, 792 ≤ i → i < 804 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 792 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_804 : ∀ i, 804 ≤ i → i < 816 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 804 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_816 : ∀ i, 816 ≤ i → i < 828 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 816 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_828 : ∀ i, 828 ≤ i → i < 840 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 828 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_7_840 : ∀ i, 840 ≤ i → i < 852 → blocked 7 i = true :=
  span_ok (by decide +kernel : span (blocked 7) 12 840 = true)
private theorem blocked_7 : ∀ i, 0 ≤ i → i < 852 → blocked 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split blocked_7_0 blocked_7_12) (range_split blocked_7_24 blocked_7_36)) (range_split (range_split blocked_7_48 blocked_7_60) (range_split blocked_7_72 blocked_7_84))) (range_split (range_split (range_split blocked_7_96 blocked_7_108) (range_split blocked_7_120 blocked_7_132)) (range_split (range_split blocked_7_144 blocked_7_156) (range_split blocked_7_168 blocked_7_180)))) (range_split (range_split (range_split (range_split blocked_7_192 blocked_7_204) (range_split blocked_7_216 blocked_7_228)) (range_split (range_split blocked_7_240 blocked_7_252) (range_split blocked_7_264 blocked_7_276))) (range_split (range_split (range_split blocked_7_288 blocked_7_300) (range_split blocked_7_312 blocked_7_324)) (range_split (range_split blocked_7_336 blocked_7_348) (range_split blocked_7_360 blocked_7_372))))) (range_split (range_split (range_split (range_split (range_split blocked_7_384 blocked_7_396) (range_split blocked_7_408 blocked_7_420)) (range_split (range_split blocked_7_432 blocked_7_444) (range_split blocked_7_456 blocked_7_468))) (range_split (range_split (range_split blocked_7_480 blocked_7_492) (range_split blocked_7_504 blocked_7_516)) (range_split (range_split blocked_7_528 blocked_7_540) (range_split blocked_7_552 blocked_7_564)))) (range_split (range_split (range_split (range_split blocked_7_576 blocked_7_588) (range_split blocked_7_600 blocked_7_612)) (range_split (range_split blocked_7_624 blocked_7_636) (range_split blocked_7_648 blocked_7_660))) (range_split (range_split (range_split blocked_7_672 blocked_7_684) (range_split blocked_7_696 blocked_7_708)) (range_split (range_split blocked_7_720 blocked_7_732) (range_split blocked_7_744 blocked_7_756)))))) (range_split (range_split (range_split blocked_7_768 blocked_7_780) (range_split blocked_7_792 blocked_7_804)) (range_split (range_split blocked_7_816 blocked_7_828) blocked_7_840)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_8_0 : ∀ i, 0 ≤ i → i < 12 → blocked 8 i = true :=
  span_ok (by decide +kernel : span (blocked 8) 12 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_8_12 : ∀ i, 12 ≤ i → i < 24 → blocked 8 i = true :=
  span_ok (by decide +kernel : span (blocked 8) 12 12 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_8_24 : ∀ i, 24 ≤ i → i < 36 → blocked 8 i = true :=
  span_ok (by decide +kernel : span (blocked 8) 12 24 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_8_36 : ∀ i, 36 ≤ i → i < 45 → blocked 8 i = true :=
  span_ok (by decide +kernel : span (blocked 8) 9 36 = true)
private theorem blocked_8 : ∀ i, 0 ≤ i → i < 45 → blocked 8 i = true := (range_split (range_split blocked_8_0 blocked_8_12) (range_split blocked_8_24 blocked_8_36))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocked_9 : ∀ i, 0 ≤ i → i < 1 → blocked 9 i = true :=
  span_ok (by decide +kernel : span (blocked 9) 1 0 = true)

private theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, blocked s i = true := by
  interval_cases s
  · exact fun i hi => blocked_0 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_1 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_2 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_3 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_4 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_5 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_6 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_7 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_8 i (Nat.zero_le i) hi
  · exact fun i hi => blocked_9 i (Nat.zero_le i) hi

private theorem rootFound : span (fun s => found SS NN idx s initWires) 5 5 = true := by decide +kernel
private theorem properFails :
    ∀ ws ∈ initWires.sublists, ws ≠ initWires → unorientedCov pairs ws = false := by decide +kernel

private theorem noRun (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goal s initWires) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h
    change 6 ≤ s + 1 at hl
    omega
  have hr := span_ok rootFound s hmin (by omega)
  rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hr
  exact bar_all (T := goal_63) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel)
    (fun h => h) (by simp [noCut]) checked s hs _ hr.1 (Run.perm hr.2 h)

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist initWires ∧ ws.Perm zs := by
    refine ⟨initWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : initWires.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = initWires
  · subst heq; exact noRun s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairs (by decide +kernel) hrun'
    have hbad := properFails zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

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

def fn (x : Fin 6 → Bool) : Bool :=
  (16918030114510907392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 14]⟩]
   , 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

private theorem table_agrees : ∀ r : Fin 64, goal_63.testBit r.val = fn (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → 10 ≤ t :=
  lower_to_circuit6 fn goal_63 10 table_agrees (by unfold IsConst; decide) noCircuit

end PEqualNP.Outside.V_meta_77660__k10_aux

theorem PEqualNP.Outside.V_meta_77660__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510907392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510907392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77660__k10_aux.upper, PEqualNP.Outside.V_meta_77660__k10_aux.lower⟩
