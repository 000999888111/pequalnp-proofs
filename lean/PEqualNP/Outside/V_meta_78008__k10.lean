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

namespace PEqualNP.Outside.V_meta_78008__k10_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff000000ff
def goal_23 : Nat := 0xe8e8e8e8c0c0c0c0e8e8e8e8c0c0c0c0e8e8e8e8c0c0c0c0e8e8e8e8c0c0c0c0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xaa88aa8888008800aa88aa8888008800aa88aa8888008800aa88aa8888008800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_29 : Nat := 0x333300003333
def goal_29 : Nat := 0xaaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xeae8eae8e8c0e8c0eae8eae8e8c0e8c0eae8eae8e8c0e8c0eae8eae8e8c0e8c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f0000000000000f0f
def goal_43 : Nat := 0xaa88aa88aa88aa888800880088008800aa88aa88aa88aa888800880088008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xeac8eac8eac8eac8e8c0e8c0e8c0e8c0eac8eac8eac8eac8e8c0e8c0e8c0e8c0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xe8e8e8e8c8c8c8c8e8e8e8e8c0c0c0c0e8e8e8e8c8c8c8c8e8e8e8e8c0c0c0c0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xaa88aa88aa88aa88aa88aa8888008800aa88aa88aa88aa88aa88aa8888008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333000033330000333300003333
def goal_61 : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0a000a000aaa0aaa0aa00aa00aaa0aaa0a000a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeae8eae8eac8eac8eae8eae8e8c0e8c0eae8eae8eac8eac8eae8eae8e8c0e8c0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S15_pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def S15_r1sG : List Nat := [2, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12]
def S15_r2sG : List Nat := [6, 7, 11, 6, 7, 13, 11, 13, 11, 14, 13, 14]
def S15_mpG : Nat := 0xfff
def S15_pool6G : List Nat := []
def S15_xsM : List Nat := roots_15.map (· &&& dom_15)
def S15_goalM : Nat := goal_15 &&& dom_15
def S15_NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def S15_HT : Nat → Nat → Nat
  | 2, 0 => 0x6489860d
  | 3, 0 => 0x6489860d5a09177657e3d3b0
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def S15_dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000aaaa000000000000f0f0000000000000cccc000000000000aa00
  | _, _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0x883888488b4
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def S15_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S15_wireAt (i : Nat) : Nat := sprW (fld (S15_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S15_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireAt (fld ids 3 0) :: S15_stateWires n (ids >>> 3)
def S15_S (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWires (packed &&& 15) (packed >>> 4)

def S15_wireSAt (i : Nat) : Nat := if i < 5 then S15_wireAt i else 0
def S15_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S15_wireSAt i; (w, projBit S15_r1sG w, projBit S15_r2sG w)
theorem S15_wireDAt_eq (i : Nat) :
    S15_wireDAt i = (let w := if i < 5 then S15_wireAt i else 0; (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl
def S15_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S15_wireDAt (fld ids 3 0) :: S15_stateWiresD n (ids >>> 3)
def S15_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireSAt (fld ids 3 0) :: S15_stateWiresS n (ids >>> 3)
def S15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresD (packed &&& 15) (packed >>> 4)
def S15_SS (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S15_stateWiresD_eq (n ids : Nat) :
    S15_stateWiresD n ids = (S15_stateWiresS n ids).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S15_stateWiresD, S15_stateWiresS, S15_wireSAt, S15_wireDAt_eq, ih]
theorem S15_SD_eq (s j : Nat) :
    S15_SD s j = (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) :=
  S15_stateWiresD_eq _ _

def S15_htAt (s i : Nat) : Nat := fld (S15_HT s (i / 64)) 32 (i % 64)
def S15_idxH (s h : Nat) : Nat := bsr (S15_htAt s) h 3 0 (S15_NN s)
def S15_idx (s : Nat) (zs : List Nat) : Nat := S15_idxH s (hk 0 zs)
def S15_CN : Nat → Nat
  | _ => 0
def S15_CH : Nat → Nat → Nat
  | _, _ => 0
def S15_CV : Nat → Nat → Nat
  | _, _ => 0
def S15_chAt (s i : Nat) : Nat := fld (S15_CH s (i / 64)) 32 (i % 64)
def S15_cidxH (s h : Nat) : Nat := bsr (S15_chAt s) h 1 0 (S15_CN s)
def S15_cidx (s : Nat) (zs : List Nat) : Nat := S15_cidxH s (hk 0 zs)
def S15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S15_cidxH s h
  decide (i < S15_CN s) && (S15_chAt s i == h) && S15_checkCutByIdx s ws (fld (S15_CV s (i / 32)) 52 (i % 32))

def S15_cutHit (s : Nat) (ws : List Nat) : Bool := S15_cutHitH s (hk 0 ws) ws

theorem S15_cutHitH_sound {u ys} (h : S15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S15_cutHit_sound {u ys} (h : S15_cutHit u ys = true) : ¬ RunD dom_15 S15_goalM u ys := S15_cutHitH_sound h

def S15_symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem S15_symsG_ok : S15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms S15_goalM == S15_goalM)) = true := by decide +kernel
def S15_ori (zs : List Nat) : List Nat := pickMin 0 zs S15_symsG zs (hk 0 zs)
theorem S15_ori_ok {u ys} (h : RunD dom_15 S15_goalM u ys) : RunD dom_15 S15_goalM u (S15_ori ys) :=
  pickMin_runD 0 ys h S15_symsG ys (hk 0 ys) S15_symsG_ok h

def S15_Z (s : Nat) := bar dom_15 S15_goalM S15_pairsG S15_r1sG S15_r2sG S15_mpG S15_SD S15_SS S15_NN S15_htAt S15_idxH S15_ori 0 S15_pool6G S15_cutHitH s
private theorem S15_z0 : ∀ i, 0 ≤ i → i < 0 → S15_Z 0 i = true := by omega
private theorem S15_z1 : ∀ i, 0 ≤ i → i < 0 → S15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z2 : ∀ i, 0 ≤ i → i < 1 → S15_Z 2 i = true := span_ok (by decide +kernel : span (S15_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z3 : ∀ i, 0 ≤ i → i < 3 → S15_Z 3 i = true := span_ok (by decide +kernel : span (S15_Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z4 : ∀ i, 0 ≤ i → i < 1 → S15_Z 4 i = true := span_ok (by decide +kernel : span (S15_Z 4) 1 0 = true)
theorem S15_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S15_NN s, S15_Z s i = true := by
  interval_cases s
  · exact fun i hi => S15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z4 i (Nat.zero_le i) hi
def S15_RootG (s : Nat) : Bool :=
  scr dom_15 S15_goalM s S15_pool6G S15_xsM || S15_cutHit s (S15_ori S15_xsM) || found S15_SS S15_NN S15_idx s (S15_ori S15_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S15_rootChecked : span S15_RootG 2 3 = true := by decide +kernel

theorem S15_proper_failG : ∀ zs ∈ S15_xsM.sublists, zs ≠ S15_xsM → unorientedCov S15_pairsG zs = false := by decide +kernel

theorem S15_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 S15_goalM s S15_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S15_rootChecked s hmin (by omega)
  unfold S15_RootG at hr
  rw [scr_no S15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S15_cutHit_sound hcut (S15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S15_SD_eq (by decide +kernel) S15_ori_ok S15_cutHitH_sound S15_checked s hs _ hf.1 (Run.perm hf.2 (S15_ori_ok h))

theorem S15_noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S15_noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def S27_pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 41), (10, 11), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43)]
def S27_r1sG : List Nat := [3, 3, 9, 9, 10, 33, 33, 34, 40, 42]
def S27_r2sG : List Nat := [11, 35, 11, 41, 11, 35, 41, 35, 41, 43]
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
  | 2, 0 => 0x17880f79
  | 3, 0 => 0x67d9f5dd3869959f
  | 4, 0 => 0x3869959f
  | _, _ => 0
def S27_dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000f0f0000000000000c0c0c0c000000000a0a0a0a000000000f000f00000000000a0a00000000000008080808
  | _, _ => 0
def S27_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0xb1e4aa34
  | 4, 0, 0 => 0xaa34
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

def S27_wireSAt (i : Nat) : Nat := if i < 7 then S27_wireAt i else 0
def S27_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S27_wireSAt i; (w, projBit S27_r1sG w, projBit S27_r2sG w)
theorem S27_wireDAt_eq (i : Nat) :
    S27_wireDAt i = (let w := if i < 7 then S27_wireAt i else 0; (w, projBit S27_r1sG w, projBit S27_r2sG w)) := rfl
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

def S27_symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S31_pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 35), (4, 6), (5, 7), (5, 13), (5, 37), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def S31_r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 5, 9, 9, 9, 10, 10, 12, 12, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def S31_r2sG : List Nat := [6, 7, 11, 35, 6, 7, 13, 37, 11, 13, 41, 11, 14, 13, 14, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 45, 46]
def S31_mpG : Nat := 0x7ffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 4 => 18
  | 5 => 44
  | 6 => 11
  | 7 => 1
  | _ => 0
def S31_HT : Nat → Nat → Nat
  | 4, 0 => 0xc70cf4f3c2fa7688948a2d3177a90f5174bf80bf4cb0f50d47b6044a39d1cd5238bd19a92a05c55e2008ff50181b0db5168c57eb147ce20a12f3181e1111f53b0fa8ef620215b14e
  | 5, 0 => 0xefb05c7be4de95fbe412e5d9d0d157b6b98a0a69b7e37ecfa873e607a522d89fa3ae23708cca8399823f9d0e81126eae7c1ba1ea610028c560b4f6295e6ee5bf59b5b701532edde44d81105f4c53e1ff48e71ff14617139e396f66ea30e710b8302f8ce22d532f8b23941d5b19fcdcbd19e066be198a91a412ef853511dce5640fa8ef620f49110e0e0202b80d8eb3d30d8a78630aea3354058fe4650514ee4f04b0da3b0352024a0301517902a1645a
  | 6, 0 => 0xe9475e4dd975ad84d0d157b6cb56f5068151f4be7bde9db267219c703b576e7918745f7a058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def S31_dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000ff55ff5500000000aaaa000000000000ffff555500000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 1 => 0xee00ee0000000000eeee000000000000e0e0e0e000000000ff11ff1100000000ffff000000000000f1f1f1f100000000eeeeeeee00000000aa00aa00
  | 0, 2 => 0xfff0fff000000000aaaaaa0000000000aaaaa8a800000000aaaa888800000000a8a8a8a800000000fcfcfcfc000000000f0f0f0f00000000ff00ff55
  | 0, 3 => 0xfefefefe000000001111111100000000fafafafa00000000f5f5f5f5000000000000ffff000000003333333300000000aaaaaaff00000000aaaaaa88
  | 0, 4 => 0xffffcccc00000000ffaaffaa00000000ffaa000000000000ffffffaa000000000000555500000000ffffaaaa00000000ffffeeee00000000c8c8c8c8
  | 0, 5 => 0x333300000000fffffff000000000ffffff0000000000fffff0f000000000aaa0aaa000000000fffffcfc00000000030303030000000000ff00ff
  | 0, 6 => 0xff0000000000aa00aa
  | _, _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8e3c1014608100552c3081554308115352d0081014b5c205652c2054214b0ca04050ce341014418204050811481d4004521142c308161520811485103081014b3020405
  | 4, 0, 1 => 0x89045214b0c20595
  | 5, 0, 0 => 0x2c308102f69cb08100862c3742241600204016850040c2040500b0c0691500b1820475b6c0c204062c60c204062c224f040600b0c2047584b0c204060c204014762c37c204062c308102b60030401515
  | 5, 0, 1 => 0x2040a1b500b0810305b270c204062c224100869a50c204062c308101e62c30810166002040148588b081008600b0c21da500308114752c37020406b4b0c20566a8b0c204062c3081023600308069b5
  | 5, 0, 2 => 0x2c30810316b8b0c204062c308101362c3081007690b0c204062c308102962d2081008610308100760030811db52c3742800600b0c205650000811484
  | 6, 0, 0 => 0xb4b0c2040600308101b52c308100762c348204062c3089040600b0c201a52e60c2040600b0c2040500b081008500b0c20475b0b0c20406
  | 7, 0, 0 => 0xb0c20405
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def S31_wireAt (i : Nat) : Nat := sprW (fld (S31_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S31_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireAt (fld ids 6 0) :: S31_stateWires n (ids >>> 6)
def S31_S (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWires (packed &&& 15) (packed >>> 4)

def S31_wireSAt (i : Nat) : Nat := if i < 50 then S31_wireAt i else 0
def S31_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S31_wireSAt i; (w, projBit S31_r1sG w, projBit S31_r2sG w)
theorem S31_wireDAt_eq (i : Nat) :
    S31_wireDAt i = (let w := if i < 50 then S31_wireAt i else 0; (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl
def S31_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S31_wireDAt (fld ids 6 0) :: S31_stateWiresD n (ids >>> 6)
def S31_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireSAt (fld ids 6 0) :: S31_stateWiresS n (ids >>> 6)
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
def S31_idxH (s h : Nat) : Nat := bsr (S31_htAt s) h 7 0 (S31_NN s)
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | 3 => 6
  | 4 => 39
  | 5 => 57
  | 6 => 7
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | 3, 0 => 0xc141cceba61e3b3981126eae75a680065cc1774b24e83a24
  | 4, 0 => 0xb855a192acdc9ca5aaa492c5aa3fc0149ee4e4ff9442bd89933c10947a3fcf8474f866556b9134b160df8e6f5f5c8e0f58a3bdb751ab39a34c067c4249b63bc4488750a8458142d53b576e7934db663f3327117a31d4acd1315d3487282fbf58243386d5230353b720eb3cd4200278a21a596393187d2c3918745f7a17ee37b1165fe77315d6ddb40d0870d20cc93d1d0489093202658a890012f3a3
  | 5, 0 => 0xec19ac9ce9475e4de14790c3d975ad84cb56f506b3d0407ba2db35a49774e46f96ac91618eb098a68d9cd6c78a253087870a39e1855cdd6b8151f4be7f3856a27bde9db27b86ccb678fd1a206ccdcd1667cd6ed167219c705c5547a355729239443e8d7142be05b73f84ea353eeadb903b576e7937397a4e2feb7fd12f9f757d2ece6e812deb890a2d1da0a426d517cc1ff92f211d26e0d21c5f9d8d19868dab1925c12418745f7a1614cd9614f99a1c14de6d04137fdc2e112d08c50ffda3820f0fbf240cf263e30c5a57210bf0396e0af1ee9b0983cf420628cfec058847cc05616d1d
  | 6, 0 => 0xec19ac9ca2db35a47f3856a214f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | 3, 0 => 0x30080202000002004020200000000c0100000003008020300000000c01010000020040203
  | 4, 0 => 0xc010000000000c010000000000c0101000000000000200000000c01000000000080102000003008020200000000c0102000000000000100000000c010000000000c0100000000000000000000000c010000000000c0100000003008020200000000c010100000000c010000000000401020000000000003000003008020200000000c01000000000000000000000000000200000000c0100000000000000300000000000010000000000001000000008010300000000c0100000000000000200000000c010100000000c0103
  | 4, 1 => 0x200000000c01010000000000003000000000000100000000c0100000000004010200000000c0100
  | 5, 0 => 0x100000000000030000000000002000000000000000000000000020000000000003000000000000200000000000000000000000000000000000000000000000c010000000000c01020000000000000000000008010300000000000010000000000001000000000000100000000c01010000000000000000000000000300000000000000000000000000000000000000100000000c0102000000000000100000000c01000000000000002000000000000000000000c0100000000000000300000000000010000000000000
  | 5, 1 => 0x200000000000000000000000000000000000000000000000000020000000000001000000000000000000000000030000000000000000000000000100000000000020000000000002000000000000000000000000010000000000003000000000000000000000000030000000000002000000000000100000000000020000000000000000000000000100000000c010000000000000010000000000001
  | 6, 0 => 0x2000000000000000000000000000000000000000000000000000300000000000020000000000001
  | _, _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) 32 (i % 64)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) h 7 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

def S31_symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 18 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 44 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 44 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6 : ∀ i, 0 ≤ i → i < 11 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z7 : ∀ i, 0 ≤ i → i < 1 → S31_Z 7 i = true := span_ok (by decide +kernel : span (S31_Z 7) 1 0 = true)
theorem S31_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S31_NN s, S31_Z s i = true := by
  interval_cases s
  · exact fun i hi => S31_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z7 i (Nat.zero_le i) hi
def S31_RootG (s : Nat) : Bool :=
  scr dom_31 S31_goalM s S31_pool6G S31_xsM || S31_cutHit s (S31_ori S31_xsM) || found S31_SS S31_NN S31_idx s (S31_ori S31_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S31_rootChecked : span S31_RootG 4 4 = true := by decide +kernel

theorem S31_proper_failG : ∀ zs ∈ S31_xsM.sublists, zs ≠ S31_xsM → unorientedCov S31_pairsG zs = false := by decide +kernel

theorem S31_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 S31_goalM s S31_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S31_rootChecked s hmin (by omega)
  unfold S31_RootG at hr
  rw [scr_no S31_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S31_cutHit_sound hcut (S31_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S31_SD_eq (by decide +kernel) S31_ori_ok S31_cutHitH_sound S31_checked s hs _ hf.1 (Run.perm hf.2 (S31_ori_ok h))

theorem S31_noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S31_noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S47_pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 67), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (9, 73), (10, 11), (10, 14), (12, 13), (12, 14), (65, 67), (65, 73), (66, 67), (66, 70), (68, 70), (69, 71), (69, 77), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78)]
def S47_r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 9, 9, 9, 10, 10, 12, 12, 65, 65, 66, 66, 68, 69, 69, 72, 74, 74, 76, 76]
def S47_r2sG : List Nat := [6, 7, 11, 67, 6, 7, 13, 11, 13, 73, 11, 14, 13, 14, 67, 73, 67, 70, 70, 71, 77, 73, 75, 78, 77, 78]
def S47_mpG : Nat := 0x3ffffff
def S47_pool6G : List Nat := []
def S47_xsM : List Nat := roots_47.map (· &&& dom_47)
def S47_goalM : Nat := goal_47 &&& dom_47
def S47_NN : Nat → Nat
  | 4 => 9
  | 5 => 13
  | 6 => 1
  | _ => 0
def S47_HT : Nat → Nat → Nat
  | 4, 0 => 0xf3772605e72a58b3cdb3af7d9f1775027efdd2647c4c31df4f8128d4488e33752bd158e8
  | 5, 0 => 0xf3f729dff2feaff3cb205497c616d778a9c45406a90d60ae8a462a2888207c93839fd1065fd304c142e3cdf8257b0ab11e4cce13
  | 6, 0 => 0x8d990af8
  | _, _ => 0
def S47_dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000ffff000055550000ff000000ff000000ffff000000000000ff550000ff550000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa
  | 0, 1 => 0xffff0000cc000000ffcc0000ffcc0000cc000000cc000000aa880000aa880000ffaa0000ffaa0000aa000000aa000000ee000000ee000000eeee0000eeee
  | 0, 2 => 0xff000000ff00003333000033330000555500005555
  | _, _ => 0
def S47_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4124205794410290620814851058a45882a5314410290a241d48e1340a4105475
  | 5, 0, 0 => 0x85105a06214410298851040762144808188510412601041029404288115010a20c148510411601041049485104106238a208188b288206
  | 6, 0, 0 => 0x4288205
  | _, _, _ => 0
def S47_stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 29
  | _ => 0
def S47_wireAt (i : Nat) : Nat := sprW (fld (S47_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S47_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S47_wireAt (fld ids 5 0) :: S47_stateWires n (ids >>> 5)
def S47_S (s j : Nat) : List Nat :=
  let packed := fld (S47_stateB s (j / 256) (j / 16 % 16)) (S47_stateW s) (j % 16)
  S47_stateWires (packed &&& 15) (packed >>> 4)

def S47_wireSAt (i : Nat) : Nat := if i < 19 then S47_wireAt i else 0
def S47_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S47_wireSAt i; (w, projBit S47_r1sG w, projBit S47_r2sG w)
theorem S47_wireDAt_eq (i : Nat) :
    S47_wireDAt i = (let w := if i < 19 then S47_wireAt i else 0; (w, projBit S47_r1sG w, projBit S47_r2sG w)) := rfl
def S47_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S47_wireDAt (fld ids 5 0) :: S47_stateWiresD n (ids >>> 5)
def S47_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S47_wireSAt (fld ids 5 0) :: S47_stateWiresS n (ids >>> 5)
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
def S47_idxH (s h : Nat) : Nat := bsr (S47_htAt s) h 5 0 (S47_NN s)
def S47_idx (s : Nat) (zs : List Nat) : Nat := S47_idxH s (hk 0 zs)
def S47_CN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 21
  | _ => 0
def S47_CH : Nat → Nat → Nat
  | 3, 0 => 0x6c13c08c
  | 4, 0 => 0xfe062330fa27e95bcd42c2bab40e95999c11ece493706fd88d990af88955e73b6dcac7645ff4a06a3f6497f60b62bc3b
  | 5, 0 => 0xfde40748f8c351d4f57ede0be4f66c9ce0349c72deb393a5d8ed07fed179f321b1ce6d04a313c3b39cbf73468d990af8765892e8720632ca4255eff63c19abf636affa9332bf6b8715307d060d19c3130c92def0
  | _, _ => 0
def S47_CV : Nat → Nat → Nat
  | 3, 0 => 0xc0100
  | 4, 0 => 0xc01000000000080101000000000000000000000000010000000080101000000000000000000000c010000000000c0100000000000000100000000c01000000000000000
  | 5, 0 => 0x100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000
  | _, _ => 0
def S47_chAt (s i : Nat) : Nat := fld (S47_CH s (i / 64)) 32 (i % 64)
def S47_cidxH (s h : Nat) : Nat := bsr (S47_chAt s) h 6 0 (S47_CN s)
def S47_cidx (s : Nat) (zs : List Nat) : Nat := S47_cidxH s (hk 0 zs)
def S47_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem S47_cutHit_sound {u ys} (h : S47_cutHit u ys = true) : ¬ RunD dom_47 S47_goalM u ys := S47_cutHitH_sound h

def S47_symsG : List (List (Nat × Nat)) := []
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
private theorem S47_z4 : ∀ i, 0 ≤ i → i < 9 → S47_Z 4 i = true := span_ok (by decide +kernel : span (S47_Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z5 : ∀ i, 0 ≤ i → i < 13 → S47_Z 5 i = true := span_ok (by decide +kernel : span (S47_Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z6 : ∀ i, 0 ≤ i → i < 1 → S47_Z 6 i = true := span_ok (by decide +kernel : span (S47_Z 6) 1 0 = true)
theorem S47_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S47_NN s, S47_Z s i = true := by
  interval_cases s
  · exact fun i hi => S47_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z6 i (Nat.zero_le i) hi
def S47_RootG (s : Nat) : Bool :=
  scr dom_47 S47_goalM s S47_pool6G S47_xsM || S47_cutHit s (S47_ori S47_xsM) || found S47_SS S47_NN S47_idx s (S47_ori S47_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_rootChecked : span S47_RootG 3 4 = true := by decide +kernel

theorem S47_proper_failG : ∀ zs ∈ S47_xsM.sublists, zs ≠ S47_xsM → unorientedCov S47_pairsG zs = false := by decide +kernel

theorem S47_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 S47_goalM s S47_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S47_rootChecked s hmin (by omega)
  unfold S47_RootG at hr
  rw [scr_no S47_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S47_cutHit_sound hcut (S47_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S47_SD_eq (by decide +kernel) S47_ori_ok S47_cutHitH_sound S47_checked s hs _ hf.1 (Run.perm hf.2 (S47_ori_ok h))

theorem S47_noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S47_noCircuit

def S55_pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 35), (3, 67), (4, 6), (5, 7), (5, 37), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (69, 101), (97, 99), (97, 101), (98, 99), (98, 102), (100, 101), (100, 102)]
def S55_r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 33, 33, 34, 34, 36, 36, 65, 66, 66, 68, 69, 69, 97, 97, 98, 98, 100, 100]
def S55_r2sG : List Nat := [6, 7, 35, 67, 6, 7, 37, 35, 37, 35, 38, 37, 38, 67, 67, 70, 70, 71, 101, 99, 101, 99, 102, 101, 102]
def S55_mpG : Nat := 0x1ffffff
def S55_pool6G : List Nat := []
def S55_xsM : List Nat := roots_55.map (· &&& dom_55)
def S55_goalM : Nat := goal_55 &&& dom_55
def S55_NN : Nat → Nat
  | 2 => 3
  | 3 => 13
  | 4 => 38
  | 5 => 23
  | 6 => 1
  | _ => 0
def S55_HT : Nat → Nat → Nat
  | 2, 0 => 0xc405ea01c1e59cce1110d6b9
  | 3, 0 => 0xfefe2c45f5152eb5d48b2407c980f6cd8780374f7974753777a0c1516d96b42a4844bb1f203a615612c574990fb66fed070fc5c8
  | 4, 0 => 0xfff2642bf58de5f5f1ced03df1c67b96ef2491ade8d7b5fcdfc6846fcba468e0ca8a1316c25816b2c2163e8bbc7e50feb713c4d1b6e17f37b666796ca576861399f2dc3d95ee715293f299208b43809f8757c3987b5888c471a1e76d5898be9e584ec3795705167c4be8bdb34b5db18945c5cb153d6eaeb836ab19792b3472f52b0d2c7b1976478118da562016a7e3d70d4d05330c1a96f0
  | 5, 0 => 0xe9ccdc66e925ee85e8ff8119e6b51cbdda35fd99d4974199c6047e8ec3a1dde7c28ef5cbb8ed2929ab551a939230114073cc99f46a2034f4669d348b46a842c93978dd6034d0575d1d6a58171a7f63ca0cd8a6900c73a1b20354f1b0
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def S55_dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800f000f000f000f000aa008800aa008000cc00cc00cc000000aa00aa00aa00aa00f000c000f000c000cc00cc00cc00cc00aa00aa00aa0000
  | 0, 1 => 0xa800a800a800a800aa00aa00a000a000aa000000aa000000c800c800c800c800a000a000a000a000ff00ff0000000000ff000000ff000000e000e000e000e0
  | 0, 2 => 0xff00cc00ff00c000f0000000f0000000cc00cc00cc00c000aa00aa00aa00a000ff00cc00ff00cc00ff00ff00ff000000aa008800aa008800c000c000c000c0
  | 0, 3 => 0xff00aa00ff00aa00ff00ff00a000a000fa000000fa000000fa00fa00fa00fa00ee000000ee000000ee00ee00ee00ee00ff00ff0055005500ff005500ff0055
  | 0, 4 => 0xff00ff00c000c000ff00c000ff00c000ea00ea00ea00ea00fc000000fc000000fc00fc00fc00fc00ff00ff0033003300ff00ff00f000f000ff00ff00aa0000
  | 0, 5 => 0x33003300330033005500550055005500cc00cc00c000c000ff00ff00f0000000ff00ff00ff00f000ff00f000ff00f000ff00ff00cc000000cc000000cc0000
  | 0, 6 => 0xff000000ff000f000f000f000f
  | _, _ => 0
def S55_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2040318114c21033
  | 3, 0, 0 => 0x5c6043428930b44c6103448605144c6040419604042460544289207418138d428940f428630d424654344820434
  | 4, 0, 0 => 0x2931a80d4a24604f52a61810d4a24204352460440d5e246043524606d0d4a246687548918101692460435246043394a24605152891a505521810cd58091810d592460435
  | 4, 0, 1 => 0x29c18135611810cd54931810d4a24804352897012d521960435ac91810d622460435246043016724604352aa5810d4a19b04352981810d4a263403529f181356c2460435
  | 4, 0, 2 => 0x29d1810d4a246303528604d1d402460404806043354a9060435
  | 5, 0, 0 => 0x2898c60436289706043600a2460ef52891810ee628919a04362891810f1629f24604362891810cd600a1810f1500a1810cd50122460435289181403629324604362891810cb628919604362aa2460436
  | 5, 0, 1 => 0x21246043500a2410f05289181a03600a24606e52891810f062891810c762891810ef6
  | 6, 0, 0 => 0xa2460435
  | _, _, _ => 0
def S55_stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def S55_wireAt (i : Nat) : Nat := sprW (fld (S55_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S55_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireAt (fld ids 6 0) :: S55_stateWires n (ids >>> 6)
def S55_S (s j : Nat) : List Nat :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWires (packed &&& 15) (packed >>> 4)

def S55_wireSAt (i : Nat) : Nat := if i < 50 then S55_wireAt i else 0
def S55_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S55_wireSAt i; (w, projBit S55_r1sG w, projBit S55_r2sG w)
theorem S55_wireDAt_eq (i : Nat) :
    S55_wireDAt i = (let w := if i < 50 then S55_wireAt i else 0; (w, projBit S55_r1sG w, projBit S55_r2sG w)) := rfl
def S55_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S55_wireDAt (fld ids 6 0) :: S55_stateWiresD n (ids >>> 6)
def S55_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireSAt (fld ids 6 0) :: S55_stateWiresS n (ids >>> 6)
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
def S55_idxH (s h : Nat) : Nat := bsr (S55_htAt s) h 7 0 (S55_NN s)
def S55_idx (s : Nat) (zs : List Nat) : Nat := S55_idxH s (hk 0 zs)
def S55_CN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 14
  | 5 => 13
  | _ => 0
def S55_CH : Nat → Nat → Nat
  | 2, 0 => 0x3de48948
  | 3, 0 => 0xf1c67b96ee756865d39e081093e6ab1826b8a4d0073465e5
  | 4, 0 => 0xf7133734e9fcd741d4e7f36cd13dd9c1aa7b96ae83e7577577fd8d0257a150e64dca1aed4508a1d93d6c4cc11047f5960981162c084660d1
  | 5, 0 => 0xf31066f2d47bd0bbcc6a48b1c40830e3a20fcafb9c85eec95c5299775ac5fe5e57a150e6518273d225c8eb1909c56267008aaf35
  | _, _ => 0
def S55_CV : Nat → Nat → Nat
  | 2, 0 => 0xc0100
  | 3, 0 => 0xc010000000000c010000000000c0100000000000000000000000c010000000000c0100
  | 4, 0 => 0xc01000000000000000000000000000000000000c010000000000c010000000000000000000000000000000000000000000000000c010000000000c010000000000000000000000000000
  | _, _ => 0
def S55_chAt (s i : Nat) : Nat := fld (S55_CH s (i / 64)) 32 (i % 64)
def S55_cidxH (s h : Nat) : Nat := bsr (S55_chAt s) h 5 0 (S55_CN s)
def S55_cidx (s : Nat) (zs : List Nat) : Nat := S55_cidxH s (hk 0 zs)
def S55_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem S55_cutHit_sound {u ys} (h : S55_cutHit u ys = true) : ¬ RunD dom_55 S55_goalM u ys := S55_cutHitH_sound h

def S55_symsG : List (List (Nat × Nat)) := []
theorem S55_symsG_ok : S55_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms S55_goalM == S55_goalM)) = true := by decide +kernel
def S55_ori (zs : List Nat) : List Nat := pickMin 0 zs S55_symsG zs (hk 0 zs)
theorem S55_ori_ok {u ys} (h : RunD dom_55 S55_goalM u ys) : RunD dom_55 S55_goalM u (S55_ori ys) :=
  pickMin_runD 0 ys h S55_symsG ys (hk 0 ys) S55_symsG_ok h

def S55_Z (s : Nat) := bar dom_55 S55_goalM S55_pairsG S55_r1sG S55_r2sG S55_mpG S55_SD S55_SS S55_NN S55_htAt S55_idxH S55_ori 0 S55_pool6G S55_cutHitH s
private theorem S55_z0 : ∀ i, 0 ≤ i → i < 0 → S55_Z 0 i = true := by omega
private theorem S55_z1 : ∀ i, 0 ≤ i → i < 0 → S55_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z2 : ∀ i, 0 ≤ i → i < 3 → S55_Z 2 i = true := span_ok (by decide +kernel : span (S55_Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z3 : ∀ i, 0 ≤ i → i < 13 → S55_Z 3 i = true := span_ok (by decide +kernel : span (S55_Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4 : ∀ i, 0 ≤ i → i < 38 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 38 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5 : ∀ i, 0 ≤ i → i < 23 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z6 : ∀ i, 0 ≤ i → i < 1 → S55_Z 6 i = true := span_ok (by decide +kernel : span (S55_Z 6) 1 0 = true)
theorem S55_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S55_NN s, S55_Z s i = true := by
  interval_cases s
  · exact fun i hi => S55_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z6 i (Nat.zero_le i) hi
def S55_RootG (s : Nat) : Bool :=
  scr dom_55 S55_goalM s S55_pool6G S55_xsM || S55_cutHit s (S55_ori S55_xsM) || found S55_SS S55_NN S55_idx s (S55_ori S55_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S55_rootChecked : span S55_RootG 3 4 = true := by decide +kernel

theorem S55_proper_failG : ∀ zs ∈ S55_xsM.sublists, zs ≠ S55_xsM → unorientedCov S55_pairsG zs = false := by decide +kernel

theorem S55_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 S55_goalM s S55_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S55_rootChecked s hmin (by omega)
  unfold S55_RootG at hr
  rw [scr_no S55_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S55_cutHit_sound hcut (S55_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S55_SD_eq (by decide +kernel) S55_ori_ok S55_cutHitH_sound S55_checked s hs _ hf.1 (Run.perm hf.2 (S55_ori_ok h))

theorem S55_noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S55_noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000000000000000, 3, 67)] (by decide +kernel) (by decide +kernel) low_27

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000000000000000, 9, 73)] (by decide +kernel) (by decide +kernel) low_29

def S63_pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 35), (3, 67), (4, 6), (5, 7), (5, 13), (5, 37), (9, 11), (9, 13), (9, 41), (9, 73), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (65, 67), (65, 73), (66, 67), (66, 70), (68, 70), (69, 71), (69, 77), (69, 101), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (100, 101), (100, 102), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [2, 3, 3, 3, 3, 4, 5, 5, 5, 9, 9, 9, 9, 10, 10, 12, 12, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 44, 44, 65, 65, 66, 66, 68, 69, 69, 69, 72, 74, 74, 76, 76, 97, 97, 97, 98, 98, 100, 100, 104, 106, 106, 108, 108]
def S63_r2sG : List Nat := [6, 7, 11, 35, 67, 6, 7, 13, 37, 11, 13, 41, 73, 11, 14, 13, 14, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 45, 46, 67, 73, 67, 70, 70, 71, 77, 101, 73, 75, 78, 77, 78, 99, 101, 105, 99, 102, 101, 102, 105, 107, 110, 109, 110]
def S63_mpG : Nat := 0x3fffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 3 => 2
  | 4 => 57
  | 5 => 545
  | 6 => 1036
  | 7 => 357
  | 8 => 25
  | 9 => 1
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | 3, 0 => 0xc8f99c64941572b3
  | 4, 0 => 0xf9a70a8af85338d5f18d3034eda49b07ecfad755e5862ec9e310e8e2e2d5b187e080e4c4db80ae36d91eb71dd90b095bd5d9500bd5611fabd00943ded004acafce18526bc980ae80c2dbe5f5c13fbe5fba2eb2e3b80baf4bb7dc7b96b63473beb5b037edabfba7dcaaeaa8b7a377f2bda1e886faa07995bd9dfd765c81504a0d76bf075b75f574b173315534717e206369635cd15657d9ad534e0d3e534b2bdd51c9c0624655170641be15ff3fc765b6379f79de2e2498992e0a8d062b2808df19b82d60174c5eff144e07ce0ed2ef530d76249f09b8cf60093dedf707203f420104b339
  | 5, 0 => 0x1e4b0d601e1907391dac64d21c6444d11c14b15b1c01bfb21b46082a1af7c40b1ad94b551a1cf710196fefa9194957fa18a18208182cb38617a8922e17711bb8171c295716006fdd157c534f14ac0b761411025a137d21371259e34a11b4abaf115a237c10b9d3aa1059de62104252ca0ee578a90ec529e60e7645280e729fa60e4140ee0e1cb96d0d7adf8e0d43fb990ce5b6ac098b84e1097e1233096d2e8d08887ed1086d4b7707a7515e0680f5b0062786c705b53935059936810538efe004ce9d71046ed545042a5884042563da03838e38034e2c7d0334a2a902fbcd3c02adc4620234b37d02055db101fde1fe00de6ecb00c5008300a6bccd005b4a7c
  | 5, 1 => 0x389e8c4b37f4a80837df31b637b1576936b05ecb3683531c366fef0635b49378359cbc2f350d558634f650d734e3e54434ac28d634651a1633fa7b7c33cab0db33b8d39b33971a3f32368ca531f99e8231d24fdb30dd989d3087e3962fcde3492eb00f9b2de740612ce538b82ce13e692c9275132c78810e2c681c392c399b952c11d98f2bfefa322bd1f3872bcc07292b130bc82ad55e042a7654b629fa653629941de2296d8abe290f45792900a301285f820927eb332a26c9690a25d8b043257f2a0524e9f5d024c2041223894a07230ff83b22a3b9d722860e15210db9e820ed49bc20c96aeb20a91cbf2025827d201319cc1fe395351f45c5081ee21a31
  | 5, 2 => 0x5276eada51fd986251d828a1518fc7fc50d2bea3504a78d14ff8b5674f67a6f64eebab3f4eaef6be4dafab8d4d71fdd04d6776494d4b0f454d3271804cbc43a34bad6fd44b547a3f4b437e734b20c9dc4b200bee49d3557c49af282148af18a348ac5d2248a94b66489de5d14863da7e478cbe7c465b34ea45cafa024550c54a45125b6344b4525644a2fad1448a6c10447dd2d34436b64943c61b42436120d2436005d7433d424c433b232d4325e97740ce377140a7a7e940472743402ff8cd3fde6e313f8f5bd33f19dd463f0bc4ef3ea57b503dd34ac93d1e54a43c1b86153b632cb83b16ceda3ad5a1153a945dc63a2648223a18bbb1396eef0d3953f6b4
  | 5, 3 => 0x722cbd0f717b04d1708566dc7030cadf6fb60c626f2e65de6f12035b6e57b8a86dfc872b6c0d02f26b5961776b3acc026ac970b969e7a3ae68a517ec68989ebe6828c767680ee318676640fc66e20d2966ad67fd6639191e642f74c363d3f12563d0f73463b334a4638fd466637f4fbb62f06b7162825447626cee47620107f561ec4fd460ee0e48606c2c8e6067e6a45fe1e4805f5822d95f0d59365e44c4635c25646d5bd56c3b5bca5a665b86620a5b18174559f6e02059e515f3598e84ac58a370c55863859c5819c01458190064577baaa35731e052568d5a3b567118d05660d85455959ce854c8bf7454b755015449e686534bfb4852b374b552907fe9
  | 5, 4 => 0x91f21a6191b85f40914a21719113e59990b2523490656f068fd572688ee9e5f98e149a4e8df4238b8da027508d3259088d20f5c38c4d4f108bc7f8d68ad31c3f8ab89d9488501b738770e766876340f58729663086e675cb867c0012867b4008853c170b85033c1184fa419184d069c684b59f7284a2c2928371594f82b74bd482a51fb9812777dc8116de5580d76da67f98d87b7ebdf39b7de68dc57d42c6e37d3958cc7d027c2e7cfea6a47c1c2bfa7c09db847bdaf2b97bc238f87ac48c597ac02e08793c258078299dbe77e80fa67782203e76f1bf4876b436d37688027874642fd273f75c1673c01c2673be994b73b86750739aa5d573144850729cba97
  | 5, 5 => 0xb4d77c95b4450c6eb3f8a7ecb32e095cb2590174b23c2792b17c8d1fb15167a1b04f2877afda9a2aaf7d4f99acb5c820ac5be917ab986084ab4a0a2baaeafab7aae749bcaa58eb72a9cdc43aa88287d8a83fc8c1a7ffec68a7f562b1a76c4513a758aa73a72c2820a69a3c17a656358ca5da7641a5998844a476565ba3d480f6a36811b6a2af550aa20e4defa15f94a2a0bb16499e9846ae9d4be1759d25ba509d18cf519c0e4fd09c093b269afdd40c9aea52379abb8af89a5a0884998f70d69921c16098cc2c8a98835dff97dbbe2f97948ff1977062969722b91296cc077e96874790966cdb35965f2046955fd39c941098fa9365a3c39341e19192be3760
  | 5, 6 => 0xd25a644bd250bed1d2361de0d18ce6e1ce90e02dce6ed93ece6acf8acd81094fcce02636cb80f9e9ca9954a9c9b2d7c7c94c674cc9125a36c86f0fb3c7aa7a2cc78bc8a8c71d961cc6886358c66bc065c58a6ba2c56d30a4c55a4cbcc527541ac4611217c448ec62c402ec8ec3bc93d0c37c3f31c32d45a5c3073cabc23bd963c1f5ca4dc195c1dcc176f1e1bfee810ebfbbdeacbf4f78e1befc21b2bef7731cbed3db15be46a151bdfd2792bdcb42adbd5b1c3cbcee5f0fbc8b5fe6bc6fd4ecbbd8c01abbaf4bf2bb7330b4badf828ebacceb7cbaca4f1dbab183f4ba16c366b9ac1876b991d994b95f594bb7e2fd1eb6bb85dab6a8119db58d6db6b55bb41a
  | 5, 7 => 0xef99eeb0ef257d19eeefe77bee80175dee796382edc3897cedb067f1eda89fa7eda396feed94f75ded486b03ece0c2f5ea71ef28ea2776f2e9b7811be97dad76e9606248e92aa42ae7b4b8e2e6f11cfae6e77fb1e69f6a97e6869cbee63fc022e62dd915e5b4ea1de4d4203de411bb87e2ec43b9e2129b0ee1af0557e121e93ae0d51362e0946819df85d3ffdf59dccedebf1ff6dea874a4de5980f9ddd6bc31ddd4b9b3dda53788dd5e8be0daa7e442d9d5a7a8d9137348d90fdc1dd78b4a29d70f3f4bd6cceec1d669ba44d63cfb39d5feacb8d5e4d18ad5cf81d1d5b3a5e1d55c9d38d505c629d48b6eb8d438db53d424fc55d346f6bad2d12aa0d2941b88
  | 5, 8 => 0xffe624edff7afcc8fdb96a52fd9bd49ffc4b740bfbedf55efba704bcfa9bb36afa0f012df9f559d1f9b9bfe7f9b3447bf984f61ef961def0f8a8f58cf7329fa0f6f3a6baf6d2137af6c4bf86f6aafa2cf55d7f68f50d86f4f4c7a309f332514af2a8cae9f2996255f2732f3ef2704dddf1ea3149f1886e9ef08cdb9ff0436a34efc112b6
  | 6, 0 => 0x127299d312688d45125cf3a7124d68db1201309d11c13963112a259c10f7275e1061e217104a4684102905bb1005e4f50fe625c20fdd035d0f9bed220e88ad940e478ae10e1f36c40e09d01e0db675d60d638ae60cb9d4320cb6939a0bf1d2720b3f38d50b29c71c0a9433270a83cd6c0a7391990a59541109f6aa850956ce2708b23287086f9bff07ca39ec07a791180772e4f30758b70b072ddebb0711b2b1071066de06a66d7c068c221406274c6e05154482050dd50304135b8003c9e63d03a8cf7203a450b1038a32ff0328f53d0327783a02f6193402edca3102cfc4f202ae751e0290d5630280290b02158d7102055db1018a529901401e4100abbdc4
  | 6, 1 => 0x21dc6dd421d5de0721a5235b21987336216a2f68213b7f812133e7ff20ec8f5b20e08ad620a5717b20367fe51fa740301f9fb0d11f473da21f17d4201ed046eb1e6d5bed1e3fa52b1e3d28501e1b7a9d1da71a4a1d4c01201d0f729f1c23c8a41bff83e21b9914e21b0fb7cc1ad35a6b1a6711601a3f5c0a19c3284519ac16e71976d409196327a51954222919320b3419214d5718df6e5a18c572b418b5029718614780185ccfc717864a57172a1add16dee8c2169b085216833fe616404f2f162672e7161ad5471616e14816086d5715e1172915a0284d1599292e1584d1dc1541b7d414c6037e14a5af9214287ccd141119b51409598f131b495e12fb33dd
  | 6, 2 => 0x3435cc4733c72be033a130a33358f73f32dc171a32b3632f328655d03267039131c0ad9531a7f24331860a9b30f0d3df30d88b5230bfd88530a15ff63062c4472f6821fb2f4c8b752f1e5bd42efa94682e9c1c5f2e9497262e0f5da52e0446872dc44f4d2da308c52d93eacb2d646d162d3736862d19458b2cca0e7a2cc168002ca76c5a2c03cfa42bb5d9ba2ae993172acddc342accef862a98c4ef2a71bcfb2a45931329c310cf291958402913d3ad289f7943289c54ea285514da26953751267ee7e6264cd4a225b179e225aa84ac25851cf52578bac725527a4e2502799324dac50523cefac92363719c22ebd25c22dc900522cd0e4622ad861f229968cf
  | 6, 3 => 0x4273451e4264772c41ff3d4741b8805b419fa5b0416d75fd412b59c84103c04e40f5e2aa40b70ae940923edb405b2ab1403263b0400cbb543ffee5643fdfc1403fd032903ef0f41a3ee74fe83e9c7eb93e8152c73e7e0cf23e6a57443e2f13293e2d3df93df12d793dd8f8d63daec3d03d3e956b3d2a18cf3d16964d3d08573f3d05eb743cfe4c653cfab6b93cbe085e3c79df733c6d493f3c5256923bb8587f3b601f103b0f5ff13a403e3a399d70633987d95d393dc654392b5da3390c66653853c03e37fa5e0837ad6db23775cdf0374fbde937173f5b36eb9d2736e87b4c3652373b3647db12361fb9c1360e0f3435d6ee003562145034ff19f134fb4fee
  | 6, 4 => 0x537b569c5327f0bf52e99a4552ddd8e0527e7d055274bbff522ba69b520c79f050e423c050c99b40507c040b507689a15029998e50114aa64f8832dd4f7c8d1b4de239bd4de213514d9575464d6859ad4d42a91f4d10c3ab4cdba7704c63b0fc4bf13d6b4be442f04b7665af4b1801f54adf16d44a6a027c4a3c315b4a23659949dd503f49d1b3974983e92d49629fe9494fa15148b77ace4812a3fd47c500e647a3f34346faa63546d92f2346a163074698c1aa4664158546509f2745fef78d45fd7c8f45f7fa2745effd65459cbce7454f925444ea375e44b6d78c4466dfbf43830dd3435981e2431e91e64300a05c42bb16cf429a0004428d33b6428cffc3
  | 6, 5 => 0x62d54659627bfae4624e19ee61ee655561df57dd61c75c7a61a4d7f16182d1ba6178195f61382a6f611eb0f8611aec4d60f33eaa5fc236655f9534245f7da3b35f27b0775ec22b215e5506665e2bcead5e0904b25d57034f5d4efa205cf064ad5ccaffee5c7849ae5c3e2d4e5c3a3c975bd50c1c5ba695335b6ae7675b62cb335aea65d25ae076ee5a6c280f5a51dbff5a037c6b5a029f7859cb16d2599874f6598e509958b458d75854583758020810573b7b8857130aca56aa2c28568cf8af56777ae95650c559562636ed55dbcb0555d0195455b87766558c38e45570230855442887553a1dad5512d877550f835154600370543d2457542f12b1540f8eb2
  | 6, 6 => 0x72bb2d3d72b5b0f172a6c88371ccdde67130425c712fbdcb7112b38770cfd42770b66d3970aa16527097b9fd708e48bb70776bd170356e346f895ca76f1561d66df50e0d6dbfd35c6db816086da5f1986d72a59e6d51bb646d14bde36ce504af6c11fca06bb6d4956bb298926b6b172f6ade3cbf6aa79a676aa0a39a6a53643369ebfeaa69dbbcd169cdf35d6996320a6980537169521cae68d7d29368d2a91568bd836768b44161689f8b6b6790a9d5677dc5ed66b2c437662cee8265db831265d790aa65ac6c6a6541cec564f0111964c5b3ab647f6ebc646232de63ec719663981dbd637f4fbb6335de506332a241631b1404630444a363016bd562e1b52d
  | 6, 7 => 0x83378a6583038ead82d99783826925878231feee81d69c3e8163c7d9815d34de812bfee381287f048119a2db80ebf79180d4275780a986f080328e47801c8a5a7ffa51007fc8b0b97fbe3c0f7fb997357fb431357f95fcf87f4e6db47f41cb2a7f104a277edfecf67ec6a5bd7db260d97d7405997cca59887ca8de377c8d52f67be195c57bdf17837b85321e7b360efb7b17dc577962e11d792d0924788de57977aefb20775af404770f149476f9c49f76b90ca47696c4cd7672451b7663589676487586763ff5887609d366753f7c177523ceb874fbd0b274d3ac5074b644e37481bf38745344e27450ba3a7400586873d21d177375c302732ac73472c85759
  | 6, 8 => 0x90c4a21790b937619040c9898fcc7aaa8fbcffd08fb8708e8f62f5e48f1cfacf8e50de118d9182028d7e582b8d2fcbc48ccb17448cc8b8fe8c86a5d88c759ea48c6d8d038c6878dd8bd1e2768bd014598bcf596c8bb7660e8b2895688b25a2b88a543ec18a02d89989b01171898c4b74893bc292893b09888933fcef8914962b88d38b4588a5e2358878e647884fc62a8834773b87fb787f87f5406c87a40777876ffc7f8719a0fa86d9dae286d684c5860d2b0b85d1094785c29a8f85b8003585677cb8855e17b7853d00ec8536200a85123c0284c99139848cf128848a834d847989668471a54e8442a69883ef09d783d27e8883a1d3cd8398ffed83581051
  | 6, 9 => 0xa0960883a07e83bfa0287417a018c7e39ffeb9a29fd83e879fd6619a9fb8225f9f5bfcdf9f0426169ef5b3409ee21a0f9eba17989e4666eb9df3d17d9dcba09d9d9d0c039d7b0b559d78dea89cd1a58d9cc56e5e9cb9cb2e9c679c589bb364a89ba4e6439b91bad19af7591f9aa131bf9a834d259a519c9599d1a78099a42ea4991a7bd198dee1e798c0d7fb98a0514998731a3c982f39cc97c66ab597b702889780f89996ff8292962cac1a95fd68ef9520941394ec854494c1176994b9252b94b8ab5794af7ad894a9a7f8948dcdfe9482a16893e62d5d93d871df93a1f3219359125a934cbc9d932e54e9928c1ace921b520091be845591b8664b918197fc
  | 6, 10 => 0xaece92cdae60a2f3ae5d349eae55997aadea4be6ade3a12dadbb4708ad87d6bead6662eead3cda3cacf953c3ac19a105abd03b9caba18b64ab93b663ab574249aaee6ee7aad5e1f2aa29ce8baa10a0fea9140efda86d8daea8434d40a83898b0a7d32a43a7abcb31a714563ba70fa460a6ff8fafa6e81188a65658f7a605d50fa5ba578da5b6bc42a5b3ecb1a5a3f4c9a5581bdaa530248aa50811a4a4eab66ca4da5b35a49a8557a47d7a81a45c6e3fa4165332a3eb6016a3e141aba3315d7da3171f14a2d695b8a2b6478ca2734e7da24880a0a21040f5a20c30e5a1cd9b79a1cab15fa191b987a15e170ea1422865a10d6270a0ff5deea0ac059aa0975f33
  | 6, 11 => 0xbfc2952bbfb27feebf9b7663bf486fccbf03ced3bed1d25abe5cdb19be370ae6bd928ba6bc759c5dbc1a9256bbfe3f10bbcbce09bbaaf510bb149749bb126166badad4dcba96bcaeba77d879ba5c01edba5240e7ba03c5cab962474db872d34ab7f92b4ab7f0402cb7dc7dabb7a9df4cb7702b44b6d3cc73b6bcbeccb68c2519b64bf5feb6347b8bb5ed9b90b5d7dba8b58c0180b4fb03f8b48c5e83b483f267b46c9b45b44ccae5b442bc86b40adfd2b39c3338b34d9ecdb31b282fb305be6fb302ff0cb2d98477b281efd2b2286091b20a470ab19ba1d6b1462e86b123a9fdb0e9a9deb0e8a317b0d2d217b03151bfb02c7c1baf6774caaf1dc9d1af092fdd
  | 6, 12 => 0xcea7de16cea5b18dce962bdfce542676ce4c1e4fce0468d0cdefc06ccdad83c2cd673852cd5d2d78cd46bedccce52dc6cc86446dcc81b9f5cc4e0843cc464d33cc43ab09cc3c941dcbc4e2c9cbb79713cb996627cb66cf36cb5ebd95cb3b73b2caf80c25cac089feca6a8519ca16d34aca162a4fc9f87ac9c9bfd454c91ed2e5c8ff3bb7c8973f9dc87e7addc86de505c82812c8c755751cc71dee19c6c17d23c63e22e3c5fb1139c5bde273c529bb97c4cef312c4b0a45bc44f1d63c4036c94c3888789c30861c5c2e1e265c2bf8b42c28f18a9c25a1b12c22d8085c12ccaddc0eb56bcc04e8ae9c032dbe8c012d3d1c00261fabff03d5ebfdd2823bfd845e9
  | 6, 13 => 0xddda7752dd52ca3cdd23812adcd81953dc948308dc74a868dc6172bedc2a917edc0577e4db878fa7db581dcbdb13dc8eda751ed2da60be2bda40daa2da3d8da9d8ee4762d8e1836cd8d74826d879d5aed873b6a9d7ec1eecd7e4acf4d7cfe254d7a0ccb9d79fb587d78b4a29d74ca8e0d73f3678d71b4913d719ca08d6e6c1b6d65556d1d6390028d5bc5864d58413cdd549d10cd4fce462d4d18b23d4734b9cd414e849d411c4a5d3f41e1fd39cf2c9d3880997d2ecf287d2d6e25dd2958f9ed257a39ed227fdf1d1bb412cd1948310d0f5c6eed0b9cbbad0570a11d011f4f6d0084aa3cfe2cef8cfb1e6f3cfaa67f3cf97386dcf76e1d5cf29a6c0cf04b79a
  | 6, 14 => 0xee5cff02ee5c8788ee54c045edbfc35fedae4c55ec579380ec0f3292ebdc9ee2ebac5f5feb8c48bbeb81bb03eb808c69eb72a822eb4e61b7eb3f8ffaeae64e28ead291d4eac16c2eeaadc592ea22a31bea1feafcea128e6ae9938c6ee953edd3e924669ae9009875e8c23f51e8a6434ae846f5b1e84113c9e83faa07e7871d15e6e37e64e6661ab1e65596a2e645e191e62a0139e610748de5e99473e58c7a88e542bc98e48ffe97e48e7313e4864fd3e48190c7e422b678e420612be4127950e3f81cbbe3e1bb5ce3dbe6fee3bf0455e3321549e30783c4e305d389e2fceb98e2eb3d42e19a16f6e0d8ce83e033be18df79a0c0de85747bde3eff46de2aa606
  | 6, 15 => 0xfcb1dca3fc597316fc1e2f5ffc1b23c9fbe5d22ffb4e0bfcfb0bc2e8fafe57a4fa695c9ffa3d3945f9ab09a3f9a42cc8f96c63b8f913ef97f913447df8e02892f8d6d1ccf8bbdb51f881555bf84d2055f835075af7d8978df7c0b87bf7bb60adf79e04e0f7961f8bf6ec38a5f6e09871f666774ef638363df5bd2a40f584a71bf4ccaed1f476d0fcf45f40f2f3ca367df3c02ba3f333ed18f2f9d224f2bbf6bef298f035f1cf88a4f1b5a1e9f18d2de4f1641d89f038df61f037922af02ff304f026324af014da8ff005e41eefcd9ffaefc402a9ef68de5aef51d926ef44b0ffef1dacadef16f08feefd1561eedaf613eeb408beeeb3b761ee788198ee6695c0
  | 6, 16 => 0xffbad7f3ffb833a5ff87e01eff67e417ff461cecfe305462fe2565bbfdec6414fd8ad734fd7c18adfd490094fd28b268
  | 7, 0 => 0x2a57f06c28f9fdf6284205bb2759993b270eafea26c61a862633e43025f33ecb257b89822496e50c2455781f242388ec234bf83521e00d6a2141b64320ea1eee2000fc4a1ecc57681ead13091b8d09c81b2b0ccc1b083b931a64520f1a221b5f19962bf6185a101d18500543177ea1cc1762f5481723c42e1700baa21623d19914fe1606135336fc12fdb82412a563a2127798ea1138db07102f2ef80fe34c8d0f3cf6910ea293260ddf0d430d7069880cc41ccb0c76dd640c735dac0c5d9d770ae0b6120ac3049c0ab9dad907185a9806fac62f06b439d605052e5e03fb30e203ead5ab03c8512203c609690326cda801c6c20201be8721004d9b3e002c7de3
  | 7, 1 => 0x574581d056fc2dcd5656d94254fcfda853588211524ff54c50f20bfe508e11c750766a3a4fbf57694f165e944ee7ca0c4df3b4cd4ca9df194be972db4b9e99a74a9106df4a18f75c49331d91492308e048294e4046d7b14346abf7964690c1e24639cc634634c66045523ebe44fa0ee944d9c0bd43e6200b4330dba142cf7ecb42b981b4421a6af441fbb7b83e7addf63da91bbc3d1ad2503bb1aca63ae4512c3aab64563a53c3583951551839377bff385f8179382f707437a735ab37556c273736f9a636b1472f34b158b934a0028b33579fe131b9b356315f9d6e3008e6782f9b83bd2f654e4f2f21d4522eaa1f092df2d29d2d88960c2b5e82b92b405cec
  | 7, 2 => 0x83bd7a2280f2a44a80bf22f180a8edac803290887f46fa5b7ec354807e4e0aaf7e284e967d656b327a7367267a6abb017a67140179053a877873a21b77716025776d4a3d7696c4cd75ef633875c06bfa75ab82c87594bef9747b1ccf7436d5ab72ad2b9772356e27722bc3d4714d1ff171387e7a6dfdab8e6d5098dc6d06cb8a6ce4032f69af616d699447e2697e961068e4f6546851781f681e8a6a672c5a6d66b80b8e655320ee63e2df9762da60b362b949e861beef946109b91360be40c15f6d6c005dce6e415d9938845d35e0315c9b51aa5c8c93235c392cde5b2ea9d55ae8a9095a80e1765a6631d159fa84fe595582a1583052a457fb54d957b4c290
  | 7, 3 => 0xb2d293b5b2565e3eb0f874f0b0aae7f5af870417af44eff1ae6a6c65adfa1dbfaca7469daca5efbcac4698c0a96eb818a964ad3ea933e00fa810cecaa806c3f0a7d07e08a7b0b167a78f9a9ca6403555a61d8affa5127799a5086cbfa4e85830a3775a35a225af67a03bd43e9d91cd3d9d588f2f9d4e84559d08d79e9c1bd2849bf883899bce82d49b1eed059a7099869a0a806d99f7c89199ad7c9f9772425595a596cd939fb9a1920b2eab914125de8fe33c908fb859eb8f52f4678e5d05eb8e3c128f8df93b8f8d693f878ce4e55f8bd1e2768bb7e6d08a71241a8a19770188d38b4587aff3b9869d0c9285a2b23e852afcf5851b63708511956985078a8f
  | 7, 4 => 0xe422b678e364f421e196beb4e0669cf0e038f97adffc7207decb6a83dcfe1ad6daa4fb64d91aa5d1d89ab972d875b06cd747487ad544326cd51a4ddcd3e98bd4d3e6491ed3e426c6d37445c4d2e60cf7d2863d78d27a8b24d19eea05d0e7f1edd0ab2c9bcfec104acf87e647cdc13e5fcd822d1acb77eb28c9b11e10c8aa5c87c8629724c8360da8c7cdfdddc79c33f8c732c35fc7098bdcc6a01a95c5c33eadc406b2bec2c8eaacc13b4d51c0eb6e1ac03ef3cebfca937bbf23c11abe41125fbb9f4f58bb86a0d6bae5df50b9f0f164b97c5ee4b91319eeb8a0f827b6e3e474b66c4cb1b64bf5feb5d0eae6b4f34c52b4c8f1dcb4961304b34d9ecdb2fdfeac
  | 7, 5 => 0xfde9c511fd99d49efc097938fbbbee27fa77d168f9f58c4ef636c076f51dbbbbf50d1376f4d8d728f406bb75f29f7d3cf21e610ef1da7ff7f1a046c3f0c6f6c7f0c077c0efc9b1d7efb8ee77ef5143ffee73705aee4d03acedc2208fedaeac85ebef2634eb86191aeadfd3e2ea361d2eea20978de964b937e8c08be7e7fa000ae68a58f0e6083825e5821cd2e5673058e51224f2
  | 8, 0 => 0xfca45aa7df430afec63cd4e3c224757bb1606fc2b0028674ad042f43a54a46d9a3ea3b338d034d13825c72ab7974cc85796ac1ab6bd4974161473a4b552177dd4ec968ed459ad36639b575da2c92a79027bad6fd225609b9204bc7c71a971b4c0bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000aa00aa00aa00aa00fff0fff0fff0fff0aaaaaa00aaaaaa00ffffff00ffffff00fafafafafafaf0f0ccccccccccccccccaaa0aaa0aaa0aaa0
  | 0, 1 => 0xffffffffffff5555fff0ff50fff0ff50fffffffffffff5f5ff00ff00ff00ff00f0f05050f0f05050aaaaaaaaaaaaaaaaffff5555ffff5555f0f0f0f0f0f0f0f0
  | 0, 2 => 0xeeee0000eeee0000ffffffffffff0000ffffffffe0e0e0e0ffff0000ffff0000ee00ee00ee00ee00e0e0e0e0e0e0e0e08888888888888888ffffffccffff5544
  | 0, 3 => 0xaaaaaaaaa0a0a0a0f8f8f8f8f8f8f8f8aaaa0000aaaa0000eeeeeeeeeeeee0e0eeeeeeeee0e0e0e0fffffffff0f0f0f0eeeeeeeeeeee0000ffffffff00000000
  | 0, 4 => 0xfcfcfcfcfcfcfcfceac0eac0eac0eac0a8a8a8a8a8a8a8a8c8c8c8c8c8c8c8c8eeeeeecceeeeeeccffff8888ffff8888ff88ff88ff88ff88aaaaaaaaaaaaa0a0
  | 0, 5 => 0xaaaaaa88aaaaaa88aa88aa88aa88aa88ffffaa88ffffaa88faf8faf8faf8faf8aaa8aaa8aaa8aaa8ffffccccffffccccfffffffffffff0f0aaaa8888aaaa8888
  | 0, 6 => 0xaaaaaaaaaaaaa8a8ccccccccccccc8c8ffffaaaaffffa0a0ffccffccffcc0000f0f0f0c0f0f0f0c0aaaaaa88aaaa0000ffccffccffccffccffccffccffccf0c0
  | 0, 7 => 0xfdfdfdfdfdfdfdfdc0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaddddddddddddddddffffffff55555555ff55ff55ff55ff55ccccccccc8c8c8c8ccccccccccccc0c0
  | 0, 8 => 0xffff5050ffff5050ff50ff50ff50ff50fffffffff5f5f5f5f5f5f5f5f5f5f5f5ffffffff44444444ffff4444ffff4444ff44ff44ff44ff44ffffddddffffdddd
  | 0, 9 => 0xffffffffc0c0c0c0ffffc0c0ffffc0c0ffd5ffd5ffd5ffd5ffffffffa0a0a0a0fafafafafafafafaa0a0a0a0a0a0a0a0eeeeeeeeeeeeeeeeffffffff50505050
  | 0, 10 => 0xfffffffff050f050fffff050fffff050fff5fff5fff5fff5f050f050f050f050ffffffffcc44cc44ffffcc44ffffcc44ffddffddffddffddcc44cc44cc44cc44
  | 0, 11 => 0xfffff5f5fffff5f5ffffffffcccc4444ffccff44ffccff44cccc4444cccc4444ffffd5d5ffffd5d5ffc0ffc0ffc0ffc0aaaaaaaa00000000ffffff55ffffff55
  | 0, 12 => 0xf0f0f0f050505050ffffccccffff4444ffccffccff44ff44ffffffffddddddddcccccccc44444444ffccffcc55445544ffffffffd5d5d5d5fffffffff0f05050
  | 0, 13 => 0xffffffff55554444ff55ff44ff55ff44ffffffff55445544ffff5544ffff5544ffffffff54545454ffff5454ffff5454ff54ff54ff54ff545555555555555555
  | 0, 14 => 0xffffffff11111111ffff1111ffff1111ff11ff11ff11ff11f1f1f1f1f1f1f1f19999999999999999ffffffff55555500ffffffff55505550ffff5550ffff5550
  | 0, 15 => 0xbbbb1111bbbb1111bb11bb11bb11bb11fafa0000fafa0000fa00fa00fa00fa00eee0eee0eee0eee0f0f0e0e0f0f0e0e0f0e0f0e0f0e0f0e0fefefefefefefefe
  | 1, 0 => 0xeeeeeeee00000000fefe0000fefe0000fe00fe00fe00fe00ffffffff01010101ffff0101ffff0101ff01ff01ff01ff01ffffffffffff1111fffffffff1f1f1f1
  | 1, 1 => 0xffffffff00001111ff00ff11ff00ff11f0f0f1f1f0f0f1f1ff00ee00ff00ee00f0f0f0f0e0e0e0e0ffffffff00110011ffff0011ffff0011f0f1f0f1f0f1f0f1
  | 1, 2 => 0xcdcdcdcdcdcdcdcda5a5a5a5a5a5a5a5fac8fac8fac8fac8eeeceeeceeeceeecececececececececffffff88ffffff88ffffffff00770077eeeeee00eeeeee00
  | 1, 3 => 0xfafafafafafa0000fafafafa00000000afaf0505afaf0505af05af05af05af05ccc8ccc8ccc8ccc8ffffffff05050505ffff0505ffff0505ff05ff05ff05ff05
  | 1, 4 => 0xff00fa00ff00fa00ccccc8c8ccccc8c8ffffffff00050005ffff0005ffff0005cccdcccdcccdcccdfffa0000fffa0000ffffffffffff0505fafac8c8fafac8c8
  | 1, 5 => 0xaa80aa80aa80aa80fca8fca8fca8fca8ffffffff00550055ffa0ffa0ffa0ffa0fafafa00fafafa00ffffffff00000505ff00ff05ff00ff05cccccdcdcccccdcd
  | 1, 6 => 0xfffffffff0f5f0f5ffff0055ffff0055ffaaffaaffaaf0a0ffaa0000ffaa0000f0a0f0a0f0a0f0a0ffaacc88ffaacc88cc88cc88cc88cc88ffaaffaaffaaffaa
  | 1, 7 => 0xfffff0f0fffff0f0aaaaa8a8aaaaa8a8abababababababab3333333333333333ffffffff00005555ffffffff00000055ffffffffffff0055ffaaffaaf0a0f0a0
  | 1, 8 => 0xfffffffff0f0f5f5ff00ff55ff00ff55ffffaaaaf0f0a0a0ff00aa00ff00aa00aaaaaaaaaaaa8888aaaaaaaaa8a8a8a80f0f0f0f0f0f0f0faaaabbbbaaaabbbb
  | 1, 9 => 0xfffc0000fffc0000aaa80000aaa80000ffff0303ffff0303c3c3c3c3c3c3c3c33333330033333300aaaaaaaaaaa0aaa0ffffffff00330033aabbaabbaabbaabb
  | 1, 10 => 0xff15ff15ff15ff15fcfcfc00fcfcfc00fffffffffcfcfc00aaaaaaa8aaaaaaa8ffffffff00030003ffff0003ffff0003aaabaaabaaabaaabfffcfffcfffcfffc
  | 1, 11 => 0xaaaaaaaaaaa8aaa8fffffffff0f3f0f3f0c0f0c0f0c0f0c0ffffffccffffffccffffffff55775577ffeaffeaffeaffeaffffffff15151515ffff1515ffff1515
  | 1, 12 => 0xffffffff00000033f0f0f0f3f0f0f0f3aaaaaabbaaaaaabbaaaaaaaa00220022ffffffffffff0033ffffffff00220022cccccc00cccccc00ffffffccfffff0c0
  | 1, 13 => 0xccc0ccc0ccc0ccc0f0f0f3f3f0f0f3f3fffffffffff0ccc0fff0ccc0fff0ccc0ffaaff88ffaaff88ffffeeeeffffeeeeaaaaaaaaaaaaaa88aaaaaaaaaaaaaa00
  | 1, 14 => 0xffff0000fafa0000ff00ff00fa00fa00ccccccccccccccc0ffccffccffccffc0fffffffffffffcfcfffffffffffffafaaaaaaaaaaaaaaaa0ffff000fffff000f
  | 1, 15 => 0xff00ff00ff00ff55ffffffffffffaaaaffffaaaaffff0000ffffffaaffffffaaffff0000ffff0505ff00ff00ff05ff05cccccccccdcdcdcdfffffffffafafafa
  | 2, 0 => 0xff00ff00ff00ff00000000ffffffff0000ffff0000ffff00aa00aa00aa00aa50505050505050504444444444444444aaaaaaaaaaaaaaffffffffffffffcccc
  | 2, 1 => 0x55445544554455445454545454545454ffffffffff55ff55ffffaaaaffffaaaa000000000000ffff000000000f0f0f0fd5d5d5d5d5d5d5d50000aaaa0000aaaa
  | 2, 2 => 0xfffffefefffffefefffefffefffefffe0101010101010101ffeeffeeffeeffee1111111111111111555555005555550055505550555055505555444455554444
  | 2, 3 => 0xfffffffffefefefe0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e0000111100001111ffee0000ffee0000ffffffeeffffffee0011001100110011ffffffffeeeeeeee
  | 2, 4 => 0x7777000077770077007700770077fffff8f8fffff8f8fff8fff8fff8fff80707070707070707ffffffffffffeeee0000eeee0000eeee00ee00ee00ee00ee
  | 2, 5 => 0x500050005000522222222222222223232323232323232fffffafafffffafafffafffafffafffa0505050505050505ffffffffffff8888fffffffff8f8f8f8
  | 2, 6 => 0x55005500550055005f005f005f005fffecffecffecffec13131313131313130000fafa0000fafa00fa00fa00fa00fa0000050500000505fffffffafffffffa
  | 2, 7 => 0xffffffffffaaffaa0000005500000055f0f5f0f5f0f5f0f5ccddccddccddccddfffffffffffafffafffffffff0a0f0a00f0a0f0a0f0a0f0a3322332233223322
  | 2, 8 => 0x333300003333fffffcfcfffffcfc03030303030303030000555500005555ffaaffaaffaa0000ffffffffffffffaa0000ffaa0000ffaaffaaffaa00000000
  | 2, 9 => 0xffffaaaa0000000000ff00aa00ff00aafff0aaa0fff0aaa0cccc8888cccc8888ffccaa88ffccaa88fcfca8a8fcfca8a83333222233332222fffffffffcfcfcfc
  | 2, 10 => 0xff22ff22ff22ff22f2f2f2f2f2f2f2f2ffffffff30303030fffffffffff0fff0000f000f000f000f0033003300330033f0f0f5f5f0f0f5f5ccccddddccccdddd
  | 2, 11 => 0x3000300030003ff03ff03ff03ff030202020202020202ffffa8a8ffffa8a8ffa8ffa8ffa8ffa857575757575757573330333033303330ffff2222ffff2222
  | 2, 12 => 0xfffffff0fffffff00f0c0f0c0f0c0f0c5577557755775577003f003f003f003fea00ea00ea00ea0015151515151515150000030300000303fffffffcfffffffc
  | 2, 13 => 0x3300000033ffff0033ffff0033f0f3f0f3f0f3f0f30022002200220022ffccffccf0c0f0c0fffffffffffcfffcfffffffff0c0f0c0fffff0c0fffff0c0
  | 2, 14 => 0xff0aff0aff0aff0acecececececececeff00ff33ff00ff330000222200002222fafaf8f8fafaf8f85555777755557777ffffffffffffffccffffffffffffff00
  | 2, 15 => 0xaaaaaaa0aaaaaaa0cccfcccfcccfcccf000a000a000a000aaaafaaafaaafaaafffffffffccc0ccc0ffffccc0ffffccc0ffffaaa0ffffaaa0555f555f555f555f
  | 3, 0 => 0xa0a0a0a00000000000f000f000000ff000000ff000000000303030300000000050505050000000000000f0ffffffffffffffff00000000f0000000f
  | 3, 1 => 0xff00ff00ff00aa00f0f0f0fff0f0f0ffccccccffccccccff000000aa000000aaaaaaaaffaaaaaaffffffffffcccccc00fafafaf0fafafaf0555555ff555555ff
  | 3, 2 => 0xc0c0c0c0c0c0c0c3030303030303030000000000000aaaa00000000000000ff00000000000033330000000000005555
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1808020040280802044
  | 4, 0, 0 => 0x1103010011028602e13090454680c1980414a0d0602c020a50600810010228303c010f8754280c040e06ea14060206c20500060282612a06028260509542c05040045ea0c040045e3250a030040112a8d01808008bd434140609000a160602048045
  | 4, 0, 1 => 0x1102002070328581833008bd406300400414a0f07020020a50b020020417285018081c88140a080081c08a1a0a04c2411506020020717a85018020080145a0c040040ea140f0043e0650a030321208a8a810011001941001038a00ca14060b0021f5
  | 4, 0, 2 => 0xc0504e2612a830101b0b845418080088008a3506020022850b00c100115a8241001038194200c0400414a31040040e0450181404010528a410011401946a0c0400408a1610820020450a0303c0110285018080e045406080081c00a160a04c24115
  | 4, 0, 3 => 0x1a0f0043a0650c04c241d08a850102403819418080088050a150a04c2411514830100117a850101b0984542c0c0408c22a03040040e2e5
  | 5, 0, 0 => 0x14850180800bc5834091d020020a64d051300800829834080b84c020a6018c410010501d83014138f80c25607850100105019830763a820020a60b050f808120298304006020b80a61d824180800829830143a82092116638501808008298301406220020a638850180800829890141d020020a6
  | 5, 0, 1 => 0xd050100103095830d206020020a60c17c180b0082983014120280c4a60c050e80105019830760602092116078241001050198288709848020a60a0303c010507d8340c041243a1160d0500a0c12029830142584c240160c03010013f8298341404004500663b850101300829828b506020020a6
  | 5, 0, 2 => 0xd3ddec080082982c1409848020a60b3c018080082982c0306020022f60a0081001050199027606020020a61485018081c82982c0c04124022866f0501808008298860906020020a60c050101309045800180a0900c4a514850180800ba1830082485c0c1160183010010508182a140404c020a6
  | 5, 0, 3 => 0xb050ea08008298c00906020020a60c02418271f02988a0906020020a650850180800829830b61d020020a6738501808008298300c3a05c020a60c1087408008298301406020480460c030109705075830140602002e560c0501844120298280c04070020a60d0518c08008299721406020020a6
  | 5, 0, 4 => 0xa03010010f811830143a04c020a60d0501849090458761406020480a60c0509a08008298e41406020020a60c264184b00929828080087c0c1160d3dc18081c829830141d020921160d0e810010507582c0318821c20a60b2d81808008298301406374022b60c05018084a04582c0c55820020a6
  | 5, 0, 5 => 0xc05130084b829800180a1f0484a50b2641808008299fc140602002206628518808008298900906020020a640050180800829a00140602002e860c020480a0e81983414063b8020a60b0a8180800ba1830143e090144a60d0501808008bd8301402820022f60c02092170984582c7606020020a6
  | 5, 0, 6 => 0xb0501808008dd8304b0405c260160c05018441e8059741406020020a60c051187a008299da1406020020a60c051ae081e8058301428820a00a60c2d018084d829834147d020020a60b0301090008299341404004140660006010240e8194280c041240e11614850181e0082982c140400440066
  | 5, 0, 7 => 0x22830100105075800080087c3a0654785018080082982c4006020020a6078a8180800829810870b84c020a60b00c180812029830140609c7c2b60c0518808530298764706020020a604004141f0e819830143e020720a60d050180800b7d830140609d980a61d850820800829830141d12c024a6
  | 5, 0, 8 => 0xa0304e02008298289f3e020020a600060283e0309543014061e4921160c05018083d8459e61406020700a61d85018081e805830141f0280c2560a03010490c84582c9206020020a6079601808008298761406048020a60c05018b34d8298280c040043e28606020361700829898140602092116
  | 5, 0, 9 => 0xb00c180800ba18283a04004140765c2d018080082993414060212e0a60c050183f1f02982cdc06020022f60d050104903045828080d84c020a60b024740800829834140612c022563205018083182982c0c0408c020a6378501808008298341406020022b60c0501878090458301404004002e6
  | 5, 0, 10 => 0x581001140194301454820020a60c0241808248458440c0400414076648301001050758289e3e020480a60c050f8082489182c080082850066228501867008298300c040053a0a64d050f80800829830092d020020a6150300408008298300c3e821360a66e03010010501d8307c04090141d6
  | 5, 0, 11 => 0xc0501808778ad830144584c020a60d03010490b845898141d020020a60c050180800b5189e141d020020a60d0501874008298fa7c040041459640850180800829834140602002f160a0c0180800829800180a09c4c0a51483010010501182a1409848020a60b0501001030958ee143a820020a6
  | 5, 0, 12 => 0xc04c2401050758301404004fc0a615020020a0381990014061d0020a60d0513008008299761463020020a60c0248c080082982ceb06020020a60c030100115b39830140612d364a60c05010970501995ab406020020a63b9d81808008298ee1406020921160780c18080082983014040057a066
  | 5, 0, 13 => 0xc1587408008298307504004141d60a03010010380196e1406020020a61d82410010501983014060b0024a60b050180800ba5830090612c024a60a850180824845806fd06020020460d0501049098459e4140602002206000a81001038195081406020020a60c05042080080182cec06020020a6
  | 5, 0, 14 => 0x5d824180800829830521d020020a6700c418080082982c2d06020020a60d03010010e8b983005040043a2e60c050f8081e89195ab606020020a60c2fc10011401982c14061242411601830040800829830091d020020a6000500207033054761432820020a60b3701808708298520c0400414286
  | 5, 0, 15 => 0x2418080081d4ae141d020020a60c050f8084b829800180a031980a50a0301001100458120c04004140760c20c1808008298001606020022f50c050f41300829830143a9d0020a60b0301001050bd9761462020020a60d05018087c829830d806020020a60a0200207032f18c21406020020a6
  | 5, 1, 0 => 0xb37018330082982c1404005860660a03010490f8458301437020020a60c050263d09005830140f0040c4a60b0141001050118301406021360060c05010014e02988a1404004140660c051600800abd8309906020480a60a01418020082983076061d0020a61480c62080082983014061d092116
  | 5, 1, 1 => 0xc030fa081c82981e141d020020a60c26530080082995a141d020020a60b0501808008ad8340c040e4141d60c260fa0800829830143a848020a60c0241c08008298300963020020a60c05010015f01987608008283a066260241808008298300c04004082860790018080082989e0906020020a6
  | 5, 1, 2 => 0xa0301001038b98307006020020a6078247408008298301434820020a60183010010381182c0c50020020a60d024100105019830bf06020022f60c050188d00829830141d020480a60b050620800ba18307606048020a60c050aa5400829830cf06020022b607830100b0082982c14041240c116
  | 5, 1, 3 => 0xc0511c0800829876140609c7c0a60c0515808008b98280c04124361160a03010240501d8283a04004141f60c020021d0309582c14061d0020a61485018081b02982827040040e0660b050180800bc58a6141d020020a60c051304b00929834147b020720a67105018080082982cb206020020a6
  | 5, 1, 4 => 0x1d9381808008298340c0f004141d60b00da0080082983414060212e0a606278fa08120298300c3e820922460a12c100103819806311a020020a60c11c74080082982c144c020020a64d030fa08008298306c06020020a6068501808008299b61406020020a60c07810010e81983014061e0484a6
  | 5, 1, 5 => 0x148501001100199b21406020020a60c05c26120082982c2204004140660c050180812001830141d0207a0160c0501879008b9830146d02002af60c050180800b45830141d048020a61485018082484582a1406124241160c050f8011212982c140412426116068241808008299349906020020a6
  | 5, 1, 6 => 0x148501808008dd830750405c020a60c2641001050198bc0906020020a60b050180800c058341404090140660c0501808498b98308642820020a60d03010016507586a1404004140660b0309608008118300c248483a1160c050f80853029934140612c024a60c050187958829830760400414066
  | 5, 1, 7 => 0xb031ac0800829852141d020020a67c05018080088182c3106020022f6550501808008298ee0c04004141d65285018080082983408008740c1160c050184b00a598287c04090145960c024180812029834140612c020060d03010016107582c0304004140060c36018081e8058305b06020020a6
  | 5, 1, 8 => 0xc1d810130082983014061e8921160c05018121e0298120c04004141f60c050240a0304582c147f820020a61488818080082983414040e414066718501808008298301404004082e61d9081808008298308906020020a60181410010501d8280c0c848020a60b3a81808008a1852dc06020020a6
  | 5, 1, 9 => 0x5010011001943014061e07c2560c26418084b8298300920820020a65d850100105019876140602092116488501808008298280800828400660b03010010532d8300c3e8212e0a60c05018081e8f1800180a0480c1153b850187400829830a406020020a60d050182c00829876142d020020a6
  | 5, 1, 10 => 0x568301001050758301441020020a60c02418120082983014538214c0a60c264f8080082982c0904004140660c020921d03045834090602c020a60c05018ae1f029834fb06020020a60c0501833008bd834143e020480a60b0c41001050118281309004145960c024ba08008298300c040043a2b6
  | 5, 1, 11 => 0xb334180800829876140612c024a60b00c1808248458300c3a004141d63b85018120082982c2a1d020020a60c1f4102405019830140612d2e4a60c050181e008018522a06020700a61d8508c08008298981406078020a60c05018e60082983009060207a0160c00dd808008298522a0400414066
  | 5, 1, 12 => 0xd05026120082982c14060212e0a60a03010010f8b9972b606020020a60b0a810011401982c0304004142e6000602813090454301406254024a60a0200207030458d61406020020a60c0881808008118da1406020020a60d0503c01050198301410820020460c05026120504582c581d020020a6
  | 5, 1, 13 => 0x301001038114766606020020a60c030100164075834143a820020a61482418080082982cdc02820020a60c05130081202981808008280e0461d82474080082983014258900c4a60c02092130e8458543506020020a600060280c041cd5b83406020020a60c260100105075876141d020020a6
  | 5, 1, 14 => 0x4f1f4f808008298301404005800660d05010016101982c1404090140660d1d81808008299429906020020a645050180800829886141d020020a60b3f0180800811818080087c3a1160b0301001020459b214060207a01600060280c00a594301406048022e60c050921203045834b606020020a6
  | 5, 1, 15 => 0xb00c420800829830146b820020a6698501808008298280c0400414e460c00c2808008ad8280c4f820480a60a0203213008298301406021500a60a0209201038198ee1404004140660d0501001100198349906020020a60b00c7408008298307d3e020480a60b0c41833008298301406021460a6
  | 5, 2, 0 => 0x4d05018081202982c5806020020a6018d4180800829828080081c0c6860c1a81808008298341406020023760c05074271f029830a206021360a60c0501093030458540c040041420606020020a038a188a141d020020a64d0301001050758123a04004145960405c2601051658300c2485c24116
  | 5, 2, 1 => 0x621c2e1200829830140602092736061f4102405165852147a020020a60c0501808118458ee0c0405c020a60c1387408008298763a04004141d60c12c10240e819800140401c0cbc50c0509213090458286206020020a60c050967c1212982c2a06020022f61485018087a8298280c040040e256
  | 5, 2, 2 => 0x1aa1406020020a6
  | 6, 0, 0 => 0xd052280c0400414e140612c102405165c30030a0e810010538ec283a040041468700060284b0092a0ec185f8301001050a1c300906020023e0538602831060cc020a70d05018780400414e180a0301001054d1c0018060203a685e3000280c008280ec16000ec120c0400414c3b0a030100105409c31600a0301001053862560c3e820020a7
  | 6, 0, 1 => 0xc00c28210400414e00148501808052f18280c0400414075e3868280518820020a779868280c0400414e3b0a030100105045c30141d110100105380052140602002686000602808120280cc1806124240105075c3014060207a01b1380076141d020026860c050620c0900414e180a03010010549dc521406020020a34386828d006020020a7
  | 6, 0, 2 => 0xc3a8280c0453014e180a260180800829c300c040f0020a0ebcfc30b406020020a70c020020a0e81822e1806020020a0ed15c30ea0a030104908b860280c04004153970b05018440400414f000b00c180800829c303106020021d173868541404004140670c05018080082a6cf700b050180800ba1c3003110301001053802aa140602014bc6
  | 6, 0, 3 => 0x5010010507c0cc188a2d0180800829c30140612c104908b8601808008283b5270c0a8120c0400414e18150501808008bdc30090400414063438003008008283b0460006010010e81822c180a2c0184b00929c301406020020a8ab860280c0400414af70c052560c2580494e182c050180800829c1e160a0301001053800301406020152d6
  | 6, 0, 4 => 0xc160120c0400414e00228501808008298301406078020a253c60301406048020a70a0e8100105164d0e160a030100105649c30146803010ef05386028b01d020020a70c050180800e2c14e001d8301001344158981406020020a5e38003009040040c6860005010010501e0ec1801afc620800829c341406020020a973860280c04004155f7
  | 6, 0, 5 => 0xc0500a31043bc14e000d050020a03305830990612c1001053858292b06020020a70006018080082a82c000a0e810012c9a1a181462020020a2cb860280c0412422c170b05018080082986e1a0a03010010551dc34140612c1024053aec280c04004154470d05018080082800e1a0a030960824805c2c2a060209201053800060c0400414076
  | 6, 0, 6 => 0x602808052f208c001d83010010507582c2a06020020a343800301409004140660c050103d008280ce290a0c4180800829c00180a0200268823060280c0400414be70c050187a2480414e167e00c180800829c521406020020ac13914761406020020a70c052b60c0400414e1601830100105045de41a0a0301001053860280cb6820020a7
  | 6, 0, 7 => 0xb05018082482822e180a0e8100105411cee1406020020a89b868121406020020a70c05074270400414e000b0a81808009a1828b006020020a03b8009814040041507600060120c0082982c000c050103d008198341406020020a9538009e1404004150761d85018082480414e16b380c180800829c34140400414065e380030140400415646
  | 6, 0, 8 => 0xc030100105076a6e180a450180824845c06140602002590238601049008283a0670c05018491e84802e000a020020a0342983014061e0104908b80030141d004d0c1600058280c0412422c180a368b40800829c3167150301001053860280c04004157d7c500c280c0400414e000c050f80812029a18c50a03010010538002c2a0602014bc6
  | 6, 0, 9 => 0xd43028c40400414e180a318100105511c003b0a030100a5e3060280c04004150e70b00c18080082b0ae180a0301049008a1c30141d12c10010538002c140602978c160c4b028c40400414e1a0a0e81001051a1c300c3c1f410010538002c1406004d0c1600068120c0400414c0064850180800829852f80a0301001053860120c0400414bc7
  | 6, 0, 10 => 0x601808248460ac1a7e050180800829c76141d03010010538601808008283a2570c05010010312822e1878050180800829c9814580301001053860060906020020a70c00c280c040045ee3b048301001051a1c001806020020a99b0601001050740c6870c430280c0429814e140609c10010501dc9e1458030100105380034141d02002686
  | 6, 0, 11 => 0xc05018080082acae180a2c0187900829c001806004d0c182b060280c04124022570006012080082a0ec000c05010260082982c03060209201053860181e04004141d700060100a0e81978c1804830880800829c301413820020612b860283a0400414c170c052560c0400400f290b050180800829c003b0483010013430003008008740c686
  | 6, 0, 12 => 0xc05018782580494e180a031560800829ef614028301001053858543106020020a70c051600c0426c14e180a168100105591c301495830109b053be034f706020020a7000a42808008280cc140612c10010501dc00180a04c240105310c280c04004146870c03010010507626f810d050180800829c00180602978c182b550340c04004141d7
  | 6, 0, 13 => 0xc030967d0412402e185f850180824845c300906020020aa23800340c04029790561d85018080082894e000b050100a5e41d800180a020020aa73060291606020020a7000681808009a20ac000b05010013441d82c0306020020a343800280c04004158260c05018080082ab4e1801850620870829c30b60a030100105380086140602002686
  | 6, 0, 14 => 0xb05018080082b22e183b050180800829c541406020020a0fb8002c030602014bc60d05018080082b0ae180a030100105601c00180a1d41001053068280c040041586700059b80c0400414c180612cfa0812029c00180a0200c685e3060104909804141d700058060c04004d0c0c25a78fa0800829c00160a0e8100105306028050602092117
  | 6, 0, 15 => 0xc02418080082a10e000c0501824053058301424848020a033914280c04004146870b05018780400414e450d050180800829c341406020020a173850623406020020a70c05018740082a26e180a0141001050b9c7614188301001053824180800828b2687000616c0c0400414c180a310100105511c3009580301001053990761406020020a7
  | 6, 1, 0 => 0xc05018084800414e000c1d81808008298310c0a030104908b8003008009a20f056868ec280c0400414e184c850180800829c00450a03010013430682827040041406700058440c0400414c000483010012c9a1a3018060202e01053860280c138f8146870b051a00c0400414e160a450180800829c521406020020a103860280c25820032e7
  | 6, 1, 1 => 0x1d830100105074d0e184c8301001054a9c2c1406020020ac8386028081e00414067000d4280c0400414c1896050180812029c3014040041406a2b861a0cf06020020a70006074080082a0ac000c02014bc83c15a901a06020020a0eb860187d04004152a70b0500a310400414ef30b050180800829c30140612c100100380030140609c7c686
  | 6, 1, 2 => 0xc0308808008283ae180a030100105441c341425820020a033800304e06020026860a2c1700c0400414f180c050101300829c003b06020021d343060280c25821360a700061320c0400414c18048304e0800829c3014ba8301001053dc0521406020020a77c060287c0400414e18270301001051a1c30141d020020a81b800341406020480a6
  | 6, 1, 3 => 0xa03010010507d78e00240501808009a1830140424c020a033860280c04004157870c3a828c40400414efe0c051880800829c301406048020a89b858280c04004152e70c05018080082a92e1820050180800829c001615020020a0330681808008283a11724050180800828d0e18061242e1200829c30030a0301024053800300906004d0c16
  | 6, 1, 4 => 0xb050184b0409014e186e2fc180800829c3014060b01001053860280c25804952a70b05018080082800e1a0a0e8180800829c2c140612c104900b850967c04004145970c0500a3a0400414e185f850740800829c30090612c1001053860280c04004157470006028081202a0ec1a048301001051a1c30920a0301001053862dc1406020020a7
  | 6, 1, 5 => 0x18501808008283ee1a0a084180800829c3014028841001053800761406020d0bc60c05092130900414e1a018a8180800829c3014066381001053800761404004140660c00c54050400414ef20b050180800829c00160a004140660b060187843020020a700068120c04004d0c1820024180800829c3014a68301001053860280c04004158c7
  | 6, 1, 6 => 0xb05018080082a54e1804830100b00829c001606020020aa3b06218141d020020a70b05010010501978ead0a2c0180800829c30dc0a030100117b800301406048141160c052280c3c80414e1804850740800829c3014060204601053800341406020720a60c4ac1808008283ae185f888180800829c300906020020a60b800280c0400415876
  | 6, 1, 7 => 0x5dc30280c0400414e000c050180884805830143a82092010538ec30141d020020a7002ec280c0400414c180a020020a14019c521a0a020020a03386028b006020480a7000601208009a20ec000a03010010564d83014958301024053800280c04004142060a0141808008280ee000a020020a0fc1da3e1a0a0301001053860280c04424020a7
  | 6, 1, 8 => 0xc05018084b80414e180a032ac0800829ee016150301001053868280c0400415827000602808008a00cc1806020920a0e845c00180a020020a903060280c13820022b70c050184b0092822e000c024740800829800180405c2601053060283104004140070c051b40c0400414e180a0e8100105409c301406022a00105380030010501983056
  | 6, 1, 9 => 0xc17c280c0400414e183b030104900829c0029150301001053060293506020020a7000501808009a216c1a0a12cf80800829c761406020ce01053860283a04004141170d0301049008283ae160a0e81001051a1c30bf15020020a0338002c0906020020a60006018082487422c000d050020a60c1dae1000a03010010538ec280c040f0020a7
  | 6, 1, 10 => 0x6028081e8060ec180a078100105019c30142d020020a3438003042060200268664850620c0400414e000c05010010309580018060283abc60b051600c04004141f70c0501844008f814e000c030021d34305800160a0e8100134300030140900415076000501808052f216c18210301001051a1c001a04004140682b0602808008280c257
  | 6, 1, 11 => 0x1d85018080098c14e180a0307e0800829c3014760301001053800300c04004d10860a030921200828b2e180a020020a0344ded41a0a0301001053860280c04004152f700060285a04004d0c180a020261200829c3014060209211343800300c3e820480a60d030100105074d0e182f824180800829c301475830100105386010490b80414067
  | 6, 1, 12 => 0x68280c0f00414c000c0e81001344158341406020020a9bb8003014138f8140660b0a818080082850e180a033120800829c001a06020141d5e3060120c04004150370a03010010501c22f810b050180800829c30141d020a801053860967d04004140670c05018080082b10e000d03010010e9a1800180602014bc84300028080082a0f0a6
  | 6, 1, 13 => 0xc0508c0800828d0e180a030964900929c30dc0a03010e1053bf82c14c7820020a70c051600c040f402e1a0a0304e4b00829c00180a030d0bc60b06028b006048020a70c43028c60400414e290a0301001052f1c301402830109b0538ec280c040047c0a70006028c60400414c180a030960812029d60b406020020a2cb860280c0400415647
  | 6, 1, 14 => 0xc0b4280c0400414e000c050184b1212983009028301001053800303a04004141d60c2fc120c0400414e180a030109400829c31670a0c4100105386018080b8041513700060100a0eaf20ec000c0508c08009a18312c0a020020a033800300800874d10760c05018080082a5ae180a030962405129c001827020020a033058060c0400414047
  | 6, 1, 15 => 0xc05018080082ab2e166e0c4180800829c30ea0a2301001053860280c040f015027a40682808008280ce1a0a030100105329c301406020020ab63930280c04004141170c051a00c0400456e1a86050100105019c30141d0209201053800341406020d0bc60c05018490902822e1815030100105011c30140609c7c0aa2b858280c04004142e7
  | 6, 2, 0 => 0x60280c040f204c1868030100105075c311406020020a0eb8ec2808008280c6870d05018490900414e185a0301001054ddc30148a0301001173860280c04004001170005818080082b0ac180a0301001050bdc300c3c020020a0eb860289825820020a700060280c2484822c001485010010541d830140612c024a34385828270400414067
  | 6, 2, 1 => 0xc050740800828d0e1886024180800829c00180a030024a953060280c04005800a7000ec280800818d0c1875050181200829c00180a030964a5e30003014008298304600060280c040045ec18041242e1300829c341406020020a613bf82c1404004140671d8a8280c0400414e001480c180800829a761a0a0301001053860280c0412494117
  | 6, 2, 2 => 0xd05018080082840e3b0c024180800829c00180a0e810013430002c2a0600414c160d05010010501822e180a450180858829c00180a020d0bc83b068280c04004154570d2c1680c0400414e180a0301001055c9c343106020020a0eb860280c3c020480a70c0146208008283ae180a110100105019c30140404c020a89b8002c1406020480a6
  | 6, 2, 3 => 0x14851600c0400414e1a0a030100105549c341406020020a023860280504004140470c12cfa7c0400414e003b8501808008298001a0a020020a823060123a04004146870a2c2860c0400414e188d050180800829c300906020020a81380030141d02014bc60c494280c0400414e140602092010501dc2c1425820020a033868280c040f0020a7
  | 6, 2, 4 => 0xb050180800829d0e1806020020a0ecb9c2c141d03010010538602808008280d4470a03010010501cd0e185b0301001054ddc30dc0a0306601053800300c04090150560a030969f0400414e1804830100105045c2c0906020020a34386028511d020020a700060123a04004d0c180a030109305045c30143e0200224053860287842820020a7
  | 6, 2, 5 => 0xc0309608120283ae000a030100a03af18001404004140685b3e0300c3e820020a70c03010010507400e180612c104900875c301402830100115b8002c140602002e860005018080081cd0cc90a030100105549c0016048301001343060287506020020a714868540c0400414e001d850180105305800180a020020a9933e0340c04004141d7
  | 6, 2, 6 => 0xa030969e0409014e188b850180800829c30140612c104912386028310612c024a70c05074080094014e180a0301001050add34140612c1001053850180824864020a7b8858280c0400414e1a0a03010010560dc0018008283a0660b0ec280c0400414bc70c4b0287c0400414e180a030100105445c2c14108301001053930280c04124020a7
  | 6, 2, 7 => 0x148582808008280ce180a03010491e029c52fe0a030100105393c280c04004146870c05018a00400414e180a020920a03045c00180a030020a8eb000301406020022b60c05018792480414e0006020020a0fc158301406020f601053868280c04004158470c452360c0400414e0c041242e0105165c30141d020020a2538002c2a0400415076
  | 6, 2, 8 => 0x13c280c04004d0c000c0501049030458001a04004141d033060280c138f8142577c06828f60400414e3b01850180800829c3014188e81001053858060c04005c20a70c03010010507654e180a450181200829c981406020020a343860280506020480a70006010010501a10c180483010012e029c3008008283a065e3860280c3c048020a7
  | 6, 2, 9 => 0x130280c0402978c180a55c180800829c76140611010010538002c1400829830760003c280c0400414c180a030104900c79c00ad0a0301001053068280c04004155370d05018080082850e0f04850180800829c30146d030103d00b800981406020026860d0501049008280ce180a2c8180800829c2c1406020020ac13830967d0400414597
  | 6, 2, 10 => 0xb0a9600c0400414e180a030100105499c310c0a030102405383c761406020020a7148501808008e014e000c05014065e30582c14259f010010538501049098041459700058060c0082982c180a030118d00829c301406020480a953800301400818d0c160c3a82808008280ce001d85010010541d83003150c410010538628c140400414067
  | 6, 2, 11 => 0x68280800818d0d690a0c4180800829c00141d0200268833000303a040043a6860c03010490b82822e180a03010010548dc283106020020a03b858060c0400414bc70d0501808008284ae1a0a014184b00829c312b510301001053be0341406020720a70d050100105018d0e0007824180800829830090602092010538607408008283a687
  | 6, 2, 12 => 0x60280c0404626c180a12c020a03129c316818830100105386818082485c020a70003010010541614c1801851a00800829c300306020020a1438a4340306020020a70c05074080082a6ee000c03010490b845834140607810010538003001053060f0560006828080501978c000c050182405129800160181410010530003014061d0020a6
  | 6, 2, 13 => 0x60120c04004d0c000a030040800829834030a0c410010538003014258040c4a6860501808008283ee160a0301001054ddc3014065441001053860280c25924240170c05130080082a54e180a0c5580800829c341406020020a89b8ec28b006020020a73b85018082480414e18048301001051a1c301406022fc01053860280c04004153e7
  | 6, 2, 14 => 0x6028082484c22c4c0a0c4180800829c30220a020020a033859d42a06020020a77f058540c0400414e180a030100164029c2d4615030100105380030140400414af60c050184b040f448e000d020020a83c158301404124260a08b80030090602014bc60a03092870900414e16150304e0800829c301428830100105380030144c020020a6
  | 6, 2, 15 => 0xa0c6d60c0400414e180a030960800811c30143c020020a033c882c1406020020a70c3a828080980414e180a3101001a6029c301406020921208b860280c25910020a7798a4280c0400414e150a030104900829c34140412426010538003014060f81545600060283a041a178d000b050100105019c312c0a29c1001053860123a06020020a7
  | 6, 3, 0 => 0xec280c009a182c180a031dc0800829c30149203010010538601808008283a2e70006028271f02a0ec000c1f4f80800829a84160a0301001053dc02c1418820020a70006018080082a42c180a0c4187900829c280c04004141f08b914280c22020020a70b0a8184b0400414e3b0a0304e0800829c00160a03010685e3061d414061e8020a7
  | 6, 3, 1 => 0xc2d0180800ac414e29aa050180800829c2cdc150301001053860120c04004144a700060280c04006c4c180a0e8103c00829c30140602092011738002808008280e0660c05018080082afee1813820020a0e819c001806020021d173060280c040041562758501680c0400414e1801850100105001c30140612c1097053858280c24848020a7
  | 6, 3, 2 => 0xc05018080082a1ee001503010010542d8312c0a03010a6053800300c04090141d60c052ee0c0400414e160a030103c00829c2c1406020020a103860280c04004151970c050620c0424c14e160a020020a03045c001806020d0bc82b058280c04004154570c560280c0400414e000c13810010541d800000a02002070328ec280c25820020a7
  | 6, 3, 3 => 0xc45018080b80414e18750501808008a1c3014259f0020a2538002c1404004150460c0518c0c0400414e180a0327a0800829c301406358100105386018780405c020a70c0500a0c0f00414e185f850181e00829c301406020020aaeba68280c04004152a70c024620c0400414e180a0312a0800829c3414061101001053860283106020022f7
  | 6, 3, 4 => 0x13c2808008280cc000c12c10010e8198301406020020a8e38003014259f0024a607850180800828d0e180a1681001052bdc30143a820020a89bbe0341404004140670c05010010501a5cef214850180800829c3014580304e3e053858280c04004155270c050103db180414e3b0a030100105305c304b04004141d033801341406020020a6
  | 6, 3, 5 => 0x7f058060c0400414e000b03010010501183014065281001053800761404004d10760c05010010501a8ee2980050180800829c301406020480a343860284b04090140670005018010530616c290b0a8180800829c000f0a0301001343000981404004140660c0509608248040ce180a030e84900829c2c030609c10010538003014040f6c6016
  | 6, 3, 6 => 0x9d051600c0400414e000c020020a8241580009060200268833050180824804141f70c0507408008f814e180a03010010532dc307606020020a89b800301406020486860d05018080082a88e180a1e0101300829c003b0a0e81001053060740c04004141d707824180800828d0e18272c0180800829c000c04004141f0eb060280c0412423137
  | 6, 3, 7 => 0xc05018440082a06e18018a8180870829c3014040041406953860280c25820022570c05062080082808e1810830100105075c00180600414c18430602808008280d1e70b00c184b0400414e180a154740800829c30143c1f01001053c329e1462020020a714d20280c0400414e180a030100105475c34149583010010538001e090602002686
  | 6, 3, 8 => 0xc0501808008b894e180a030100105599c2c1406020020aa9b8681808008283abc70005018080087cd0c160a020920105019c301468031ba01053862601406020020a70d05018082482822e180612c10490b805c00180a030880181b0501808008283e6870c030fa080089014e1804850100105019c00180a0307c0a12b00030140612422c16
  | 6, 3, 9 => 0xc0500a316e80414e180a52c180800829c304706020020a343800300906020d0bc6000ec18080082a0ac000a020020a83c2d8001a0a030104908b000300904004140660c050820800828d0e000a030100a0faf18301418830100115b83010494385c020a70b370060c0400414e180a030921200829c001a06020020a8430a4280c0400414117
  | 6, 3, 10 => 0x5818080082850c160a020020a031a1c2c2a028301001053800341406004d0c160003010010507614c1a75050180800829c3014061d0100105380030470602002686aa520280c0400414e1895ad0180800829c761406020020a81b858540c040041547700060020a0eb060ec000c0508208009a18000306020020a85b06054141d020020a7
  | 6, 3, 11 => 0x6010010541e10c185f830100105011c301406020037c0538002c14040040c6860c570280c0400414e160a030100105095c301406020020a9c3860280c09004146870c160283a0400414e180a12c104909805f02290a030100105380034140602978c160c334280c0400414e1801850180824845c301406022ec01053860967c04004141d7
  | 6, 3, 12 => 0x602808248460ec290b00c180800829c001a04004141d83b060280c3c020022570b050181e0400414e1425a78f80800829c31790a0301001053860284b3e020920170005828080501978c1815050100114019c30030a020020a173800301406048026860c050184b0089094e180a032e60800829c280824a1c2601053860280c040f402687
  | 6, 3, 13 => 0xc05018084b82a54e180a4ac18b300829c00180a004d0c183b0ec280506020020a71dafc280c0400414e160a03010010544dc3014af0301001053862f40506020020a70c05018ae0400414e1804830103c00829c30140602002bd053860280c04004156170a03010490d80414e000c0501812052f183014060227801053860284b3e020480a7
  | 6, 3, 14 => 0xc051a00c138f814ead0a0301001054ddc30b6580301001053800300800818d10560d370280c0400414e180a030103c1f029c30dc0a0141001053860280c3c09c7c0a70c0301001050766ee000a030100a5e429800180a0301097053060280c2580494bc700060283a0082982c000a030100134429800180a02978c183b060074606020020a7
  | 6, 3, 15 => 0x1dc30280c0400414e290a030104900829c001a0a020026883b060283a0400414bc70005806310400414c150a030921200829c2c140412426010538ec121406020020a70c050b4b00400414e001503010010501d80018040280cbc82b060280c258214c0a70a0c41808008283ee180a0301001055bddf0180a0301024053860287c04004152a7
  | 6, 4, 0 => 0xaa06828310400414e180a154180800829e501a0a0301001053860280c04004151270c3f0280c0400408e180a0301001054c5c001a0a0e81001053060280c04004081170d088280c0400414e000d050100a5e41d8301458030104908b869600c04004141d7
  | 7, 0, 0 => 0x602808008280c687000617e2a06020020a700060180800829790570c051600c25820020a80c050620c04004144a80c052560c25820020a800000300c008298305600060280c040041553700060280c0400414287000a4341406020020a70c0a8280506020020a80006028082480414067000003008008283a0660c0a8280c0400415478000602808008298307700058280c0400414bc7
  | 7, 0, 1 => 0x60061418820020a700060280c04004151370c050182725820020a80006028050600414c1700550341406020020a70006018082485c020a700060280c040297994700060280c0f020020a7000003014040280cbc6000002c0306020020a6000003014040040c6860c051600c0400414c1800000340c040041505600060280c0400414257000002c1404004150760c518280c13820020a8
  | 7, 0, 2 => 0x602808008280c4a700000304e06020020a60c050180824848020a80006218140600414c170006028082484c020a70c05228b006020020a800068280506020020a700060280c040f0026870005828b006020020a70c0500a0c0400414bc80c2fc280c0400414bc800060280c00829831e70000030140609c7c0a60c05018081e004146880000030080082a0f05600060184b3e820020a7
  | 7, 0, 3 => 0x76140602002686003f82c1406020020a70c0501808008f814688000ec280c04004146870c051a00c13820020a80006006bf06020020a700060280c0082822c170c050187813820020a800058280c13820020a7000617e14040041507700520341406020020a700061600c04004150570006a181406020020a70c4b2181406020020a80c430280c0400414bc800062581406020020a7
  | 7, 0, 4 => 0xc0501808248041513800060280c04004154470c3f0061406020020a80c050620c04004155280c00c280c04004141180c2fc28b006020020a80c052560506020020a800060182704004150570c0a8280c04124020a80c051600c042cc020a80c050187825820020a800058280c25820020a700068280c0400414117000621814040041507700060280c22020020a700060280c040047c687
  | 7, 0, 5 => 0xa42c1406020020a70000030142d020020a600060280c041241411700060280c2480414c170c0500a0c13820020a800000300c008283ac160006054140602014bc700000280c04004150b60c43028b006020020a8000605414060200268700060292b06020020a700060184b04004150570c59c061406020020a800060280800828230770c430280c04004154480c0a8280c0400414688
  | 7, 0, 6 => 0x30140602978c160c3aa181406020020a800000301406004d0c1600061d41406020020a7000628c1406020020a70c0500a0c25820020a80c3f028b006020020a80c430280c13820020a800068280c04124020a700060280c00828d0c170c051600c0400414118000003014060209211600000340c04004141d60c00c280c040041585800000300c0400415086000601808008283abc7
  | 7, 0, 7 => 0x61b81406020020a70c05018440400414688000600614060200268700060280c25804144a70c00c280c04004146880000034140602014bc600000341406020026860c0a8283106020020a800060280824804150770c430280c25820020a8000003008008283b07600060280c04004d0bc700068280c04004146870c050184b04004152a80c050180800828d0bc80c00c280c04124020a8
  | 7, 0, 8 => 0x6028310600414c17004002c1406020020a70c051600c04124020a80000030141d020020a600060441406020020a7000003014040297907600061600c04004141d700000301404004d10760c051a00506020020a8000602808008f8140670c050184b040041411800060280c220200268700058280506020020a700060280800828d10770000030140612c024a60006006140602014bc7
  | 7, 0, 9 => 0x58280c04004141170006028b00602014bc700060541404004140670c050182704124020a800000280c04004140760006028b0060200268700060182704004141d700068283106020020a700060280518820020a70c051600c0400414688000600a0c04004150570006028d006020020a700060291406020020a700060280c3c020020a70c05018080082894bc80c05018080082822c18
  | 7, 0, 10 => 0x60280c040041547700060280c25820480a700060280c040041400700000981406020020a600060280c258209201700060280c1382014bc7000009e1406020020a600060280c13820026870c050184b04124020a8003e0341406020020a700060280c04004152e700060184b04004141d70c050182704004146880c0500a0c040041400800060280800828950770c3a8280c04124020a8
  | 7, 0, 11 => 0x60280c04004d0c170c050620c04374020a80c050180800828d0c1800060121406020020a7000003414040041406600060280c04004152a700060280c2582014bc700060280c04004151e7000602808008280cbc700060280c25820026870c051600c04004144a80c430280506020020a80c050184b04004146880c05018082480414c18000003014008280cc160006018080082823057
  | 7, 0, 12 => 0xc0a8280c04004142880c430280c04004141180c051600c040041537800058280c04004146870000030141d0200268600062181462020020a70c050620c13820020a80c59c280506020020a800060283a040041468700000300906020020a60c052280c04124020a80c050187804124020a800058280c04124020a700060280c0402978c170c0500a0c04004141180c2fc280c0400414118
  | 7, 0, 13 => 0x600a0c04004141d700000300c04029790560c0500a0c04005de0a800000300c04004d10560c050180800828d10380c050620c0400414c1800060285a06020020a700060180800828d10570c00c280c04004140480c050620c25820020a800062ce1406020020a7000002c140602014bc6000002c14060200268600060180824804150570c3f2181406020020a800061f81406020020a7
  | 7, 0, 14 => 0x602808008f8150770c051a03106020020a80c052283106020020a80c430280c04124020a800058283106020020a70c0500a0c04004146880c2fc280c04004146880006054140600414c17000602827040041406700060280c04029792e700060280c04004142e700060280c04004158570c0500a0c04124020a80c2fc280c04124020a800060280c04004d10370c370283106020020a8
  | 7, 0, 15 => 0xc050180800828d10280006218140602014bc7000621814060200268700060620c0400415057000601808008283a11700060121406020026870c050182704004154580c430280c040041468800068541406020020a700060284b04004140670c024280c04004146880006028050602014bc7000617e140602014bc700000301406020480a60006028050602002687000617e140602002687
  | 7, 1, 0 => 0x60280c04004226870000034140600414c160c00c280c04005c20a800060282106020020a700060280c0082978c1700060062a06020020a70c0501808008282268800060541404004150770c430280c04006980a8000003009060200268600060280c04004d10270c051600c040047c0a800060283a06020020a700000280c04004141f600060120c0400414687000602808008280cc17
  | 7, 1, 1 => 0x60284b3e020020a700060061402820020a700060180824804141d700000280c04004150a60c430283106020020a80006028ac06020020a70c00c280c0400414bc800000301400829830760c0a828b006020020a8000003014060207a01600068280c0400414bc70006006140600414c1700000301406048020a600060280c040f4020a7000002c1404004140660c2fc283106020020a8
  | 7, 1, 2 => 0x60280c041240268700000300c040283abc60c3a8541406020020a80006028b00600414c1700000300c040043a6860c518541406020020a80c051600c04005620a80c050180824804146880c050182704004142580c0a8280c13820020a8000601808008283a6870c0501808008289411800000341404004150760006028080082979077000003008008280d05600068061406020020a7
  | 7, 1, 3 => 0x60280c24848020a700060283a06020026870c370541406020020a80c050740c0400414688000621814040041406700000301406020d0bc600060280c1380414c1700060280c04028d0bc70006828b006020020a70c0a8280c25820020a80c051600c0400414bc800000521406020020a6000617e14040041406700060280c0412414bc700060280c0400415377005c02c1406020020a7
  | 7, 1, 4 => 0xc4b0280c25820020a80c050180800828946880c050184b0400414bc80c00c280c13820020a800060280c040f0020a7000602808008280c11700060280c04004154570c050620c04124020a80006160b406020020a700060620c04004141d700060280c2580414c1700068280c13820020a70c050180824804144a80c050184b04004480a800060280c00829839570c050620c04004142e8
  | 7, 1, 5 => 0x60284b04004150770006028310602014bc70c00c280c25820020a800060280c0424c020a700060283106020026870c05018080082978c18000002c2a06020020a600060280c0402894bc70c050620c04004146880c05256b006020020a8000602827040041507700060280c040049468700060280c040041552700068280c25820020a700060280c04004140470000030140400415046
  | 7, 1, 6 => 0xc051600c13820020a80c370061406020020a80c0500a0c040041553800000761406020020a6000002c140600414c16
  | 8, 0, 0 => 0xc05018080082822e1886050180800829c30140283010010538617e1406020020a70006018080082a0ac000b0501808008298301406020020a60b860280c25820020a70c05018270400414e180a2c0180800829c00180a020020a83b060061406020020a700068280c0400414c180a0301001052f1c00180a030020a60b060541406020020a7
  | 8, 0, 1 => 0x60280c040047c0a7000602808008280cc180a0c4180800829c301406020020a25380030140602014bc600060280c04004d0c180a0301001051a1c3014060209201053800300c04004141d6
  | 9, 0, 0 => 0x301406020020a6
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 3 => 40
  | 4 => 49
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

def S63_wireSAt (i : Nat) : Nat := if i < 406 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 406 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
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
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 12 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 182
  | 5 => 1290
  | 6 => 2399
  | 7 => 900
  | 8 => 23
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 2, 0 => 0x94bd2e7d
  | 3, 0 => 0xf72d151bf60581a9c77151fdbf253039a459eae381f805d76ef5210468478a4f4c32204a39d01603
  | 4, 0 => 0x58713dcb55bfe7ae551170645398bc4953054168509519fd505cca904fbb30974f5523e24ee8f5194e82b1364c5d5b2c4bad6fd44ad8ce9148fd935d476d2e03455c67123eb19a313de64aaa3d3e4ce43b6d5ba63b17858f3993108f37489a0036ac178f35ae6882353e1c4133a5d63832c609ce328bd3df322e75e62f9f21d52d52b3ec2c92751329b9d6db278777a8253bf017228ff048218baf8c20e999432058e1fd1efa93621d42ee461ca9abf81c0fa688198c23cc1446a5b013fc541713c5126810fffedf104252ca0e1a43040c732b2f0bdfb04e089843f3076cac4f06cdc08b067e3ed90551345b049c3a950247153601cbe66100d573d900148bdb
  | 4, 1 => 0xac7eec70ac7d3d80ac5a89d3ac1a0b5ba91cf69da6a5d802a57dd8d1a0c67bdd9f415fb89f2ac4d89dabf8c99d4fdeae9d2d20889b01262299e43e2094ec6204942c55f7928a357791d2a517911a3d009118b7799108c8388fb3d9f38fb164468f8aed9b8ed4644d8e0191618869cdb583c59017819d5c177c049150775bf29d771b2d2f72fa0cb7727e3ad070b484836ff5b4d46fe4a1dc6fd39a3b6f5123286e57b8a86ae07ec769154b9e6613cde0650a037364a3d5166410343563b1aef86333d24262dd0db562579483619d944a6170659160f2ddde60eb6cd26079fa6b5fbc456d5ebac8375c4d3db45b1eca645a9a8ef259f958fd5995aeea58faf44c
  | 4, 2 => 0xfcdc8dcaf6f57568f64ef808f35962def31fe0d4f02308e6efd8df4cee022819ebadfa3fea7b28efe6eb85a3e6d6b88fe6c40b7fe4798151e3518df2e3405903e2287463e04ef9b1e00962d0dc7fb07fdb0a262cda8c18a6da7f89b4d79cbb76d6729b54d4f69831d2feb5a2d27fa4d8d084830bcd81fa9dcd0d7610ccee7fbcccbbf779ccae3655cc343f77cc27692acb0ca9bec9e30449c9dc29edc9bfd454c8bbc89cc71d71e3c1f5ca4dbdcb42adb9b099feb9a000f7b94f678db90c8616b74bf6d0b6555483b62baa38b149879cb131d854ad8f5d41
  | 5, 0 => 0xcbf07170c881c600c58ca7e0c5477950c0e3e180bef273a0beb4a300be828e60bc94ce70aed77cc0a7dc5a00a7064200a395df40a1d13a00a05a0c709b66a1b0948cef20927e4ef090ddbf40888c2e507eae0a507aa9836078006e8077ce1d30740a9ec072ed6260716988d071066de06a867f10684f68406739a67064e6589064d2e47052119210517624c0507ba5704c63e1604806de1042f257303eabbab03c6988802e4987302e1964a02d618b402b118dd0285f4dc02615930024d07fb01e8b4e601c6c20201ac9fb301a15a4b0177355d016288a9014941cf014921f0012e05e800e46d3500c2b64a0095eac30086279700643e4100430c4c003017d0
  | 5, 1 => 0x19edb7b019cb01261988dbf81955e26619456ef3189b7ce318992235189439b11762f548174e200b173caf78171a842616e6242d16341e94162f01a1161ad547158eef3215615336155e545815531c3a151ca834151331ce14e5bdd214bd7f9d147f2396147d8863137ac1fd12a54f5012a524a01294194b127299d31270b5381254b82712210c86120b336d11b7cc1011a35cd0119c8dc2117dce45116dff3d116b1fdc10e00a6c10cb751510b56a05104d67b0104362e01034bfc6100d2e040fc644070f28bf9d0ef8bc3b0eee69890ec105400ea293260ea141990e9625080e7410130df9c5a50da60dc40d19fd900ce9c8f30ce5238e0cd63c9d0cc72319
  | 5, 2 => 0x25a9d112258b6f062579d2d7256faf57252e6cae252afad924b1bc27249048dd248bee7a246770642441b677242a602c23d2b46b23ad4b8f239a6942237b85282339893b22eab21722cd0e462278f39b2274c3e62233ead8221769b521fb211021fa5f2820b8364320a587da20a5717b2084a732206448c4201911d11ff051c81fd85dbf1fbf29321fa165c31f8120f71eece09a1ecc57681e7f13f81e5ac0101e429c441e3fa52b1e3c25cf1e1b7a9d1df27fdb1dc1fb291d9863c11d89c0851d84a4cf1d83696a1d17c0c51cf9a28f1cdcde5d1cdbdeba1cb4608a1c67bfbf1c6214e71c4639081c2f70101b9c9d8b1b92db1b1b677b221a6cd91c1a49e77c
  | 5, 3 => 0x328d28a231dfba55318fb547317c283c3177ecdb3115c78c30f7c71730eda1fb30c8632f30b7e8af308cc4f3308354fd303f5f00303dd9792fe4219c2f326d4b2f2ec6c02f1c09cd2eb77eda2e16ae142df280b92dbe6d762d62937c2d51a09c2d4a95912d19118b2cdd563f2cc5ae432cb69ab22c8cd0372c560bdf2c41480a2c2d87fc2be1f0212bd514e72bcb60692baa42282b5ce1ae2b48c9a52b277d922b1255482b033c342ab1c1712a76d8f72a3922622a00497329f785a729da19b729d2a79f2980fb9028cd0938289f7943288b1ca12885acf1287efd512720647a26d9063626c0a6a926adb23b268a16df26660bd8264c3ff2262ae13225d9bb08
  | 5, 4 => 0x3f87f53e3f79c6fe3f6077c03f4f62703f4df9603f37dcfd3f32f5f83f205fae3f09ef533ed3e6683e6a57443e69fbf63e4780e93e2d3df93df62efb3d972c213d66db213d4f86683d41445c3d16964d3cdb060c3cd11ac93ccf5cee3c7500ae3c6218e33c2c20fa3c16bbc13c048e183b57da2d3b3d27653acb3ab939f4873139dc004039c9256239926380397a617e38e6f7ea38a9b09f38a01a0c388044eb380f3a2437f6271337c58d5f3786e11c3752c82036550f87361fb9c135ea7f77355247893546d02134f79862348a66d13423ad9a341f77f1341586f73411840433d8f91033c9991633658eb4335ef50e332b817c3313873832ee6dbe32e910a7
  | 5, 5 => 0x4a23659949db7675494fa15148ea068848c0ecdb4872cd5b482f9454480b669d47e860c047b22e5047aaff3f4799b0a4478cf934475e7c09475b229047259db047231965467bb89c465c04bb46480db34631da7e45f7fa2745f6bfdd45c0b75645b0661a45805f2e453f961b44fdaacc44fa0ee944e59dad44db8e4144d9c0bd44bad9d644a669c74489b0a04464449a43ec42b743cef8a14399b0fd435e586a4358dd804329287f4316946c42fcb33a42e5678c42c2a966427b3ab842602eca421a6af441945d834158018141351e704112f8ed40f1947940ac768f409fbb7f409f31a1407c06c84059c3b94049feb3403263b03fb4b3033fac556c3f9ccc1d
  | 5, 6 => 0x56248ecd5606f44e55f84807556657725551aefc553da38555371a335520323354c1651e54b3f8fb545283c8541c43265411113853df95ac5373ce35534b504553478f40534082e25319053f52cb6e5752b944bb525c8977522de58252297a8f5218b22152027ae051fdea4151f5b6ca51085cf250ebdbe9506efed7506ea99c5056fa545043eab14fc7a1484f89c7024f8431e84f10bbc84ec5af014ea0b6b14e794a3d4e61ae084e56765f4e55830e4e3e6d554d7b02c54d77b6f04d1d10134cbe1a0f4cb47f414ca1c9834c917d3d4c8071fd4c5311274c5186034bf13d6b4be40ef04bdf84784ba417b64b3583354b319f2c4b18e4aa4accaf5b4aafb965
  | 5, 7 => 0x61abe3c9611aec4d6119b31460f5bb4560dea42b5fa966d55fa31b825f9a4d515f7de11a5f7a5b8b5f404e4b5f3589d55ee8f9c85ee1825a5ea20ef45e74aae95e56d7695e0390685d883f0a5d6548e95d35e0315cf064ad5cd0be0a5c3a3c975c3456325c3153ad5c20f9bd5c0c985c5c0b2de25c013d975b58f0515b47f2915b33257d5afd68855ab5ddf55a8e63ae5a6b06195a4b59835a151913599bee05599a420b599874f6597323b5596258d4595c335b5922e5fe5915885a58e3236c58d5ee3f58c522f75892144557fb54d957fa9869579be369578a52c7575b2818574e708d571ff35456e2741056c761325699c2c05696c89d564a05f8563493b4
  | 5, 8 => 0x6e9c15646de6ed346dab9f1e6d9959d26d8fee796d5837cf6d51bb646d33e5be6cd156056cb2fac16ca71c9d6ca0661d6c9fa5616c946e346c7f19f56c5096e26c38ab736c00561f6bd358556b4c8b2a6b18871a6ad320b36aad9a3f6a72bf7f6a31cbbe69c4789669a0a9146954ba456953fb23692e382768e4f6546880432f685414b767d5647567aa82556790a9d5677dc5ed675a2f576750b29b66eeb734668956c36685e3806550557265488ea265378701650f31fa650ef4e364c5b3ab64b3192a649e21f86499abe3647ec81864595bf364455661640a556663eda48963ec3d9663b870366349a09c634748be631a2d94631647f662f0a9d462639e0c
  | 5, 9 => 0x7cc9f2cf7ca8de377c30464e7bc407fe7ba4d27f7b9d3dc87b9b2e167b783a357b41ef607aec44777a9f0b367a0b21b579a439d779a06a2579923e4278d3ff5478ca2e3b78839543784eb3917849d7eb777b0c38771b2d2f770555e476e84b1d76c1dd7676b90ca476b4ae06764875867644301f76240a8475e6102775c06bfa75551c5e74ecd33674bcb751747b1ccf7475edb574229884741cd5fe741bba317415c9ac7385152873811ed3735186777317837b72f784a1729a066c7284089a72782e0971de131071d0fe65719cb41a71057f7470fac3b070ecf27870e29743708e48bb7080e5d97070fbc1704952b16fee372b6f8f6b816f47007d6f236198
  | 5, 10 => 0x87fc5a6187bdfd4187aff3b9876ffc7f87496aaf867e29c68678dbb9863845bb85d2223585b12fc3857507238555fa8885207d52849e19ea8483591984730f0584630ee184469f31843c2767843617e3842586be83f9c48983d27e8883caf14f83b2305c83addce2839ea35183920bdd83902b168362296682dafdc2829af3f98256a4a9822d8f75821e45fb820ec5ff81f6efc881ede3cc81b2fa2b8166842f80fadc9980cf622180cc11ac80352bae803290888004297f7fc8b0b97fb997357f941e727f741bb17f3575e97f2e84d07f2daacf7f00cc3e7eb09d8c7e8976537e686a9d7e5aa6b97dee66907dcde1167d8ee4377d3244547d05fe477ccd90a8
  | 5, 11 => 0x94f3b77494a5738694a209e0945604a7943874f4941df2c293d043f393c4a0ed93927efc938c689a935bdbf79209adb39186490491785d9d917297ff910b67de9109e2b390eb4fa590c9593390b3f07c908f72a1907436748f87b9b38f482ae68f00eab78eea3ba58eb1f21f8eaaf6a98e9c47578e2849a88da4ec7a8d85b28b8d5096488d35260b8ce5ad2d8ccf4a2c8c2c66c98bde9ccd8b8e42c48b85cc168b2de71f8ac1f8548a9f6bf78a5479b58a2353588a1dced98a0a0ecb89f1fdaa89bb6f0189810262892b13428924ecde8914962b890e62cc88f0e6dc88a4c04488a3129e889bee558894244e8857548e883bc15d88361fc38824f3c98817b877
  | 5, 12 => 0xa17d767ea0d9c364a0a8ff68a042bd81a0334f2b9fe373809fb8225f9f76f88b9f54be919ef2e60b9eeaa5879e87c4639e52cb2a9e3324879e15d1669e0eea7f9dfbf1399de196ce9db432a49d8720509d7ac8029d6ffb7b9d6f6dfb9d4807fb9d3109559d2a8f619d28bd919cf776e59cb66c0b9ca9cba39c8afe469c3547009c09c4c89c073f569ba92da99b7dcd189b6d832e9b67bd7f9ace7a379a91d1e79a9053da9a13818799ebbc4e99b814da993cc3a8990b46c298eeebbc98538966984edc8a982a9be997f5b63d97c3331b96bbe66896b7314596aceef196aa1c049648a49f95fe086495d43c1095b891c495af65fe9585dfcc9541cf8f95296bf7
  | 5, 13 => 0xaf092fddaeb63aefaea03b35ae1d871fae18e19aae05354bae04e232adc1b114adb2fd5fad6f2c56ad26e159ad253738acf3590aacc4aad3ac91d5efac779081ac634969ac4697bfac2fabb9aba18b64ab984d2fab96660fab6b3184ab321bbdab290681aaecdee7aa31c373a9f3b383a933e00fa88c4034a86ccb65a7de80e0a7bd65f3a7847a46a77b05f7a714469aa6e16005a6cef7efa6ad7462a6aa8d39a69d73aaa67974cca611acfaa6071374a5fc0085a59e988fa57c5f35a5581bdaa54d9ae9a5137ecaa4e13067a49f043fa48f7867a448b3f2a42bb2d0a408e51ca3ea3b33a3c15c95a340817fa2d695b8a2a9a0c8a24c67bda23ad12ea1848342
  | 5, 14 => 0xbd04b7c7bcdd7e30bcdaa0b2bcafea1cbc6e0c3cbc681046bc5d55d5bc549d95bc398812bc1c6f3bbb566e3dbaba86b0bab7eb8ebaa8672eba5c8b6eba3ab98cb9a51184b93b13e0b9008501b872d34ab86d8b9db7a33dabb7a223ddb7a1fd3ab77907e5b7776e78b75ed9a3b71ddba3b6d39873b6d22123b6a1e294b68c2519b6820c4ab6790707b6347b8bb63307f6b62e7b95b6101f9eb5d7dba8b5b667c1b5126585b4d4338fb498db99b4961304b42de766b40704fbb3d28026b3bf32e1b36bc7b0b345ef3db32de309b323e6c1b2ab28f0b28f5434b27645bab208b40db1f0af38b180be05b175392cb0c7a7d9b0b5f7a9b0a86fe1aff6b006af6774ca
  | 5, 15 => 0xc9ad4dc9c9988640c9344de6c92f8dd7c924745fc8fc7f67c8def8dbc8afd448c7dbd2dec7d472aac735abb4c71238a5c6e6cec9c660184ec647084ac6150262c5ee6adbc5bde273c575d633c55be88dc4ee5421c4c48fe3c490e4b4c3f5f204c3e9e907c366b746c31656d3c2c8eaacc25dafbac258113dc24c87cac20e0ca5c1ce1caac1cc90aac1c411d0c194f705c18c248bc06332bbc0618ad1c03ef3cec03de639c024d17fbfff63b4bff0095ebfc0ef13bfbbe317bfb2bf8bbf4dbc4ebf23c11abf0b0027bf06777dbedf8fd4bedde490be933d20be4334cfbe31e14fbe1fb562bdf18729bdb8b5dbbdb0ff1dbd70502bbd56e25abd404339bd22d950
  | 5, 16 => 0xd6108b00d5eaa1b2d5ac28cdd586237ad56a878bd556568fd51436ced5095b13d4ef38f6d4eecf17d4d38a82d4327135d40de8b1d3cd583fd3b0e550d3ace39bd3a2e8b9d305860bd2b1f4b5d27ea164d27ae039d227fdf1d1eb2bced1d134dbd16db6e4d15397e6d110ec5ad0c279edd0643aa7d04e9914d03a2745d00b98c0cfdd0ad8cfabdcc0cf64d40ecf292bf6cec443d5ceae3edace9fefd8ce28767bce25d980cddc1acccdbfe2afcda3bae0cd805adfcd607dc1cd3fef94cd1d0d86cd1a820dcc76c9edcc26dbc8cc241208cbf65d2fcbc53787cbb79713cba474c1cba35384cb7a665bcb77e328cb693604cae35f5dcab5c2d0ca76fca8c9fa5f33
  | 5, 17 => 0xe53763d0e51d2acae503a55be502dd8ce4fad8dbe4a5de1ee453e08fe404af5ce3e188cde3be362ce3ad9016e36614dfe35839fbe31ce362e309f07ee2d3d5c2e27e248be2196656e20196d4e1af0028e1a1291ce147cf7fe0f16a0be054ba1ddff9e6aedf95a00cdf6b8cf8df430afedf3af91fdec5bc47dec27cbdddfc863addf17798dd926c4fdd5dd612dcde22dedc636ee4dbd3e1a9dba29cfadb889ab2db0e0fb5daf68a4edac4ca20da927da6d968c379d963036cd95ce294d946f288d8fec94fd8f68877d8c92459d8b8328fd875b06cd85b92acd7f4f39bd7edfcf8d7eb45f7d76a4952d74d231bd70be977d6faea45d66dbc00d66c4fa4d6498ea5
  | 5, 18 => 0xf299b0eef1d33f8ff1c9ae51f19f8017f168ef69f1590028f14ab3c0f142cae2f0f5857df0d03f94f0c9db47f0429833f03c40bcf00411e3f0019c36efb8d86befa1ed07ef81ec90ef2e00fdef2bbc11ef0f6205eeea0404eeb58faaee7cb68cee7a45e2ee5bc42fedc77af4eda658d3ed8a629eed6bd4d3ed55185ded51c65bed1875f2ecd07021ec9a4c8eec92440eec809887ec438b58ec2124b6ec05a659ebc706d2ebb73879eba131edeb2f1cc1ead291d4ea96468cea7ec44dea436c15ea2c3d15e9fdf091e9453427e93d0ff4e8f36f42e878caa3e861d288e7ae899de766ce63e71fcfd1e67c9738e5f717a3e58c7a88e54ca1b0e54c834ee53c854b
  | 5, 19 => 0xfddfea37fd94a92efd90b9acfd8fdc97fd79c7b0fd3fe6d8fd314560fc8ec3ebfc88adb0fc6d8a53fc4d957bfc3fc17efc15be6dfbbbee27fb678b0efb5242a7fb0c6676faffb266faf96770faadae68fa62eb7efa5f4748fa369143fa34760cf9f58271f9bffa8df9bfb0f2f95a7f2df92e4527f91b0e5ff8e092b9f8bad3d4f89aca46f899fa75f88fd5cdf8559f3ef83ff6e4f81c3ff1f7d15cbcf7474a22f71c4120f6ec38a5f62c1165f620a9cdf5e19a48f5cdbc91f5a3edf5f5938957f553b900f52c16dcf51946a2f4e757aaf4db5aa2f4a95246f48b51d1f44bd043f4183a14f3c5fc52f39bb0b6f36e82a3f2fdf762f2cd2f23f2bdde49f29f7d3c
  | 5, 20 => 0xff76e574ff2163a6fef9ab8efee1676dfe907d2afe723852fe2565bbfdfc30b9fded03c8fdea6bd3
  | 6, 0 => 0x604d71205bd16be05bb07af05812dff056c7ab2051e66cb04e9c22d04d253f304d0bb3a04b53d63047ad62104757772044fe47503fa11ce03ead5ab03ea732403da82b103bde8f103b2f4780391081a0386dbf8035754150326cda8030a954a0304a94302fcef1c02d8b6f402ce14f402bcb07e02b90eac02b8fa690287c42f026c6abe025fa8db023da29301fb881901ec40a501d4cb8b01d1085a01b3c65c01a15a4b01a0b6c0019acb2b015f91e90153d265012f4dfe012df3ec010fde8600fddd1a00fce51a00db611a00cad50a00c2c19100bc658000ab90b2008e5757006d3b210058fce40053fa2500506ecd003813a8002c7de3001c5aff0011a8de
  | 6, 1 => 0xe7410130e09fc9e0ddf0d430ddae8e30dd9a5a20db679900dabb3ec0d6aed530d36fcee0d02eaa60cf53c120cd81e8f0cd5dcd20c8001670c76dd640c7364380c54863f0c23f90c0c1edfa10c1ccd1b0c09f44a0bb7c1130b5b96930b35da7a0b165cfb0ae0b6120ac70dc60ab709000a7c5cea0a778de80a244d850a0dc95409ef779b09eee4d109ceee9d09c0424009b7903a09b64c77097dc7800964b73b095adc0a092e5e20090e0ff408bc3e4208a51edf088f56b708791d2307df1b58079f3b600773cea3075b003207328992072c559907140c6006f3be3406e24b5206b0db7c06a81fdd069c7b4a0658b28d064eba2b06495234061e02d5061b2801
  | 6, 2 => 0x16473482163f6c34162aec6815d55ea215ce2a5215caccff15ca920415b2d90e15b0196b15a3cfdc1598caa115728bb215492c841524b93414ef7bb914cc1a5c14bd7f9d14bb8ef314a71c891470774f145ae41513f075ce13ed462613b147eb13aaf271139b0fb51377b157136cf62b13606067135336fc1352e504132c953712fd842412eb51db12c9ebdf12b0247d12a578ab127798ea126de687126d30b9123ca57b11d4fb0311c9fd8611c1edbd117f925d1161c83210fec28210f67da810e9a09310c719ca10be96901072f85510342473101214780fe34c8d0fab98460f9260d90f7d4fb20f713d9e0f61f9b00f5c5ae30f3949220ef5aabb0ef10317
  | 6, 3 => 0x1c15d1511c14bec81c124f4e1bfd09b21bf11aa21b90fc8a1b799d071b77ce591b6a91cf1b48d0f91b42de9d1b3b35251adb37921acf6f9d1a971b4c1a222a541a1b8bba1a14b0e31a03016119ed2cbd19cb012619c42d36196263ae19559314194ff85a193769121934d2e01933a1b818f2c37118e8483218c95bd718beda1b1894b46b1886b293186eeb71185b91301858e3c418523500184eb778184783b5181f38141805e22e17cd783317ca11411790ca7a17739bee176ddc191759a494174efa5c1744ea3217389f1e16efa0bd16ebd4a216e5bf5316da9fbe16d65c4e16d094e416c8a5c616b35c8e16b29e5316a736b5169966e61691fd4b166ef2f7
  | 6, 4 => 0x23e6598023bf85c2236137c222e4f53622c94e7822bbdafb22b034e7228c0f3d2285b1fb225609b92216ddb92205f99c2203dae221fb211021b797a3219a9cea218b8c7421688bb3215d02402152e5ff213d0eb421050d4120ea1eee20d8ad8620cacad82058910a204bc7c7202edc641ff484211fd3fb1c1f7e87921f55bd851f3d90391f18ba8f1efe10491ee375101ee25fff1edf31171ed5d86a1ecc57681e60aaa11e548ece1e52cccf1e51e49f1e0f0fea1def83c61ddd13c71d83696a1d73c5b51d4f03f01d4d07631d3d23f71cfb886c1ced72a41c86eb061c707dac1c5766541c5698951c3958a21c35cb001c35c0431c2fa4101c2c952e1c270b54
  | 6, 5 => 0x29c62ce129bb0f9c29a73bec299bb4ab296d2eb9292794bb292571db291a050829060f6d2903befc28dc0eb828a1a2f7286eeca928611bee28246e2b281608dc280a045c27df70d727d9491727bbea3727bad6fd279ad36c27908086277e256a2759993b2751d376274135b5273dd2d7270e7bea26ed651f26c5a00126bb0883269d5d7a2686e356266e8caf266d292c266a1862264c082626020cca25e34c6725d9cfb225a276cd25a060372585a297258177f9257b55822552643e252681ef25153ec524ff646024f2b99624e71efa24e612ab24e44a9424e190be24d141ff24c6db37248ba0ae2471b6872455781f2452142a2427640224195bb223f28f71
  | 6, 6 => 0x3008b2782fea185c2fd3e97c2fcedbe12fc0fa962fbb37062fa9edb82f94ef382f7a3ed82f77dd182f6b2cd02f589f3c2f226f6c2f0c89392ef714b02ee415c22ed715732ed39c582ebb11e92e9f00bc2e9b72062e5674b72e3c7b152e3b78172e1309a92df17baf2dd3c6d32dd1a7ad2da3cf082d4960222d3c5be82d1962b82d0cbbf42cf047fa2c92a7902c887e062c5d7d862c4c1a582c41480a2c2d87fc2c1547672bd8be422bbf25062bbe27f12bb17dde2ba0f8882b9995122b7d4e8f2b5e82b92b4911002b3004742af99df92ac839752ac68bcf2ab79d7f2a9f59212a8573992a82c5162a69204c2a57f06c2a33a2c82a28a1492a1794b929eab549
  | 6, 7 => 0x3680656536416bf3363cfe783607daa33606beb43604a69035f52bdc35c08d5d35babf7b350c8487350c646035022df934ddb3c434d487fe349e610d343e7db3340d0d8f3403a59c3403763033e5831533c0eaf733b3da1133b0dcb03396113033851cf33377066d337536f4335d6e88335315fb3303945332febef232fab43532f6d4ab32dfa63f32d05c3c32c66f5932be084932a61dc93279c80532737a2d32641d11322b6911320bb60831e598dc31ce07f531c848b931c612a331988c22313cac14311f632a311c332b31193f203109e79f31054e6b30d5288630c505f830b620c53097b9ff308bb1b83084e619306a5f6b3039fee4302ff2483023f05e
  | 6, 8 => 0x3cb290703c9fea023c948ffb3c7c07c63c351b353c2bb6dc3c29d5943c1d9ad63c1c53963c19e2fa3bff2b973bddebe23bdb8e0b3bd3af5e3b7fd9643b7cca463b7646983b6261de3b5a69003b46b7f23b258d963aeac1b33ae81c293aa2ef183a9d02293a6197923a5247e43a4551103a28b34a3a1ea8703a1b25fb3a11bb2739f4bb3139ee477039e6ac4c39b575da39b37ba0398c0cca3980e4fd3975977239697657395155183938a3873919609238eb39b238af6c0638818233387bb16f384e789038053b6e37dc0af537c3588a37b0a86d37a366b93781cd0a3754ebc5372f0319372637ec36fe776e36e6b62c36da573836d61ca936c5666836b247fd
  | 6, 9 => 0x42dba3b642cf7ecb42b01a1242a611a0429ad84f4286955a4284b34e426967eb424fe851421eff86421a6af441f6a1e041f015a941de018d41d67dc041d0e86441c7005d41affda4419d62824198225a4157a990410f17fd40cf3531409ebae4409ced364072ff16406aae79406403154045bdae4038a851400b8a903fda9ae63fd6031a3fd197163fc2158e3fa6f1653f257f4a3f220c0d3f0151ef3eff0cc63eef11ad3e7b585b3e73adc83e4c4b2f3e4bb3cc3e2383c33e1d369b3e11ca343e0ff8913e0c49483e06c1243dd287783dc53a893d9edce23d9eac1a3d90fc5f3d74a7e53d414d063d1f8c333d111dbc3d1012583cf39af63ce809133ccdb41d
  | 6, 10 => 0x4a1ef81e4a10b73049e0a70649d58a7a49ce259a49b6db57497b5fa84974fdfe4956e573492308e0491c288d48f8f79448d0ed9348ce066a48bb25e348b423cd48960df8484ab1224836107d48325e2048294e40481923a747ff408647f0662447ba8c1a47b943f54798f5c947621b9f47520efd47414006473ed11c473dfc2f46fe7d4846dfaae646c3c478469d12b646908de24620a5d2460682054604da4345cfaf39459ad3664581c198456e4fb6455e1a11452a7e614524ae53450c816944d9a000444d3ace443fa759442d08cc442a991f44002a3943aa082743a11883436dd5f24349bb824330dba143258b7f432350b843188d4a4310e9ff43105970
  | 6, 11 => 0x51ae99095160b8df5158cfe951586327512dd60d5104ce8d50f5d99050df226950cb5b7d50bb2e185096c674506b0bf7506765235056154e5041939d50099d2f500962404fd676904f93fafc4f8e074e4f6084724f3a833d4f1fd6b74ef6478b4ec968ed4ec642fb4ec11e334eabfc1f4e4d8b754df3b4cd4ddc07d64dc6aa214db733d84da638a64d9c68e94d957a164d5a09e84d4c7fb24d2dcace4d2a574b4d1a27904d0a38594cd81f5f4cc241514cb836774c553ca44c4c03594c36993b4c2222324c0192364bb980b04b7db4fa4b6ae4434b3f659b4b319f2c4b16f3ad4b05a8554aafb9654a9248104a9030b24a6a5ed84a573dbd4a3f97374a3e8e01
  | 6, 12 => 0x5878bb975857b7255824dd12582194ac57e229d457c5aaaa578564f9575cf008575ab348574e0059574581d0571d135d570e61fc56f712c056bea9f456ad4d855665e3bf5652d1ca56224d6356192c85560808d455c78ce055c7049455a9e7775587db4a557c4ecc55757cf555539d955543998c55386514552177dd54f98a3654f7da1a54db89c154d4fb8654d4ec78547ec759545db5bf541717c053ed843653b9999b53b386e453b1b0f5539f85635398eec65378e3da53530966530aa44152d0ca9152cbe91252be970152a30aaa529f974752837b4f5280967f527fa130527b24c3526e947452691c325243efa6521ed553520e40795206aea151f9078c
  | 6, 13 => 0x5ff5153d5fdb7d165fcd57355fcab7895fb1c9d15fa624785f93c95c5f8a48b45f7a5b8b5f4a1e555f2437665f22689a5ee92fe15ed8fb2d5ecb52695ec4a3115eb8d2395ea378895ea00a9a5e985a945e5f6cb85e2ec0cb5e1db7055e000df55df119f55de2456b5dc6ac865d971beb5d6808305d399a325d35e0315d2943e05cbabeca5cb372a05c9b51aa5c95722b5c7c045a5c6ab5f95c500b5a5c3945fc5c392cde5c3355645c2ed8435bf981c95bb876d55b891d1a5b584e8d5b17cbf65ad8b3b15ac266a25aba89e55a9d427159e01a1659c59d0e598b120459819e915967d2c6595210ed594462f05934fe33592778ff58f1435558c55bc558a5d72e
  | 6, 14 => 0x660438aa65fe2d9e65f64c1d65c8ca4265bc2dc965b9b9336598b0b665959c6a656c2a4a656b0082653d38b8651d5dc264a88b9b64a5bd1c649e96ee649e21f86487459a64810a8d6481093e646fef756454d45e644dc70c6437bd956416d81464066f5764023ae563e9b1e363c48b7463b8703663a2a81c63999d8d633a3f8262da60b362d9d44762c6ed5062b949e86271b84e623b14036227d9c061d9b60a61d7b7b161d230d961cd647e61beef9461ae2e4461473a4b612e79586122c116610fb31f60f474f360f1b2aa60e933d060cccb1560bbbd1060ba190560b8431960b47631609c1b546089a3c86076bfe060579c4e6054e9d6602e7f0c602d728b
  | 6, 15 => 0x6c84409a6c7f5a4b6c7f19f56c6a29316c62e9936c5b81eb6c12d0176c102fa16bd497416bbe6fb96ba6bfe46ba42b606b989cec6b87949b6b22ec2f6b1700be6ac06ba66aad05446a6fb5cd6a6ec8da6a4c1cc76a2bd05d6a2823696a05ab7e6a041fc069f3110a69dae4d069d336d269c73fc669c5740369b363c869ab82fd6987e8fb698742ae697e6210695f4ecd694cd4ee69259332691d3d7a690a47fa68cbc4b768ac7d9368a20ad9686d86ee681e566a67f9116667f4f3c267f3389867e65a23679bf1d16785611167159ebd670528e766e8091466b7e48d66a5c50c6693469c66835f6966717cc5667140e26651246266336efa662f036966273962
  | 6, 16 => 0x72145687720c52cb7207a34071ebe4c771e5b8c771d3b8d871c1653871a6478971a1b0bc715e12d1714d1ff171384a7a7125092f71047a6a70da77fc70d798aa70b8314370b4274070a2969e70541fb9704caf9f704952b1704614ac7021f942700f94716fe2db956fc734116fb758006fb383a06fb181d26fa7bd856f9b05916f6bfbe96f277c5a6eca4bdd6ea3d14d6e78162e6e6cd5596e696df96e4b47886e3dbc076e3d92fd6e292c076debe8ed6ddd53b46dd4aa3b6dceb4506dc712b16dc4a9766db432526d6d0baa6d682f466d5be5d36d46855e6d44dd576d2d61226d1c59076d09fdeb6cfdfd426cd93c016cc9d1ec6ca4af856ca11a9c6c896525
  | 6, 17 => 0x77d42a6177cfa1fe77bbb50c77a99cab77a6554177a52ee1779f1a1f7780b4ac7772b2c5775cef20774c3db57743a912773a51db7737afff77165ca4770d21e777033fc276dcc54076b65a767681e477766edcd67641f94675fbbee375ef633875e243a575ce17cb75c54a0d75b9792375b6438a75ae8c4875aad75a75a1d82a75710b4b7566a2a1755d7bce7544990a7541659e7535ad007526c1ae752371b975167b1574e40ff874ac76f074a6874174a06a14747108dd7469ae02745e97ef745c3d0b7436a1ab7423bb517417933b73a09568737805d0734cf26b73240e35728d194472669c45726667867238889a72356e2772332703722bc3d47227ef8b
  | 6, 18 => 0x7eca033a7e8c11557e6a2a057e60d2797e4fcad87e4e0aaf7e29d9467e284e967de79ebd7de39c977dd546c37db9fbfd7d847c1e7d7283597d6c88ed7d1e78737d1d27917d0e672d7d0a66bb7d04987a7ceed3bd7cd73dbb7c5ecfe37c5b11af7c246e627c08edab7c0344de7bee9d4e7be319937bd939a57baf38f07b80fc3e7b783a357aec44777a86a7017a7f0bdd7a7109f67a601ff17a514fa279d675d479c938d479a3718f798e32bb7974cc85796ac1ab793681a279200b20791422b678f013eb78d3a2bb78ca623b78bad86e78b2912878a500207893a4fe78872d64787fa106786900e678640d157840d8de783883267836ce04780e1ae377ed5fc6
  | 6, 19 => 0x85975dcc857ea49e856118a98550ef4a853c7a2a852e5a4584fe66ec84f74ef384b3998f84ade48e84a2a155847343058461a74b8415dee58352d0d0834ffb4083448f8982f15acb82dbeb2f82d85c4082d040aa829cf63d827095e8826cfe1c826bbabb825c72ab821a9f5a81f8f7c281e53e6a81c9533981a6c6908198870681839fa88166842f8144e4af813f0cef812f0301812ef5b78124c8ef811e239080c6e3e980b480b480a8edac80929c35808ae97d8085a4ae80842077805225458051a40f8017e5b37fc132597fbe6cdd7f98e1957f75064b7f5d27147f54750e7f46fa5b7f36ffa67f353cd27f1f82377f1f08ae7f17e54b7f019c0f7f00cc3e
  | 6, 20 => 0x8ddd7bd38dd703fc8db7f2db8db2cb6c8daf16458da1d88c8d973d8f8d8ff2cb8d034d138ce4e55f8ccaa99d8c9aed148c17fee68ba5ba878b7dab948b6cc04f8b68ad588b5d1fa48b48b1358b1352c48ad29f448ac314638ab77aee8ab5f4f08a8ddbc38a6f28c58a677d3f8a4b66a28a4146bd8a3ebf9d89f8c66989e0699e89d05f9d899354ef898b5d51897dc5388974b5f689116b988907ccbf88c536ca88a470ab888e01e9888880e7886e691e885106b2881ed6b387f69f2787b70e2787aff3b9877e775b873d97da8734e8a18705feff86fd39e386f0bba8868b81408685af7a865890b28648ed5b8638fc42860d3ced85c938d9859df6588597b209
  | 6, 21 => 0x9571ea4795556f4a954ab8c5953538f195275c1894f6c92494f3b77494daa91494728ec69466ad87945433a494304983940bca6493f9e77c93eddade93d8f5d793c61d0a93a96b2b938c689a935e2f009337de449312eb0f92e9738692deb4c892dade77929491569254b74f921a58d19212ba4291e5598f91d2a5179184c0d4915a59b4913d1cf1913b7bdd913329219108bcc690fab24490f8618f90f08c5d90ac6d6090a02fbd9077e13f9053e3b89051e97190402c4f9034598c902bcf6a8ff7cdc68fbd75ce8f776e4d8f67ba338f5c73f68f2e4c468ed44de68eb87c568eb752318eb515258e8a03388e84f6c68e7de2fe8e5d05eb8e449de78de548e6
  | 6, 22 => 0x9b8d5f559b8642569b8556f09b3852bc9b2ca00f9b1b72a99b0f339f9afef4439aec99279ac388729ab5ee649a9a51419a9863b49a419e0d9a11a2049a0a2de099f1014199e4f5fe99e4558399ca996e99c6e77a99afaf8a99a2f584999a13a8998a49af9984694899413da1990a10e898efa10798c74882988aa0f398815e3898813bbe987efe9e986a8dc8985edf7998536727984db9c0984422fe9836cfac98359f4e97fd200997ee41f697db65fc97d0908097b87a109790f744977ac13e974501dc973d6579972ddbe796fed3d396f8e57796e31c939683de5a96801a0a965ec138963aa4f8962733e59626a44996085a6d95fc990095eac38395aad8c9
  | 6, 23 => 0xa3257249a3121464a310a4afa2aa9ee1a2a9a0c8a28ace1fa21e368ea20d2db0a20ba1eaa1ebf9e8a1d2a8e2a1b4322ca1b21588a18481d8a15d0875a1540534a1381d8ba1130cb0a0f18081a0d1c1b3a07df073a07b13bba060c2e0a0594099a03bd43ea038d8e1a01fa9ea9fecc9369fe623509fcdbd859fab49979f981f559f966d9d9f8960419f5539d09f5539789f5089929f209ac99ee8b6a49ec8b52f9e8ca4af9e255eab9e2145d19dd9e2789dd7890c9d9e5c869d9b9cf09d8eaf569d8bd2d19d79f5369d6d0e6d9d320ba19cf0d8719ce335269cdc02bf9cb29c229cb1c9fe9ca9ffa39c51bed29c4a82759bef37f09be347f39bb8d5e99baf417f
  | 6, 24 => 0xa991d42ca962b9e1a933e00fa923c45ba91d944ca90e7b61a90842a0a8ff1027a8d20451a8a2c057a89e4d69a89e444aa879198da83a13eca822a1b7a816c3c4a80f15b6a7dab947a7aeb3f9a7a0472fa78e67f0a786d596a6f5cea9a6ea41f8a6e0238ba6c9845ea6c06680a6a9703fa69d73aaa64d4191a64043caa63ee52da62ff7b1a62d1cbea62afbe1a6009e0aa5fabf58a5f4b3e8a5e9cf73a5e9a999a5e0c257a5d8952aa5bea974a5b085cca5a40a08a59f5c89a54a46d9a5282274a4fc2372a4b7a235a4a96e0da482d909a4750862a470812ca4654216a43528c9a43178eca42341fca40e4686a3ea3b33a3a600d3a360bb99a352c72fa32ca4b0
  | 6, 25 => 0xaecbbf20aec12a87aeb52f56aea5bafeae487938ae3b9dd4ae39f850adf7aad2adf139a7adc1c274ada2156bad5d7485ad5bcfe3ad5a9e8bad36fdbead0ea1dcad0e882ead042f43acfe1617acf1fc10acebca08acd05308acbfc222acb287e4aca5efbcaca45b5aac9a5080ac7dcf14ac6914c8ac685cc8ac5e3c3cac539e04ac408cd1ac360de9ac30a41aac187fbeac092345ac022320abf3151babe450e2abd9e34cabb88ea5abb28a26abae3f24aba4bf77ab6c4823ab3ad2d2ab277516aaad06e0aa9e8cdbaa9a4f71aa53114daa3de031aa3b45e1aa3ab7b2aa32eef8aa13200aa9fd964ca9fc2ddda9e19d0aa9b89fa5a9b19c38a9a2e7a0a9a05b04
  | 6, 26 => 0xb51f832db5197659b5119d0eb509686eb4d5029cb4d0a8f3b4c8f1dcb4c8c881b4ab3b5bb4961304b48ee5afb48b8b11b480458ab4099449b3fdcd0eb3e898a0b3d3a66ab3c4dce2b3834b50b37b49c4b34ea411b314ebe3b302946fb2ff7016b2fdfeacb2f01022b2ea834fb2b36c85b2907fcab27c5007b266f394b24958fcb2229975b1896794b179da27b1606fc2b139f505b12b86a1b1292c97b0e45fdab0e0bcefb0d494cbb0d27016b0bc4069b0bb5546b0861e59b08487b7b07f9179b07b3b26b0767f54b049efa9b0165670b0028674aff5aafcafe8bdc3afc9d8a8af963bcdaf801f9aaf7289b0af689c63af3f7327af3de031af01e8caaedcdd92
  | 6, 27 => 0xbb9ca02dbb7b9959bb770bd0bb670470bb531505bb299da4bb1d12d2bb03cee4bb032de5bada1f0ebad73302bacd2828bac8effbbabbe3e7bab7fd1bba7b1bb0ba575102ba530d4aba3f7de4ba31f70dba285de7ba2020a2ba1ae9beba15b3adb9f0f164b9ceb687b95dfa99b9516d83b93dfd57b90ebd9eb9021be8b8d7fa19b8b53a80b86c0e9db8527ad2b84d3c24b843e4ccb843314ab7fcee85b7e583f2b7d544ddb7c9d68bb7a1bf08b7745a82b7554810b7320970b727fe96b7142525b7135723b702f2d5b695816ab67e5d46b6676d4db6604bd2b65fa368b62583d7b60296c6b5b5c67eb5a23179b581120cb5765e35b5390e1bb52b54a1b522089f
  | 6, 28 => 0xc3beb994c2fe28dac2e3c37ec2c8eaacc2bf08d7c2aa1803c2716798c244dc54c23f2621c224757bc20a532cc1d9a478c162c993c13f803bc13b4d51c134e24ac12f8a60c1100c0bc0f6125cc0f081d4c0da1eb1c0b6e782c0b55267c0a4871fc0a28d29c095d0b7c072d5f5c06bd764c055711dc046582ac03ef3cec019af96c0179735c015f981c0158441bfca937bbfc5b839bfbbdcf2bfb16815bf34019dbf28e148beb6dc66bea87748bea5ae9abe741684be59d4fcbe32f2ccbe13f7dcbdf9743ebdcb7a3fbdb74816bdb19b00bd6751dfbd58416cbd140adebd032032bcfbebaebc58c556bc3133a3bc13014ebbfba74ebbdcbd71bbd9828abbc43027
  | 6, 29 => 0xcb20f7e4cb023dd0cafe4709cafa285ccaf08269ca94beeeca8a3f6dca5ecc38ca465ea9ca285e34ca25ee7cca23fe33ca044e61ca009d68c9e7345dc998bb6dc96cbc5cc9456f53c91e193bc8fc7f67c8d0c243c8b0f513c8a14203c8905925c84e5a63c8415900c7eb6f04c7cdfdddc7b5a010c7ab7fd1c779b179c7415131c7098bdcc6fd6178c6f184d1c6d53558c6b8dfcdc66c4bebc65ee0fcc65a70eac63cd4e3c62ec86cc62dfeeec5fe2836c5f62d9cc5c6463cc5945bb3c58a5748c5881fb8c56e4f65c54b3755c539590dc50f3c71c508e13cc4e4cd0fc4b09106c4aca905c4aa2ee0c451629cc4122ba0c3fd4076c3e0bf79c3bed928c3bed313
  | 6, 30 => 0xd2863d78d2318c4ed2079acdd2054d16d2041ba1d0c1a111d0a9e36fd0994a97d083f8c2d079ede8d03e6785d03a2745d0232dfdd015f9ead014f4e0d012c3fbcffb0b24cfebdc4acfdd0aafcfad036fcf984908cf87e647cf4b4bcdcf31fa1bcf2afda1cf27f6d8cf09439ccec6447cce9d5584ce65b390ce60ca70ce4862ffce2ffa5cce16c52bcde628ffcdce9ce4cda0c7c0cd8c27eccd841daecd805adfcd6f1390cd6a4ed3cd3de905cd35ce79cd17a2b9ccf9cc15ccefdd51ccd28dc2cc6ba7d8cc508e0fcc495c28cbdbbcb2cbc5d86ecbc2438acbbf3237cbbac4bccba474c1cba1ef7ccba1e420cb7c65decb2a8c4ecb297488cb262973cb25949c
  | 6, 31 => 0xd9899446d96b9ee8d95cbb9bd89a0fdbd88d56dcd8818b18d866b6f8d816dc0dd80e9482d80b720bd807e83ed7d86c73d7cb9315d7af9aded79e92c3d7932d87d76a4952d768624ed7515354d737c69ad728003ed70e5eccd709ae6fd708cdaad6bee8d9d6b857d0d6836c8ed6744274d673a7cdd6691df2d65e646ad640a975d63094c4d60236ddd601ec66d581b5b0d5419c37d53b3d92d5370069d536da24d50cef41d4edc992d4e300f3d48680c5d473d25cd46eb214d43befe2d431eb77d4266983d41cba62d40a7679d3cbea07d3ac36f2d3898764d37c2bf4d376d747d374cf45d3693938d33435c7d323159ad3222a77d31229bfd2f4ea59d2bde8af
  | 6, 32 => 0xe19b3f5ee188ae8ee14c14c1e14b1489e1427964e13c6ef7e12c70fbe0ffae8ce0dd2a7ae0b97f83e08cc857e0581ab4e04413fae038f97ae0354365e02fda06e01369a8e00210d1dfe2b113df8a5452df78a4d0df69f563df67b9b0df48954cdf430afedf22fb2cdf0535dfdf00d57cdecb3683de459ba3de25bf59de0a57daddb8fba9dd92eec4dd8f1df6dd563637dd33c5b3dd24a0bfdd1d25f6dd127663dd0bd920dcfed2b4dcb9da2edc978a41dc5f42d1dc23ea78dbefe56bdbee5ae6dbca3ef4dbbba4c5db8747dddb5d2df7db4e4526db4b0211db34e578db3396d3db26507cdae06882dadf1f37daaa067bdaa07211da3991bcda1dee12d9df9f8a
  | 6, 33 => 0xe86ebdc2e85033cfe84e90d5e844879ae8416fcde83c35b9e822fba9e80e75d2e7e43087e7a63073e797ef5be78e6d5ae77219c9e721faeee70ee24fe70916dee6f972e8e6acad56e6a0abc8e68a24f0e62cbfc4e5ae8a86e56dc578e56360b3e55ffc4ce55955d9e5543cd4e54ca1b0e5116f70e5101ea1e508e0bde4e5e47ae4d5881ae4d31505e4c5da06e4c4907ee473c298e4700730e4530db4e42f2cace42ad41ce422cccce4197c70e3fb9022e3cb8bc7e35897a1e309f07ee300a69fe2ca45f6e2c2aad2e2a96c58e26d77e4e25d86d4e24e4a7fe24cca69e24c91bde2137346e20a898ce1fa8eeae1f183f8e1b55d34e1b1d38ce1ab6e6fe1a7781e
  | 6, 34 => 0xef26b132ef153fa9ef08d848eed90ed1eecc7b78ee73705aee4b06d9ee441d87ee219eeaee1b8b62ee1978e9ee0a30c3ee077ccdedec2443ede49018eda41b84ed8e5d74ed84a309ed7858d5ed431c19ed1ccb30ecfde8fcece880f5ecdff646eccfdd16ecc92927ecb4d194ec9e553dec8cc3adec5d20d8ec549d20ec427309ec3c7038ec398cbaec2f3c26ebc558aceb932410eb8c0853eb86191aeb543239eb2e138beb09ee0aeae55e30eab9c4acea96468cea7bfe27ea436c15ea361d2eea2377dfea07af48e9f1d15be9e77dcde9d46048e9b07265e9a8dd8ee99a1f07e98d42e0e96c5f20e946b8c2e93a7c29e918d3cae9139cc5e8f3e148e8c63acc
  | 6, 35 => 0xf60487b5f6015527f5ec8332f5d92105f5d617bcf5b7eccbf55eb248f5540450f54a16c3f52c164ef5118fa0f50e82daf50d7da4f50d1376f4decc22f4bae0d1f4ba3235f4a63c97f4771b89f46e103bf46147e5f4310e89f4171e90f4094acef3f26163f3ed103cf3e4d07df3c99fa1f3c59772f382499bf36d6326f34589acf33d4589f3363338f32edfe3f314af98f30dfabcf2f4684af2eed4aef2dcd763f2c2d63ff2bdd68df2874b16f284be26f1f3c501f1e87c3df18e8484f14b2440f1494039f1199123f0fe4272f0f8e7caf0e69adef0e0de99f0623839effd9f73efe7ec97efe7b57aefc9e157efc6d5ccefb8f347ef774eebef559278ef4b879e
  | 6, 36 => 0xfbf5a0e2fbf095adfbc8393bfbbbee27fbb601a2fb706700fb6e540cfb6859a0fb1971ebfb084bc9faf96770faca024dfac9505ffab96cf3fa724737fa69a763fa495937fa382ce3fa2a4f3df9d50a58f9caff7ef9b3b4bcf9a8de2af97ea149f9487498f931db2df930ae76f911afb4f8fc36c4f8eada63f8d2fb95f8bee954f8ba63def89f147af883d0cff87b8377f8746261f8722139f8599be1f84f3af0f84dbdc2f83d389ef81bc138f7ffee30f7e6b4aff7e52be7f7d51d6cf7a36e49f78a036ef77eef98f7746ecff743ab64f7325255f6e4893ff6e170bef6c6756ff6a99faaf6a1d3c6f6826d6ff67ff3c1f66f78eef66d42d8f610fd67f610637d
  | 6, 37 => 0xffe1b266ffe01c5cffdc72e5ffc8a5efffac5e79ff994092ff5e7c32ff5d07f6ff4f04a3ff394fb8fecc59b3feb401a2fea3031afe7b2333fe78ac4afe5aabd5fe4fa7a7fe48c441fe3c4620fe185b0dfe05f2acfdcf2e0bfdac6838fd900026fcd03a5bfca45aa7fc7e58b6fc625588fc602501fc3d03d0fc2d6f9a
  | 7, 0 => 0x1228ea0f11fb9b0511d6fcd111a70310118a65101111076c10ebeb2610b5c03810a86dc3109b8f5f104ca5380ff9b4950ff69c160fd7ab830fbfbb940f8e18210f69fe8f0f1ccb8c0e76f61f0e554d310d2a36ae0cadaf8f0c1909160b21e4020acff6c40a95abb40a9110570a31d4fa09e0560f094447840911d74608ee855908a0a0b608826cc10856e82b084ab2930841238b083ef509080445000800a9ae07fa3a2607c77d28079b8d19078e79b30682586906784d8f05bd16be05b0f1af05a50784058415900439016703bbfe8f03b2d4cc02fad6d102d7ef6202d3cdcc020fe53101ce5d2600fc745e005b25a7004ef00f0032cb4f002387260001faf7
  | 7, 1 => 0x2111098720ba697c20881d5120734409204bc7c71ff5a8cf1ff18ce91fe2902a1fc91f531fbf14791f7c51da1f2faccf1f2811ab1ebcbb301e11c3ee1dd84e381da2b6a41d8849071d75cd6a1d5650581d1c82df1cb3daa01bdbf9a21ba4410a1b92c58e1b8015711ab8fa971aa45bc81a8786461a5a47351a4657bc1a2689941a10d8f719f66f3e19b5836f1955c714194ff85a1932c7c519309b1818ee5c6a18c304951823a1bd18210b9e181f381417c5515b17908267175489f71748008b16e5bf5316b6d2c516562424163b0c6c15c45c6715817993151fafb51504ae4214eb531714918c82148e274414841c6a1456a034141501b713a6c4f4129b58c8
  | 7, 2 => 0x35022df934b780b2349f360f343dd20233f37b6933d9bf5433a458d032f77e9732ee9c5a32ee290f32cfe6913279b3ae3257d2bd323075f23207c25c31c3be303115c78c30f7c7173080a62b2f99c3b52f4adfff2ee464ff2eda5a252ed5c9a72e43133b2e3b78172dc3f0d12d36cbf52ca3738b2c9e463a2c6846c32c4e637b2be890ab2b809e582b629e192ad652e42a9bf6972a7a0c092a0ec17f29e1136329a2c9bd2901e06b28b0c579281ca7d227f6fb5d27c16f8927befb442751d3762734720a2697e8a6266339d926592eff26306cc925c8b3fb25475d6e25153ec5250a8f2924a0efe624195bb223286823230afcd322845c9b2262f29d21442fbb
  | 7, 3 => 0x47d1e419479a41cc46cda6694658a1fa46480db345e9bc02459a9f6645645e2f455a535544ae4750442f8a7144034ea043d58eb94391bc72438081a6433787f4432afd47432759d742e7497e42d719ef42808eda4272e58d4215bd7d41b9e6ce41954ff9417aab5b40e178724063a198402d8bbc3fefe83d3f8f8aef3f2b7e0d3e91feef3e6dfba63e06c1243dd2bab03d9f10e23d624bf33d226d743d1012583cd2ee573cbd7f663c74aae63c7116693c351b353c1c53963bc878be3b93a7be3b0869f33aeac1b33a59187f3a11bb2739f1ba6739a9fcf5388884e237cc0b2537bc6ed7378b2a383758b2223741fc4b370a61c93613cc4335cb04c2354e7030
  | 7, 4 => 0x57e5484657e0ace957c5aaaa56f8fdb85617665955e5f7f455e2e3cc553226d1552440f4552177dd54cc4d5e54b3f8fb534a60c7530d77b352adfe4e52a522de52a30aaa5292c4115238b42d5208fe5d51ed51d9519ce74a5193f54651889df9513b914c51379c4a51261cea50d8a88750b3edf6506d2f9c500962404fb5f2c14fabe7e74f32015f4f1df9b84f1d4a8a4eda5bcd4eb81e434e4c04554d9e423e4d2fc0334d25b5594c79ca814c75b25f4c6159624c55ef5e4c36993b4bf45f2a4bb54d5d4b9e687d4b1be1334a4629254a461ae84a3e8e014a0f365649c3c060498c789d4986dc46491947da48c0ecdb485a08724824173b481d8a02480f5887
  | 7, 5 => 0x6826258e677e51ef677447156739299266e82bef66d0083c663a0ffd6627fbfa6620b9a7660438aa65c37fb065721eee652e3e1f6522187b6508169064cd91346452a28e6437a76064066f5763d8d4bd63cc11566344734f6313fb0562faed9a62d8cb986273c7bd623d28c761e9316a61847d1761562fa26117845d60734f7f604899275ed3c0bc5e4edd165e0732795d57eb305d3dd03a5d0b7a765cf0f3c85ced4f2e5cdbd98a5cd1ceb05cd0be0a5cb348a25c55703e5c40c8025c1b83955bef9ff45b550c985b2644555b2595195add09145ad8b3b15ab9df535a9d7bcf5a08fd2359f29c9759de1cab59b6febb5959d3ad594b77c758f2debd589d98e7
  | 7, 6 => 0x7b8b6d157b0cd27d7a60b0277a5c65bd7a2b616f7a1c0e737a1c09a37a0006cc7986643078f3c0ed78cbae147897bba57869153f77acca0577a52ee177940df577165ca4770152f676f7481c765564a87649e2b475fb925b75e6d6c475cfb0237557aef8746fb1a573b6edf47380095b732b42377317019972de74f772be1e7771d07ca07188136071790a017168f8447154bb157139d88370ed741c70da77fc709e28d4706a5a187065f8156f8024fc6f5bff936f12e2cf6ea838c86e93cc4d6e6cd5596d9fdf0f6d970b306d81db286cca85bd6c921eed6c9127b16c5096e26c4777646a4619e46a24204669965bb66955aed36878c84968381a8e68323dec
  | 7, 7 => 0x8e7774ee8e6d6a148e5fe9698e1407258e0535538d2d673b8cfd1bf38c8835318c73a10c8c3178528b7707998b5f157d8b33d3228b25c1dd8b1e5e678ac1f8548a8fd3848a8f990f8a81b1ac8a0f6c2789b1e68b89325b8088b153de87a195fe87486f788734e8a18716934686f5978b8658c4b2864e4d4d8643acb0861f095385975dcc851ba7b784daec948425b93b83f0064783caf14f8365f2958345557f83453e518166842f80f477dc80a2d7a580741893803abd4a7fe8f91c7fb667f57f91aa0d7f1a86fd7ea564857e8bc68e7e3b59cc7dedb8257d50016c7d0298687cf30c817cc3eb427c3401917c29f6b77bf2181e7bac6d5d7ba8b2ff7ba70d54
  | 7, 8 => 0x9ea8cd5b9e1ab9b39e0c0bde9dd923a29d93e0319d8bd2d19d59b45a9d2db1119c7dfb1f9c24c0449c0ed9a89c001ead9bf613d39bee78af9b899e3f9b0db4ad9afdac109a9053da9a5d28869a47398e9a3ac6af9a0a2de099cd19bb99c6e77a9955cb869943fbbc9905ae5298c54cf798a5e6a0988e21c298659bb797e247c197bdb5669791fca9975f1b14972737f796d678d89679fc8595df692995d4f1c495b6cab894f17d7c94e772a294c77cc794bcbbec94a59d20946c2b2994483efc936993799353cc43930327d39285b16a92355c27922c668d91fea84591f3c09d91be64bb919be29a90e5739590db68bb906b3c489036e6108fc2821f8f875a39
  | 7, 9 => 0xb41fa4ceb3e566eeb2c1f90cb2c1bb80b26da76db24c2792b213f321b20c13e1b1cf1177b1bcb467b1b0cb74b0e70fbdb0e58234b0713355b02dfae5afdea4aeafc3644faf8e9f3baeecf633aedb4042adaf1361ada15e2aad8f0ce5ad5953abad042f43ac92888dab329ca8aa9d04abaa90b5b4a9a3e1e8a992c7fba93f11e6a92693c7a87ffe0aa86ccb65a8097be5a7de80e0a7a4a730a7494f3aa7236e7ea6d11bd2a6a9703fa69a6237a666ca06a58b8280a5282274a4e7c4d3a4e029afa4c76d3ba4bd6261a473f423a43528c9a3f94722a310a4afa2f8ad75a2e63ac2a2d6cd4aa205f57ca2052b97a1ca6833a0d77ad3a0d4638f9f82cae19f69f52c
  | 7, 10 => 0xc78588a0c7732d84c6ea5468c6c301bec6758d5bc663182bc58dba48c530c395c5052eddc4e3aa87c4a92b2cc474d653c4547d8ec4275413c3c95b54c31a63f7c2d431bcc2bf08d7c2aa1803c206d7acc1df7fefc1d2cc09c127598dc0d8a9dec0c6f7d0c0a6abc7c0622e50c0582376c0008cf8bfb0fbecbf654925bf5887a1bf5100b8bf46f5debe4b1d39be35c87fbd58416cbcfd38a6bcbaede9bb7abd19bb652286bb5ae243ba4cef42ba32bdd1ba28b2f7b9a03374b972738db90d3a35b8d61784b8c5b65db8a62e67b88d3ea8b855edc9b772f1adb67e5d46b64a4f78b5c5e686b5b0760bb584313ab5765e35b4c862e1b4bb0b98b485f76bb4465a4d
  | 7, 11 => 0xd885eb6dd856cff9d7c5a233d7a752bdd7515354d72ffdb8d7271de4d65f10d2d5bb6041d4ced099d4bb51d0d4a94451d42a4be1d3f0aeded3ebc1ead33435c7d328c79cd2e6fa5ed2e580e3d2df8146d2a85f4ad28dd89cd1f4b2d2d1f25512d1eaa7f8d1d99dc7d1b86869d145e89dd0c279edd0ab28dfd09ce78fd079ede8d05f4e55d014f4e0d006b3c6cf8f816bcf78d5c1cf3cdbe9cdb44bc3cd85be64cd79e86fcd799622cd3a351bccf92b43ccdd20b9cc5557cdcc263f2bcb94bb10cb7f376bcb49e30bca073f65c9d29163c9d0e61cc949d476c8fc09efc8d116d2c89fd233c8986371c893ec51c880e03ac844ee55c838a6dec7d59901c7ac024f
  | 7, 12 => 0xed771631ed55185deca043f3ec3b5971ec3a6e4eec37a8a4eb98772feb267b0cead79cfeeaade011e9e2c3ace9de054be9c66f66e9b5bdfbe8c8270be871bc35e733d936e7126db9e6a3e32ee686acf6e64e1250e62620b1e61c15d7e600b12be5e1375de5833360e4e1993be4afc7a3e4a82c7fe48a00b4e48016fee3b89dcde3b0f058e3ae92f3e34af87be25db32ae25509ffe22f03c1e1f8e74fe1b985dae0b42e25e0354365e00b67ace009c8a8dfe8b3badf72b4c1df171427ddad7bf3dda12672dd58e168dd2a6f77dd190b05dd0f002bdd0625d6dcb31078dc8510c3dbd6f4d1db55272adb3f7d4cdadc58f8da47ce37d9951c8bd98114e4d88aef6b
  | 7, 13 => 0xfdfbfd39fdca2d26fd9a4923fd31c047fc6a2180fbb7d641fbb29ff4fb75caabfb13c062fb0a6be0faffb266faf43e6dfac9505ffabfbbf5fa640fbcfa30e118f9c1467df9b4a13ff9a8de2af931db2df8e22325f882393af86b4b7df84dd18df7474a22f7471e5bf73ca3f5f6efe83ff6e1774af6b3b20ef6b11bdcf68cee03f625d425f610fd67f5debaa7f4b2a2fdf4a89823f445b367f4424e84f408d5b8f3f1910ef3aa68a7f3399440f2eed4aef2e06376f28940baf2236585f1b1807ff18f7599f132a566f0f641c7f0d84188f0a78b93f03ad29cefd6b2c6efb8f347ef250e54ef1ece18ef0dc6d7eed62b88eebf6432ee459b63eddcf9e1ed8e5d74
  | 7, 14 => 0xff638fb3fede37fbfeb0f725fdfe2851
  | 8, 0 => 0xee17d85bebaa5577e50ac2afd9e66a7cc853e5fac742b862acb924e5a3f1d6579ce3352698d72b3f96692c988425b93b8166842f7ef30aa06f70099964cd913457a7aa6b4d5615d936d61ca92e54f1831c7fdeee0ff5fcaa0e741013
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 2, 0 => 0x189400c0301
  | 3, 0 => 0x20040208725005350840000000000c01057110d520c540200000200402064018053508400001804348030300000400c020000000000c01050000020040208
  | 4, 0 => 0x80108400c05108140000000200402080010d500c5302001802148430200191520c5300000002004020600000300802040000020040203000002004020800000300802080018810440302000000010d10300000000c010500180424c030100000100c02060018d5408530000084500853023008051081400000005010d20300184204c03010000020040208000003008020800000001001000000030040206000005010d20200188104403020000010080203000005250020100184204803020018d5210530000000100c0206
  | 4, 1 => 0xc55110d3027204140040400001842048030271081400c0400000002004020600180424c030100000400c020100180424c030200000100802060008450085302000002004020800184544c9302000c050105300720413004040000180424c03020000030040208000000010d10300000400c020100000000c010500000100802060000010080206001881044030200189400c03017108130080400000005404120000000400c0201000005010d203000000010d10300000100802080010d500c5302000002004020300000400c0200
  | 4, 2 => 0x10d400c03000018420480302000003010020000000000000000000000080108000c55010d30200000400c020100180544c930200180544c530000000301002000010d520c530200180544c930200000300802040000020040203000005010d2020010d500c5302000005010d20300000200402070008450085302000002004020800188104403020010d500c530200000200402040010d500c5302000003008020800000200402030000000000005000c05108130100184204c030100180544c9302000c05010d3020000020040206
  | 4, 3 => 0x5010d20300189400c0301000003008020600000540c12000000020040207000c55010d30200180424c0302000003004020600084500853020000030040207000002004020871081300804000018420480302000805108130200000100c020800180424c030100180544c9302000001008020300000400c020000000400c02017204130040400001881044030200000300402060018810440302000c05108130200000000801030000030080204000005010d20300000300802040000000000005000000010d1030018053508300
  | 4, 4 => 0x21595210c04000000010080208000005010d202000002004020300180544c930200180424c03010000000000000000001008020800184544c93020000020040203001802148430200180424c03010010d500c5302210c05008540000000200402060000052500201000000000000000000400c0200000003004020800184204c0301000c05010930072041100c0400000005010d20071081400c040000180544c530000000200402060010d500c530200180544c93020000030040206001804348030300000100802030000020040203
  | 4, 5 => 0x5000003004020800000535002030000020040208000005010d200000001008020800188544c530000180434c53020010d500c5302000c55010d30200180544c930200180544c93020018d51109302000c05010930100000434802030010053508300001842048030200000200402080000020040203000002004020300000000c010500184544c9302
  | 5, 0 => 0x300000000401040000054402202000000000000500000500c5202000000000000800000000c010400000104402020018d05901300000005440220200000214842020000000040108000000010d10300000000c010000000434c520200085210c0300000003010d20200000400c0200000000008010800000000000030000000080108000005010d202000000010d104000005340220200000544062000000000000000000000004010800000400c020100000000801080000020040203000000004010800000204c0201
  | 5, 1 => 0x5150020000000520412000000010440201000005204120100000544c8200001800588430000000500c520100000434c5202000005340220200000300802080000051002200000000008010300000000c0100000000010010000191210c030000000424c0201000000000000500000424c020200000544c920200000501092010000020480201000000000000600000000c010000000001091010000000000000000000010d104000c051081300000000010d103000000000000500000000401030000000109102
  | 5, 2 => 0xc010500000500c520200000214842020018d058413000000000100100000000004010600000000401080000000080103000005408120000000000401070000000000008001055010d3000000030100200000000000000100000000000050000053402201000000000000800000500c5201000000010010100000000401040000000000001000000010d1000000000000006000005010d20200000000000000000052406200000002148420100000000c0104000000010d103000005340220100000000401060018d00900300
  | 5, 3 => 0x18d521053000018c1050030000180544c9302000005010d20000191058413000019053485300000000010910100000001001010000021484200000000010d103000000000000500000000c0100000000010d104000000010910100000000801030000052402200000005404120000000001051040018810440302000005010d202000000000000400000525042000000054402202000005440220000000500c520100180544c530000000000000060000000080103000000010d102000000008010800000300802000000051002200
  | 5, 4 => 0xc95010d30000000544c4200000000004010300000530412000000053041201000005448420000190104c0300000000000000600000530812000000000900200000005348420000188104c0300001850588130000000001091020000000080103000000000000000000534842000018c2050030000000530412020000000000003000002048020000000510812010000030080204000000000000300000000000010000050109201000002048020200191058c130000000204c02010000000000006000000010d104000005440a200
  | 5, 5 => 0x400c020200184204c0301000002148420200000544802010000030040202000000000000500000000801030000053402201000005200220000000000c01040000000000004000005448420100000000c01050018d5110930000000300402020000050109202000005308120000000000c01040000051081202000005010d203000005350420000000544022010000053402200000005348420000000000c010300000000401030000020480200000c0504843000000050109201000001044020000000000000020000000105104
  | 5, 6 => 0x520412010000054484200000000000000500000400c0200001885344130000000000801060000020480200000000000000800000000c0101001003000a30000000544c920200000501092020000050109202000000000000100000000c01060000030040202000005440e200000000008010800000400c02000000054402200000000010d10000000314c420100100500c930000000000000080000000080103000000000000000000434c520200000544c02000000000080108000000000000800000000801030000053081200
  | 5, 7 => 0x191520c53000000053484202000000000000300000000c0108000000000000800000540c1200000000010010000180424c030100000434c520200100300063000000021484202000005340220000000001001010018810440300000413004030000000000000080000000000000000005010d200000005048420100184204c030000000000801040000054484202001881044030200000000401030000020480202000005010d2020018d540853000018053485300000001008020400000500c520100000434c52020018454481300
  | 5, 8 => 0x10510400000544802020000000000000000001044020200000000801030000050484202000005340220000000000000040000000000001000005348420200000000000010000000080106000000010d1030000000000001000005204120200000000851000018c50484300000000008010300000000c010500000544c42000000053101200000005448420200000000c0101000005010920100000001051040000010440201000002048020000000524c0200000005440220100000000c010100000000000040018d54040300
  | 5, 9 => 0x8010400000000c0108000000010d1030000054002200000000000000400000500852020000005881200000005110920200191510023000018c544813000018d058413000000030040201000003010020100000544c520000000000c0107000000010510000000000c010500000100c020200000424c0201000005340220000000000c0101000000004010800000524c4200001842048030000000504842020000000000003001890584130000000000c01040000000000000000001044020100100100413000000054480202
  | 5, 10 => 0x2004020400000100c02010018c20500300000000010910100000000c010400000000000060018d05881300000005108120200000000000080000000080108000005304120100000000000030008130080300000002048020200000000000060000000080100000005348420000000400c0200000000004010600000000c0105000000010510400180544c530000000544c920200000500c520200000000801080000054402200001885344130000000000c010500191058c1300000000000000400000520412020000021484200
  | 5, 11 => 0x5108120000000204c0202000005448020000000534842010000054081200000000008010400000501092010000000000008000000008010700000000000000018453481300000005250020100000424c0201000001044020100000544c920200000214842020000000040108000001044020200000000c0106000000000000000000000000010019105841300000000008010400000000c010100000300402010018053484300000000010d1020000030080208000001044020000000424c020100000434c52020000000100100
  | 5, 12 => 0x401030018d5200230000000204c0201000005350020000184544813000000054402201001885344130000000525002010000000000000000005348420000000544c9202000001044020200000204802010000000000008000005010d202000005108120100000000000030000000040103000000010510000000544022000000000000002000000000000000180544c530000191058813000000053402202000005108120200000500c5202000000000000800190104c030000000000c010500000100802030000054480200
  | 5, 13 => 0x5010d20200085400c0300000000008010300000500c52010000020480202000000010d1040000000080108000000008010800000104402010000000000000000000010d104000000010010000000400c020100000544c42000000050085202000000010d10300184544813000000000105104000000010d10400100500c5300000005108120100180544c5300000000010d10400000424c02010000000109102001805348530000000000c01020000000000005000000000000400000000000010000051081201000005010d203
  | 5, 14 => 0x544c9202000005440220000000001051040000000100103001845348130000000544c920200000524122000000000000005000000010d10000000008c0200000000010910200000000801030000053402202000005010d2020000000000000000005108120100000424c020100184205003000000053002200000002048020000000000c010300000000000010000000000001000003010920100000000000050000000040107001885344130000000000801030000053402201000005340220100180544c93000000000100100
  | 5, 15 => 0x18004900300000005010920000000544022010000000000001000000010d10200000000401080000000080106000005340220100000000801030004050484300000005204120100081400c03000000000000003000000010d10400000000801060000000000003000000010910100000424c02020000000000000000005010d202000005340220000040520413000000000000000000005108120000100500c530000000544c92020000000000002000000010910200000510812010000000000002000000010d10300000544c9202
  | 5, 16 => 0x801030018420480302000005440220100000544022000004110100300000000000000500000500c5201000c9520c530000000200402030000000080104000000008010600000434c520200000000c010100000501092010000000000001000c0501053000000000109100001005348430000180534853000018c5444130000000000401030000050109201000005204120100081520413000000050085202000005048420000000000801080000030080206000005440220000000520c520100000000000010000021484202
  | 5, 17 => 0x80100000005108120100191520c5300001905344130000000000000080000000109102000c05008530000000104402000018d5400230000000204c02010000000040108000c55010d3000000010440201000000010010000000434c020000000000c010000000434c520200000104402000000050109201000845008530000000000000040000054484200000005010d2010000000000000000000004010600000000c91000000052041200000000000000800000000c01050000000080103000000010010000000434c5202
  | 5, 18 => 0x5440220200000424c02020000010440202000000008410000000000801080000000040103000005010d202000000004010300000000801030000000080103000005108120200000000000050000000080108001910588130000191008c03000000000080103000005048420100000510812000000030080204000005440220200000001051040000054081200000003008020400000000000050000051081201000000010d103000005204120000180544843000000052041201000000000000000000000801040000000000000
  | 5, 19 => 0x500c5202000c054484300000005340220200000104402010000000040103001845448130000000000000040018853441300000005008520200000520c520000000000c010500000500c52020000020040203000000000000300000500c52020000053081202000005010920200000530812020000054402201000001044020200188544c5300000005010d2020010d5150c300000000000000800000000401080018d05901300000000008010600000524402000000051508200000c01004130000000504842020000000080100
  | 5, 20 => 0x1890584130000000520c52020000050085202000005010d2020000000000001000000010d10300000000000000000000000000000001044020100000100c0201000000010d103000002048020000000000c0100000000010d10400000000401030018d0090030000000000801060000000040108000000010d10200000000401030000020040204001845348130000000104402020000000109101001095010d3000000050085202000000000000300000000000000000052500201000000008010800000104402000000054402200
  | 5, 21 => 0x801030000020480202000005440220000180544c5300000003004020100000000c01010000054406202000000000000100000000c010500000540c1200000000010d103000005008520200000520412000000051081200000000010d102000005204120200000544022010000000080103000005340220000000000c010700184204c030200185058813000000000040104000000010010000000000c0103000005340220100000501092010018420480302000000010010000000000c010000188544c53000000000040103
  | 5, 22 => 0x540812000000000080106000000000000500189530403000000054402201000000010d103000000000000000000000401030000000100100000005310120000100500c53000010553504300000005048420100000000801040000000080108000003004020200000500c52020000000040108000005250020100000544c52000000051081200000005008520200000000c010500000000c010000000424c0201000000010d10400000000801040000054402201000000010d102000000000000100000001091010000000000004
  | 5, 23 => 0x520c1200000005340220100000520412020000010440200000005008520200184204c030000185530803000000000000003000000010910200000520412000018d52040300000000010d10300000434c0202000000000000600000000c01050000053402202000000010d1020019153040300000001004120100000000000050000050085202001805350830000180424c03020000000040108000005010d2020000054480202000005010d20200000000000020000000109101000000008010700000544842020000000000005
  | 5, 24 => 0x434c5202000000010d1030000052041200000003008020400000000c01000000052041202000005108120100000000c010600000304c0200000005010d202000005350420000000400c0201000005340220100000000000030000000080108000000008010800000104402010000051081202000000000000100000000801080000000109101000005240220000084500853020000000000002000005304120100000001091010000000000005000000008010800000400c0201000001044020100000534022000000000000000
  | 5, 25 => 0x1885444130000000534022020000053041200000000010d102000c5544c4300001905244130000180534853000000051081201000005010d202000000004010300000504842000000000080103000000004010300000504842000000000105104000005340220200000000c0103000000000000600000510812020000054041200000003008020800000000c010600100300403000000000000001000005340220100000001051040000000109101000000000000400000400c020100000544c920200000000c010800000100c0201
  | 5, 26 => 0xc0108000000004010800000000c0106000000000000500180038c03000000000040106000004348020300000424c020100190204c0300000000000000000000544c82000018453481300000000000000000000500c520100000500c52010000054402200001810590d3000000000109102000000010d1030000000000008000000000000500000204c020100000001091020000000000000000000010010000000000401030010d500c530200041100c030000000504842000000000040108000005308120100000000c0104
  | 5, 27 => 0x18905841300000005440220000000000401030000050109202000000010d10400000200402040000053101200000005340220100181210c030000000000c010200000400c0201000000000000200000000000040000000040106000005340220000180544c830000000000c010600000304c0201001805448530000000544022000000051081201000005250c200000005440220100000000c010500188104c03000000030040201000000008010300000500c52010000051081200000000008010800000000000000000040500200
  | 5, 28 => 0x5204120100000001091010000052500200000000010d10400000400c0200001881050030000081200c030000041400c0300000000000000100000000000060000000000003000000008010000000400c02010000030040202000000000000100000424c020200000501092010000000000000000000000000000000000c0103000c55010d3020000051081202000000008010800000204c0201000000004010800000544c92020000000080108000000010d103000005010d20200000000c0100000000010d1040008051081300
  | 5, 29 => 0x30000053402201000000000000300000204c020200000544c920200000000c01080000000080104000005340220200000000000050000020480202000000010d10300000424c02020019152002300000005240e2000000000000001000005010d2010018d5100230000000000c0108000005108120200180534843000000000040103000005340220000000424c0201000000010d102000000000000800000000c01060000000109101000000010010100000434c5202000005010d20200000000801030018d05881300
  | 5, 30 => 0x5010d202001003000630000000400c02010000000080103000000010d1040000000000004000005110d202000005204120000000000000010000000000003000000010d103000005440220200195210c030000000544022000000053081201000005200220000000000c01000000000080103001005008530000000500c52010000000000003000001044020200181530843000000054402202000000004010800000501092020019053481300000005010d2020010030002300000000008010400000000401080000000000004
  | 5, 31 => 0x21484200000005048420100000000000080000000000002000005340220100080504843000000000040108000000008010300000544022010000000000000000005204120200000214842010000000080108001915204030000000000c01050018d05901300000000008010300100500c530000000544c420000000000c01050000000000005000c05048430000000000c01030000050484202000002048020100000000c0105000005440220100000504842000000051081202000000010510400000001091020000000000001
  | 5, 32 => 0x544c420100000510812010000000080104000000010d1040000000100100000005010d20200000000c0101000000010010000000000801080000020480202000005010920200190204c03000000052041200000000010510400191058c13000000000000008000000010d102000005108120000000000c01060000000100100000000000000000000000c010500100510813000000054484200000002048020100000534022010018d058413000018854441300000000000000000000400c0201000000010d1040000000109100
  | 5, 33 => 0x180414c0300000000008010600000000c010500000000c01010000010440201000000000000600000400c0200000000000000800000000000010000000000006000000010010100000000000020000051081200000000010510400000000c910100000000c01020000000080103001910584130000000400c02010000000000000000000010d103000813010030000000000401080000000000001000005108120000000000401030000000000001000000000000000000500c5202000000000000800000510812000000052041202
  | 5, 34 => 0x60018d0588130000000424c0202000c02008130000000000401060000000000000000005350820000109510813010000050109201000000008010800000500c5201000000004010600000520412020018c52441300000005200620000000510812020019105881300000005108120200000000801030000052500201000000010910000000000801080000000105104000000010510400000104402010000052041200000003010020200000544022000000052500200001842048030000000001001000000000040104
  | 5, 35 => 0x80000054402202000000008010800000544c8200000005308120100000544802020000030040201000000010d1020000000000006000005404120000000544c920200000434c52020000000000001000000010d10200000534842000000000080106000005010d202000000010910100000000000060000054480201000000000000100000540c12000000000000005000005444020000000100c02010000000105104000000010d10300000000c010000000500c5201000005010d20200000400c0201000000010d103
  | 5, 36 => 0x18c1050030000000544062020000053081201000001044020200000000c0105000003010020000000424c020100000501092010000000000004000005010d202000005448020200000424c02020000050105200000000004010300000400c0201000005340220000000204c020200188104403000000030100200000000004010400000000c0102000005204120000180544c430000000400c0201000000000000800000434c520200000520c520100000000c010100191008c0300001005048430000000500c52020000030100200
  | 5, 37 => 0xc010400180414c0300000005348420100000544c920200188104c03000000052041202000000000000100000530812010000000000008001805348530000000000401030000030040201000005440220200000000c01060000052041202000000010d103000000000000300000001001010000053484202000005010d20200000000000060000000000000000005010d202000000008010300000000401060000010440200000000000000000000534022010000053041201000000000000500000540412000000000000004
  | 5, 38 => 0x8010600000510812020000051081200000002004020300100500c530000000000c5100000001044020100000530412000004151081300001850588130000000001051040000000080108000000010d1020019153085300000000000000000000000c010500000001051040000010440200000000008010800000001091000000000080108000001044020100041400403000000053041202000000008010800000500c5201000005108120100000001001030000053041201000002148420000184205003000000000105100
  | 5, 39 => 0x4010300000500852020000053402202000000000000000000000000000000000000003000005010d20200000000000080000051081201000000000000000000214842010000052041201000000000000600000000021000000000080104001805350430000000500c52010000053081200000004250020000191510c93000000000080104000c05008530000000544842000000000000006000005204120200000540c12000000051081201000000000000100100300813000000000000002000000010d10400180544c5300
  | 5, 40 => 0x18954040300000000000000300000000c0108000000008010600000000000030000053402200000000008010800000000000000019153002300
  | 6, 0 => 0xc010600000000c110000000000c5101000005348120000000000061010000000000004000000000000800000510812000000000000003000000008110100000001001000000000000003000000000e1020000000000002000000000000200000000c110100000520c52000000000000003000000010d104000000008110100000000c0105000000000610000000524402000000000002101000000000a10200000000021010000000000001000000008410200000000c5102000000000610000000001091020000000000008
  | 6, 1 => 0xe101000000001210000000000c0101000003000a200000002148420000000514c020000000204802000000051101200000000000a1010000000006101000000590520000000000000060000054480202000000010d10200000501052000000000109102000000000000500000544c9202000000000000400000000000000000000000003000000000210100000104c0200000005448420200000000c010500000500c92000000000000003000000000000300000000c0101000002044120000000000c01030000000806200
  | 6, 2 => 0x100000000000030000000085102000005010d200000000010010000000504842000000054480201000002008120000000300402010000000000004000000000000800000000000020000050484202000000000000800000000000050000000040101000000000000400000000000060000000000001000000010d1040000052041200000001044020100000001091010000000000006000000010d102000000000000800000000401020000000000002000000000000300000000c0100000000000a1000000052041202
  | 6, 3 => 0x5348420100000008c020000000000121010000010440200000005440220000000000000030000020480202000000010910100000000c110000000000851010000051081200000005448420000000540c120000000500852000000051412200000000588120000000000000060000000080103000000000000300000000000080000000105100000005000a2000000030006200000000010d10200000008c02000000000000004000000010d1020000000085100000000000000300000534022000000000000008
  | 6, 4 => 0x81102000005344120000000000000030000000000002000000000210200000000c910000000100412020000000109102000000000000800000000c0101000000010510400000000801040000000000003000000010d102000005000e2000000000000001000001044020100000544c520000000544022010000000000008000004350920000000000c0104000005244020000000000c010100000504842010000000000003000000000000300000000000020000000000003000000010010100000000000040000000000003
  | 6, 5 => 0x10910200000534022020000000002100000000000000300000000841020000000000008000000000000600000214842010000000109101000000000210200000000c510000000000c010600000100412000000053485200000002148420100000000061020000054402200000005348120000000000c01020000000000004000000008010300000000000030000000000006000000000000200000000811000000000000008000005108120000000000c91020000000000004000000584120000000000801040000000002100
  | 6, 6 => 0xc0103000000000000000000504c4200000005348420000000000000080000000000002000002008120100000100412000000051081200000000000000300000000401020000053480200000000000000800000000811000000000000008000000000000100000000c01000000000109101000005440220100000000c5102000005204120200000058c020000000000000030000000109102000000000000300000000c5101000005140e20000000000c0101000000010d1030000000000008000000000210100000000c9101
  | 6, 7 => 0x10d103000000000000800000000c0100000000010d1030000000002101000000000000200000000c5102000000000000000000544c1200000005048420000000534122000000010440200000000010d1030000000000008000000000a10000000214842020000005841200000000010d103000000000a100000005308120200000000c010200000000000050000021085200000000000a10200000510c120000000400c02000000000100100000000010d1030000000002101000000008510000000000401030000052041200
  | 6, 8 => 0x300000544c92000000000000005000000004110200000000000000000000085101000000000000100000544842000000000000001000005010d202000000004010400000544c920200000000c5101000005204120000000000c010500000000c01020000000040101000000000610100000000c01030000000000001000000000a101000002048020200000000c11020000054441200000000000000800000000000050000000000006000000004010300000400c0200000000000000300000000c010400000544c5200
  | 6, 9 => 0x4000000010910100000000000010000000002102000005440220000000000000080000000006101000000008010800000000c01010000000000000000000008110000000530812000000000080103000000000000800000000000060000000000001000005348420200000000000040000000000002000005010d202000005150c2000000000085100000005448120000000504842000000000000006000002048020100000000061000000000000004000000004010100000000c010400000000000010000000000008
  | 6, 10 => 0x2102000000010910200000000401010000050484200000000000000300000001091010000000000003000000000210200000000000030000000000004000005150020000000000000000000053484201000000010d10200000000121000000052041201000000000e1000000000000002000000010910100000000000060000000080102000000000000800000000c5102000000010910100000000c010000000000061010000000040103000000008510000000400c0200000000010510400000314c0200000000000a102
  | 6, 11 => 0x8010400000204c020200000000061020000000002102000000010d1020000020081202000005340220100000000000010000032500200000000004110100000018122000000000000001000000000a1000000010440201000000010510400000000000050000000085101000005148020000000000000010000053485200000000010d10000000534412000000002812200000000081220000000000021000000005840200000000000610200000000000030000000085102000000004110200000000000080000053484200
  | 6, 12 => 0x504842000000052041200000000000e1000000000000008000000000000100000000c9101000000000000400000000000080000000109101000000000210200000000c91000000000101100000000010910200000000c910100000324c520000000000000020000052402200000004350520000000544802020000000006102000000000000000000001091010000000000004000000590d20000000000851010000052041200000000000000400000000021000000000081100000005048420200000000000020000054484202
  | 6, 13 => 0xe102000000010d102000000010010300000000c0101000000010d1040000054402200000000000000300000301012000000050484200000000590d20000000058c1200000000000000600000300812000000000000000000000000e101000000000000400000000021020000021484200000000010d10200000000c01000000000000004000000008010800000204802000000041500200000000008010100000000c010100000000000030000000081102000000000000800000500c520000000500c920000000400c0200
  | 6, 14 => 0x2102000002148420100000000c01060000000000006000000010510000000000000030000000040102000000010d10200000524c420000000000c51010000000000001000000010d104000000010d1030000030006200000000010d10200000000000000000000080102000000000000300000544842010000000000008000000008010200000000c01050000000000004000000010510100000000121000000000000005000000000a10000000214c02000000030002200000000000000500000000c11010000053484200
  | 6, 15 => 0x50000051081200000005448420000000000000000000053441200000005440220000000000021020000000000003000000004110100000300412000000052441200000000000a1000000000000008000000010010100000544022000000000000005000000010910100000000c010500000000000000000000000003000000000a10200000500c52000000000000000000000000000500000000000040000053402200000000000000300000000000080000000080100000001044020000000000000030000000000008
  | 6, 16 => 0x30000021484200000000000000800000000c110000000204c0200000000381220000000434c9200000000000610200000000c01020000053481200000005010d202000000000000300000104402020000000000003000000010910200000434c52020000050012200000000008010200000000000080000051081202000000000000400000400c120000000000c51010000000006101000000000000500000000c510100000000000040000000000002000000010010000000000c0100000000000000400000500c5200
  | 6, 17 => 0x4010100000000c010800000400402000000000040101000005204020000000000000030000050012200000000000000200000520c520000000000c110100000000000020000000085101000000010010100000000c010400000001091020000000000003000000000000600000204802010000000040101000000000000400000000000020000005880200000000000000000000000c010400000000000030000000080108000000010d10200000000401030000000000003000000000000300000000851020000000002100
  | 6, 18 => 0x2000000181220000000000000040000053484201000005108120000000000121000000000000004000000001210000000000000060000000105104000000081220000000001091000000000000000000005344120000000001091020000000080103000000000000100000000c1101000000000000300000000c5101000000008010600000000c910200000000000080000000000000000000000210100000000c51020000053402202000000480a200000000000210000000000c0100000000000000800000434c5202
  | 6, 19 => 0x10d1020000040006200000000000000400000000c01010000000000002000001044020100000000801080000000000008000000000000300000000c910000000534842000000000000003000005340220000000000000030000053402200000000000610100000001091010000054480201000000000a10000000544022020000054484200000000000a10100000000c9101000000000e101000005340220100000000021010000054484201000000008110100000000000050000000000008000003000a2000000000040101
  | 6, 20 => 0x534402000000000006102000000000610100000000c010200000000c11020000043505200000005000e200000002048020000000001091010000000085100000000000210200000000c5102000005108120000000544802020000000109102000000008110100000000841020000051081200000000010d103000005448120000000000c01010000000105104000005240e200000000000000000000000811010000000081102000005001220000000501092020000000000003000000000000100000000000020000000000008
  | 6, 21 => 0x54484200000000000000000000000c510200000000c010400000000000050000000000001000000000000300000000c01010000000000003000005444120000000000000060000020441200000000010d1030000000109101000005204120000000400c02000000000000000000000000000800000000000030000000000008000005448520000000000000040000000085101000005448120000000000c0100000001044020200000424c02020000000081101000000000610000000000c010200000000121000000000101100
  | 6, 22 => 0x400000000061020000000000005000000008010300000000c0102000005204120000000000c0101000000004010400000000000040000000000006000005048420000000000c9100000000010910000000000000030000000100101000005100a20000000424c02010000000080100000000008010800000001011010000000080104000005340220000000000c0101000000000000400000540412000000000000008000000000e10100000000000080000054402201000000000000500000000c01020000043500200
  | 6, 23 => 0x534842000000000109102000000010d104000005048420200000000811010000000000006000000000000000000544402000000000080106000000010d10400000000000040000000000003000005344020000000000000010000000000005000000000000300000530022000000050484200000000000000800000000801080000000000008000000010d103000000010d104000000008510200000000811000000000000004000000010d1000000000041100000000010d103000000000210000000000000020000000000006
  | 6, 24 => 0x53041200000001050020000000001091000000000105104000000010d102000000004010100000534802000000000080103000000000a102000000010d10300000000851020000000002101000000000e100000000010d1020000000100101000000000e101000000280e20000000000000000000000109101000000000a1000000000000008000000000000500000520c120000000000000030000000081102000000000a1000000000109102000000010d10400000000c01000000053484201000000000a10100000058c9200
  | 6, 25 => 0x30000000006100000000008110200000000411010000054484201000005140a200000000008010400000000000020000000085102000000000610100000544c520000000534842010000000080103000000010d103000003001220000000000c510100000001051040000053402202000005108120000000001091010000000000003000000010d10200000000000030000000101100000002048020100000000411000000000109102000000010010000000434c9200000000010d102000000000a1000000000041101
  | 6, 26 => 0x300842000000000002101000005444020000000400022000000000000004000001044020000000000061010000000000004000003050020000000000021010000053041201000000000000300000544c9202000000004010200000520412000000000000003000000590020000000534022010000020480202000005108120000000000c010300000001091010000053484200000000000000400000058812000000050085200000000000000200000000021010000054480201000000000000800000000000030000000080103
  | 6, 27 => 0x21020000000002101000002108520200000000000010000000002101000004000a200000004000220000000000000030000000000004000000000000100000000401040000000000003000000000000800000000c010100000314c9200000000008510200000000c0103000005108120200000000c0103000005244020000000000c910100000000000080000000000004000003008020000000544022000000050484200000000010110000000534842010000000012101000000000000400000534022000000000002101
  | 6, 28 => 0x534852000000000002101000000010910100000534412000000000084100000005048420000000058c1200000000010d102000000000a10200000000000080000052041200000005244120000000000000040000000000000000000000000300000000000040000000006101000000000000300000400062000000000100101000000000a10000000000c1100000000000000300000000000020000000080103000005010d200000000000210100000104402010000053481200000000000e102000000000000800000000c1101
  | 6, 29 => 0x10000000000004000000000000000000000000000000050012200000005448420000000001091010000000000006000000000000500000400c0200000000010910100000500c520000000534842020000053484200000000000e1000000000000008000000010d10000000000000050000053101200000000004010200000424c0200000000000000800000000061010000000000006000000000e100000000000e101000005048420000000000000040000000000003000000000000400000424c02010000000000003
  | 6, 30 => 0x1091010000051081201000000004110200000534022010000000000005000000000000800000000000080000000000008000000010010000000000c01010000053500200000000004010000000000c010200000000000030000030040202000000008110200000000c410100000000000000000010440200000000010d10400000544c92020000050484200000000000000800000544c92020000000000008000005448520000000001001010000000000005000000000000100000000c0100000000010d1040000000080104
  | 6, 31 => 0x1091020000000000003000000010d102000005440220000000000000000000021484202000000008510100000000c01020000000012100000000080a2000000000041101000005010d20200000000c01010000050006200000000000a1010000000002101000000010910200000000851010000000080102000000000000400000000000020000000041100000000000000300000501092020000000000001000000000a1000000000100101000000008010000000544c1200000000000000600000000000040000000000002
  | 6, 32 => 0x204802000000000006102000005040e200000000010910100000400c020000000520022000000000109102000000000a10200000000c110100000000000010000000080106000000000a101000000010d1040000000085100000000000000300000000000040000000000003000003001220000000534842000000000000004000000000000500000404c020000000001091020000052041200000000180a2000000000806200000002048020100000001001010000040040200000000004110100000000851000000000000003
  | 6, 33 => 0x40000000081100000005448420100000000c91010000000002100000000008010100000000c11000000000000008000004000e20000000000c01020000020500200000000000210200000000c110100000001091010000053406200000000000610100000504122000000000000001000000000000100000001091020000010440200000000000000800000544812000000030109202000000000000000000214842000000054081200000005048420000000000c010100000000c010100000000061000000000041101
  | 6, 34 => 0x800000000000060000000085102000000000000100000000811010000050105200000004000a200000005108120100000000c0102000000000210000000000000010000053402200000000000000300000000c0103000000010d10400000000021010000000000006000000000210200000001091020000000080108000000000610100000204802010000054480201000000000000200000000c01020000000000004000000010d1030000053402201000000008110000000000c010000000500062000000052041201
  | 6, 35 => 0x1051040000000000005000000000000000000000000010000000000001000004000a20000000000000030000000000008000000010d1020000000002101000005448420000000058852000000054484202000000010010000000520c12000000000080103000000008110000000000c1102000000000000800000000c110000000000c51000000000006100000000008010400000500c9200000003150d20200000315002000000000000000000005440220000000000c1101000005204120200000001091010000000080108
  | 6, 36 => 0x3000000000000600000204802000000000000008000000010d10200000510812020000000002101000000010910200000000c51010000000081100000000000000800000000c91000000000109100000000010d104000000000000300000000c5101000000000000200000544812000000000000006000000000610100000534022010000000040101000005140220000000000c5100000005448020200000000c510100000000c010100000001091020000050484202000000008010800000000000060000030040200
  | 6, 37 => 0x1091010000000081102000000000000200000000c510200000000c0101000005000a20000000000000080000030006200000000010010100000000000060000000000008000000080e2000000000000004000000000e1010000000006101000000000e1010000000000003000000010d10200000000851010000000080108000000004010300000058c5200000005010d2000000000000001000000000000100000000000010000020081200000000000e100000000004110200000000c91010000000006101000005000e200
  | 6, 38 => 0x401020000000000000000000010d100000000080a200000000590520000000434c520200000000000030000042481201000000000000400000000411000000054402200000000004110100000400c120000000501092010000000000005000000010510100000000021000000000000004000005340220000000000c510000000000851010000051081200000005010d200000000010010000000058812000000031500200000000000000800000000000010000000040101000000180e20000000200812000000000000004
  | 6, 39 => 0x434c020000000000c0102000004150d20000000000c510200000000021010000000080104000000000e10200000000000060000053402202000000000610000000000c910200000000000030000000100100000000010d102000000000000400000000021000000000109102000000010d104000000000000200000000000030000000000002000000180a2000000054484200000000000000800000000c910200000001011000000051480200000000000000600000001051040000010440200000002148420000000000c5102
  | 6, 40 => 0x40000000000005000005440e2000000054484201000000000210100000000c110000000534842000000052441200000000010010000000000000000000053402200000000000210000000001001030000000000001000000008410200000000c5101000005440220000000000000080000000109101000005100220000000000801000000000000003000000000000400000000c9102000000000a101000000008010200000434c520000000000811010000005901200000000000000300000000c010100000000c0103
  | 6, 41 => 0x400000000000040000000000004000005204120200000000c9102000000000000300000000c51010000000000001000000004010000000000021000000000006100000005108120100000000c010100000000000050000054484200000000000210000000001001000000000109101000005344020000000000c010100000000061010000054480201000000000000000000424c0202000000010510400000534022020000000000002000005440220200000000c1101000002148420000000524412000000000000008
  | 6, 42 => 0x100000544802010000000109102000000000000200000058c92000000000000000000005010520000000000c010300000000c01000000000000003000000000a1020000000000004000000010d102000000008010200000104c0200000000000000300000544842010000000000003000000010d10200000000401010000051508200000000000000300000400c02000000050484201000000000000300000000c510100000000c51020000000040102000000010510400000544c1200000000010910100000544c9202
  | 6, 43 => 0x80100000000010d10200000000c010100000424c0201000000000000400000000851000000000000006000002148420000000544c9200000000010d1020000040006200000000000a10200000400c920000000000000030000000000004000000010d100000000010d1040000000000001000005204120000000000c01040000000000001000000010910200000000000040000000080108000000001210000000000c9102000000000000100000000c01010000002812200000000010d10200000400c0200000000010d104
  | 6, 44 => 0xe101000005444120000000000c01020000000000004000004008120000000000000020000000000008000000010910200000301002000000050109201000003000220000000000c0102000004250520000000000c1102000000008410200000000401030000000000008000005108120000000000811020000000000008000002108520100000540c120000000000000030000052041200000000004010200000400c52000000000000004000000008510100000000000060000000000003000000000000000000544c8200
  | 6, 45 => 0x4110100000000c110200000000000020000000000008000000000000400000400412000000000000001000003000a200000003000220000000100412000000000000004000005348420000000001051040000000000004000000008010300000000000030000000006101000000000610200000000000030000000041102000005040a2000000000000003000000000000400000000c010300000000c51000000050085200000005348420000000504842000000000085101000000008010300000000000020000000000003
  | 6, 46 => 0xc01010000000040103000000008110100000544c0200000000000000100000544022000000020480200000000000000800000000000010000000081100000000010910200000000000050000020480202000000000000300000000000020000000080100000005440620000000104402000000000085101000000010d10200000524402000000000100100000000000000000000000021010000010481200000000000000800000000c0101000003000620000000001091020000000080103000000000000300000424c0201
  | 6, 47 => 0x54402200000000000210200000510c92000000010041200000000000000800000000c01010000000081101000000000000300000434c5200000000010910100000000c0102000000000000400000000c0100000000000210200000000c010100000000000020000000040108000000008010000000424c02010000000000008000005240220000000000c91000000005841200000000000000200000500c52000000000000008000000000000800000000c9101000000000000000000000841000000000000008000005010d200
  | 6, 48 => 0x504842010000000040102000000000210100000000c01010000050504200000000000000800000000000040000040085200000000000610200000000000080000053484200000000000000400000000c11010000000101100000000004110000000000121000000000000004000000000000600000000000000000000002102000000000000400000214842000000000109101000000000000200000000851010000053402200000000381220000000001001000000052041201000000000000600000000000020000000002101
  | 6, 49 => 0xc0101000000010110000000510812000000000000000000000000000400000000000060000002812200000000000000600000000c01040000040002200000001044020000000514c820000000000000010000000040102000003004020000000000c910100000434c52020000020081200000000004110100000000c010100000000c910100000000c110200000301012000000000000008000000010d10100000534022000000051081201000004000e20000000000c0101000000588120000000000061010000000000006
  | 6, 50 => 0x10d102000000010d1030000000085101000000000000300000000000040000051081202000005340220100000544842000000000000002000000000000800000000c510200000000000000000000109101000000000000300000000c5101000000000000800000000c010200000000c5101000002108520000000000c01010000054402200000000000000000000000c0101000000008010400000000000030000000109102000001004120100000000c0104000000010d10200000000c01080000000000000
  | 6, 51 => 0x53484200000005010d20200000400c02000000000041102000005204120000000000c0101000005010920200000544812000000000080103000000000000300000400c520000000000c11010000053484202000000010d102000000000000800000000000030000030080200000000000210000000001051040000000000003000000008010200000000000060000000000002000005448420200000204c02000000000000006000000000000600000000000040000053081200000005108120200000534842000000000084101
  | 6, 52 => 0x5010920100000000851010000000000005000000000610000000000c01010000054402202000000000000200000000c910100000000c11010000000000001000005048420000000000061010000000000008000000010910200000058c1200000003000a200000002048020000000544022010000000000006000000000a102000000000210000000000000010000000000000000000008010300000000000020000000000001000000010010000000000021010000000000005000001044020000000000000040000000006101
  | 6, 53 => 0x30000000105100000000004110100000000c010300000000c110100000000000040000053402200000000000000300000058c5200000000008010000000000c91010000000085102000000008510200000000401000000000006102000000000000000000435092000000000006101000000010d10200000000401010000000000002000000010d102000005440220000000058c5200000003000a20000000544c42000000000081102000000000000800000000c0100000002148420000000000021010000000084100
  | 6, 54 => 0xc010100000524022000000000000003000000000000300000000851020000000000003000000000000300000000c010100000001091020000000000003000000000000800000000000050000050109202000000010d10200000000c010100000000000020000000000008000005340220000000000000060000000080100000000000000600000000000010000000002102000005000a200000000000000300000534022000000000080103000000010510400000511012000000000000003000000000000000000000c5102
  | 6, 55 => 0x5448020200000000851020000000109101000000000000100000530812010000000100100000000000000200000038122000000000000008000000010910200000000000030000000000003000005304120200000000061020000000081101000000000000100000544842020000000040103000000010510400000301002000000000000004000000000000300000000c510100000000c01020000053440200000000010d102000000000210200000000000040000000000000000000010510400000000c01000000000000002
  | 6, 56 => 0xc0103000000010d103000000000e10100000504842000000000080103000000000000300000000c01020000000085102000000010110000000500c520100000400c02000000052441200000000004110200000018122000000000000000000000000000000000000000030000052041201000000000000800000000000040000000000001000000000000300000000c0102000000000e101000000081220000000500c5202000000000000800000000c11020000000000000000000010910100000000c010400000544c5200
  | 6, 57 => 0x8000005204120200000001091010000050484200000005340a200000003001220000000000811010000000000000000002048020000000000801000000000000003000000000000800000001091010000000000004000000000610000000000000080000000000008000000000a101000000000000400000000801030000053402200000000008510200000301092000000051081200000005404120000000000411020000020480200000000010910100000504842010000000000006000005204120000000000c0101
  | 6, 58 => 0x534802000000000002100000000010d102000000000000300000000c010200000000000060000053481200000000000000800000000c51000000000000001000000000210200000000000030000000000005000000000000300000000c0104000005140220000000504842020000000000003000000000000000000001051000000000040100000000010910200000500852020000051081201000002048020000000000811020000021484200000000010d10200000000c010000000000c010100000000000080000005901200
  | 6, 59 => 0x204c0201000000000a102000000010910100000534022000000000100100000005304120000000000061020000054402202000000000a101000004000a20000000000c110100000000c0101000000010d10300000000c910100000534022000000050109201000000000000600000000c110100000400c0200000000000000300000000c9100000000010910100000000c510100000544c520000000000000030000000105104000000010d10200000105002000000000000008000005440220100000534022000000000000008
  | 6, 60 => 0x10000052041200000005444020000000000000010000000000002000005340220200000000411000000000000006000000010d104000005010520000000001091010000000000001000000000000400000524c020000000000411010000021484202000000000000400000000411000000000080103000000004010400000001091020000000041101000005108120000000544842000000000000008000000000000600000000000030000030109201000000000000300000544c120000000000000040000000105104
  | 6, 61 => 0x900200000000000000300000104402000000000109101000000010d10200000000000030000000084102000000010510000000000000080000000109100000005001220000000510812000000053485200000000000000400000540022000000050109201000000000610100000000c51020000040006200000003000620000000000000020000000900200000000000000400000000c010100000001091010000053484200000001044020000000000851010000054402200000000000000400000000000000000000000004
  | 6, 62 => 0x544412000000000109101000000000000500000000801080000052041201000000000000000000000000010000054485200000000004110200000000000080000000000003000005108120000000000000000000000000003000005348420200000000c010100000000c01010000000000005000000000210000000000801020000030081200000001044020200000000021010000000000004000000000000100000424c0202000000000000200000000061010000000000008000000000000100000000c010200000500c5200
  | 6, 63 => 0x10d1040000000109101000000000210100000000411020000053484200000000010910200000000061000000000000003000000008410000000000c910100000400c0200000000000610100000504842010000052041200000000180a20000000000000000000000000003000000000000000000324c0200000005000a200000000010d102000000000000400000000c010200000000021000000000109101000002048020000000000000000000030041200000000010d10400000000c01040000000002101000000080a200
  | 6, 64 => 0x544c120000000000c01010000000040101000000004110000000534842000000000000003000000010510000000000c010100000000000030000000000001000000004110100000000000030000000040100000004000e2000000005885200000000004010100000301052000000052041201000000000000500000000000030000000080102000000000000300000544c920200000000000000000000000001000000010d10200000414c0200000000010d10300000000c01010000050484200000005310120000000434c5200
  | 6, 65 => 0x80000051081200000003150d20000000000411010000030085200000000010d10000000000841000000000000004000000000000100000001001000000000000001000000004010100000000c910100000404c0200000005200620000000544022000000010440200000000010910100000000c01010000000000005000000000a100000000000e1010000054441200000000000000400000000c0100000005440220100000001051000000000041102000000000a102000005048420100000000000080000000000008
  | 6, 66 => 0x401010000053481200000000000000300000000000000000000002101000000010910100000544c52000000053440200000000008010400000000c0108000000010d1020000030002200000000004010100000000000050000000000003000000000000300000520412000000000000008000000010910100000000000050000000000008000000000000800000544c12000000000000008000000000000500000204802000000000000002000000000a101000000000e10200000000c1101000000000000400000000c0101
  | 6, 67 => 0x800000000c9102000000280e20000000000811010000000000004000000080e2000000000084102000000000210000000000000010000000006101000000000000400000210c020000000000021010000000105100000003000a2000000000109101000000010510400000000000040000005841200000000010910200000001091020000000000002000000000e10200000000c910100000000c9101000000000000100000504842000000000000008000000008010400000000021000000020480200000000000a101
  | 6, 68 => 0x3001220000000000c110200000000000030000000002102000000000000300000000c9101000005140220000000544022000000000109101000003000a200000000000000400000000c9101000000000000400000001091020000053402200000000588520000000544842000000000000002000000004010300000000c1100000000000610200000001091010000054440200000000180e20000000000000080000000006100000003050020000000534412000000000000008000000010910100000000811020000000000002
  | 6, 69 => 0x1051000000000000001000005348420000000000c01020000052441200000005000e20000000000000010000000002102000000000000800000504842000000000109102000000000000400000000000010000000000004000000000a100000002148420000000504062000000000000000000000010910100000000c510000000000c91010000000000000000000010d1020000000000003000000000000300000000c910100000000c5101000000000000200000000c110100000504c820000000000c01020000005901200
  | 6, 70 => 0x5108120100000001001010000000100100000002048020000000000000020000000105104000000000a1000000000000003000000000000400000000401040000000000003000005444120000000544022000000010440200000000000000000000504842000000000000000000000004110100000000000030000000109102000000000e1010000000002100000000008010300000000c0102000005348520000000000c9102000000010910200000534412000000000084100000000010d102000000000000200000000c9102
  | 6, 71 => 0x81101000000000a10000000000000030000050508200000000004110100000000c010200000434c5202000000008010000000000851010000021500200000004000220000000000000010000054484200000005148020000000000c5101000005350820000000510c1200000000004110000000000401030000053484202000005440220000000415092000000000000000000000000a1010000000109101000000000e10100000000c0101000004008120000000324c52000000000109102000005448420000000000c0101
  | 6, 72 => 0x8010000000000411010000000000003000000000a1020000000000003000000008510100000000000040000053402200000005050c20000000000c11020000000000003000000010d104000000008010300000000851000000054402202000000008010300000000841020000000000008000005010d202000000000000800000000801040000000000006000000000e101000000010d102000000000000600000414c020000000000c010000000000000030000040006200000000010d101000000000a1000000000000002
  | 6, 73 => 0xc110200000001011010000000109101000000000210000000000061000000000080103000000000e10200000000801040000050109201000000010d10000000001091010000021484201000005204120000000000000010000050109202000001044020200000424c02020000000109101000005408120000000000c010200000000c010100000400412000000052406200000000010910100000544022010000005884200000000010d104000000000000800000535042000000000000003000000000000600000000c5100
  | 6, 74 => 0x80108000000000e100000000004010400000000000040000000040102000000010d1020000000002100000000000000100000000000030000050006200000000000000400000000c01010000000000003000005440220200000000811010000020500200000000000000800000000c5100000000010d10400000000401020000000080102000000380a20000000000c510100000000021010000000000003000000008410000000000c510200000000c5101000000000210000000000c91020000000000005
  | 7, 0 => 0xa100000000000210000000000000000000000000004000000000000400000001051000000000000002000000008010200000000c910200000000000030000000000001000000010010000000000c910000000001091000000000109101000000000000100000000c1101000000000210000000000811020000000000001000000000610100000000411000000000000003000000000e100000000000a10000000000c01000000000000001000000010910000000000000080000000081100000000008010000000000c0101
  | 7, 1 => 0x10000000041100000000000000100000000841010000000085101000000000000400000000c11020000000006100000000000210000000001001000000000000006000000000e10100000000c11000000000012100000000000000400000000411000000000101100000000008110100000000c5102000000000610000000000c5100000000000000100000000000020000000000001000000000000100000000c0100000000000a10200000000411010000000006100000000000000100000000801000000000041100
  | 7, 2 => 0x401000000000000002000000000210000000000000030000000000004000000010d100000000000000300000000000080000000012100000000000a101000000008410100000000000040000000000008000000000a100000000000000400000000021000000000000002000000010d10200000000c11000000000000008000000010d10000000000c510000000000c110000000000061000000000000003000000000000400000000c910000000001091000000000000000000000008410000000000021000000000000008
  | 7, 3 => 0xa10100000000000010000000000004000000000000100000000061000000000081102000000000000300000001091010000000000002000000000000100000000000010000000084100000000000000800000000c510000000000061000000000006101000000000000200000000000040000000101100000000000a10200000000c110100000000021000000000085100000000000610000000000401020000000000004000000008110100000000801000000000000001000000000000800000000021000000000000008
  | 7, 4 => 0x40000000000003000000000a100000000000000200000000801000000000000002000000000000100000000c510000000000000040000000085101000000000000100000000401000000000084100000000000000100000000c110000000000000040000000000001000000000000100000000c9100000000010910000000000c0100000000008010000000000000010000000109102000000008110000000000000020000000000002000000010510000000000061020000000000003000000000a100000000000e102
  | 7, 5 => 0x80000000000002000000000000200000000000010000000000003000000004110200000000851000000000000003000000000000400000000c5100000000000000000000000c010200000000411000000000081101000000000a10000000000000020000000000001000000010010000000000c5100000000000a1010000000101100000000000000200000000c9102000000008010000000001051000000000000001000000000a101000000000000100000000c9102000000000000400000000801000000000000001
  | 7, 6 => 0x210200000000061000000000000003000000010910100000000000080000000000003000000000a100000000000210000000000811000000000000001000000000000200000000000040000000000003000000000000300000000061010000000002102000000000000300000000000030000000100100000000000210000000000401000000000000002000000000a10100000000c110200000000061000000000006100000000010910100000000c11010000000105100000000000a10100000000000030000000006101
  | 7, 7 => 0x40000000085100000000000000800000000000020000000000000000000000a100000000000000200000000c9101000000000000100000000000010000000000004000000000e1000000000000000000000008410000000000000010000000000001000000000a100000000008510100000000c010000000000061000000000084102000000004010200000000121000000000000001000000000e101000000000000400000000801000000000041100000000000000800000000061020000000000008000000010d100
  | 7, 8 => 0x1091000000000080100000000000e1000000000040101000000000000200000000c110100000000000010000000109102000000000000300000000000030000000006100000000000000800000000000010000000081101000000000000400000000c0100000000000000100000000061000000000002100000000010d1000000000040100000000000000100000001011000000000000001000000000000200000000c010000000001011000000000000001000000008510200000000000010000000002100000000000e101
  | 7, 9 => 0xe100000000000a10200000000000030000000000003000000000000800000000c5102000000004010000000000c11010000000084100000000000a1000000000000002000000000000000000000c5100000000010d100000000000a1010000000105100000000000a1000000000000002000000004110000000000000030000000000003000000008410200000000c510200000000811020000000105100000000000000400000000c1100000000010010000000000801020000000006101000000000000200000000c9100
  | 7, 10 => 0x841000000000000001000000000610000000000c11000000000000003000000008010000000000851000000000002100000000000a10000000000c91010000000000001000000000000000000000c5100000000010010000000000c1100000000010110000000000000030000000000003000000000000100000000000000000000109100000000000000100000000411020000000085101000000000000100000000021000000000012100000000000e10100000000c0102000000000000100000000401010000000101100
  | 7, 11 => 0x8510000000000c910000000001091000000000006100000000008410000000000061020000000081100000000000610200000000000000000000000001000000000000100000000021020000000000001000000000000400000000c1100000000001210000000000c51010000000105100000000010d102000000000000100000000811010000000040100000000000000300000000000020000000109100000000000210200000000000010000000000003000000000a10000000000c51000000000085101000000000a102
  | 7, 12 => 0x610000000000c9100000000000000800000000000020000000081100000000004110100000000851000000000000004000000000a10100000000401010000000101100000000008410000000001051000000000080100000000010d100000000000e10200000000000030000000109101000000000000200000000000030000000000001000000000a100000000000000200000000c010000000000000010000000081101000000000a10100000000c91000000000084100000000000000800000000000040000000109102
  | 7, 13 => 0x411000000000040100000000000000100000000c0100000000010010000000000841000000000081100000000001210000000000061020000000002101000000000610000000000411000000000105100000000000a10000000000000080000000080102000000000000300000000c91010000000000001000000000000100000000000010000000105100000000000000200000000811000000000000002000000000000300000000c5100000000000e10000000000c5100000000000a10000000000000000000000041102
  | 7, 14 => 0x200000000c1102000000000a100000000000e100000000000610000000000000010000000085100000000000210000000000121000000000000000000000004010200000000c1100000000000a100000000010d100000000000000100000000000010000000000002000000000000400000000021020000000000002000000000a10000000001051000000000006101000000010510000000000000030000000000001000000000000200000000c91020000000002101000000000000200000000000030000000002102
  | 7, 15 => 0xc91010000000000001000000001210000000000801010000000085102000000000a10000000000061000000000085100000000000000400000000c01000000000085102000000010d1000000000084102000000000000100000000c5100000000000000200000000401010000000006100000000008010100000000000080000000084100000000000a10000000000411010000000006100000000000a1000000000000004000000008010200000000000040000000000003000000000000400000000021000000000002100
  | 7, 16 => 0x84100000000000000200000000000010000000012100000000000e100000000000000300000000000030000000000003000000008110000000000c91010000000000001000000000610100000000021000000000081102000000010d100000000000e100000000000210100000000411000000000000003000000000000300000000c110000000000c5101000000010d10000000001001000000000002100000000000a10200000000c910000000001091000000000002101000000000e10000000000401020000000000003
  | 7, 17 => 0x811000000000085100000000000210000000000000010000000000003000000000000400000000c1100000000000000200000000c510000000000c0100000000000a10000000000c91000000000109100000000000000100000000000040000000002100000000000a1020000000000002000000010d10000000000c510200000000121000000000000003000000010110000000000000030000000000004000000000e100000000010d10000000001051000000000000000000000000000400000000801000000000000003
  | 7, 18 => 0xa1020000000040101000000000000000000000411020000000000001000000000a1000000000081100000000010d102000000010510000000000c010200000000c010000000000c1100000000008010100000000000050000000101100000000000000100000000c910000000001091000000000040100000000000000200000000c110000000000000040000000000008000000000000500000000411010000000040101000000000000800000000061000000000000001000000000000400000000c11000000000006100
  | 7, 19 => 0x6102000000000000400000000121000000000002102000000008110000000000851000000000084102000000000000100000000000010000000002100000000000e1020000000000004000000010910200000000000020000000080100000000008510000000000021020000000040100000000000610100000000061020000000101100000000000a100000000000210100000000061000000000002100000000000000800000000c01010000000000004000000000210100000000c510100000000841000000000085100
  | 7, 20 => 0x200000000c910200000000000020000000000000000000000000300000000000040000000041100000000008110000000000061000000000100100000000004110100000000000030000000000003000000000e100000000000000000000000811000000000000001000000000a100000000010510000000000c510000000000401000000000000003000000000000300000000000020000000000001000000000a10000000000c01000000000000004000000010d1000000000002100000000000000200000000c5100
  | 7, 21 => 0xa1000000000002100000000000000000000000c1100000000010010000000000061010000000000004000000008510100000000021010000000080102000000000000100000000021000000000012100000000000000300000000c51010000000000008000000010d100000000000000300000000c010100000000021010000000000002000000000a10000000000c51020000000000003000000004110100000000c910100000000c9100000000010910000000000000050000000080101000000000a1000000000006101
  | 7, 22 => 0x30000000000001000000000a10200000000021000000000012100000000010010000000000000010000000000004000000000000200000000000010000000006100000000000000100000000061010000000000002000000000a10200000000000020000000002101000000000e1000000000000003000000004010000000000000020000000101100000000000000200000000061000000000006100000000000000100000000841010000000002101000000000000200000000c11020000000041100000000000e100
  | 7, 23 => 0x121000000000002100000000010910200000000000010000000000002000000004110000000000801010000000000002000000000610200000000c11000000000000001000000010d100000000008510200000000401000000000006100000000000000200000000000050000000000002000000008410000000000401020000000085100000000000210000000000c9100000000000000100000001091000000000000004000000010110000000000811000000000000000000000000000000000000411000000000000008
  | 7, 24 => 0xa102000000010910000000000c110200000000c11010000000000002000000000a100000000010510000000000c5101000000008510000000000000030000000084101000000000000200000000000060000000000008000000000000000000000c510000000000801010000000081102000000000000200000000c91000000000109100000000000a100000000000610000000000000080000000081100000000000210000000000c5101000000010110000000000000080000000080100000000000e1000000000085100
  | 7, 25 => 0x801000000000000001000000010110000000000061010000000000008000000004110000000000000010000000041102000000010010000000000841000000000081100000000000000000000000c0102000000000000800000000c510000000000061020000000000000000000000000800000000c1100000000000a101000000000000100000000c91000000000109100000000010110000000000000080000000040100000000000000200000000801000000000000008000000010d102000000000000400000000c9100
  | 7, 26 => 0x1000000000000300000000021020000000000003000000000000300000000c01010000000000000000000010d10000000000021000000000000001000000000a1010000000000006000000000210200000000851000000000000002000000000000800000000c510000000000000020000000000003000000000a1000000000040100000000000a100000000010d1020000000000003000000000000200000000000010000000101100000000000000200000000c9100000000010910100000000000080000000000004
  | 7, 27 => 0x10d10000000000411000000000000008000000000000200000001001000000000081100000000000210100000000000080000000041100000000008510200000000000020000000084101000000000000300000000c0101000000000e102000000008410100000001051000000000040100000000000000400000000000030000000012100000000000e101000000000000200000000061000000000000002000000004010000000000061020000000002100000000000000100000000c010000000000000000000000006100
  | 7, 28 => 0x8410200000000841000000000002101000000000a101
  | 8, 0 => 0x200000000000000000000000000000000000000100000000000000000000000001000000000000200000000000000000000000001000000000000000000000000010000000000000000000000000100000000000020000000000000000000000000000000000000020000000000000
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 13 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 2 → S63_Z 3 i = true := span_ok (by decide +kernel : span (S63_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 57 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 57 0 = true)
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
private theorem S63_z5_448 : ∀ i, 448 ≤ i → i < 512 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5_512 : ∀ i, 512 ≤ i → i < 545 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 33 512 = true)
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 545 → S63_Z 5 i = true := (range_split (range_split (range_split S63_z5_0 S63_z5_64) (range_split S63_z5_128 S63_z5_192)) (range_split (range_split S63_z5_256 S63_z5_320) (range_split S63_z5_384 (range_split S63_z5_448 S63_z5_512))))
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
private theorem S63_z6_1024 : ∀ i, 1024 ≤ i → i < 1036 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 12 1024 = true)
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 1036 → S63_Z 6 i = true := (range_split (range_split (range_split (range_split S63_z6_0 S63_z6_64) (range_split S63_z6_128 S63_z6_192)) (range_split (range_split S63_z6_256 S63_z6_320) (range_split S63_z6_384 S63_z6_448))) (range_split (range_split (range_split S63_z6_512 S63_z6_576) (range_split S63_z6_640 S63_z6_704)) (range_split (range_split S63_z6_768 S63_z6_832) (range_split S63_z6_896 (range_split S63_z6_960 S63_z6_1024)))))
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
private theorem S63_z7_320 : ∀ i, 320 ≤ i → i < 357 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 37 320 = true)
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 357 → S63_Z 7 i = true := (range_split (range_split S63_z7_0 (range_split S63_z7_64 S63_z7_128)) (range_split S63_z7_192 (range_split S63_z7_256 S63_z7_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 25 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 25 0 = true)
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
def goalR : Nat := 0xeae8eac8eae8e8c0eae8eac8eae8e8c0eae8eac8eae8e8c0eae8eac8eae8e8c0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_78008__k10_aux

theorem PEqualNP.Outside.V_meta_78008__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127500480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78008__k10_aux.upper, PEqualNP.Outside.V_meta_78008__k10_aux.lower⟩

