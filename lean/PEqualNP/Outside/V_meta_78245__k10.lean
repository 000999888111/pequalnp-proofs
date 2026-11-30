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

namespace PEqualNP.Outside.V_meta_78245__k10_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaa8e880e8a8c880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 21), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30), (35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 9, 10, 10, 12, 13, 13, 13, 17, 17, 18, 20, 22, 22, 25, 25, 25, 26, 26, 28, 28, 35, 35, 35, 37, 37, 37, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 21, 7, 14, 11, 11, 14, 14, 15, 29, 45, 19, 21, 19, 21, 23, 30, 27, 29, 57, 27, 30, 29, 30, 39, 43, 51, 39, 45, 53, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [6610123361031, 6619015745031, 11020937135886, 11008371527179, 5510729634567, 14337021643534, 48537795890733, 18713224087317, 54052214999865, 18748223859989, 18704667838227, 9909113259787, 30881640682270, 27531211509259, 6610392124935, 11008102762251, 30894136888093, 40708441181703, 13237780024078, 45136234485037]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 163
  | 6 => 1242
  | 7 => 907
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x89899031
  | 4, 0, 0 => 0xeddf627dda61b2e3548a41fc0727c311
  | 5, 0, 0 => 0x6c66792d6a0153b269904ec96926e5bd686d9fcd66367a6f64ddd2ba626b4bdc61726fea60fc1c815def06025c61bfdf59df37c559da4c0e58b4d59655da41c854a5d7b3545a014b50f654894e028a724d0bc2944ba9d3944a5a685949a5e5da4886f7a6479d9f50457a83133f20593f3cf59fa7399f822c377d550c377c4b0136d7baf636341f5c35f1a6ef352ad3bc34da33003420ed1032dec13332a7a3de2f85b00d2f227a402cfb3f9b2ba0de4b28236284270f75bc267110542670130c222fa7aa202215df1eeaea5f1ecdbdd01b82746c1a7ba54e1a077bf215b6f2490ea8399e0d213aee0ca3b5de0b2310000a1ec4270769535006f786ca02e354b5
  | 5, 0, 1 => 0xcbca6b00cba49ca0ca9ad4e7ca480017c8373744c7fd6c08c67cb4afc478426ac1110989bcb3eea1bc653de6bbabf7f6bb699f2fba346190b8e01448b5a82bdcb434601db36a6c85b1ac4cefb0b4cb97b0802a1db0215703af2bf62bab23472da81d3d80a7fed1d9a3cd6064a2ff17439f36a4059e54b24c9d39f7539cbf1b7a9be83b799a2ad28f99bd0b2a9939f1dc98a3e81495de1d13927f0db59174cafd9126ed588f4176b68ccd137e8ba9d0cc88d73e9f88abe23885dc9cdb81ab4656813c2fe980612a1f7fad07407f7e12b37ee5a9ea7dcd39907d4f84c87c27dda27952717478f95c1f75ed4544746c6be27220381670129c356e53391e6d39d47f
  | 5, 0, 2 => 0xfd679deffc1f02d3fa210620f71c1030f6d2c4ecf57380d1edab516aed3afeafea78a1bbe5fc05cee594636fe498c4b8e369e910e22d262adff948f9df2e513edf1ea261dea8bd13de56981fdd1a5b1cdc0b9e19d9f85ca5d9394d1dd81f9893d59a6de7d4ba5af4d48eb923d47d2d29d4762169d3bcdb79cef16b05cd7131e7cc80d575cc4c8453cc1ca7c0
  | 6, 0, 0 => 0xef87a470ed48efb0eccb7400ea8399e0ea563de0dfe87010d8687440d7be6840d15d59f0ce919930cd64ec30c76b2fc0c5be1980c12d1f90b760dc10b22aa340ac0be340ab5165e0a533d690a18d2fd0a07784409c80e50099be559097f4255092822d108defe5008c0717608be569a082a1dbb0807ec25072886b5071ebcc6070b6e2706e4120e06b6b95906a5dad80670b57b0644bf3305ecc2ee0573298d0567fa510524aa2c04675516043aed2d03e84179033c60d90334891e0330b353032dcf470306fda902d338cd02a697590290636f027b432e023e5948022760e602196a260208f23601d045a501766d810104b42a0084b00c001f23880010041b
  | 6, 0, 1 => 0x1b5c23861b30be7f1b086a1c1af080381ae554351aab4b721a90d8471a8a316f19f58fc019e89c5919ccae5619b9c86819b775791932068f18b4be7718b1b33e18a1f77718a1db0a18917f94185e1bcc185ae16018491f3e180bfcf817e5a7ad17da74f31783d36c17802805173fcca6170095b5167d5873167b58e8165bdebe1658ec5615e6693515b6f2491576ce42152bd00a152b19b5151b48d314cd083e14c746c714a1cfb5149a449b146dd6781401a17513e889c513b13c8e137eabf912e6d71512ded9d712a8bcce1274662d126c23b311d7ef0c11a58ee011a2fa931182c6e911418fe410f7dc1910d6ef02108dfb000fc5ca4e0f39231c0f0a2ca1
  | 6, 0, 2 => 0x26b8bfe526b622e026a6019926929fdb2678501026645027264570c0262906692618d46625f1deba25cfafe525b515bc2575f2e524f7ed0f24ebf29024c13174241a1c8a2412110a23a8da94234d886f2342b25822a8dda422725c46223769d321f40ce021f0c94721d6d25821ba041d213fea01212acd6b20f0ba5620c3fe2c204765262039fdd72014b8841fe205301fbbaa661fa76a351f9748ee1f601c511f3289d01f165eb11ed2190f1ec054711ea65d111e958f1d1e90bd9f1e8569621e377bea1df565bf1de8e6291db48e521daf23d21d7550671d62fcac1d3ed48e1cb4d3181cb356241c47a89d1c321cbe1c26e3261bdc203c1ba8fd461b8989a6
  | 6, 0, 3 => 0x3847fd763839ba7d3837a20037a5ab2f378bca19376bc4d2371fff3136e6415536a8270e364134b43628707535a264d33582312935636ed435389f9734d6594234bd92e3344e166f340c055d33bf6f82334b791132db49ce32b9d01932b29c3232a7a3de329818b03266d74332008a2931cf9c5931be3162314fc4ae3134e2c230c5a1fa30b17a1b30341d6c3020be7a2f364e4c2f16dd022ef431192ee5b6912eb2619a2da362162d7eac952d6ecb4f2d4599c22d3cb38d2cfd4cb22c9221e72c05dd8b2baf016a2bac739c2a6115a22a4abc0b2a410c0329c9f845298caa2529676491293a4a2328ebeb2e2866bf56285367de284533b427bf8f03271a6e10
  | 6, 0, 4 => 0x43e02b9843cfd02243a6d47543a5743a43611f16433fa33f4323f83b4303f2f442e2380a42d567a842cafe9042a5c751426d9733424e8253422d12f3421efd334197cdb141814761417c5d42417ae7e741730c304103154f4090fe93408a0596405b725140599961405380cd3fd129013fa021c53f8b2cfe3f313b653f0b3c833ee8bf8e3ebf5c103eaab5b23e51fe3b3da13db43d7b1e3a3d3209773cc117773c904c443c73557f3c153f903bd37f5f3bcc4b8e3bc2caa43b3a508c3b2a790d3b113a1f3ab9c1273a728eb63a36cad539f45ca439b5118939aa4f6c39a6d15b39955ad5396b594f395f96ae394fcac639385a32390d0b543899aedb38591bb5
  | 6, 0, 5 => 0x50fcb6f250c3a09350c083ea50bb410450b98cc04fff82024fd63c634f852c6d4f5a6fd74ed591294ecd1a174e7421054e4076434e226b744d8edfa44d24cf014cebbc2e4ce69ba94ccd68b54cc5fa3c4cb72e2b4cad02654c3ac3c24bfbcd8a4b8302974b60c7774b3060ba4ae5bac34add3fb54a974fec4a4282984a19e0d649ee7a4949d48b0f49b1cb3f499b5245494735504926b51049215d7348ef7a5e489483274881c4db484290cf4817ca0d47f98a4a47eb6a7f47e8ab4047ab732747a969a6479899714762397847610a6f46f8474e46c1b2c8465c454c45eb319d45dc9cc345d63c9845d333c345c7c85445701e2244e31715445fe0474421a80f
  | 6, 0, 6 => 0x5e74b1945e71f8f65e656a0e5e199a5c5e09049a5df820a75df3c6e45dd029f45d9e8de65d3edab75d0437f15d03b9ec5cfc81f05cf2b5ff5c8e153c5c173fbb5b141d745b0b3ef55a85e4375a75721d5a68458d5a2cc3f459d95b0059cc583a59c356265967cb1f58d7e68458c2049758bcfd23588e54645883ea50586d653b58017ea857febcd657d2593e57c264b057bff591579aeed8577e28155745e0fb56c1f2db56b9267356b21c84559b0952557f5c91557784d6552853955512031d5511616d54e3a072549d984f547c7bae54306802542a3bbc540d75f75391b86c533ce857531098e052816c3a527c935651f4736e51eea6ae51a3b229516453ce
  | 6, 0, 7 => 0x6bc331326ab50f936a498d116a0ace5a69904ec9697493476938c0c0689eda766821124f67b86005676ecbc2670c881e670627f366fae65966e4cb6d66cebc7866c490a266c30d4f667b89e26624a083661766a566023419658297b76579562f657276706539ae46650679ec64f83f6464ef0a7e64dc587464818a936452eb0d64127297634cf6e1632c349262f60e5762d8cb5d62ad943162aa1560628d2c46628562b16280cd08627b8a1461f0cf7061c51f9f61ae76a96186cf60617feb5d61726fea6130f73c60f0e55260c081b7608678f4602bb2d36014a9d0600d32ae600b42b25ff2ebbb5fd2e99f5fb4db715fae7b465f3c4a0f5f16df6a5eb15eef
  | 6, 0, 8 => 0x780a48d977d643fe77c76e4b77c4255077a7a114772d50a876ec036776583ef0764d3db5761580527611a2df760f11d2760b20f27603a2dd75dd035175d6a32675d13e927535c06e74ebd95c74c30ad374b825897452eaad744fee3074391d8f73fbe2cc737c6a24736c3eab72d87a3472c5acef72592772722f2814720f427a71c71b6c718e49e47142642071323762711aed517111845170b28612706fc19e70259ab4701c39856ff442ca6ff14a9a6fd70d576fa458616f0092436ef970426ee525036ec539806e7d846d6e4243826e37ac586e3412e76e13b8366df384186db1357f6d5d4dc16d19a2926cd3af3b6cd020406c8913746c5e9d666c55d0e4
  | 6, 0, 9 => 0x85a4a126859f123d8577d8858528ba238523266884fccbd184bd5b5584952cea8408da6a8408a2fd83c714aa83a276fb833fcf3682d256fe8297921f828431898277192481f06d1281ef6bed81aeace1819b4b08818d60468182b75981316cf48103242c80f382ad8094d00f8076a51f8073565a805053ab7fefa5537fcf8a267fbaa5987fa1e4517f9ad7a77f5d02fb7f20d6ab7ef04ed37ee26c7b7e6b005c7e4fd77a7e1c26677da329187d9e80da7cc86c177c0f957d7b725a9f7b4daf147aff326e7acc2fde7a98c0657a92b2b77a5d67a27a2be2bb7a2269da7a1a3cad7a028f3679e20780797ec6d17976ef16792e645b78b9448078734632784a37a4
  | 6, 0, 10 => 0x92db9ffa92a0dbac9291bd31927e36f2924ad8ac9237841891d7069f9199b1d991880d4b9180cfe59174cafd9129b39190d0378190c0e84590bd79359097827090304c02902d5b0c8fe727818fa1088c8f8cf8c18f1d7bc08e8f081c8e725f848e6de55c8e6a85208e26e5f78e2278f18daa93db8ce6acb38c0b847c8bfbf3508bea21d78b6e36028b34a47b8b342d3f8b047cde8af32bff8ae435ad8a8af92e8a7a9db88a7a9a9d8a0a542789e9d6fb89cec5d189aec08a8990c85b897fd93188d6051288d133a788a51e9d888a4536880cdd5b87f329e787f05116879289638779fbe08747520087347efa8697e97e862eae4f861497468604fe9385eb68b7
  | 6, 0, 11 => 0xa3e292d5a3a74f86a39ac362a35ccc35a35a4b36a34fd1cea2f87581a2dee76ea2b12677a296fa28a1745b98a1554f4fa14b3eada11b53dfa0fdb8f1a0bf9eaaa03af27b9fb9dc6f9f6861d19f67cab99f2eb7e69f2bfd249efdaaf79ed629319ea165819e9842f79e2dbe589dccd3d09d6407ef9d5fe66f9d58cf549d1ecbc39cbf1b7a9c7f14889c6f54319c5150c19c24f22d9c224ca49c029e899b756a269b5bb1f19b5a8a139b52b2589b27740c9adb35989aa6da719a3c86029a11709f99428cac99179fc898b5e8a7989f410498341daa97942172975ed57896bc370a9617cd339522500393fca1ae936a0d26934f2dc49347c93992f9ae4292f6b093
  | 6, 0, 12 => 0xaf4f6175aeb1faadae8a636eae7a07f8ae651889adce3011adcd0863adc6b8efadc5e519adae2acaad81abe0ad40cc1bad2c0b55ad245454ad227b27ad209d4fad1a0d32ad0c5bd1acd99b96acbd3eedac9e215dac637b96ac207a85ac142108ac0d8531abe61769abd3209dabb4f5adabb1a6e8ab94a992ab42051eab3a3f82aaf860f8aab60831aa9b5389aa939139aa4ba25ea9d0c5fca97755a4a95a76f5a8fc3611a8cc5a0fa8c22d4ea8255610a801fc3aa7b2ffc7a773ff9ea76b4f4da72733eaa70aed3fa6bf7766a6768364a63d7091a62bfff7a5da4240a5c26085a54674b0a51dfaf1a4e102aba4c467f2a4c3d7bca4bc745ba4b8fe18a406231d
  | 6, 0, 13 => 0xbc0e880fbbfbc9c3bbf13299bbf07120bbea8865bb9554cdbb8a5aaabb6e9c90bb3f33fabb2c83cfbb25780fbae49c3bba39020eba0abab5b9720104b9719e2ab9653685b95247afb92f5c87b8031352b7bc51e7b792a617b749d50ab73c469db6db23feb686bea0b62bf158b6187b80b5f70d5ab5ed3c51b5b4c94fb5a0c1abb58ff299b574c2ceb5681dccb53b688ab533f09fb4ed1118b4c8726fb4c201a3b4be85ccb4081b57b34b2de9b324fe99b2a179deb2a00218b25bf2acb22ac669b2295fe2b224595eb187c3e5b0f756bdb0f45aa7b0b62913b0639ba1b0512c3ab0499080b03b1c5fb0167aacafedb434afecda51afd66e6eaf8d49edaf81c9c5
  | 6, 0, 14 => 0xc8897092c8684fbac85246a6c80b3e80c802f5cdc7fd6c08c7e9128dc7e751f1c7933438c6fb2141c6fa342cc6bcc5edc610ee06c5d3a1b6c576664ec52d6e65c512954ac4f23cc7c48b39f0c484c5f5c478426ac45ac750c4374b3ac406c3f6c3a85e1ec36f2174c3409628c32e2226c3248b03c2d474bfc2582b12c25748e3c2310365c1fd94bec1c86e35c1c74be6c1438dfbc115bd36c0eb8503c0c07cc8c0aefa8cc0a3db5dc072144bc065c116c060a091c00bab3ac007349cbf5ffedbbf3fcb31bef77d6abecb0a92bebd2cbbbeb94159be93f34abe3bf042bdbc8780bd15572dbcf80b4bbcd4bababcbb9829bc9eab44bc8b9d4cbc653de6bc2067d6
  | 6, 0, 15 => 0xd4007ddcd3e8827bd3ca8f6fd3401715d2e04dfdd2b65212d23889ebd1a51e2fd1256833d11892ced0f95577d06626b0d03db7cad02ede41d000bef7cfd29977cfba4a1ccfa9f353cfa8f22ecf93d6a0cf89ee0ccf6ae6fbcf171212cf16e621cf104267cec12179ce8e225cce6a62a9ce3e72c4ce09d9eccdef7705cdb5173bcd646e7dcd544d36cd4d4423cd34ca7ccd029b64ccd7abf8cc7cf22ecc636159cc43ba15cc3c097fcbfdef38cb9f62becb7a0fdfcb5c187fcb5b9707caf82cfdcad7f953caa044d6ca2c216cca2828fbca011952c9ea9cccc9ea613bc9e6e84dc955416bc92eff1fc91ee96ac8c3d232c8b74ff0c8a2587dc89d7b8fc89b3aa8
  | 6, 1, 0 => 0xe27a972be1d78511e1d1ec39e1c1513be17ef874e16fd115e164f719e12b8cdfe0fc529ee0b0c46fe0551cf8e017b384dfe459a6dfddf97bdf9bd708dee51458deda826fdeb9fbbcde7a6e86de3eef08de3480bcde29ad41dd889314dd580b4fdd10cae8dcf96d59dcf7b9f8dcc9e4eedcb029fddc5fc220dc240b61dbc78eb0dbbbbc27dba5c180db3264eddb2c04c2daba50fad96a2915d8fc9c9fd8ec7b58d8bdf00cd83420ded8326b5dd825bc9ed8078597d7fe104bd7fb8f7bd7eecd68d7c8ad1bd78489b0d76bb5dbd70860edd6d828a2d638eec1d5ca8787d59bfc3bd57d319dd51552b6d500d448d4f3c4e7d4e16939d4762169d454066cd43a869f
  | 6, 1, 1 => 0xef9917deef959e75ef8bcdfbef6b2279ef6847e7ef301078eeb6c0aeee668835ee12c54dee108515edff4ae2edf882ededf3b601edea070ced5e15c5ed2e695fed14e65eecde4c59ec9c2465ec9aa4e8ec6f887bec5ed828ec41d777ebf6128debed4b1aebb11d6beb9e1ad9eb1a9bc8eafa8b81ea9f9574ea7e1bbfea3b5d21e9d243d8e9c4d5cfe9bd95f2e9b624cde99a86a9e991f997e99083a7e9827d08e95e0499e918fde8e8d6a521e83f8ab9e8356cd5e82f92fee7b160ece6f17752e65f5618e6527f1ce64c55b1e6163fdce59a4bdce57b431fe54da7b3e542f83be4db98e8e4bc6908e458c67ce416f495e3963e6de34e74c9e34173f7e2d0e57e
  | 6, 1, 2 => 0xfad792e2fad3ffe0facfb439fac83e9afac5e212fac0f34cfa99b34efa9321d7fa8559f5fa5536affa0bebf0f9f5fb7ff9eddb67f9e348d9f9a8b337f9963cc4f943fd5ff93770f2f914bcf6f8a2bf0bf88ed30ef879b5d9f837603df7e9791bf7a72054f794c018f76ecf87f760f6a9f751fd83f705f1c8f6cf8829f6b5bc52f61649e1f6019973f5f4fc2af5ece40cf585ad9ef56a71faf528b1c9f524d273f4fbad49f4e0ba2bf421cbc3f414bef3f3c7c120f3756ca3f36d449cf3498f0ef30425ecf2ab5983f2a432dbf2a008caf2962ebaf27dee33f1dfc445f1deac57f1d10e6ff1b74c4bf1582cd2f0ffaaaef0d41a31f09f3fd3efb9afc6efa703a7
  | 6, 1, 3 => 0xffe602bdff4ea4d4ff49e5b7ff3a2dc7ff2ee50eff0d80a2ff0a572afeff5658fe80a4dbfe6faf54fe2c1ca4fdfbf995fdf4a2a0fdaefc54fd977f69fd93ab53fd76da79fd03f230fc7d7b9efc697111fc02cecffba0428cfb964055fb6d2ecffb6b201bfb4be3ec
  | 7, 0, 0 => 0x13ec0a3313c64d7e13b478a2134220d9131d3b5412766fe6122bc8a911f546a611c9fc59108cbea2106602d20f88aeee0f52f7e70edcd7070ed48efb0ecd7e060eccb7400e62c7b30de1f81f0dd0f89d0dbed9ef0db6ae630db3a33c0d359d660d31a8270c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0a5133e10a4a18090a18d2fd09d69a7109c8d28f093db6800801277907f8bba507852a5a07540f0806e4120e06d33f7406c8af810670b57b0626d89105a02dba0544cdf60499b2c1046cf47e0451cc9a043aed2d0402104d03a5f4b303490f6b0346c6ec0306fda902fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f0122554d00f26ece002f4827
  | 7, 0, 1 => 0x22d42c94225227cd2232fccd21f40ce021da3c20216845b4213fea01212bd53220c3fe2c20bd10b42039fdd7201138cd1f601c511ed943511eb180c41e1b1b781e08fcca1dbf2e791dad523a1d0c61251c91f0b51c7f660e1c567a591c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1b30b0d61b22957d1ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf19570811194d07b418bc18ae18b98c20189246be186b8f5c17c2485d17a485a01780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a147387c81444561114352eb4141f8fdd140ddc32
  | 7, 0, 2 => 0x375c328c3661bf2535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac4949335a9b0e33513a6032b9d01931c32ec331b30d7c317904b931701ec5315f0dca313507a630c2219f30b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f57be142f474c872f1086872ee5f83b2ee1b4002d6782ad2cfda1512cf45da32ceb381e2cc710002cbbaac62c9d909e2b5379482ad2a9b42aa950482aa4095a2a36041229f7564d292e66d928f2496d28dc699928a5bcb42880e0ed2870b3da280c081526c74c0626b60929257200952563fe19250869ae25029ba324f1d90e24c4815c24bad1af242a74e0241a19e723bebf212358f6eb22f2b390
  | 7, 0, 3 => 0x46f3f1d646e757da46d9577146cd9c504621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff64433319843e02b9843cfd02243a4bde94323f83b4303f2f442a809fe4298d5fc41ba41a0417604ab40fd5c89409f8ab4408d4406405648194027bccd400015073fe16c1f3fd89f2f3f1911403ef2c9303ecde4943eca17bc3e51fe3b3e22f7d83d99f5103d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c153f903c05e1c63bcc4b8e3bbd9fd83ba453603b9517d93b8c25f93b41294f3aefec363a9cdd1a3a4179283a3b4fbd3a36cad53a2919be395780d438f32a203889bf72386dc67538495668376a4f69
  | 7, 0, 4 => 0x560409b255fdc57d55e7a0d6559741d6555e780a54f23f9c54bb11625391b86c538ed0be537f76e65310cae852e2f8d752b23514526f455b52652dd55264f3015223ea5a51f4736e5169512f5164663951529dc450d632f750c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1d7d8f4f1c75a54eb1e7524e31041e4def43ed4d8180284d2f3c8a4d2885244cfebf194cd3f7294cae6cf64c8d80f44c8364a34c6505a34c50a0f34c1021324c034b734c02950f4b8b4c2a4b550f714b36c4a04b0d46544ae5bac349d837ae49c137dd49a1a3af493d4cfb48be36e948a30f4847f7376147e5621747c09368479295b9477294e6470ecdb2
  | 7, 0, 5 => 0x675a94b06724e6de6722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164f1090064bb1a686482b4d9644d15206438425e6430b85d63ff7f4763d8096f639e21dd62df652162aa156062a89ff762125aeb61b3740a61b0ce8d61356e3460c081b7608a602b603fd0126014a9d06013f4556001d5a75fecffb25faaa4325eec2d245ee65ec95e4f53365e4e7aea5e199a5c5df820a75db7a25f5d3edab75d017f515cfc81f05bcd8fcd5b8b47325b53dfd65b1760205ad310425ab5abb15a910ab55a24f22f5a0f56b159bf3e13595bb8d458bcfd2358871ddb5883ea5057c463485731eb8a571071d556c7b29456713ef9563d6c9d563a3637
  | 7, 0, 6 => 0x7e0ce9f17dd7bdf57dc3c7c37db0481d7c7dc63b7c3a52057b7c8fb07ac3e1087a98c0657a5ac63379ff8fe979fc07f6795af53878e4f5a278ba6f2e7858dcaa77cbd182776a85b4773a3b4c770282c076b0ffbe76abcfae768e6365764d3db575a33707748bed82739f2b397278be2071e3fb2171cfa26f71cce639711403f87111845170f150466f36b6b86f1f7e7a6ee55b736ee525036e4243826e13b8366d7b8cdc6d7263e76d5d4dc16cb455396c96dad26c33a3606bf88c416bee9c076bbf6b7e6afb3f026ad542766a75398c6a498d1169da458569904ec96986998d69415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f
  | 7, 0, 7 => 0x91ffdd0791869cbe911bcb6190dec3a290c0e84590943691902d5b0c8ff96af68f8b65ae8f0950aa8ed4acb68e6a85208d8425078cac4f718c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d8a713de3895dd9a188c8f860889ee77a8863d05b87b4a88f878389bf87263362868acfaf861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777855ede98852f6aa28507f4ca84fccbd184d2c17584613cd484135e9584013fe783f3378c83b31a7d83490ab0833fcf36831991368302b3d682843189824f20f6824ebd7681f06d128130b34b8128f3f380b18522809d616c8077f719805053ab804dee4d7f2d59fd7f087fb5
  | 7, 0, 8 => 0xa37ea8d1a32c9765a312e913a304b735a258df4ea1f4e361a10a5eb9a0e18795a0c6aa12a07a6a93a039bc45a022680c9e60f45a9deb9d439de491ff9dd97e959cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699d4553f99c2b8b89972845b9941b91698fd6fd798e90a55988b180e98440b229839f57d97e410729794217297941ecf976de83c96f519d9967edfc8966e67f095feb81b956af0e495546bd09549597394ffe11f94ea215094e23c7194dbd1b494acc95294ab5faf9492ddb2943d5a679437159c93ffe5d593d86ffd935864a69353153f92a935379244de8392427637
  | 7, 0, 9 => 0xb4659c05b413c523b40748eeb401a675b34b2de9b275c1e6b24f2404b19e29acb1838f47b158ad0fb14a7c74b1295a81b0bd8805b0b62913b0b06ff8b084e60eb03b1c5fb0316723b0049811afe37ca7af99e6ccaf359018af0a244eaeaf7316ae96a897ae08364cadf62d26adf473f8ad7136f2acd99b96ac584a90abd3209dabb1a6e8aba7945fab7128a0aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8d53ae9a8aceb64a888922ba86f1acca86c13e6a837e8f9a7de7870a77db8c7a6ea9da8a6bea662a64e8b36a5ef21d7a5dd0329a5cfa42ba5c07eeda5937c4ea54349f0a5312b42a42a80b8a4234630a3dc3944a3bebdf8a3ac4ce7
  | 7, 0, 10 => 0xc68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c55b362bc4da6697c4cca2acc43bc065c3827a75c3753fb4c3101f35c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0cf08e9c0a94172c09467eac08ae272c088584ac060a091c02871dec026c9e4bfb0bb14bf75efa6bef995f1bed51344bebd2cbbbead66f1be769f18be620e8cbdbc8780bd15572dbc1d1430bc0e880fbbfbc9c3bb70a784bb6e9c90bb5f66ffbb25780fbaf2a1aebab4727aba47a138ba2b822dba11faf3b9653685b8db3bf4b8b93da7b7f96484b7aa7e56b7794bf6b749d50ab6e02c80b6498d71b60aa1c8b5e0fc76b5c668b8b5111350b4f2b450b4ed1118b49043bc
  | 7, 0, 11 => 0xd8fc9c9fd8ec7b58d80e38fad7fdd228d7fb8f7bd7c3a15ed7b2eb4bd71460e3d6a4388cd64ef1c4d6363344d5f72ec6d4b5a9d7d43a869fd4007ddcd35f5289d358ca24d2c7c583d2b37aa2d271ba71d24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73d03a22d3cff609b7cf46f35bcedaf033cea8ef3bce8e225cce16f6e3cdef810bcdef7705cdc8ba32cd52d7cdcc3c097fcbfdef38cbbcb7cecb78c448cb3cc489caf82cfdcad7f953caccec61ca94fea2ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8edb51ec8e27018c8a2587dc87c4895c8357a45c82a4e78c7fd6c08c7abb727c77e7691c708d5a6
  | 7, 0, 12 => 0xeaa4b7c1ea7e1bbfea5d0618e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8f3ed30e8dba282e8a202a5e7baf5ffe78c552be7311744e72b167be703cb5fe6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e4386609e3963e6de3412cc1e27a972be2760958e1f09bdde1edd638e1df1b87e183f5d5e173acfee010dfbadfb8f64bdf9a4d5adf35f6a6df1c1212df1b03fdde7c5035de53bb01ddc8da88ddb2f137ddaadc85dd44ebefdd09d483dcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db4ac3addb3264eddb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da5e734eda5a94e6da067d68d99d6794d982c8fbd916e5cf
  | 7, 0, 13 => 0xfddfc652fda9c5a0fd76da79fd533e5bfd1304b1fcd4c3e5fc4e4806fbadfa39fba0a51cfb6d2ecffb34fe8ffac83e9afab21684faa3a2ccfa359d84f9a8b337f9554771f92dd199f8f9194ef8ec2452f8a2bf0bf8037aa5f75ba0adf61649e1f56a71faf542c7dcf528b1c9f46969daf3caa704f3c7c120f3498f0ef303c3f4f2feec90f29bf981f1dccc71f071128bf05ab396f0457ffeefb5a3deef6634edef2e9b0feee8ad45eeca28f2ee9b0dd6ee82c328ee18b783ee12c54dedbd194fedacebaced95a377ed6973f8ece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0b
  | 7, 0, 14 => 0xffb3f673ff33d146ff123350ff0a3806fee73185fee14d72febb539efe971ab2fe64aba8fe073c2afdf4a2a0
  | 8, 0, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd1826e42438269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0, 0 => 0x69904ec9
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000333300000f0fffffffff00000f0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffffaaaa00000000ffff000000000000fff0fff000000000ffccffcc00000000ffaaffaa00000000ff00ff0000000000fafafafa00000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa00000000aa00aa0000000000777777770000000055555555000000003f3f3f3f0000000033ff33ff000000003333ffff000000003333333300000000330033000000000022222222000000000f0fffff000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff000000fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa0055ffff0055ffff00550055ffffffff005500550055005500330033ffffffff00330033333333330033003300330033000f000fffffffff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff0000ffff0000ffff0000aaaa0000ffff000000000000ffaa0000ffaa0000ff000000ff000000fafa0000fafa0000f0f00000f0f00000eeee0000eeee0000cccc0000cccc0000aaaa0000aaaa00005555ffffffff000055550000555500003f3f00003f3f000033ff000033ff
  | 0, 2 => 0x11111111ffffffff111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a05ff05ff05ff05ff0505ffff0505ffff05050505ffffffff0505050505050505030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00000000
  | 0, 3 => 0x5500550055005500505050505050505044444444444444443f3f3f3f3f3f3f3f3f3f3f3f000000003f3f00003f3f00003c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33ff33ff0000000033ff000033ff000033cc33cc33cc33cc33773377337733773333ffff3333ffff3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc33333333333333333333333300000000333300003333000033223322332233223300330033003300330033000000000032323232323232323030303030303030222222222222222222222222000000001f1f1f1f1f1f1f1f11ff11ff33ff33ff11ff11ff11ff11ff1111ffff1111ffff
  | 0, 4 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988888888ffffffff88888888aaaaaaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777777777770000000066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ffffffffff55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa555555557777777755555555555555555555555500000000555500005555000055005500ff00ff00
  | 0, 5 => 0xaaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a000000000aaaa8888aaaa8888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000ffff0000aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa000000000aa88aa88aa88aa88aa88aa8888888888aa88aa8800000000aa55aa55aa55aa55aa00aa00aa00aa00aa00aa0088008800aa00aa0000000000
  | 0, 6 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c888c888c888c888c3c3c3c3c3c3c3c3c0c0ffffc0c0ffffc0c0c0c0ffffffffc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb00000000bbbb0000bbbb0000afafafafafafafafafafafaf00000000afaf0000afaf0000aaffaaffaaffaaffaaffaaff00ff00ffaaffaaff00000000aaff0000aaff0000aaaaffffaaaaffffaaaaffff00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa8a88888aaaaaaaaa0a0a0a0
  | 0, 7 => 0xccffccffccffccffccddccddccddccddccccffffccccffffccccccccffffffffccccccccffccffcccccccccceeeeeeeecccccccccccccccccccccccccccc0000cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000ffffffffcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00ffffcc00ffffcc00cc00ffffffffcc00cc00ff00ff00
  | 0, 8 => 0xeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaa00000000eeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceecceecc00000000eeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaa00000000eeaacc00eeaacc00eeaa0000eeaa0000ee00ee00ee00ee00ee00ee00cc00cc00ee00ee0000000000ececececececececececccccececcccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaea00000000eaeac0c0eaeac0c0eaea0000eaea0000eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0ddddddddffffffffddddddddddddddddcfcfcfcfcfcfcfcfcdcdcdcdcdcdcdcdccffccffffffffff
  | 0, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0e0a0e0a0f00ff00ff00ff00ff000f000f000f000f000f000c000c000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccc
  | 0, 10 => 0xfafafafaf0f0f0f0fafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f000000000fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaa00000000fafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf000000000faaafaaafaaafaaafaaafaaa00000000faaa0000faaa0000fa00fa00fa00fa00fa00fa00c800c800fa00fa0000000000f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f300000000f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0
  | 0, 11 => 0xff00ff0000000000ff00fc00ff00fc00ff00fc00cc00cc00ff00fa00ff00fa00ff00f000ff00f000ff00f00000000000ff00ee00ff00ee00ff00ee00cc00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa0000000000ff0000ffff0000ffff000000ff000000ff000000cc000000ff00000000000000fefefefefefefefefefefefeccccccccfefefefe00000000fefe0000fefe0000fe00fe00fe00fe00fe00fe00cc00cc00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafa
  | 0, 12 => 0xff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555ff55ff5500000000ff33ff33ff33ff33ff33ff3300000000ff11ff11ff11ff11ff0fff0fff0fff0fff0fff0f00000000ff05ff05ff05ff05ff00ffffff00ffffff00ffff00000000ff00ff00ffffffffff00ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fc00cc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00dd00dd00ff00ff00cc00cc00ff00ff00cc000000ff00ff00c800c800ff00ff00c000c000ff00ff00aa00aa00ff00ff0088008800ff00ff0055005500ff00ff0000ff00ff
  | 0, 13 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00cccc0000ffccff0000000000ffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0ffc0ffc000000000ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff0000000000ffaaaaaaffaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffaa0000eeaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa000000000ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff8888888888ff88ff8800000000ff88ff00ff88ff00
  | 0, 14 => 0xffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffcfffc00000000fffc0000fffc0000fffafffafffafffafffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff0ff00fff0ff00fff0ff00f0f00000fff0ff0000000000fff0f0f0fff0f0f0fff0f0f000000000fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeffee00000000ffee0000ffee0000
  | 0, 15 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa0000000000ffffa0a0ffffa0a0ffffa0a000000000ffff8888ffff8888ffff8800ffff8800ffff8080ffff8080ffff5555ffff5555ffff5555ffff0000ffff5500ffff5500ffff5050ffff5050ffff4444ffff4444ffff3333ffff3333ffff333300000000ffff1111ffff1111ffff0f0fffff0f0fffff0505ffff0505ffff00ffffff00ffffff0055ffff0055ffff0000ffffffffffff0000ffff5555ffff0000ffff0000ffff0000ffaa0000
  | 1, 0 => 0xffffffcc00000000ffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffffcc00ffffff00ffff0000ffffff00ff00ff00ffffff00cccccc00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffcfc00000000fffffafafffffafafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f000000000fffff000fffff000fffff000ffffc000fffff000ffff0000fffff00000000000ffffeeeeffffeeeeffffeeeeccccccccffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffccc0ffffccc0ffffcc00ffffcc00
  | 1, 1 => 0xffffffff88880000ffffffff88008800ffffffff80808080ffffffff55ff55ffffffffff55555555ffffffff55550000ffffffff55005500ffffffff50505050ffffffff44444444ffffffff33333333ffffffff11111111ffffffff0f0f0f0fffffffff0c0c0c0cffffffff05050505ffffffff00ff00ffffffffff00ff0000ffffffff00f000f0ffffffff00cc00ccffffffff00aa00aaffffffff00550055ffffffff00330033ffffffff000f000fffffffff0000ffffffffffff0000ccccffffffff00005555ffffffff00000f0fffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcccccccccc
  | 1, 2 => 0xffffffffff000000fffffffffcfcfcfcfffffffffcfcccccfffffffffcfc0000fffffffffafafafafffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffddddddddffffffffccffccffffffffffccccccccffffffffcccccc00ffffffffccccc0c0ffffffffcccc8888ffffffffcccc0000ffffffffccc0ccc0ffffffffcc88cc88ffffffffcc00cc00ffffffffcc000000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888
  | 1, 3 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce70000f260000f83fffffff0003e0e0000e1c00007ffffffff00001fe00001fc0000007ffffff0000001ffffe000000007fffc780000001fffe27c0000007ffc0000000001ff8ffe00000007fd3fe70000001fc3fe7c0000007f03f8000000019fbf3fc00000060e3c7800000007f7effc00000018d036700000001c3e27c00000007038800000001fffffe000000078f07600000001fcffe7c00000067ffcff00000019cbfffc000000672fc9800000019c0f200000000070f89800000007c7fffc0000001f1c387000000003f01fc0000000003fff
  | 0, 1 => 0x7f000003f00001dc07f80ec07f07001f003801e01bc07f80dc07f068018e034019c01c01f870f89f007007e003007c1e3fff80f3fff0780181ffffffc1e006000f00600170071ffffffc05c01c672fc98017007000b006003c003fffffff00f000e007001c003ffffffffff000fffffff0000003ffff8f3fff000fffe000fffc003fff800389f000fffe0000000003f9f8003f9f000fe00000fe000033ff8003cff000c1f0000f1e0000fff8003bff000318e0000d9c00039f800389f000f181ffffffc003c600000760000fe7e000fe7c0033ff8003cff
  | 0, 2 => 0xc90c001fffffff243000672fc98c90c0018081000ffcfff9ffc3ff3f03ff07f80fe0ffcfe39ffc3e738ffffe7c7fffce3ffff800000038fc1f07c7f1e0e3cf83fffffff38f3e0f838f1e0e3cf839f1c38738f3e0e0000000e3c0001f1c0003873e0e7c30e1ce00f801f0038030f3e0e7c70e1cc20c0398103070070e0e1c3021cffcc7f98fc37f388fffe604fffce20c007ffffff38830006040c0021c380070c08007ffffe03ffffc1fff8000fff8007f01ffffffffc1fc07fff03f8007f01ff9fff3fc1fc07f80fc07f07f01fe034019c1fc07f8000000
  | 0, 3 => 0xf80f001e001c031c306060e046036831806340d83e7ff9fff3ff9ff9ffe7e0000003e7c0007f3c000f18f07fe0cfc7fe7ff9c7f3ff98cffcfff9fff3ff3ff3ff8000000cff00019ff00033a33e3e7d3ce7cffcff19fff3e325ffffe72ffffc97fffe000000325cc63e72c367c97ce71fffffff25f39c18d0367c97ce719cbf26325f39c0000000c9700019cb000321f39c670fc98c80ce019c0f2032033800000000c17ce719cbf26304301c6023c180070e701c3e26001c39c0000000f9ffe0ffcf1e1f3ff07fe7ffcffcffc1ff83f11ff243fffe023fff
  | 0, 4 => 0x1c0000000001f800381f3883070604ec6000001c00038180000070000000000000000000000000000000e003243003e020407000000fffffffc000003870f89f000000e000001c000003800000000000000000000000000000000000000000000003fffffc7fffff8ffffff00000000dbcffc1fdfbf8fffff8ffff1f9f1df3e3e7ec4e7ffff1ffffffffffffc7ff8fc77ff87f07fe031c7ffe3ffff8f3fffff80e7fe3ce27ffe3c607ffffffff8f1801c3e27ffe3c607fffff8ff8f181e3c1d83fe3c600000000ff80001e3c0003e03c007f03f80
  | 0, 5 => 0x70e7e000000001c39f80000070070e7e000000001c39f80000000070e7e000000001c39ff8f07600070e7e003007c01c39f80000000070e701c3e26001c383870f8870070e001c3e20001c3800000000007007e1c3e07c01c01c070f8180070070000000001c003870c00700700001c3000001c000070c000007f1801c31d8001c0007ffc00000700001c3000001c00000000000000e7e1c0e27c00039c07038980000e70000000000038387038870000e0e000001c00038380000000780f801fce38000038007038800000e0000000000003800000000
  | 0, 6 => 0x30030006000c00c00c0000000003000000600000018006380c0067000000e000001c39c3e007cc0e0060fffe030fffc1800607ffffff060018003001801800600000000060000003000000000000000000c97ce7f9cbf27f25f39f8000000c9700019cb0000e3cf9f9f1fb9f38f3e7e0000000e3c0001f1c00007f0ffe1ffe3fc1fc3ff80fc07f07f0ffe00000001fc00007fc000007fffe1c3fffc01ffff80000000070e7fffffffc01c39f870f89f0070e7e1c3001c01c39f870c0000070e7e1c0e20001c39f800381f0070e7e000001c01c39f8003818
  | 0, 7 => 0x37f31fe63f0dfcde0c6398f0367368fffe634fffcda0c63fffffff368318fff4ff9cda0c639fdfbff368318e6340d9cda0c6398d0000368318e6000c1cda0c639800300368318e030019cda0c6380c0060368318e000001cda0c63e72fc98368318e0000000da0c6018d0360368300e6340c1cda0c0018d0300368018e634019cda006018d0060368000e634001cda339c18d3c983680001ffffffcda000018d000036800000000000d80c6398c036736031806300d80c00c039800307317307060b0c60c03fff9803fff3003001ffffffcc00c007f03f80
  | 0, 8 => 0x36f0e7e7f7e27cdbc39f98d000036f0e7e0000000dbc0001fdc00036f00001c30000da0fe39fd3be73683f8e6340d9cda0fe380000003073e7e7c3ee7cc1cf9f98003003073e7e0000000c1cc001f0c30030700007c30000c00f801f03b803003e006000c00c00f80000000036831fe634edfcda0c6398d03670670ffe1f3e3fc19c3ff80c00600670ffe000000019c06007cc06006700001f3000001c39f870f89f0000e001c0e20018007c00c38780000070000e063fe3c63fffffffff8f18fe3c1d9cfbcfe39fdc3e73e8318e6340d9cdfcc7ffffffff
  | 0, 9 => 0xc70c1f183800031c307c6003c18c70c1f1800f0031c307c00c3878c70c1f003001831c307c0003818c70c1f07c70e1f1c307c0000000c70c181838f1831c301c60e3c18c70c001838f0031c007c60e3878c70018183801831c001c60e3818c703e0f8380e1f1c00007ffffffc70000183800031c00000000000c60c1f1830f1e318306060c3c60c00c071800f06300301c0003818c0fc00f807f01f0030006003c00c00c00000000030030000000000c0000018000000dbcfff9fdfbff36f3ffe6340d9cdbcfff870f89f36f3ffe0000000dbcc639fdc367
  | 0, 10 => 0xc77cfff838f1e31df3ff80c0067c77cffe1c3e27f1df3ff8000000c77c1f19fbf1e31df07c0000000c770e7f9fbe27f1dc39fe0e0000c770e7e00000031dc00067ec000c7700001c300031c33fc67e3cf8c70cff0000000301f39fe70fc9fc07ce7e000000301c000670c000c00ce019c0f2030033800000000c00ce0000000031c307fe0e3c7fc70c1f1838f1e31c307c60e3c78ff8f1f1e3cfde33df3fc67efcf8cf7cff000000033c307c60e3c78c7fc1ff83ff1ff1e307c60f3c78c70ffff838ffff1c307c7ffffffc70c1f1838f1e31c307c60e0060
  | 0, 11 => 0xf80fe000000003e03c007f03f00f80f0006000c03e033807f03c80f80c001fc0f003e030000000000f803e01fc0ee03e00f801800300f803001fc00c03e003807f03880f800e000000003e0007fff0007ff800001fc00003e000001800000f8000000000003dfffffffffffff7ffffe6340d9fdfffff8000000f7f0001fff0003c03f807f03f80f00fe006000c03de3c7ff8f3f7ff78f1ff838f1e3de3c7f98d0367f78f1fe0000003de307c78f3c78f78318fe3c0d9fde000078f0000f70f1f1e38fde3da3c63f8d3f67f00f001e00fc031df3ffe7efcff
  | 0, 12 => 0xf80fe01fc0fe03fe3fe07ff3fe0ff8ff81e3c1d83fe3fe00000000f97fe71fcbfe63e5ff9c0000000f90fe01fc8fe03e3ff83ff1ff87f8ffe0e0000003e23f807f13f80f80fffffc0ffffe03fff8000000f80fe01fffffffe03f807f2ff98f80fe01fc0fe03e03f807f00300f80fe01fc00003e03f807803f00f80fe01e000c03e03f806703c80f80fe01800f003e03f806000000f80fe007c0ee03e03f807800700f80fe006000c03e03f801800000f80fe000000003e03f800000000f80fe001c0e203e03f800000000f80fe01e001c03e03f8000fc07f
  | 0, 13 => 0xfe8ff8fff4ff9ffa3fe3ff03f80fe8ff8e6340d9ffa3fe38000000fe8fe01ff4fe03fa3f8018d0000fe8fe000000003fa0c63ffd0367fe80001ff40003f83fe07fc3fe0fe0ff800300183f83fe00000000f87fe7ffc3fe7fe1ff9fff03f80f87fe7e7c3ee7fe1ff9f9800307f87fe7e1c3e27fe1ff9f8000000f87fe01fc3fe03e1ff800000000f870e7ffc3e27fe1c39f8000000f870001fc30003e1c0001f0c000f8700001c30003e03f9c7f03f98f80fe700000003e03f807f03f80f80fe0ffc0fe1fe03f838000007f80fe0e0000003e03f807f03f80
  | 0, 14 => 0xfff0001fc00003ffc00078f0000fff00019fb0003ffc00060e0000fff00007f70003ffc00018d0000fff00001c30003ffc0000003ffffff00000000003fe3ffffff3fffff8fffe6340d9ffe3fff8000000ff80001ffc0003fdffffffeffffff7fffe0000003fdc0007fec000ff0fff1ff8ffe3fc3ffc7f03f80ff0fff1e38fde3fc3ffc60e3c78ff0fff06300d83fc3ffc0000000ff0fe01ff8fe03fc3f8060e0000ff0fe000000003fc307c7fe3c78ff0c1f00000003fc00007fe0000fefffffff7fffffbffff98d0367feffffe0000003fbc0007fdc000
  | 0, 15 => 0xfff3001fff0003ffc0607ffc060fff0181fff0003ffc0007ffc000fff0e7ffffe27fffc39ffffc000fff0e7e634001fffc39f870f89ffff0e7e0000003ffc3807fff880fff0e000000003ffc01c7fff818fff00700000003ffc003fffc007fff0001fff0003ffc0007ffc000ffff181fff1d83fffc607ffc000ffff001fff1c03fff0607ffc460fff3181fff0d83fff39c7fffc98fffce700000003fff0007ffc400fff3e0ffff0e1fffcc007ffc300fff01fffff01ffffc0607ffc060fff0001fffffffffc0007ffc760fff0001fff0003ffc0007f0c000
  | 1, 0 => 0xfffff8e0000003ffff9ffffff9fffffe7e0000003ffff807ffff80ffffe01fff0c03ffff807ffc000ffffe01fc0fe03ffff8018d0300ffffe000000003fffc7ffffff7fffff1fe6340d9ffffc7f8000000fffcfffffff3fffff3ff8000000fffc1f1ffff1e3fff07c7ffc000fffc1f1838f1e3fff07c18d0060fffc1f00000003fff0007fffc00fffc001fff0003fff0007ffc000fffc0000000003ffcfffffffbfffff3ffe6340d9fffcfff8000000fff318ffff0d9fffcc63fffc000fff318e6340d9fffcc638000000fff3181fff0d83ffcc007ffc300
  | 1, 1 => 0xffffffe0000003ffffff8000000ffffffe0000003fffffff8fc77ffffffffe3c1d83fffffff8f0000fffffffe001c03ffffffe0e0460ffffffe6340d83ffffffe72fc98fffffff8081003ffffff9f1c387ffffffe6040c1fffffff9810300ffffffe03f01ffffffff80fc000ffffffe03801e3ffffff80d0067ffffffe003007fffffff80f0060ffffffe00b0063ffffff801c007ffffffe000ffffffffff8000367ffffffe0001d83ffffff8000387ffffffe00001ffffffff8000000ffffff1fffffe3fffffc0000000fffff8ffffff9fffffe398d0367
  | 1, 2 => 0xffffffffc00003fffffff8f3f7ffffffffe3c0d9ffffffff8f0000fffffff9fbf3ffffffffe0e3c78fffffff8380183ffffffe0e0000fffffff800f003ffffffe000000ffffffe7f7effffffffff8f0767ffffffe63f0dffffffff98d0367ffffffe6340c03ffffff98d0060ffffffe634001fffffff98d0000ffffffe6300d83ffffff9800307ffffffe6000c03ffffff9800000ffffffe030019fffffff80c0060ffffffe0300003ffffff8000000ffffffe1c3e27fffffff870c000ffffffe1c0e203ffffff8003818ffffffe0000003ffffff8000007
  | 1, 3 => 0x3fffffffffff80fffffffffff1e3fffffffffc367ffffffffffe27ffffffffffc000fffffffff8ffe3ffffffffd3fe7ffffffffc3fe7fffffffff03f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x442000080000004817bfdfff00012040000608000024fbfdfff000009200000a40000007bfdfff0000001eff7f580000007bfde7d0000001eff66fc0000007bfd0140000001efa7fec0000007bd5fef0000001eff7ffc0000007b81fc20000001eff7ffc00000072e9e790000001eff7ffc00000059d4fef0000000adf66fc0000002b019820000001caa594000000050806400000000acf4658000000227d03d000000088a7fec000000222901000000008804000000000222901000000002453fbc0000000914186000000001f00f40000000000feb
  | 0, 1 => 0x3b004801f00500ec036807c03d03200d201a00e40ec036807c03d029009a01500b40ec036ab7d9bf03b00da01f00f4003ded8002feb0000001eff7ffc00000000000000120041eff7ffc0480102229010012004000a00400240027bfdfff00900080050010003dedfbfffff000f7b7effc050003dedd082feb000f7b6000bfac003ded80029ab000f7b60008000003ded8002feb000f724000bf08003ded8002feb000e5b2000b9a4003ded8002feb000b3960003fac0015ad80029ab000a101eff7ffc00284000006400005624000860800112c8002029
  | 0, 2 => 0x1eff7ffc0000002229010000000000000006fc6b78d7c1bf1b61ad635a06ec6346830d1418618dffbe345bfbc637fef840200018dedba345b9b46346837ffdfff18d1a0ddba79e46346830d1418618d1a0c10000006342020d1400418d1a0c34506186106810d0018218d1a0c3450618424483091418618d1a0c34506180ec036807c03d000f7b6000bfac0000007bfdfff00000000000000210200040000003bf7fe01fbffc0efddb007efd603b00dbeff7ffc0ec036fb81fc203b00da89f40f40ec036807c03d03b00da01500b40ec0368000000
  | 0, 3 => 0xa40a10142019029028405080640a40a101420190167d79b2f3f19659f5e6c100800167c2122f3d01451b566cacfc659259318262b0104bf4cfa99fc0f52fd33e84020004bf084899f40512b532ea65702d4964c6098ac04125bffda62bffb496fff6100800125aef5a629ffb4964c61ffffffd2593185dd6fef4964c6098ac0412593180402000496084098a4041259318262b0104844c20980c00121130804020004964c6098ac041049118222b0104964c6098ac041259318040200018d1a0c34506180ec036a27d03d03b00da01f00f4003ded8002feb
  | 0, 4 => 0x5840800bc040014ed5bfab7f9bf43244f289ae0e50c913ca26b83943244f200080010c801022690104004420880e0004a44a789549af129129feff7ffc4a44a7ab7d9bf129129e25526bc4a44a78000000129000825500104004810900982020009201020a7b5bb5876ab650ed6ed601008003b5bb5876ab650bcdbb0d7651f1af36ec35d947c6a7ba1dbeff7ffe9ee876d0fc67da7ba1db43f19f6903dedd082feba4056b7420a6ae9028407bfdfffa40a100adf66fe90284072a9650a40a10142019029028400000000a40000142000029028407b81fc2
  | 0, 5 => 0x5bf5efe99ac0416fd7bf8d569af5bf5efe35580116fd7bf8d029825bf5efe110a0a56fd7bfd4826405bf5efe11f80f56fd7bf84020005bf5efebdfe6fd6fd7bfaf7f9bf5bf5e6cbdfe6596fd79b04020005bf5efebdfe6fd6fd33eaf7f83d5bf4cfa10080016fc6b7af7d9bf5bf1a4cbdf66596fc236af7d83d5bfa948bdf59516fc2127ffd0145bf0848bdf40516fc21204000005bf5efebdfe6fd6d97bdaf6b9bb5b65ef610080016b57afaf579af5ad5ebe355a6bd6b57af84020005845e24bc0e6096117892f039825845e24340a6096117890402000
  | 0, 6 => 0xb40b3056603f0ad02cc10000000b4000016600002da6ce7d9d4fefb69b39f6753fbeb92a64d4c0e69a60f7b7430bfae982864fbfdfffa60a19343039a69828648000000a60000143000029028405080e405bf5efebdfe6fd6fd7bf84020005bf0848bdf40516fd7bfaf7f9bf5bf5efe10080016fc2122f7d0145bf5efebdfe6fd6fd7bf847e03d5bf5efe10080016fc2122f7d0145bffffebdffffd6fffff84020005bf5effffffffd6fd7bfaf7f9bf5bf5efebdfe6fd6fd7bfaf7f0145bf5efebc0e6096fd7bfaf7f9bf5bf5efebdfe6fd6fd7bfa66b839
  | 0, 7 => 0xb7bb3df67f3ffeda6ce7d9d4fefb69f7bf675bfbeda6ce7fbfdfffb69b39fef57fbeda6ce7fbfdfffb69b39f6753fbeda6ce7d9d4004b69b39f6753fbeda6ce7d980fc2b69b39f6753fbeda6ce7d0c0e69b69b39e25526beda6ce7a229010b69b39e0000002da6ce7d9d4fefb69b39f6753fbeda6cc359d4fc6b69b39f6753fbeda6866d9d4e6db69129f67526beda510a59d6004b690009eff7ffeda400259d4004b6900080000002da6ce7d9d4fefb60b3976703faeda6ce7d9d4fefb52b34566a3f4ad03dedd982febb40b305eff7ffed02cc17b81fc2
  | 0, 8 => 0xfff5efffffe6ffffd7bfddd6004fff5efe1008003ffc2127ffd014fff0848bdf4053fb7fefffd7feffedffbf775bfbffb7fef8402000ffffffffffffffffffffdd82fc2ffffffe1008003ffeed37ffdfd6fff0849fff4053f13fc97f83fc2fc4ff25760bf0bf13fc90402000f7bf7ffeffffffdeecf7fbfdfffffffffffffffffffffffd4c2e69ffffffe1008003ffea76fffde7dfff0849fff4053ffffffffffffffc4ff25fe0ff0b9cb97cf2ebe79e72e5f3cbaf9e6da6ce7fbfdfffb69b39f6753fbefb6ee7ddd4fefb69b39f6753fbedeecf7fbfdfff
  | 0, 9 => 0xe72e5f3cbac0439cb97cf2ebe79e72e5f3ca0f9039cb97cf2ebe79e72e5f3430b9a79cb97ca26b839e72e5f2245861b9cb97c8002000e72e5f3cbaf9e79cb97cf2ebe79e72e561cbaf9439cb97cf2ebe79e72a1d3cba79e79c913cf2eb839e721245cba464b9c80107bfdfffe720041cba40439c80100000000e72e5f3cbaf9e798396cf2c3e69e72e5f3cbaf9e79cb97cf2ebe79e49e529ca5f9139039487283e40e40e521420b9039039480002000e400001ca04003ffffffffffffffffffff775bfbfffffffaf7f9bfffffffe1008003ffeef7fffdfff
  | 0, 10 => 0xfffffffdbaf9e7ffffffddd6fefffffffebdfe6ffffffff8402000fffedfbffff9f7fffb7e8402000fff5efffffe6ffffd7bff6eb010fff5efe1008003ffc2127ffd014fff0848bdf4053fdbffdffebffbff6fff61008003fffffffffffffffffffe1008003ffc2127ffd014fc4ff25fe0ff0bf13fc95d82fc2fc4ff241008003defdfffbffffff7be5fbefff9f7dcbdfdfbebffbe72e5f3cbaf9e7bdbb7cf6ebe79ef6edf210080039cb97cf2ebe79e7be5fbcbff9f79cb97cf2ebe79e72f7f7cbaffef9cb97cfbfffffe72e5f3cbaf9e79cb97cf2ebe79
  | 0, 11 => 0xfc4ff241008003f13fc97f83fc2fc4ff25760bf0bf13fc97f83fc2fc4ed21fe0f903f13b480402000fc4ff25fe0ff0bf13fc95d82fc2fc4bb05fe07f0bf117897f83982fc45e241008003f10224ff81029fc40801fe04003f102005d80000fc408001000003ffffffffffffffffffff775bfbfffffff8402000fff0849fff4053f13fc97f83fc2fc4ff25760bf0bdefdfffbffffff7bf7ffcbaf9e7defdffd9d6feff7bf7fe0008003def97efbffe7df7bb3dfeff7fffdec0127bfd014f72f7f7efaffefda7deffbd7feff40f725ee0ff0bfffffffffffff
  | 0, 12 => 0xfe4ffb7ff0ffaff13fc97f83fc2fc4ff255209903f13fc90402000fd6ff65feaff4bf5bfd90402000fc4ff25fe0ff0bf37fcb7f97fc6fcdff2c1008003f13fc97f83fc2fc4ffb7fe0ffaff13fed8402000fc4ff25ffffffff13fc97fabfd2fc4ff25fe0ff0bf13fc97f83fc2fc4ff25fe0c003f13fc97f83fc2fc4ff25fe0ff0bf13fc97f83fc2fc4ff25da0f903f13fc97683000fc4ff25fe0ff0bf13fc95d82fc2fc4ff25760bf0bf13fc95d82000fc4ff25760bf0bf13fc95482e40fc4ff24bc0e60bf13fc90d02982fc4ff255209903f13fc9047e03d
  | 0, 13 => 0xfedffbfff5ffbffb7fefff83fc2fedffbf775bfbffb7fef8402000fedff2dff5ff1bfb7fcb5dd6004fedff2c1008003fb6ee7ffd5feffed0809ff54013f93fedffc3febfe4ffb7530b9a7f93fed8402000ffffffffffffffffffffff83fc2ffffffffffffffffffffddd6fefffffffebdfe6ffffffff8402000fffff6dfffff5bffffdb0402000fff5efffffe6ffffd7bf8402000fff0849fff4053ffc2127ffd014fff0848bdf4053fdbffdffebffbff6fff61008003fdbfd97febfd2fedffbfff5ffbffb7fef8d569affedffbe1008003fb7fcb7fd7fc6
  | 0, 14 => 0xfff0849fe04003ffc2127ffd014fff0849fff4053ffc21276e9010fff0849fff4053ffc2125dd4004fff0848bdf4053ffc2120400febfff08481000003ffffffffffffffffffff775bfbfffffff8402000fff0849fff4053fffffffffffffffffffe1008003ffc2127ffd014ff6fff7ffaffeffdbffdff83fc2ff6fff7ffaffeffdbffdf6ebe79ff6fff7770bfaffdbffd8402000ff6ff65ffaff4bfdbfd976eb010ff6ff641008003fdbb7cffebe79ff6edf21008003fd82107fe9010ffffffffffffffffffffddd6fefffffffe1008003ffc2127ffd014
  | 0, 15 => 0xfffbb4dfff4053ffea76fffde7dfffa9dbfff4053ffea527ffde54fff5efffffe6ffffd7bfffff014fff5eff775a6bfffd7bfaf7f9bffff5efe1008003ffd79b7fff996fff5e6c1008003ffd33effff83dfff4cfa1008003ffc6b7fffd9bffff1a4dfff665bffc236fffd83dfffa949fff5953ffea527ffd014fffa949fff5953ffea527ffd654fffa949fff5953ffd31a7fff014fff4c681008003ffc2127ffd014fff1a4dfff465bffc2127ffd014fff08dbfff40f7ffc2127ffd014fff0849fff7fffffc2127ffd654fff0849fff4053ffc2127ffd014
  | 1, 0 => 0xffffffe1008003fffffffffffffffffffe1008003ffffdb7ffffd6fffff6dfffff5bffffdb7fff014fffff6dfe0ff0bffffdb5dd6fc6fffff6c1008003ffffffffffffffffffff775bfbfffffff8402000ffffffffffffffffffff8402000fffedfbffff9f7fffb7effff014fffedfbdbaf9e7fffb7eddd6e6dfffedfa1008003fffb5a7fffe54fffed69ffff953fffb5a7fff014fffed681008003ffffffffffffffffffff775bfbfffffff8402000fffbbdffff7fffffeef7fffd014fffbbdf7753fbfffeef78400000fffbbdffff7fffffeed37ffdfd6
  | 1, 1 => 0xffffffe3558013ffffff8d02982ffffffe110a0a7ffffffd4fe67dfffffff5209903ffffffd482000fffffff5209903ffffffd482640fffffff5209903ffffffa62b010ffffffe1008003ffffff8d16186ffffffe345861bffffff8402000ffffffe11f80f7ffffff847e014ffffffe11a80e7ffffff845602dffffffe11f80f7ffffff8402000ffffffe10a8043ffffff8416004ffffffe100bfafffffff8402febffffffe1009903ffffff8402182ffffffe10080a7ffffff8402000ffffffffffffffffffff8402000ffffffffffffffffffffddd6fef
  | 1, 2 => 0xffffffffe0c003fffffffffffffffffffffffffffffffffffff014fffffffffffffffffffff6ebe79fffffffdbaf9e7fffffff6eb010fffffffda0f903fffffff683000ffffffffffffffffffffddd6feffffffff77fbfffffffffddd6feffffffff775bf1bffffffddd6e6dfffffff775a6bfffffffddd6004fffffff770bfafffffffddd6feffffffff760bf0bffffffdd82000fffffff775bfbfffffffd4c2e69fffffff5308003ffffffd482e40ffffffebdfe6ffffffffaf7f014ffffffebc0e60bffffffa66b839ffffffe99ac043ffffff8d569af
  | 1, 3 => 0x3fffffffffffd6fffffffffff9f7fffffffffffffffffffffffe6ffffffffffff014fffffffffaffefffffffffd7fefffffffffffffffffffffff83fc2
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x141450a53
  | 4, 0, 0 => 0x504ab37ca54504952ad114504c66f5144891914289e4
  | 5, 0, 0 => 0x191504ab1b4be500224504f931974500191318f98392f5001e13196a35d8750014131a053a1875000c6505fe3e587500224785913e48c5001e1504c61b587500141318f961c2d50022464541318ea50022478591318da500141318df6f42d500141318ab1b5875001e120cf9151875001e1645413e4855001e1644f9318555
  | 5, 0, 1 => 0x1e1644f94ecc25001e1504833e4435001413e4c661ddb5001413e587319a850022464506254ab5002246450647095500191504f93182f5001e1318f915187500141319a93e5875001e1318df6f4545001413e58731824500191318f9769405001e1504c63e56b5000c62acf9151875000c63e5e15058d5000c63e54161dde5
  | 5, 0, 2 => 0x224644c656d0e5000c63e587785405002243e4ab4a0a8500191504f92f9db50022464541318705001e1504f9318445001e1319063e5875001e1504c63e54e5002246449c2acdc5002243e5a92892b5001e1644f9319395001912acf92f854500224644f93185750014120def3e5875001e1645413186e50022478541318e35
  | 5, 0, 3 => 0x2243e54f5589c500224645413e4ad5891e1645413e4c660022450512254ab50022450512470955001e1504833e511500141319ef3e5875001e1645063e4be5001e1504c63e4435001412acf92f8425001e1644b835c9e5001413186d61c2d500224785913e49d500141319563e587500224505a9288e4500141318ab3e4435
  | 5, 0, 4 => 0x191318f94edde5001e13186d1518750014131a003e587500141784c63e5785001e1504c6464df500141318f961dd9500224784f93185b500141318df801bd5000c63e45461c2d5001e16455c270dc5000c63e6114bd875001e16449c3e55e5001e1504c637185500224504ab37ca65001e1504c63e5855001e150524255875
  | 5, 0, 5 => 0x1417ecab3e587500141318f95fd145001e1645413e4ba5001e15048337dbd500141318883e587500191504f92f9d9500191504ab3e5f95001e1504c63e51150014120cab3e587500191504f9319d8500191504952ad235001412acf92f9875000c6785413e57d5001e1504c637c345001412acc63e5115001e1504c63e4625
  | 5, 0, 6 => 0x22478591504985001e1504f920d885001913e5e1504c1500191504883e4be500191504f9768c55001e1504c63cd875001e1504c61b443500224784f931929500141318f910c2d500224504f9318465000c63e5875060b500224644f93193150022478541318745001e1504f96c4a15001e1318f9735275001e1504833e5875
  | 5, 0, 7 => 0x1e1504c637187500224785413e4a35001e13e5873192a500191504ab3e48450022478591318795001e1504c63e587500224644ab35c9e5001e1504c637dbd5001e15049531911500141318f986d72500141318ab3e5875001413191c3e5875001e1318f961d2b5001e1504f931980500141318ab37dbd500224785413e4895
  | 5, 0, 8 => 0x224785915048e5001e13e54130987500224644c64814b5001413e587784c5500141318f94442d5001e13e4c64f1875001e15809c3e5875001e1504df318a55002243e4a22ad2b500191504ab3e4be5001915051c3e4be5002243e54f270ab5001e1504c637da25001e1504c6391875001e164506254b85001e1318f9150435
  | 5, 0, 9 => 0x22478506448955001e1504c61ddbd500224644c65a90a5001e1644f92f93c5001e164506484955001e1504831b58750022464556270dc500224504a22ace4500224784a23912b50014120cf961c2d5001e164541318f25001e16449c2e0dc5001e1504c64446d53e5e1504c62c9876001e1504c63e5885002247854f270dc5
  | 5, 0, 10 => 0x1412ad913e4a55001e1318f944454500224645413e4875
  | 6, 0, 0 => 0x224644c6504f9085800504f9319e164617600224784f95809c109800504c61b5915fc2d600141318f961de18718008919150524470956001e13e4c615191729800785913e560270b8600141318f9949870b5800891413e4c66b49f600191504f9318be0b5800504c6644f97861f6001e1645411b4c6035800891e13e56053c9c6000f9504c6559915fd800644f931a5a4e02d6
  | 6, 0, 1 => 0x224644c65a8d70b580078591504f931a40600224644f9319e714980078541644f931915600224645413e4c67bd800504c6784f9645b9600191504f9319fa75d800891413e48387173600224504f96cca20b5800891e1504f9644a9600191504c63e64e0b580078591504c63e65260022478591504c6405800645413e63b318ab60022464541490952ad800504f978591319aa6
  | 6, 0, 2 => 0x191504f9484c62ad800785915049c3e4be6001913e624504c655580078541318f937d7f600191504f93191c485800891913186d505fe6001e1504c6644f93ed800645413e4830b41a6001e1504c61b65261d800785915046d318be60022450591319e13bd80078541644c639252600224644f95815627180078591504c6372526001e1504f920d91605800785913186d969386
  | 6, 0, 3 => 0x224645413e48322180078591504f931a3b600224785915052425580000141318f961c2d500224785913194c35d800784f9504c653d4d60022478541319bf1dd8003e4c678591505c56001e164541318f98dd800890c6504f9645d36001e1504f9318a0109800891e1505b32886d6001e1504f93199304980078591504f9318d2600191504c61b5e1939800504f9319ef6457f6
  | 6, 0, 4 => 0x1913e4c65060d0b5800891913196a35dfe6001413e4c6646310b580078541318f961e60600224784f9504c6131800785913e6523193c6001e164541318f95bd800504f9319911142d600224504f920c420b58006454131a053a24e6001e164560270f9949800645413e4832e02d6001e16454120c6d06980078541318f9109876002243e591319e14d9800785413e4c6218426
  | 6, 0, 5 => 0x1e1645413e4c6485800784c63e54197987600000785413186d61d400645413e652784c5600141318ab890f961d80078541318f910a53600224504f9644837b5800504c63e652785906001e1644c63e54151d800891413e512318ab600141319913e64b0b5800891e1644c64084e6001e131991504f9935800891413e4c64491c600224784f9319450f580078541490956457f6
  | 6, 0, 6 => 0x1e13e5413194f57180078591504833e5236002247854120c6d10980078591504f98ecb8600224645413e4222ad800785913e652504c26002243e4ab645412a180078591504832e06d600224644f9319417b1800644f931854991d7600224644f931a114bd80078541319913e4146001413e5e1319f7109800785913186d1b054600224785913e4c618d80089191318ab1b4546
  | 6, 0, 7 => 0x644f9949e1504c62c9c00645413e5e131823600191504f9890c60b9800784f9504c657042600224644f9318540b5800504c6644f96f42d6001413e4c6644ab6b1800504c63e587786646001913186d78541835800784c63e587505cd6001e150591318f970980089191504f97ec886001e1504c61b5918c5800785913e4c6506386001e1504c6490f961d800785413186d644456
  | 6, 0, 8 => 0x1413e5e1319915d5800785913e4543180d6001e1644f9504c604580064541319e13e4e96000f931991505e1959800891413e4c67857960022478541319a337d80078541318df891bd6001e1504c63e59110d8007854131a523c442600224645411b4c60918003e4c68452f6457f6001e1504c6280f937d800785413e4c6891896001e1504c61b59192d800891e164506318956
  | 6, 0, 9 => 0x1913e54131956571800891e1504f9319126001e1645413e63b209800890f9504c67857c6001e1504f9644c60dd8006454120cf99482d6000f9318546457f0b5800645413e624319d96001e164541318063f180078541318f937d8760022450591319a91b5800785913e4c65063d6001913e4c6506580b5800318f97854184587600141319913e6247fd80078591504f9318976
  | 6, 0, 10 => 0x1e13e4c6505ca109800504f9319915fdd9600224785913196a1f1800890f9319412ada4600141319915fcf97fd800505e1318ab3e587600191504c63e42d8a1800891913e5413184b600224785913186d15180078541318df5fdbd600224504c66fcdf0b5800785413186d645bd600224504c6644f980180078591504f931a356001e1644f93195f26d8007854131a243e5876
  | 6, 0, 11 => 0x224644c63e5fe15180078591504831b6526001e13186d151915fd800784c63e587505276000f9319e150591721800785413e5913180c600224504f96cda9289800504f9784c6645ac6001e1318f91525261d800504c63e6006457f6001e1644f9318be151800644c61b5e1506586001e1504c63e57f61d800784c63e5414a1876001e1504f9319125fd800785413e59120d9d6
  | 6, 0, 12 => 0x224784f9319415b1800784f9644c68913e600191504f931a4475d80089191504f9220246001913e5e1504c655d800645413e4838ec2d600224504f9644c60e1800891e1504c6644e6600224784f96cca2151800785413e4c66459c6002246454120def1b5800644c6784f9938546001e150483644f96f180078541318f901987600224644c6814e8151800504f9318ab6b57f6
  | 6, 0, 13 => 0x1e164541490f92f9800891413e4c687173600191504c62ac6d069800785413e4c6108cb600224785913189c371800891413e5913182a6001e1504f9644c60e9800890f9504c6785a4600191319e1504f99418003e4c664541786096001e1644f920c540698007854131a52644f66001e1504f920c428c5800645412ae243e4be600191504f9914b80b5800891e150591318736
  | 6, 0, 14 => 0x191504f93182d069800891913e4c656d2f6001e164541914b81b5800645413e6243182c6001e150591318f96c180078591504833e46c600224645413e4832ad800504f9784c66b57f600000784c63e45461d400891913e4c64182d6001e1504f93199160580089191504833e51c600191319e13e541965800891e13e4836452b6001e16454120e3b1b580078541318f9989876
  | 6, 0, 15 => 0x191504ab318f948d800784c6504f95857f600224504c62ac6d109800891e13e528318a8600191504ab318b81b5800504f920cab6457f6001e1645413e4c7035800644f9318547860d6001e13e4c6151918c5800785413e4c66463e600224785413e4c641d800784f93185464445600224784f920c54109800504f931a1c5cd7f6001e13e4c673d28069800785913e4832e0546
  | 6, 1, 0 => 0x1913e4c67854116180064541784ab3e4be6002243e5413194f0b580089191504f931888600191319413e6480b5800785413189537d7f6001e1504c63e4428b9800891e1644c64186d6001e1644c6504f9025800785913e4c6150cf6001413e4c610a6475d800891e16454131867600224644f9150c60918006454131a52784f86001e1319913e64b151800785413186d1b0426
  | 6, 1, 1 => 0x1413e4c6221915fd800785413e4c68c4406001e131854644f96f5800891e1645413e4836001e13e4c66454129d80089191504f97ecab6001913e54131a24775800891413e4c61082d6001e13e4c62e1cf4a180078541318f91dd7f600191504f9318b80b5800504f93182d644126001e1645413186d069800890f9644c66a4546001e1504f9644c68b180089191319413e4d96
  | 6, 1, 2 => 0x191504c6814e8069800891e1504c653c6d600224785413e4cd0e5800891e1504f90d8a26001413e4c61097f0b5800785913186d50648600191319413e5fe069800644f9319e1504b16001413e4c66461a5c5800891413e4c6645ed6001413e591319ae0b5800785413e4423180d600224784f93199814180078541319bf37e4b600224644f931a1116580078591504833e4fc6
  | 6, 1, 3 => 0x1e164541318f948d800891e1504c61b4426001e1644833e65215180089191504f9784b36001413e4c6784428c1800785413e5b32881a6001e164541318b81b5800785413e4836457f6001e1504c61b591049800891e150483644e46001e1318f95053b61d800644f931854786586001e1504f93199160980078591504c63e5046001413e5fb2ad915fd800891e164483504dc6
  | 6, 1, 4 => 0x224785913e5491f980089191504f97bc816001e150591319ae1b580078541318f194987600191504f931a290ad800645413e4b8785f8600191504c62ac6d949800784f931a5a4e042600224644f920def151800891e1319bf37c546001e16454120cf9019800644c6504f97fa486000f931991505e1889800785913196a35c1a6001e1318f95065a61d800504f931a605fc2d6
  | 6, 1, 5 => 0x1e1645413e486035800785413e587318a16001413e4c6646170b58008914131a053a042600224645413e4c609980089191504c65586d6001e1504c66fcf961d80064541318b8814e8600224319413e5fe109800785413186d1097f6001e150591318f9931800504f9644c6785f5600141318ab644f96f180078541318f994992600191318b8504f97f9800785413e4c62f8426
  | 6, 1, 6 => 0x1413e4c62ac428c5800891e13196a35c426001e13e4c64e19173180078541644c63924c6001e1504c63e591445800891e13e591319446001e1644c62e16a35d800644f9319e15041e6001e16454131923251800784c63e65273d286001e1504c61b6605fd80064541318f99482d6001413e4c678591651800785413e5b3288b8600141319e13e64e109800785913196a35e486
  | 6, 1, 7 => 0x1e1644f9914b8151800504c63e4df5fc2d6001413186d7859185d80089141319913e514600191505e1318f981d800785413e4c66459d60022478541448c6255800891e13e4c6551286001e1504f920c42069800785413e5b36b8a2600224784f9319914b580078541319913e4086001e1644f920e3b15180089191504f92ac24600191504f931a400b5800644f9318ab1501a6
  | 6, 1, 8 => 0xf9319915062482980078541318f9948436001e16454131a401b5800644f92acc62e054600191504f9784c632180089191504c67bc6d600191504f9318aa99180078541319913e5bc600191504c6784f91c5800645413e4c60901a600191504c62acf91b180089141644f9319136001e1645413186d94980064541319e13e51e6001e1504f9644c68b5800890f9644c62ad2b6
  | 6, 1, 9 => 0x1e1504833e59161d800785413e59131a3c6001e1504c61b4df5fd800504c6784e83e587600191504c6814e8949800784c65056a3e5876001e1504f93184211580078591504f920c866002247854137cc6299800644c6505fe3e6526001e1504f920cb8109800504f9644c66a41a600191504f931a3b0b580089191505242542d6002243e4c62ac54109800785413e483644a06
  | 6, 1, 10 => 0x224504f9108c6091800785913196a35e52600224785913190f35d80078541318f992c42600191504f92e0c6091800785413e4c6980456001e1504f93199133180078591504c61b4d26000f9319915fd41829800785416cca23e652600224785413191a37d8003e4c678541834426001e1644f931854069800645413e624318ac6001e1504f9318428c580089141319913e4206
  | 6, 1, 11 => 0x224644f9504c6339800891e13e4c653c54600191504f97edf72ad80078591504c63e46c6001413e4c6785912d180089191504f9318ab6001e1644c63e64815180078541319913e516600224504f9319a910980089191504f93191c6001e1318f95053861d800645413e4c64842d600224784f9644c64ad800504f9645a9318b86001e16454131a3b1b580064541318f9785e96
  | 6, 1, 12 => 0x78541318f910d400504f9644c66a5ae600224644c63e4ab52d800891e13e4c6150426001e1504c6108f96f5800891913e541318286001e1644f9318b815180078541318f964468600224645413192024d80078541318f1645bd6001e13e4c615191049800645413e4837bc1a6001e1504c66fcdf069800645413e483785f7600224785913184835d80064541318ab3e4fc6
  | 6, 1, 13 => 0x1e164541319211b5800644c62acf9948546001e1644f920d4157180078591504c63e6496001e1504f9318015fd800644c63e652505de6001413e4c62ad915fd80078541644f9318bc600224504f93181b5cd80078591319411b54760022450591318ab391800504f93191c6457f60022464541318ab371800784f9319915fd2b6001e13e4c6504428bd800891e1644c63912b6
  | 6, 1, 14 => 0x22464541319203a180078591504c637249600224645413e4c67a1800891913e4ab50559600224644f931956151800785413e4c6645a16001e1504833e65210980064541318ab3e4066001e13e4c6150425fd800891913186d8452f6001413e4c65fde186580078591504f93185f6001e16454120e523c5800504f9319e16441c6000f9319e150658109800784f9644c66b8546
  | 6, 1, 15 => 0x141644c66a4f9949800891913e560270ab6001e164541318f93f1800785413e587319b160022478591504f931980089191318f94ce11600191504f9948c6091800891913186d1502d6001e13e4c6152605fd800891413e4837bc4260014131a243e5870b5800645413e4837bcb86001e1504c62e1bf37d80078591319413e633600224504f9319120b580078541318f937c456
  | 6, 2, 0 => 0x1e1644c63e65215180064541318f92ae3f6001e1504c61b62461d800785413e4c66457f6001e164541318f9191800785413e4c68c57f60022478541644c6391800891e1504c64486d6000f9318547859185d800891e164541318dc600191506243186d765800891e1644f931905600224504f92ad916ad800891913e4c67854b60022478541318ff0ed800784f920d91505ca6
  | 6, 2, 1 => 0x1413e59131a24781800785913e4c6900546001e1504f9108c62e5800785413e5916bca0600224644f9319ef15180078591504c63e4066001e1644c63e65e4ed800785913e4c64181a6001e1504c63e64b5fd800785413e4838ec426001e13e54131991745800890c6644f9785376001e1504c637cf96f5800785913e4c657d386001413e4c62ac42069800891413186d646006
  | 6, 2, 2 => 0x224504f9319ad5cd80089141644f9318af600141318f961de10b5800784c63e4df5fc546001413e591280c62ad800504f9319e1646256001e13e54131991695800785913e4c6009386001e1504c6644f93858007859150495319236001e1645413e645219800785413e6452e0426001e1504c66457f391800785413e4c62f987600191504f9948c676d80078541318dc6457f6
  | 6, 2, 3 => 0x1913e4c6504ab90580078541318833e5876001e1644f9418c62e1800504c63e587785d7600141318ab3e59161d800785913e4c68913c600191504f92acc6219800504f92acc62e042600224785913e56027180078541318f92e111600141318f961de15cd80089191504f9318ae6001e1504c6644f98ad800891413e4c665429600191504837bcf994980078541319bf37e526
  | 6, 2, 4 => 0x1e13e560271915fd80064541784f9890c56001e1504f93184206980078591504f9318bb600191504f9319e18fd800644f931a118352f600141319e13e624641800891e16449c580dc600224644c6504f942980078541644c63e5186001e1644f931a3b151800891e16452425454600191505e1318f97e5800504f9644c67861d600224784f931906109800784f9504c653c1a6
  | 6, 2, 5 => 0x1e1504c637d916f5800784f95054f318b8600224504ab644f9299800645413e5e120e3a6001e1319413e591611800784f93194164597600191504f97dcc62ad800891413186d87173600191319413e5e197180078591504f920e54600141319e1644f988180078591504f9890c2600224785413e4c666580078541318f9948416001e131991504f975580078591504f9318966
  | 6, 2, 6 => 0x191504c61b42d069800785413e4c62e0426001e1504c63e591669800785413e4c610812600191504f920e6475d800504c6784f964586600224785412559145d80089141319913e4756001e1644f931921151800891e16449c3e50d6001e16454120c6d1b1800645413e5ef20e3b6002246454120cab1b5800785413e591318a06001913e54131956069800784c6504f9920426
  | 6, 2, 7 => 0x2243e5413194f559800504c6644f98024b600224784f920dcf4a1800504c62acf9948426001e1504c63e64b61d80089191504f920c2d600224504f93184232980064541318ab948f1600224504c63e4ab681800784c63e6525058e6001e13e54131991535800644f9504c6786416001e1504c63e59161d800644f95055c318ab600141784c67ecf961d80078591504f9318866
  | 6, 2, 8 => 0x22464541318fd095800645412e1e13e4b06001e1504c63e59194d800891e1505913186a6001e1645413e483035800890f9504c65584260022464541318881b5800785413197f3e4f6600224504f9319917c5800644f950556318b86001e13e4c6645418a980078591319063e6526001e1504f9319ae109800891e13e4a250552600224645413e5ef2ad800644f931a114be586
  | 6, 2, 9 => 0x224319913e600151800784c6890f915187600224645417ecab1b580078541319873e5bd600224784f9504c6659800645413e4c67bc1a600224784f93191215180064541318f948c2d600224504c61b4420b5800645413e5e1319f76001913e624318547658008919131a05504ec600191504c62e06d0b5800504f920d915fc2d6002243e591504c6541800504c6784f9645ba6
  | 6, 2, 10 => 0x1e1504833e65261d80078591504c6948f16001e16454120cf92f9800891413e4c6785a06001413e4c6109e185d800504f931991869d7600191504f9890c6789800785413194f3e6526001e150591318f9465800785913e5413195c6001e1644f920e5a4e1800785413e5913188b6001e164541318f957980089191504c67a86b60022478591504831b58003e4c62ad91505ca6
  | 6, 2, 11 => 0x224504c66fcdf80180078541644c63e4a16001913e4c6969e14fd8006454120de13e64e600191504f97bcc62e180078591504c6570dc6002246454120e053a180078591504c648c6d6001413e4c66442d651800891913e4c60752f60000078541318f9445400891e1645244189560022464483504f97f980078541318f9948426001e1504831b5915fd800644c63e652785406
  | 6, 2, 12 => 0x1913e4c678541061800644f9319e1506266001e1644f931906485800645413186d9482d6001e1504c6644f90d1800784f931991505ca6001e1504f93197f049800785912e1413e49e600191504c6558f9949800891e1644835a8d76001e1504c6914f961d800785413e4c6900426001e1645414909506980078541318f96f97f600224784f9318314a1800891413e4c67bc426
  | 6, 2, 13 => 0x7854120cf961d400504f9319e1644196001e1645413e4c602d80078541318f9644056001e1504f931912441800645413e4b8915d96001913e4c68452f069800784c63e541151876002243e4c61521c5cd800785413e4c68ec426002247854149095109800785913e5605709c600191504f93182d3218007859150524254b8600141319913e5bc0b580078541319b33e5876
  | 6, 2, 14 => 0x191504c62ac6d1b1800785413e48364445600224784f93194167d800644f9318540b41a6001413e4c610a310b580078591318f94ee5a600191504f9784c689d800644c6504f978614600224784f9504c60f98003e4c678541645c7600191504f93180075d800891e1504f96cc8a600224644f920cab151800504c6786053e587600141318f978591861800784f9504c68918c6
  | 6, 2, 15 => 0x191504f93181a765800890f9644c64ac2d6001e1504f9644c632d800784c6504d73e5876001913e4c62e2114bd80089191504f920c246001e1504c6254f961d800785413e4c6484426001e150483644f992d800891e13e4c641912600224645413e4c6181800890c6645413e6016001e1504c61b5916f180064541319ef3e6526001913e48378541835800785413e483646316
  | 6, 3, 0 => 0x1e1504c63e59b5fd800785913e4c6508106001913e4c62e0540b5800785913186d1501a6001e1504c61b4428c580078591504c61b252600224504f920d916a5800504c6644f98001a6001e1504c63e41a61d800890f9318ab73d28600224644f93188815180064541318f91b02d600224785413e591421800785413e4c64481a600224644c6504ab439800890f931a114bc426
  | 6, 3, 1 => 0x224645413191c1b5800891e1644c61b52b600191504f9319e18e9800891413e4c687047600224785913e56023580064541319e11b5e96001e1645414909594980078591504c63e654600224785913e483151800891913e4c6785346001e150483644f96f5800891913e5fb2ac54600141319913e5e1929800645413e4ab3180d600141318f97858786d800890f9318541082d6
  | 6, 3, 2 => 0x141318b8644f980180089191504f9318d1600191504f931a6475d800644f920de1506586001e1504c62e0f961d800891e1504f93183c6001e16454149095901800785413e512318b86001e164541914f92f9800504f9890c6109d96001e1645413186d1b1800645413e4c67be3b60022464541318ab1b580078591504c63f00e600191504f9784c605d800645413e4c62e1d96
  | 6, 3, 3 => 0x191504f92ae247e1800891e1504c666c696001e1644c63e523151800891e13186d15042600224785413e4c618580078591318b81b4546001913e4c62ae5a4e180078541319911b468600224504c63e600109800784f920c546457f600224504f9319e50fd8007854131a243e5926002247859135cc627980078541319913e62e6001e13e4c6645cc499800645413e4c67e8aa6
  | 6, 3, 4 => 0x224784f9289b34ad80064541318ab3e64e6001913e4c6785414c180078591504f931884600191504c60b4f93f1800891e13e4c673d28600141318ab1b5915fd80089191504c67850e600224644f9319417c180089191504f93182d60022478541288f945d800891e1504836fcdf600224784f9319a64a1800504c62acf994987600191504ab3e4c62f9800645413e4c678c166
  | 6, 3, 5 => 0x191318f9948540b5800891913e4c65056d6001e13e4c673d285fd800890c6504f97857e6001413e4c687173069800504f9319915fc2d600224644c62ad6a35d80078541318f90199260022450591318e40b580089191504c63702d6001e1645413e4c6035800891413e5b3288ab6001e16454131a243d580078591504f9028b86001e16454131a523f1800644c63e6528452f6
  | 6, 3, 6 => 0x1e1644f931a5a4e1800784c6504f9645d4600224504c63e57787180078591504c61b4fc600191504c63e4060b5800891413e591319e460022478591504c61b5800645413e4832ac1a6001413e4c6645e18c1800785413e65231989600191504c63e666769800891e1504f96787f600141318f9785875c9800785413e59120e396001e1504c6644f9291800891e13e54f3189c6
  | 6, 3, 7 => 0x224644c6504f97f9800785413186d6457f6001e1645413186d191800785913e4c69685660014131991800f9949800785915052448495600191506243e4c646d80078541318f9949876001e1504f9319b25fd800891e13e4c62892b6001e1645413e4c62f980078541319123e6526001e1504c6890f910d80064541318f9949d9600224644f93194309d800644f9504c6785f36
  | 6, 3, 8 => 0x224504f920cab109800785413e4c6955876001e1645413186d019800891e1504f96cca2600191504f931888069800645413e4832acb86001e1319913e5bc15180064541319e13e64e6002246454131a053a1800891913e5602702d6001e1645413e4b8035800504c63e587785da6001e1644c61b652151800504f9318b887173600000504c62acf961d400785913e4b85055d6
  | 6, 3, 9 => 0x1e1319413e5916d5800645413e5fb2ac1a600141318f937e005fd800504c6814e86457f6001413e4c61082d069800785413186d3e58760022431991505e13c1800319413e5fe6457f6002247859120cf9419800644f9318ab5060d6001e13e541319a65fd800504f9318ab64631600224785913196a35d800644f9319e1505586001913e4c6504ab569800504f9318ab644456
  | 6, 3, 10 => 0x1e13196a35d915fd800644c6504f9891fd6001e1504c63e523445800890f9644c66a52b60000078541318df6f540089191504f920deb600191505e13e4c6475800891e1645602706d6001e1644f9504c68c9800785413e5b32897f60022478541289b3391800784f93185410a31600224785913e4d013580078591504f920c1a6001e1504c6645bd379800504c62ad913e64b6
  | 6, 3, 11 => 0x224784f920d4153d800504c62ad913e5bd6001e1504c61b4420698007859120d413e648600191319413e624779800001e1504c63e587500224644f93191c151800645412acf9948be600191318f978541839800504f9644c62802d600224784f9319cf171800891413e4c622042600191504f9220c62e180078591504f931804600224785414911225580078541319bf6f0df6
  | 6, 3, 12 => 0x224785413e48310980078541318f90ed7f6001e1645413e4832e1800504f931a1c85d73600224504f97ecab109800504c63e59161c2d6001e1504f920d910498008914131a05644ee600191504f97ecab2e1800645413e4c62182d600224644f93185433980078591318f91b0546001e13e591504c6545800891913e4c62ac54600224504f931991701800504f9318b81082d6
  | 6, 3, 13 => 0x191504832acf99498003e4c62ac546457f6001e1504f9319b2281800644c63e5e15065d6001e1504f931912485800784f9644c6505536000f9319e1505915e9800644f9318ab5065860022478541318a2391800644f9319e15060d6001e1504f9319918c5800644f9784c65055a6002243e54131991741800504c63e65287173600224505913e5e12d9800785413e4c6644456
  | 6, 3, 14 => 0x1e1644c6504f91ed80078541318b81b4426001e1504c66446d66980089141318ab6fcdf6001e1504f920c425fd800891e16454134c65600224645412acf947d800645413e62420dee6001913e4c65061075d800785913e541318cf600224645413e4c6091800785413e483645ae6001e1504c6644f91d980078541644c62806d6001e1504c6644f992d800891913e541319e66
  | 6, 3, 15 => 0x1e1504c6644f96f580078541318f961c4360022464541319e13b5800504f96457f31824600191504f931a442a980089191504831b42d6001e1504f920e605fd80078591318f915233600191504f9319f70b5800891413e591319a96001e1504c61b59161d80078541318f948c426001e164541318861b5800891913e4835055660022478591505031f580078591504c648cf16
  | 6, 4, 0 => 0x1413e4837859185d800645413e4c6891db600141318f9948420b580078591504f9954be600191504c6948f10b5800784c63e54173d876001413e4c66a5915fd80089141644c66a4e46001e1504f96cca2281800644f9504c65702d6001e13e4c6645418bd80078591318543e4fc600191504c6220f994980000191504ab3e4be5001e13e4c6505ce5fd800891e1644f9318546
  | 6, 4, 1 => 0x1e1644c63e40615180078591504833e640600224645413e4837bd800891e1504c66fcdf600191504f92ae452e180078541644c6890f76001e16454120cf9949800784f9318546457f60022478591318e415180064541784c67dc6d6001913e4c67854100d800645417ecab3e6526002247859131854371800645413e4838ecab6001913e4c678541961800891e13e4c66454a6
  | 6, 4, 2 => 0x1e1504833e4df5fd800784f9319cf729286001e1504c61b6521098003e4c6645417282d6001e16454131a521bd800785413e4c610a2d600191505e1318f993d800891e1504c60ccdf600191504f93181a2b1800785413e4c6645a2600224645413e4c6425800785913e4c65056e6001913e4c64e1e183d80078591504c63e4fa6001e1645413195c1b580064541319e13e6286
  | 6, 4, 3 => 0x191504f9318ab06980078591504f920e376001e1318f96454172d800645413e4c64701a6001e13e5913192b06980078541318a23e5876001e1504c6890f9105800785413e4c6646396000f9319e150591629800891e1644c652066600224644f9418c62ad80078541318f96f0426001413e4837bd915fd80078541319bf37d7f600224644f931906471800504c63e587786666
  | 6, 4, 4 => 0x1e1504f93184233180078591504f9914b86001e1504f92e1916bd800890c6504f9645fc6002246454131a051c9800785413e4c6645106001e13186d64541729800784f9318541081a600191504f9319e1819800785413e591318b9600191504f931a640c180078541644f9318a56001e1645413e4838ed800891e150591318fe6001e1504c63e59138180064541784f9318bd6
  | 6, 4, 5 => 0x191504f92acc62e1800891413e4c647042600224784f927191549800645413e4952acb86001e13e4c66445465d800504c6784f95dd7f6001413e4c62ad91049800891e13e4c61092b6001e1319413e624639800645413e51c318b86001e13e591318b84ad80089191319413e47a600191319e1504f9855800890f95054f318ab600191318ab504f992180078541319913e5006
  | 6, 4, 6 => 0x1e13e591319ae4ad800644f93194177264600224644f9504837b1800784f9318b8150426001e1645413e4c642d80078591504c63ce52600224644f920e114bd800891e164541318db600224785913e4c6419800785913e5413184a600224645413181f3a180078591504833e5216001e13e591318a015180078541318f91b042600224504f9318ab10980078541890c63e5116
  | 6, 4, 7 => 0x22464541318f97ad800644c6504f9786476001913e541319e1849800784f931991504326001e1504c66f0f937d800504f9318ab1097f6002247859125541435800318f9785414bd876001e1645413e4c6069800504f9645ae318ab600191504c6784f901d80078541319603e5876001e1644f9504838e1800784c63e454645876001e1644c6504f9431800785913e4c6218546
  | 6, 4, 8 => 0x224784f9644c6169800891e1644f9319466001e1504c6270f961d800504f989191319a76001e150591318e4069800645413186d1b02d6001e164541318dc069800504f9318ab9817f600191504c63e5da991800784c6504f964646600224504c6644f9389800891e16454131878600224784f9644c6145800784f9319066457f6001e164541318f9179800891913e4831502d6
  | 6, 4, 9 => 0x224785413e4c61098008914120d913e6006001e1644c6504f9361800644c6784f9891406001e150483890f961d80078591504f9318b86001e1504f931991049800644f9784c67dc546002247854120cf9449800785413186d66d7f600191504f920e24765800785413e4c611412600224784f9504c653d800504c6785913e651600224645413e4c909180078591319413e6486
  | 6, 4, 10 => 0x1e1645413e4c623d80078591504c62e0dc6001e1644f93195c15180064541318ab3e6526001e1504f931991201800784f9504c653d7f600224504f9644c6329800645413191c3e6526001e1644c63e6524ad800891e1504c653cdc6001413e4c62ad9185d800890f9319cf4a02d6001413e5915fcc669d800784c6504f9645b46001e1504c6108f93f1800891e1644831b4546
  | 6, 4, 11 => 0x1e1644c6948f1151800891e164541490906001e1644f95809c069800785413e4c61097f600224645413186d345800784f931991504156002247854131842391800645413186d991d7600191504f975cc6311800645413e4c6891ee6001913e5e1504c62fd800645413e42d3180d6001e150591318b8391800891e1504c6370426001e1504f9644c66b9800785413e4c6645c16
  | 6, 4, 12 => 0x1e150591319ae391800785413e59120d9c600224645413186d0b5800891e1644f91249c6001e1504c63e406109800785913e4c68d0536001e1504f931a605fd80078591504c6018f16001e1644c6949413d1800890f964541784b7600224785915045d25580078591504c68d86c6001e1504f9644c604d800891913e541319566001e1318f994854109800645413e640318ab6
  | 6, 4, 13 => 0x1e1645412e0f948980078541318f93c587600224644ab504f927980089191504c6558dc600224785913e4c613d80078591504f93180f600224644f93195b26980078541319913e435600141318ab3e4df5fd800891e13186d73d286
  | 7, 0, 0 => 0x890f931991505e1831e24784f93194173c427001e164541318f9949a243e4c6785416457b7784f9318b86454173dde13e4c6505386457f778541319913e624379c00504f9319e1646176891e13e591504c6549e24504f978591318b57645413e4c60b624991de1645413e6243180a7785413186d89191981de1644f931a2450456789191504f9319240b5de16454131a241b6367
  | 7, 0, 1 => 0x1e1504c63e4df5fd991504c61b624786647645413e624784c6311d913e4c6891e15060f7891e164541319241b5de1504c66457f3e4de7785413e591318a2069e24504c6644f937c2d7001e1645413e4c6901a24644f9319418442d7891e1644c6270f935dc0089191504f9319ef689141319e1644f93b9d91504f931a64891d77891e1504f931991679de16454131a241b46c7
  | 7, 0, 2 => 0x2247859150524255a24785413186d644df7891913186d78541845e24645413e483318ab7645413e4c62ae2475de2478541318f91083b7504f931a246457f0b5e243e4c6645414a02d77859131a24504f93d1de1645413e6243180d7891413e4c62ad915cdde1644c6890f93c4547785913e624504c6575e24645413e4c62ac2d778591504f920e24915de1644f9504c68925b7
  | 7, 0, 3 => 0x78591506243e4c62f9de1504f93199110a3178919150483784f9815e24504c63e6056461c7645413e4c6991e175dde1318f994991505cf7785913e4c696a244e1e2464541784c62ac6d7891e1644f920d41151de1644c6891413e5687891e1504f920d916cde24785413e4c6288427645413e4c6786240adde1504f9644a2318b87001e1645413e4c68eda243e4c6151e16461c7
  | 7, 0, 4 => 0x224644f931a114bda24785913e541318497891e13e59131941551d91504c6784f98924e789191504f9319e10b5c0078591504f9319216504f931a24645e177de2478591504c63e47d7645413e624319e17e9de1504c61b6246457f7644f9319e15052f069e24504f9319910b5957891e13186d645414a1de1504c6890f9949877891e1644f9319415c1de1644f9504c65801a7
  | 7, 0, 5 => 0x891e1644f9504c6341e2478591318f9504667891e13e5413196053de247859120d413e4d77891e13e4c673d414a1e2478541644c63e4e47785413e4c689191005e2478591504f9318837645413e4c6891e175de2478591504833e4957891e164541318f9371de1644f9504c62701a789191504f97ecc62add91504f931a24784167891e1319913e5414b1e24504f9319e1645737
  | 7, 0, 6 => 0x504f9319915fde175de2464541318f90b4fd778541644c6288f9949e24644f9504c678613778591504f931a24251e243e4c6785414bc427504f9319e15cd915fde24784f9504c6580427891e13e4c615191109d913e4c62e1e15052f778591504f920e24069d413e4c6891e1646197785913e541580c62e1d413e4c66457f7842d764541318f9949e1999c00891913e4c61502d6
  | 7, 0, 7 => 0x644f9319e150611835e24644c6504f9785fe7785913e4c6969414e1c00891e1644c61b454689191504c6784f91c9e24644f9504c658156700224504c6644f9801a2478541318f9644697001e1504c6890f961da24784f9504c627042700224785413e4c64499e1644f95049c318b8700191504f9890c6765a2478541318a23e4df7784f93185489191981de1504f9318836457f7
  | 7, 0, 8 => 0x785413e4c66457f115de1644f9319412e15f7644f931854891e1991de1504c6644f98924b789141319e13e5916edde164541318f93c41a778541319913e4df92dd913e4c6785418920d7891e1644f931924151de1504f931991892317891e13e4c6289414a1e24645413e5e1319fb7785413e4c689042101de1504f931a2464445789191504c6815e13a1de1645413e483890b87
  | 7, 0, 9 => 0x89191504c6784f9095e24785413e4c6645a377854131a24644f96f5de164541318b83e4f17644f931a245065a0b5e24784c6644f937c547891913e4c6151e1845de1645413e62420c827644c63e652785414bdde164541319603e6527645413e4ab890c6915e24785913196a504d77891e1645413e4c6195d413e5e1319fb6457f7504f9319e16461c069de164541318f92e1237
  | 7, 0, 10 => 0x89141319913e5bf0b5e24784f931854645287644f9319e150624961c00891413e4c6871736891413e4c6109e1871e2478591504f9318907891413e5916ccc62add413e4c62e1e16461c789191504f9319e17c9d91504f931a242ae44789191318f981541845e24784f9644c66cd2b7891913e5e1318ab151de1645413189c3e65277854131a243e4f1109e2478541644f9319177
  | 7, 0, 11 => 0x891413e591319e16a5e24784c6645413e4e57785413e4c664442069de1645413e62431a457785413e624644c66bde24644c6504f978564789191504f9784c6091c00645413e4c60b41a6785913186d89141969e2464541318ab3e6057891413e4c6785910a5c0089191504f920cab67859150483890f9949de13e4c6152246457f778541319915fcf96f5e24644f9318ab504547
  | 7, 0, 12 => 0x891e1504f9644c66cdd913e4c6785418912e778591504c6948f93c5d91504f9318ab8901a7645413e5e131a24911d413e4c678591892687785413e4c6915915fdde1504f96457f319af700224645413e4c6221a24644f9319e15041d789191318ab504f935de24645413e495318ab7785413e4c664660069e24785413186d645bf7891413e591319e17d9e2478591504833e46d7
  | 7, 0, 13 => 0x89191504c6784f9815d41318f9949e16461c778591504f931924069c00891e1645413e48367854131a24644f93d9d413e4c67859187217700224645413e5fb2ad9e1504f9318b8644427891e1644f931941151c00891413e4c61082d6891e1644f931924419de1645413e62420e3b700191504f9318b80b59e1504f931a24645937001e1645413186d0699e1644f9319412e09b7
  | 7, 0, 14 => 0x504c6784f9815915fdc0078591504c62e06d6001e1504f920d915fda24784f931991150507645413e4ab890c62e1de13e4c6504546457f789191504f9784837bdde1644f931941890537645413e4c678664069de1504f931842892607785413e4c66cd915fde2478541644c66cce4789191504c63e4e80b5de1504f9318b864660789191319413e56a0b5de1645413e645890b87
  | 7, 0, 15 => 0x891e1644c6504f9409e24785913186d5056a778591504f931a24069e24785413e4c649042778591504f9490c62e1e24644f9319e1151e77644f931a24505380b5de1504c6644f937c1a7645413e5e1319fb7dde2478591319413e4d77644f9319e150611069e2478591504f9318957891e1644c63e541521d91504f9319e1069e37001e164541318f948d800891e1504c61b4426
  | 7, 1, 0 => 0x891913e4c67854150de2478591319413e44e7784f93199150528069c0064541318f99482d67854131a243e5916f9d91504c6891e13e4f87784c6504f935d915fdde1504f9318956457f7645413e5e1318ab069d413e4c610a24786647645413e4c62e1e1991e2478541318f9108ff7891913e541319e17d1de164541318f9068fc7891e1644f931941531e24645413186d784e87
  | 7, 1, 1 => 0x78591504f9890c62e1de1504f931a2464412764541319e13e4e8939e2478541318f937c42789191319e1504f9595de1645413e4c6068c77891913e5e1504c6565e243e4c678541844427891e13e4836454173dde1504c62e1913e4df7645413e4c6784b82a9de1644c61b62450538778591319413e624921de1504c63e652644427644f9318b878541845de1504f9319915fc1a7
  | 7, 1, 2 => 0x78591318f994941979c0078591504c61b652664541318ab890f9949e24785913e5603189c7891e13e4c650442515d91504f931a24784307891413e5e1318ab109e24785413e4c6645c37785913e4c615224969de1644f9504c6892427645413e5e12acc62e1e24785913e54120d49778591506243e4c6489e24644f9319412ac9a7891e1644f9504831f9de1504c63e652646607
  | 7, 1, 3 => 0x890f9319e1645414d5d91504f931a240b42b778591504f931a24209d913e4c650538785d77891e1319913e5bf151de164541319243e6527891e1644f931941419c0078541319913e5bc6785413e4c610a245fde24504f978591319ab7891e13e4c650528109de1504f9318b86457f7891413e591319e1879de1504f9644c6891ae7785913e4c6890548d1de13e4c62e191505287
  | 7, 1, 4 => 0x891913e541319e1269e24645413e5e120c81789191504c63e5e11ade24784f93199150431764541319e13e624809d913e4c689141785dc7001e1644f931854069a24504f9319917843f7001e1504f9318428c5a24785413e483644a2778591504c63e46d1b1e2464541318ab3e46d764541318f9949e1991e24785913e5413184d7785413e4c6982245fdde16454131a243e40e7
  | 7, 1, 5 => 0x78591504f931a24901de13e4c66454189126764541784c62acf9949e24504f9319915cc2d76454131a243e5e1769c0078591504c63e46c600224645413e4c62ada2478541318f96459b700224645413e4c64719e16454131a243e652700224784f9644c64ad9413e4c678591892177890f9319e150591725de1504c6644df3e6527891e13e54131991749d91318f9949e1506117
  | 7, 1, 6 => 0x891e1644c63e56a151de13e4c66457f50526778541318f937e245fdc00504f9318ab6457f6891e164541318f91b5e24785413e5913188a778541318f9949915fde24644f9504c6785567784c63e652645414a1c00891e13e4c615042678591504f931a24955d91504f9319e1892297001e1644f9318b8151a24645413e4c620c2d7645413e4c60b62475de24784f931991151987
  | 7, 1, 7 => 0x78541318f91b5915fdde1645413e4c62e0867891e164541318831b5d91504c61b624785d7778591504f931924485e2478541644f9318a67785913e4c689141041e24785413e4c6108cd7891413186d785915cdde1504f9319912e0a07891913e483785414bdde164541318f9948067891e1644f920d41581e24645413186d7842d7891913e4c6505e1149e24644c6784f93a0547
  | 7, 1, 8 => 0x891e1644c65a8f935dd91504f9784c689265789191504f9319fb0b5de1644f9319419681a7001e164541318f93f19e1644c6890f95056970022478591504f9319a24645413e5e1318c97785913e4c6152244e1e24784f9319411083d7891e1644f920d41271e246454131a053e4e87891e150591318f9469e24785413e591318397891e1644c65046d199de1645413e4c68923b7
  | 7, 1, 9 => 0x1e164541318f9019a24785413e4c649112778541319913e5bf069de1645413e4c6891217891e1504c66446d1a5c0078591318f9948546001e1504f9319915fd800891e150591318e4689191504c6784f907dde1504c63e6526466270022478591504c6371a24645413e4c6785ef7891413e4c678442795e243e4c62ad91505cf7891e13e4c673d914a1de1644f931a24505427
  | 7, 1, 10 => 0x891e13e4c66454173de24504f9644a2318ab7891e1504c63e5bf109e24784f9504c6645a6778541318f99499161de2478591504c61b465778541318b8644f96fdc00891e1644f95809c67859150483890f93c5e247859131895504d7789191504c63e42d095de13e4c68914196842789191505e1319fb1b5de1504f9890c6645b27785913e4c62e141969de13e4c664541892577
  | 7, 1, 11 => 0x784f9319915fd41731d91504c6784f93a01a7891913e4c6845e14bdde1644c6504f95a81a7784f93194173d915fdd91504f9890c69142d789191504f93182d091e24785913e4c6505497001e1504f931842069a24785913e4c65047e7891e1504f96cd91289e24504f9319910b4297784f931a2464541731e24504f920de16461c7891913e5e1319414c9e24504c6644f937e007
  | 7, 1, 12 => 0x1e1504c63e59161d9e1644f9319414e01a7891e1504f9644c6289c0078591504f9318866891413e591319b30b5e243e4c6151e1645737001e1504f9318b8109a2478541319913e43b7891913e4c6151e10b5e24644f978541318b2778591318f994941969d91504c6784f9892667001e1504f9644c6281a24644f931a115052f7891e1645413e48340dde1644c63e6525053b7
  | 7, 1, 13 => 0x89191504f9319e1205e24784c6504f95a8427645413e624319e1765e2464541318f98142d7891e1504f9644831fdde1504c6645bf3e652764541318b8784f93a1de1644c62e1413e56a700224645413e4830b5a24785913e4c6150d07891913e4c62ad414bde24785913e4c620c547644f931854891e175de24644f950560318ab7891913e4c6504540b5de164541890c69146d7
  | 7, 1, 14 => 0x89191504f9318950b5de13e4c6891414e0427784f931a2450591739e24785913186d50454700191504f9784c67dd9e1644f9318b8505387891e150591319b31b5de1504f920e24646607891913e541270c62ade24784f93189c645287785413e4c6289915fde24504c6644f9786007785913e624319414e9e2478541319bf3e4df7891e1504f920d91109e24504c6784f93a0427
  | 7, 1, 15 => 0x891913e4c65042d50de24504f9319e1644477890f931991505e1711d91504f920e24786647001e1504c63e6521099e1645413e4c60680d7001e16454131a523c5a24644f9319e15052f7891e1644f9504c6581e2478591504833e5247891913e5e1319fb151c00785913e5413195c6645413e4c60b624069e24645413186d7860570022478591504831b5a24644c6504f935c2d7
  | 7, 2, 0 => 0x78591319413e62459de24644f920de150611789191504f9318ab221d91504f9890c62e02d7891e1319913e54158dcf9319e15052f6457f778591504c61b624069de13e541319606457f7891e1644f9504c6271d91504c6784e83e652778591319415a8f9949e2478591504c6580dc7891e164541318f943de24785913186d504d77891e164541318951b5e2478591319411b5487
  | 7, 2, 1 => 0x89191504f920de12adde13e5413189c6457f7891413e4c62ad91871e24504f9319912ac9f789191505e1318f93ade2478591319413e4487001e13e4c6645417299e1504f93199189040789191319413e4d77f9e24504f931a1c785737891e1645413e4c634de2478541319bf644df7645413e624784c67e1e247854120d913e4df7784f9319915062498dd91504c62ae243e4f17
  | 7, 2, 2 => 0x645413e4c67841a059e24784c6645413e56277859150624318f948dde1644f9890c65055f7504f9319e164573069de13e4c6891915053d77859150624318b81b5de1504f920e246457f7891e13e483645414a1de1504f989191318c37645413e4c67842d069e2478591504f93190d7891e1504f96ccc6289de1504f9644c6288a076454131a243e5e1811de1644c63e652505387
  | 7, 2, 3 => 0x504f9318b8785915cde24504f9644c66cda97504f9319917857f869e24504f9318427842d7645413e4c62e1e10b5de1504f9644c6892437645413e4c6784b87e9de16454131a243e4f17785913e4c689141009e24645413e5e1318887785913e62431a45151e24504c6784f9645777504f931a24645e1869de1645413e4c620c1a7504f931a247859163dd91504f9319e175c1a7
  | 7, 2, 4 => 0x891e1645413e4c6175d91504f931a240b6297891913e4c67854109de24784f9644c66cc547891e1504f931883109d413e4c610a24785d77784f931991505cf729e24504f9318ab64442778541318f93c5915fdde1645413e483318b87645413e4c62e1e175de24504f931842785737891413e4c678591871e24504f9644c67849f789191504f97ede12add91504c6890f99482d7
  | 7, 2, 5 => 0x22464541318ab1b59e1644f931a24150537891e1504c66446d66dde1645413186d892527891e13e54131991265e2478591504c63e503789191319e13e605151e2464541318f91b42d700224785913e4831519413e4c67861c6457f7645413e5e1319fb069e24784c6504f9645d67504f9318ab89191981de164541318f92e0947891e1644c6504f91f1e2464541319e11b46b7
  | 7, 2, 6 => 0x224645413e4c60b5a24645413e4c60b4c97645413e5e17ecc62e1de1644f9504c68909b7891e1644c63e4d7151e24785913e4c6254547891e13e5413199153de24645413e524318ab778591504f9948c62f9de1504f9644c689261789191504f931924471e2464541318f9785ea7645413e4c6891e1001c00645413e4c6991d7678541319913e6246f1c0078591504c61b46c6
  | 7, 2, 7 => 0x785913e54131960571de164541318833e6527785413e4c689191981d91504c63e652785d77001e1645413e4c60359e164541318f9892367504c63e652785915cde2478591318f9151027785913e4c615224069e24785413e4c6644427785413e4c6890428c5d91504c63e6527842d7891e1504f9319911fdc00891e13e4c673d286891413e5e1319fb109d91504f9318ab892647
  | 7, 2, 8 => 0x1e1644f931a5a4e19e1644f9890c62e0547785413e4c6981915fde243e4c664541786237891913e4c678541165de1644c6504f98925e70022478591504c61b59e164541318f98906c789191504f9318837bdde1504f9318426457f7891e1644c63e454139e2464541784f93191f789141318ab644f937dd91504f931a242acaa7001413e4c66457f0b5a24644f9318ab506117
  | 7, 2, 9 => 0x890f931991505cf0b5e24785413e59131836700191504c6784f993980089191504c6814e86645413e4c6891e1991c0089191319413e5fe6001e1504c61b5915fd9413e4c62ae246457f7001e1504c63e65261da2478541319913e4ff7001e1645413e4c62f9a243e4c62ad91505287785913e48389141969e2478591504f9319247891e164541490f9255de1645413e4c69141a7
  | 7, 2, 10 => 0x78591504f9914c62e1e24785913e4c61504d7504f9319915fde1991e2478541319913e4df764541319e13e62439dd91504f9784c6890aa7785413e4c66441a64dc00891e1644c65a8d76891913e4c678541845de1504f9644c66cc1a7645413e4c6891e178de247854120d913e5bf7785413e4c6491915fdd91505e1319fb3e652700224785413e5b32899e1645413e4c620e3b7
  | 7, 2, 11 => 0x891e13e4c6645414a1e24645413e4c678608789191319e1504f93b1e24784f9644c65052b7891e13186d6454173dd913e4c67854189267778541318f937d915fdcf9319e1506116457f7891e13e4c664541515e24645413e5e1318ab789191504f9319e1471d91504c6784f98141a778591504c6890f93f1c0078591504f920c1a6785413e62431a45109de1644f9319411501a7
  | 7, 2, 12 => 0x1e1645413e4832e19e16454131a243e4067891413e591318a20b5e24784f93194115042778591319413e4d7069de1645413e4c62541a7504f9784c62ad915fdde1644f9318b850454700224644f9318ab1519e1645413e624318c77891e1644f9504c6235e24785413e4c66cc4270000078541318f961d5e1644c6890f9948547785413e5916ccc62e1de1504f931a246457f7
  | 7, 2, 13 => 0x78591319413e4d7921c0089191504f93182468919150483784f93a1e247859120d413e56a7001e1504c6644f992da24504f9319e1645957891e1644c63e46d151c00644f9319e15060d6001e1504f9319918c59e1504f9644c66cdae789141319e13e605109de13e4c6505286457f7001e1504f931991115800891e1504f920c42664541318b8784f9815d413e4c678591891717
  | 7, 2, 14 => 0x785913e483891414e1de1504c6644f989262778591504f9318b8069de1504f93199106812789141319e1644f96e1e24784c6504f935c427891913e4c6504ab56dc00891413e591319a96891e1504f931895109de1644c62e1413e4d77891e150591318a21b5de1645413e495318b8778591504c6914f9949e24644c6504f9786167504f9319917857f5c5e24644f9319e1150527
  | 7, 2, 15 => 0x1e16454120cf9949800784f9318546457f689191505e13e4c62c1e24784f931941644507001913e4c6785419619913e4c6891e15053f778591318f994941151e2464541319e13e4fd7891913e4c65052f0b5de150591319b33e6527891913e541319600b5e24504f9319e16441b778541319913e5bf6f1c00891e1644f9318546001e1504c6644f96f59e1504f9318428901a7
  | 7, 3, 0 => 0x891e1319413e591351de1504c6890f9645877891e1504f931991449de1645413e62431886700224645413e4837bd800891e1504c66fcdf6891913e4c6505e179de24644f9504c62702d778591504c63e41a039de1504f9890c62e042778591319413e624359d913e4c62ae245065a7891e1504f964483679d91504c6786053e6527891e1504f9644c6335de1504f9644c6890a07
  | 7, 3, 1 => 0x891413e4c6645e1795d913e4c65065a786647785913194135cf9949de164541318953e652789141318ab644f96fde24785913e5605049c7890f931991505e1495d913e4c689141786107785413e5915fcc6281e24644c61b5e15052f7891413e4c6644ab6b5e2478591504c65806d789191504c63e4ab481e24644f9784c65055b7891e13e4c664541171e24784f9319915043d7
  | 7, 3, 2 => 0x1e1645413e6452e1a24784c6504f9645b67891e1645413e4c6279de1644f931a245065a7891413e4c6784420fdde1644c6890f95053b7891e1645413186d34dc0078591504f920e3b6645413e5e131a247ddc00645413e4c62ac1a6891e13e4c61519173de2478591504c62706d789191319e13e5414cdde1645413e4c625640778591504c63e652069d413e4c6785918925f7
  | 7, 3, 3 => 0x784f931941969915fdc00891413e4c62ac426891e1645413e4831f5e24785915052431895700191504f92acc62e1a243e4c678591505c677854131a243e652109e24504f9784c6645ad778591504c694a243c5de164541318b83e652789191505e1318f9481de1644f9319418923476454131a243e4f10b5de1644f9504c68915c778591504c63e46d069e2464541318f92ac937
  | 7, 3, 4 => 0x891e13e591318a2151e24644c62ad413e56a7891913e4c65042d09de2478541319913e4337891413e483785915cde24785913e4c650491789141319913e5e1885de1504f9890c6645837891413e4c6871915cdc00891e1644f9319066645413e62431a45765e24645413e4837842d7891413e4c66461c0b5de1644f931941068107891e1504c6644f96fde24504c6644f9785b77
  | 7, 3, 5 => 0x644f9318ab891414e1e24645413e4c6784937891413186d78591871de1644f931941069427784f93199150624729e247854131895644df7891e1504f931991249de1504c63e5bf6457f7891e1504c63e46d109de16454131a243e46f7891e1319413e591585de1645413186d890f1778591504c62e0f91b5d91504f920e24785d77001e1645413e4c6069a2464541318ab3e4e87
  | 7, 3, 6 => 0x89191504c6784f93a1e2478591319413e56a764541318f9949e1769e24645413e483785fb700191504c62acf9949a24504f9319911082d7785913e624504c6301c00891e1504f9318426001e1645413e4c62e1a24784f931941645987001e1504f931991049a24785413e4c610839789191319e13e541599c00891e13e5413194f6001e1644c6504f9921a2478541319913e4777
  | 7, 3, 7 => 0x784c6504f95a9915fdde1504f9319912e1b27001e1504f931a605fd9e1645413186d3e65277859150624318f93cdde13e4c6891416458b7784f931991505cf069e2464541319e11b5ea789191319413e5e1355c00891913e54131956678591504f9948c6955c00785413e4c61097f6504f931a24646600b5e24644f9318547852f7891e1644f931960151c00785413e591319ae6
  | 7, 3, 8 => 0x191504c6891e13e603789141319913e5e1375e24785413186d64442789191504f9784c6089e24504f9784c6645767891e1644f93189c151e24784f964541318a87785913e4c6891414e1d913e4c6785414be587504c6784f93a1915fdc0089191504c61b42d6
  | 8, 0, 0 => 0x78591504c6890f9949de1645413e624318b8778591504f931a24069e2478591319413e4d77891e1645413e4c6255e2464541319e13e60570022478591504f920da24785913e4c6504547891e1504f9644c66cdde1645413e62431a45789191504f9784c67ede2478591504f9318837645413e4c6891e175de24504f9319e164573789191504f9319e10b5c0078591504c63e6526
  | 8, 0, 1 => 0x891e1645413e4c6491c00891e1645413186d6785413e4c689191981e24785413e4c664442700224645413e4c60b5a24504f9319e16461c778591504c6890f93c5e24785913e5413189c7891913e4c6785414bde24785913e541319607891e1504f9644c6289e24784f931991505cf7001e1504f9319915fd800891e1645413e4c66891e164541318f91b5c0089191504f9318ab6
  | 8, 0, 2 => 0x1e1644f931a2450538789191504c6784f93a1e2478591319413e56a700224785413e4c610980078591504f9318b86001e1645413e4c6069a2478541319913e5bf7785913e4c689141969c00891e1644f9318546785413e4c6891915fde24784f93199150528789191504f9784c62ade2478541319913e4df7891913e4c678541845d91504f931a24786647
  | 9, 0, 0 => 0x891e1645413e4c66
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 617 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_192 : ∀ i, 192 ≤ i → i < 256 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_256 : ∀ i, 256 ≤ i → i < 320 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_320 : ∀ i, 320 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_384 : ∀ i, 384 ≤ i → i < 448 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_448 : ∀ i, 448 ≤ i → i < 512 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_512 : ∀ i, 512 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_576 : ∀ i, 576 ≤ i → i < 617 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 41 576 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 617 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 (range_split wireD_ok_all_192 wireD_ok_all_256))) (range_split (range_split wireD_ok_all_320 wireD_ok_all_384) (range_split wireD_ok_all_448 (range_split wireD_ok_all_512 wireD_ok_all_576))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 617 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 617 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 163 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 160 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 163 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1242 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1232 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1242 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608)))))) (range_split (range_split (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752)))) (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832))) (range_split (range_split z6_848 z6_864) (range_split z6_880 (range_split z6_896 z6_912))))) (range_split (range_split (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072)))) (range_split (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152))) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_896 : ∀ i, 896 ≤ i → i < 907 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 896 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 907 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 32 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78245__k10_aux

theorem PEqualNP.Outside.V_meta_78245__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020441319360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78245__k10_aux.upper, PEqualNP.Outside.V_meta_78245__k10_aux.lower⟩
