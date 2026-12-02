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

namespace PEqualNP.Outside.V_meta_126243__k10_aux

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

def dom_24 : Nat := 0x10100000101
def goal_24 : Nat := 0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff
def roots_24 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xff00ff0088ff88ffff00ff0088ff88ffff00ff0088ff88ffff00ff0088ff88ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x80f080f080f080f080f080f080f080f080f080f080f080f080f080f080f080f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_28 : Nat := 0x111100001111
def goal_28 : Nat := 0xff00ff00000f000fff00ff00000f000fff00ff00000f000fff00ff00000f000f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xff00ff00080f080fff00ff00080f080fff00ff00080f080fff00ff00080f080f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x11110000000000001111
def goal_44 : Nat := 0xf0fff0fff0fff0ff000f000f000f000ff0fff0fff0fff0ff000f000f000f000f
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xf8fff8fff8fff8ff080f080f080f080ff8fff8fff8fff8ff080f080f080f080f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xffffffff88ff88ffff00ff0088ff88ffffffffff88ff88ffff00ff0088ff88ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_56 : Nat := 0x101000001010000010100000101
def goal_56 : Nat := 0xffffffff00ff00ffff00ff0000ff00ffffffffff00ff00ffff00ff0000ff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0x1111000011110000111100001111
def goal_60 : Nat := 0xfffffffff0fff0ffff00ff00000f000ffffffffff0fff0ffff00ff00000f000f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xfffffffff8fff8ffff00ff00080f080ffffffffff8fff8ffff00ff00080f080f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S24_pairsG : List (Nat × Nat) := [(8, 0), (8, 40), (32, 40), (32, 0)]
def S24_r1sG : List Nat := [8, 8, 32, 32]
def S24_r2sG : List Nat := [0, 40, 40, 0]
def S24_mpG : Nat := 0xf
def S24_pool6G : List Nat := []
def S24_xsM : List Nat := roots_24.map (· &&& dom_24)
def S24_goalM : Nat := goal_24 &&& dom_24
def S24_NN : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 0
def S24_stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x1
  | 2, 0, 0 => 0x1
  | 3, 0, 0 => 0x1
  | _, _, _ => 0
def S24_stateW : Nat → Nat
  | 1 => 5
  | 2 => 5
  | 3 => 5
  | _ => 0
def S24_GT : Nat → Nat
  | 2 => 0x200
  | _ => 0
def S24_GB : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0
def S24_symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def S24_ori (zs : List Nat) : List Nat := pickMin 0 zs S24_symsG zs (hk 0 zs)
def S24_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S24_symsG.getD (k - 1) []))
def S24_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S24_stateB s (j / 1024) (j / 64 % 16)) (S24_stateW s) (j % 64)
    if c &&& 1 == 1 then S24_symA ((c >>> 1) &&& 3) S24_xsM else S24_symA ((c >>> 1) &&& 3) (stepS dom_24 (frcN (c >>> (3 + S24_GB s)) (S24_SF f (s + 1))) (fld (S24_GT s) 12 ((c >>> 3) &&& ((1 <<< S24_GB s) - 1)) <<< 1))
def S24_S (s j : Nat) : List Nat := frcN j (S24_SF 6 s)
def S24_SS (s j : Nat) : List Nat := S24_S s j
def S24_SD (s j : Nat) : List (Nat × Nat × Nat) := (S24_SS s j).map (fun w => (w, projBit S24_r1sG w, projBit S24_r2sG w))
theorem S24_SD_eq (s j : Nat) : S24_SD s j = (S24_SS s j).map (fun w => (w, projBit S24_r1sG w, projBit S24_r2sG w)) := rfl

def S24_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S24_S s i))
def S24_NS : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0
def S24_SP : Nat → Nat → Nat
  | 1, 0 => 0x109f7df7
  | 2, 0 => 0x109f7df7
  | 3, 0 => 0x109f7df7
  | _, _ => 0
def S24_spAt (s q : Nat) : Nat := fld (S24_SP s (q / 64)) 32 (q % 64)
def S24_idxH (s h : Nat) : Nat := let q := bsr (S24_spAt s) h 3 0 (S24_NS s); bsr (S24_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S24_NN s))
def S24_idx (s : Nat) (zs : List Nat) : Nat := S24_idxH s (hk 0 zs)
def S24_CN : Nat → Nat
  | _ => 0
def S24_CH : Nat → Nat → Nat
  | _, _ => 0
def S24_CV : Nat → Nat → Nat
  | _, _ => 0
def S24_CB : Nat → Nat
  | _ => 0
def S24_CW : Nat → Nat
  | _ => 0
def S24_chAt (s i : Nat) : Nat := fld (S24_CH s (i / 64)) (S24_CB s) (i % 64)
def S24_cvAt (s i : Nat) : Nat := let c := fld (S24_CV s (i / 64)) (S24_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S24_cidxH (s h : Nat) : Nat := bsr (S24_chAt s) (h >>> (32 - S24_CB s)) 1 0 (S24_CN s)
def S24_cidx (s : Nat) (zs : List Nat) : Nat := S24_cidxH s (hk 0 zs)
def S24_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S24_armL : List (Nat × Nat × List Nat) := []
def S24_cutK (s : Nat) (ws : List Nat) : Bool := S24_armL.any (fun a => S24_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S24_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S24_cidxH s h
  !(foundH S24_SS S24_NN S24_htAt S24_idxH s h ws) && ((List.range 3).any (fun k => S24_chAt s (i - k) == h >>> (32 - S24_CB s) && S24_checkCutByIdx s ws (S24_cvAt s (i - k))) || S24_cutK s ws)

def S24_cutHit (s : Nat) (ws : List Nat) : Bool := S24_cutHitH s (hk 0 ws) ws

theorem S24_ccb_sound {u ys hint} (hc : S24_checkCutByIdx u ys hint = true) : ¬ RunD dom_24 S24_goalM u ys := by
  unfold S24_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S24_cutHitH_sound {u ys} (h : S24_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_24 S24_goalM u ys := by
  unfold S24_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S24_ccb_sound hj.2
  · unfold S24_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S24_ccb_sound hj
theorem S24_cutHit_sound {u ys} (h : S24_cutHit u ys = true) : ¬ RunD dom_24 S24_goalM u ys := S24_cutHitH_sound h

theorem S24_symsG_ok : S24_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_24 == dom_24) && (applyMoves ms S24_goalM == S24_goalM)) = true := by decide +kernel
theorem S24_ori_ok {u ys} (h : RunD dom_24 S24_goalM u ys) : RunD dom_24 S24_goalM u (S24_ori ys) :=
  pickMin_runD 0 ys h S24_symsG ys (hk 0 ys) S24_symsG_ok h

def S24_Z (s : Nat) := bar dom_24 S24_goalM S24_pairsG S24_r1sG S24_r2sG S24_mpG S24_SD S24_SS S24_NN S24_htAt S24_idxH S24_ori 0 S24_pool6G S24_cutHitH s
private theorem S24_z0 : ∀ i, 0 ≤ i → i < 0 → S24_Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S24_z1 : ∀ i, 0 ≤ i → i < 1 → S24_Z 1 i = true := span_ok (by decide +kernel : span (S24_Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S24_z2 : ∀ i, 0 ≤ i → i < 2 → S24_Z 2 i = true := span_ok (by decide +kernel : span (S24_Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S24_z3 : ∀ i, 0 ≤ i → i < 1 → S24_Z 3 i = true := span_ok (by decide +kernel : span (S24_Z 3) 1 0 = true)
theorem S24_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S24_NN s, S24_Z s i = true := by
  interval_cases s
  · exact fun i hi => S24_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S24_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S24_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S24_z3 i (Nat.zero_le i) hi
def S24_RootG (s : Nat) : Bool :=
  scr dom_24 S24_goalM s S24_pool6G S24_xsM || S24_cutHit s (S24_ori S24_xsM) || found S24_SS S24_NN S24_idx s (S24_ori S24_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S24_rootChecked : span S24_RootG 3 1 = true := by decide +kernel

theorem S24_proper_failG : ∀ zs ∈ S24_xsM.sublists, zs ≠ S24_xsM → unorientedCov S24_pairsG zs = false := by decide +kernel

theorem S24_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_24 S24_goalM s S24_xsM) : False := by
  have hmin : 1 ≤ s := by
    have hl := run_len h; change 2 ≤ s + 1 at hl; omega
  have hr := span_ok S24_rootChecked s hmin (by omega)
  unfold S24_RootG at hr
  rw [scr_no S24_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S24_cutHit_sound hcut (S24_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S24_SD_eq (by decide +kernel) S24_ori_ok S24_cutHitH_sound S24_checked s hs _ hf.1 (Run.perm hf.2 (S24_ori_ok h))

theorem S24_noCircuit : Lower dom_24 roots_24 goal_24 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_24 goal_24 := by
    have h0 : isConstB dom_24 goal_24 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S24_xsM ∧ ws.Perm zs := by
    refine ⟨S24_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S24_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S24_xsM
  · subst heq; exact S24_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S24_pairsG (by decide +kernel) hrun'
    have hbad := S24_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_24 : Lower dom_24 roots_24 goal_24 4 := S24_noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 10, 11), (0xc0c00000c0c, 9, 11)] (by decide +kernel) (by decide +kernel) low_24

def S11_pairsG : List (Nat × Nat) := [(8, 0), (9, 11), (9, 1), (10, 11), (10, 2)]
def S11_r1sG : List Nat := [8, 9, 9, 10, 10]
def S11_r2sG : List Nat := [0, 11, 1, 11, 2]
def S11_mpG : Nat := 0x1f
def S11_pool6G : List Nat := []
def S11_xsM : List Nat := roots_11.map (· &&& dom_11)
def S11_goalM : Nat := goal_11 &&& dom_11
def S11_NN : Nat → Nat
  | 2 => 1
  | _ => 0
def S11_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1
  | _, _, _ => 0
def S11_stateW : Nat → Nat
  | 2 => 4
  | _ => 0
def S11_GT : Nat → Nat
  | _ => 0
def S11_GB : Nat → Nat
  | 2 => 1
  | _ => 0
def S11_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
def S11_ori (zs : List Nat) : List Nat := pickMin 0 zs S11_symsG zs (hk 0 zs)
def S11_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S11_symsG.getD (k - 1) []))
def S11_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S11_stateB s (j / 1024) (j / 64 % 16)) (S11_stateW s) (j % 64)
    if c &&& 1 == 1 then S11_symA ((c >>> 1) &&& 1) S11_xsM else S11_symA ((c >>> 1) &&& 1) (stepS dom_11 (frcN (c >>> (2 + S11_GB s)) (S11_SF f (s + 1))) (fld (S11_GT s) 12 ((c >>> 2) &&& ((1 <<< S11_GB s) - 1)) <<< 1))
def S11_S (s j : Nat) : List Nat := frcN j (S11_SF 5 s)
def S11_SS (s j : Nat) : List Nat := S11_S s j
def S11_SD (s j : Nat) : List (Nat × Nat × Nat) := (S11_SS s j).map (fun w => (w, projBit S11_r1sG w, projBit S11_r2sG w))
theorem S11_SD_eq (s j : Nat) : S11_SD s j = (S11_SS s j).map (fun w => (w, projBit S11_r1sG w, projBit S11_r2sG w)) := rfl

def S11_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S11_S s i))
def S11_NS : Nat → Nat
  | 2 => 1
  | _ => 0
def S11_SP : Nat → Nat → Nat
  | 2, 0 => 0x183c7911
  | _, _ => 0
def S11_spAt (s q : Nat) : Nat := fld (S11_SP s (q / 64)) 32 (q % 64)
def S11_idxH (s h : Nat) : Nat := let q := bsr (S11_spAt s) h 2 0 (S11_NS s); bsr (S11_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S11_NN s))
def S11_idx (s : Nat) (zs : List Nat) : Nat := S11_idxH s (hk 0 zs)
def S11_CN : Nat → Nat
  | _ => 0
def S11_CH : Nat → Nat → Nat
  | _, _ => 0
def S11_CV : Nat → Nat → Nat
  | _, _ => 0
def S11_CB : Nat → Nat
  | _ => 0
def S11_CW : Nat → Nat
  | _ => 0
def S11_chAt (s i : Nat) : Nat := fld (S11_CH s (i / 64)) (S11_CB s) (i % 64)
def S11_cvAt (s i : Nat) : Nat := let c := fld (S11_CV s (i / 64)) (S11_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S11_cidxH (s h : Nat) : Nat := bsr (S11_chAt s) (h >>> (32 - S11_CB s)) 1 0 (S11_CN s)
def S11_cidx (s : Nat) (zs : List Nat) : Nat := S11_cidxH s (hk 0 zs)
def S11_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S11_armL : List (Nat × Nat × List Nat) := []
def S11_cutK (s : Nat) (ws : List Nat) : Bool := S11_armL.any (fun a => S11_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S11_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S11_cidxH s h
  !(foundH S11_SS S11_NN S11_htAt S11_idxH s h ws) && ((List.range 3).any (fun k => S11_chAt s (i - k) == h >>> (32 - S11_CB s) && S11_checkCutByIdx s ws (S11_cvAt s (i - k))) || S11_cutK s ws)

def S11_cutHit (s : Nat) (ws : List Nat) : Bool := S11_cutHitH s (hk 0 ws) ws

theorem S11_ccb_sound {u ys hint} (hc : S11_checkCutByIdx u ys hint = true) : ¬ RunD dom_11 S11_goalM u ys := by
  unfold S11_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S11_cutHitH_sound {u ys} (h : S11_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 S11_goalM u ys := by
  unfold S11_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S11_ccb_sound hj.2
  · unfold S11_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S11_ccb_sound hj
theorem S11_cutHit_sound {u ys} (h : S11_cutHit u ys = true) : ¬ RunD dom_11 S11_goalM u ys := S11_cutHitH_sound h

theorem S11_symsG_ok : S11_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms S11_goalM == S11_goalM)) = true := by decide +kernel
theorem S11_ori_ok {u ys} (h : RunD dom_11 S11_goalM u ys) : RunD dom_11 S11_goalM u (S11_ori ys) :=
  pickMin_runD 0 ys h S11_symsG ys (hk 0 ys) S11_symsG_ok h

def S11_Z (s : Nat) := bar dom_11 S11_goalM S11_pairsG S11_r1sG S11_r2sG S11_mpG S11_SD S11_SS S11_NN S11_htAt S11_idxH S11_ori 0 S11_pool6G S11_cutHitH s
private theorem S11_z0 : ∀ i, 0 ≤ i → i < 0 → S11_Z 0 i = true := by omega
private theorem S11_z1 : ∀ i, 0 ≤ i → i < 0 → S11_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S11_z2 : ∀ i, 0 ≤ i → i < 1 → S11_Z 2 i = true := span_ok (by decide +kernel : span (S11_Z 2) 1 0 = true)
theorem S11_checked (s : Nat) (hs : s ≤ 2) : ∀ i < S11_NN s, S11_Z s i = true := by
  interval_cases s
  · exact fun i hi => S11_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S11_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S11_z2 i (Nat.zero_le i) hi
def S11_RootG (s : Nat) : Bool :=
  scr dom_11 S11_goalM s S11_pool6G S11_xsM || S11_cutHit s (S11_ori S11_xsM) || found S11_SS S11_NN S11_idx s (S11_ori S11_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S11_rootChecked : span S11_RootG 1 2 = true := by decide +kernel

theorem S11_proper_failG : ∀ zs ∈ S11_xsM.sublists, zs ≠ S11_xsM → unorientedCov S11_pairsG zs = false := by decide +kernel

theorem S11_noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_11 S11_goalM s S11_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok S11_rootChecked s hmin (by omega)
  unfold S11_RootG at hr
  rw [scr_no S11_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S11_cutHit_sound hcut (S11_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S11_SD_eq (by decide +kernel) S11_ori_ok S11_cutHitH_sound S11_checked s hs _ hf.1 (Run.perm hf.2 (S11_ori_ok h))

theorem S11_noCircuit : Lower dom_11 roots_11 goal_11 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S11_xsM ∧ ws.Perm zs := by
    refine ⟨S11_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S11_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S11_xsM
  · subst heq; exact S11_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S11_pairsG (by decide +kernel) hrun'
    have hbad := S11_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_11 : Lower dom_11 roots_11 goal_11 3 := S11_noCircuit

def S15_pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (7, 3), (8, 0), (9, 11), (9, 1), (10, 11), (10, 2), (15, 11)]
def S15_r1sG : List Nat := [4, 5, 6, 7, 8, 9, 9, 10, 10, 15]
def S15_r2sG : List Nat := [0, 1, 2, 3, 0, 11, 1, 11, 2, 11]
def S15_mpG : Nat := 0x3ff
def S15_pool6G : List Nat := []
def S15_xsM : List Nat := roots_15.map (· &&& dom_15)
def S15_goalM : Nat := goal_15 &&& dom_15
def S15_NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1
  | _, _, _ => 0
def S15_stateW : Nat → Nat
  | 3 => 4
  | 4 => 4
  | _ => 0
def S15_GT : Nat → Nat
  | 3 => 0x10
  | _ => 0
def S15_GB : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S15_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
def S15_ori (zs : List Nat) : List Nat := pickMin 0 zs S15_symsG zs (hk 0 zs)
def S15_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S15_symsG.getD (k - 1) []))
def S15_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S15_stateB s (j / 1024) (j / 64 % 16)) (S15_stateW s) (j % 64)
    if c &&& 1 == 1 then S15_symA ((c >>> 1) &&& 1) S15_xsM else S15_symA ((c >>> 1) &&& 1) (stepS dom_15 (frcN (c >>> (2 + S15_GB s)) (S15_SF f (s + 1))) (fld (S15_GT s) 12 ((c >>> 2) &&& ((1 <<< S15_GB s) - 1)) <<< 1))
def S15_S (s j : Nat) : List Nat := frcN j (S15_SF 7 s)
def S15_SS (s j : Nat) : List Nat := S15_S s j
def S15_SD (s j : Nat) : List (Nat × Nat × Nat) := (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w))
theorem S15_SD_eq (s j : Nat) : S15_SD s j = (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl

def S15_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S15_S s i))
def S15_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S15_SP : Nat → Nat → Nat
  | 3, 0 => 0x28491372
  | 4, 0 => 0x57e3d3b0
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
  | 0 => checkCutEntry dom_11 roots_11 3 s ws hint
  | _ => false
def S15_armL : List (Nat × Nat × List Nat) := [(0, dom_11, roots_11)]
def S15_cutK (s : Nat) (ws : List Nat) : Bool := S15_armL.any (fun a => S15_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S15_cidxH s h
  !(foundH S15_SS S15_NN S15_htAt S15_idxH s h ws) && ((List.range 3).any (fun k => S15_chAt s (i - k) == h >>> (32 - S15_CB s) && S15_checkCutByIdx s ws (S15_cvAt s (i - k))) || S15_cutK s ws)

def S15_cutHit (s : Nat) (ws : List Nat) : Bool := S15_cutHitH s (hk 0 ws) ws

theorem S15_ccb_sound {u ys hint} (hc : S15_checkCutByIdx u ys hint = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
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

theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x101000001010, 0, 4)] (by decide +kernel) (by decide +kernel) low_24

def S31_pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (7, 3), (8, 0), (8, 40), (9, 11), (9, 1), (9, 41), (10, 11), (10, 2), (10, 42), (12, 44), (13, 45), (14, 46), (15, 11), (15, 47), (32, 40), (32, 0), (33, 41), (33, 1), (34, 42), (34, 2), (35, 43), (35, 3), (36, 44), (37, 45), (38, 46), (39, 47)]
def S31_r1sG : List Nat := [4, 5, 6, 7, 8, 8, 9, 9, 9, 10, 10, 10, 12, 13, 14, 15, 15, 32, 32, 33, 33, 34, 34, 35, 35, 36, 37, 38, 39]
def S31_r2sG : List Nat := [0, 1, 2, 3, 0, 40, 11, 1, 41, 11, 2, 42, 44, 45, 46, 11, 47, 40, 0, 41, 1, 42, 2, 43, 3, 44, 45, 46, 47]
def S31_mpG : Nat := 0x1fffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 4 => 9
  | 5 => 15
  | 6 => 7
  | 7 => 1
  | _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c01a2a05008022b04810
  | 5, 0, 0 => 0x171b150685580880621b0902026040c868
  | 6, 0, 0 => 0x1810850c012
  | 7, 0, 0 => 0x1
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 4 => 9
  | 5 => 9
  | 6 => 6
  | 7 => 4
  | _ => 0
def S31_GT : Nat → Nat
  | 4 => 0x830520510233200120
  | 5 => 0xd32931930840622520510244233222200120
  | 6 => 0xd43942940633244233010
  | _ => 0
def S31_GB : Nat → Nat
  | 4 => 3
  | 5 => 4
  | 6 => 3
  | 7 => 1
  | _ => 0
def S31_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
def S31_ori (zs : List Nat) : List Nat := pickMin 0 zs S31_symsG zs (hk 0 zs)
def S31_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S31_symsG.getD (k - 1) []))
def S31_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S31_stateB s (j / 1024) (j / 64 % 16)) (S31_stateW s) (j % 64)
    if c &&& 1 == 1 then S31_symA ((c >>> 1) &&& 1) S31_xsM else S31_symA ((c >>> 1) &&& 1) (stepS dom_31 (frcN (c >>> (2 + S31_GB s)) (S31_SF f (s + 1))) (fld (S31_GT s) 12 ((c >>> 2) &&& ((1 <<< S31_GB s) - 1)) <<< 1))
def S31_S (s j : Nat) : List Nat := frcN j (S31_SF 10 s)
def S31_SS (s j : Nat) : List Nat := S31_S s j
def S31_SD (s j : Nat) : List (Nat × Nat × Nat) := (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w))
theorem S31_SD_eq (s j : Nat) : S31_SD s j = (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl

def S31_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S31_S s i))
def S31_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def S31_SP : Nat → Nat → Nat
  | 4, 0 => 0xa143619
  | 5, 0 => 0x131491e4
  | 6, 0 => 0x790991c9
  | 7, 0 => 0x3b576e79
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
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 3 => checkCutEntry dom_24 roots_24 4 s ws hint
  | _ => false
def S31_armL : List (Nat × Nat × List Nat) := [(0, dom_27, roots_27), (1, dom_15, roots_15), (2, dom_28, roots_28), (3, dom_24, roots_24)]
def S31_cutK (s : Nat) (ws : List Nat) : Bool := S31_armL.any (fun a => S31_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S31_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S31_cidxH s h
  !(foundH S31_SS S31_NN S31_htAt S31_idxH s h ws) && ((List.range 3).any (fun k => S31_chAt s (i - k) == h >>> (32 - S31_CB s) && S31_checkCutByIdx s ws (S31_cvAt s (i - k))) || S31_cutK s ws)

def S31_cutHit (s : Nat) (ws : List Nat) : Bool := S31_cutHitH s (hk 0 ws) ws

theorem S31_ccb_sound {u ys hint} (hc : S31_checkCutByIdx u ys hint = true) : ¬ RunD dom_31 S31_goalM u ys := by
  unfold S31_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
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
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 0 → S31_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 9 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 15 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6 : ∀ i, 0 ≤ i → i < 7 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 7 0 = true)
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

def S44_pairsG : List (Nat × Nat) := [(4, 0), (4, 68), (8, 0), (12, 76), (72, 76), (72, 64)]
def S44_r1sG : List Nat := [4, 4, 8, 12, 72, 72]
def S44_r2sG : List Nat := [0, 68, 0, 76, 76, 64]
def S44_mpG : Nat := 0x3f
def S44_pool6G : List Nat := []
def S44_xsM : List Nat := roots_44.map (· &&& dom_44)
def S44_goalM : Nat := goal_44 &&& dom_44
def S44_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def S44_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x3
  | 3, 0, 0 => 0x3
  | _, _, _ => 0
def S44_stateW : Nat → Nat
  | 2 => 4
  | 3 => 4
  | _ => 0
def S44_GT : Nat → Nat
  | _ => 0
def S44_GB : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def S44_symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xffffffffffffffff0000000000000000ffffffffffffffff, 64), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
def S44_ori (zs : List Nat) : List Nat := pickMin 0 zs S44_symsG zs (hk 0 zs)
def S44_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S44_symsG.getD (k - 1) []))
def S44_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S44_stateB s (j / 1024) (j / 64 % 16)) (S44_stateW s) (j % 64)
    if c &&& 1 == 1 then S44_symA ((c >>> 1) &&& 1) S44_xsM else S44_symA ((c >>> 1) &&& 1) (stepS dom_44 (frcN (c >>> (2 + S44_GB s)) (S44_SF f (s + 1))) (fld (S44_GT s) 12 ((c >>> 2) &&& ((1 <<< S44_GB s) - 1)) <<< 1))
def S44_S (s j : Nat) : List Nat := frcN j (S44_SF 6 s)
def S44_SS (s j : Nat) : List Nat := S44_S s j
def S44_SD (s j : Nat) : List (Nat × Nat × Nat) := (S44_SS s j).map (fun w => (w, projBit S44_r1sG w, projBit S44_r2sG w))
theorem S44_SD_eq (s j : Nat) : S44_SD s j = (S44_SS s j).map (fun w => (w, projBit S44_r1sG w, projBit S44_r2sG w)) := rfl

def S44_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S44_S s i))
def S44_NS : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def S44_SP : Nat → Nat → Nat
  | 2, 0 => 0x666a579c
  | 3, 0 => 0x666a579c
  | _, _ => 0
def S44_spAt (s q : Nat) : Nat := fld (S44_SP s (q / 64)) 32 (q % 64)
def S44_idxH (s h : Nat) : Nat := let q := bsr (S44_spAt s) h 2 0 (S44_NS s); bsr (S44_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S44_NN s))
def S44_idx (s : Nat) (zs : List Nat) : Nat := S44_idxH s (hk 0 zs)
def S44_CN : Nat → Nat
  | _ => 0
def S44_CH : Nat → Nat → Nat
  | _, _ => 0
def S44_CV : Nat → Nat → Nat
  | _, _ => 0
def S44_CB : Nat → Nat
  | _ => 0
def S44_CW : Nat → Nat
  | _ => 0
def S44_chAt (s i : Nat) : Nat := fld (S44_CH s (i / 64)) (S44_CB s) (i % 64)
def S44_cvAt (s i : Nat) : Nat := let c := fld (S44_CV s (i / 64)) (S44_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S44_cidxH (s h : Nat) : Nat := bsr (S44_chAt s) (h >>> (32 - S44_CB s)) 1 0 (S44_CN s)
def S44_cidx (s : Nat) (zs : List Nat) : Nat := S44_cidxH s (hk 0 zs)
def S44_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S44_armL : List (Nat × Nat × List Nat) := []
def S44_cutK (s : Nat) (ws : List Nat) : Bool := S44_armL.any (fun a => S44_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S44_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S44_cidxH s h
  !(foundH S44_SS S44_NN S44_htAt S44_idxH s h ws) && ((List.range 3).any (fun k => S44_chAt s (i - k) == h >>> (32 - S44_CB s) && S44_checkCutByIdx s ws (S44_cvAt s (i - k))) || S44_cutK s ws)

def S44_cutHit (s : Nat) (ws : List Nat) : Bool := S44_cutHitH s (hk 0 ws) ws

theorem S44_ccb_sound {u ys hint} (hc : S44_checkCutByIdx u ys hint = true) : ¬ RunD dom_44 S44_goalM u ys := by
  unfold S44_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S44_cutHitH_sound {u ys} (h : S44_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 S44_goalM u ys := by
  unfold S44_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S44_ccb_sound hj.2
  · unfold S44_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S44_ccb_sound hj
theorem S44_cutHit_sound {u ys} (h : S44_cutHit u ys = true) : ¬ RunD dom_44 S44_goalM u ys := S44_cutHitH_sound h

theorem S44_symsG_ok : S44_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms S44_goalM == S44_goalM)) = true := by decide +kernel
theorem S44_ori_ok {u ys} (h : RunD dom_44 S44_goalM u ys) : RunD dom_44 S44_goalM u (S44_ori ys) :=
  pickMin_runD 0 ys h S44_symsG ys (hk 0 ys) S44_symsG_ok h

def S44_Z (s : Nat) := bar dom_44 S44_goalM S44_pairsG S44_r1sG S44_r2sG S44_mpG S44_SD S44_SS S44_NN S44_htAt S44_idxH S44_ori 0 S44_pool6G S44_cutHitH s
private theorem S44_z0 : ∀ i, 0 ≤ i → i < 0 → S44_Z 0 i = true := by omega
private theorem S44_z1 : ∀ i, 0 ≤ i → i < 0 → S44_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S44_z2 : ∀ i, 0 ≤ i → i < 1 → S44_Z 2 i = true := span_ok (by decide +kernel : span (S44_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S44_z3 : ∀ i, 0 ≤ i → i < 1 → S44_Z 3 i = true := span_ok (by decide +kernel : span (S44_Z 3) 1 0 = true)
theorem S44_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S44_NN s, S44_Z s i = true := by
  interval_cases s
  · exact fun i hi => S44_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S44_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S44_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S44_z3 i (Nat.zero_le i) hi
def S44_RootG (s : Nat) : Bool :=
  scr dom_44 S44_goalM s S44_pool6G S44_xsM || S44_cutHit s (S44_ori S44_xsM) || found S44_SS S44_NN S44_idx s (S44_ori S44_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S44_rootChecked : span S44_RootG 2 2 = true := by decide +kernel

theorem S44_proper_failG : ∀ zs ∈ S44_xsM.sublists, zs ≠ S44_xsM → unorientedCov S44_pairsG zs = false := by decide +kernel

theorem S44_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 S44_goalM s S44_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok S44_rootChecked s hmin (by omega)
  unfold S44_RootG at hr
  rw [scr_no S44_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S44_cutHit_sound hcut (S44_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S44_SD_eq (by decide +kernel) S44_ori_ok S44_cutHitH_sound S44_checked s hs _ hf.1 (Run.perm hf.2 (S44_ori_ok h))

theorem S44_noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S44_xsM ∧ ws.Perm zs := by
    refine ⟨S44_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S44_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S44_xsM
  · subst heq; exact S44_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S44_pairsG (by decide +kernel) hrun'
    have hbad := S44_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S44_noCircuit

def S47_pairsG : List (Nat × Nat) := [(4, 0), (4, 68), (5, 1), (5, 69), (6, 2), (6, 70), (7, 3), (7, 71), (8, 0), (9, 11), (9, 1), (10, 11), (10, 2), (12, 76), (13, 77), (14, 78), (15, 11), (15, 79), (72, 76), (72, 64), (73, 75), (73, 77), (73, 65), (74, 75), (74, 78), (74, 66)]
def S47_r1sG : List Nat := [4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 12, 13, 14, 15, 15, 72, 72, 73, 73, 73, 74, 74, 74]
def S47_r2sG : List Nat := [0, 68, 1, 69, 2, 70, 3, 71, 0, 11, 1, 11, 2, 76, 77, 78, 11, 79, 76, 64, 75, 77, 65, 75, 78, 66]
def S47_mpG : Nat := 0x3ffffff
def S47_pool6G : List Nat := []
def S47_xsM : List Nat := roots_47.map (· &&& dom_47)
def S47_goalM : Nat := goal_47 &&& dom_47
def S47_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | _ => 0
def S47_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x18
  | 4, 0, 0 => 0x830400
  | 5, 0, 0 => 0xc108480
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S47_stateW : Nat → Nat
  | 3 => 5
  | 4 => 7
  | 5 => 6
  | 6 => 4
  | _ => 0
def S47_GT : Nat → Nat
  | 3 => 0x110
  | 4 => 0x910521222211
  | 5 => 0x920532233222010
  | _ => 0
def S47_GB : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def S47_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
def S47_ori (zs : List Nat) : List Nat := pickMin 0 zs S47_symsG zs (hk 0 zs)
def S47_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S47_symsG.getD (k - 1) []))
def S47_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S47_stateB s (j / 1024) (j / 64 % 16)) (S47_stateW s) (j % 64)
    if c &&& 1 == 1 then S47_symA ((c >>> 1) &&& 1) S47_xsM else S47_symA ((c >>> 1) &&& 1) (stepS dom_47 (frcN (c >>> (2 + S47_GB s)) (S47_SF f (s + 1))) (fld (S47_GT s) 12 ((c >>> 2) &&& ((1 <<< S47_GB s) - 1)) <<< 1))
def S47_S (s j : Nat) : List Nat := frcN j (S47_SF 9 s)
def S47_SS (s j : Nat) : List Nat := S47_S s j
def S47_SD (s j : Nat) : List (Nat × Nat × Nat) := (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w))
theorem S47_SD_eq (s j : Nat) : S47_SD s j = (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w)) := rfl

def S47_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S47_S s i))
def S47_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S47_SP : Nat → Nat → Nat
  | 3, 0 => 0x233dc71a
  | 4, 0 => 0x2629c4a2
  | 5, 0 => 0x17035c54
  | 6, 0 => 0x8d990af8
  | _, _ => 0
def S47_spAt (s q : Nat) : Nat := fld (S47_SP s (q / 64)) 32 (q % 64)
def S47_idxH (s h : Nat) : Nat := let q := bsr (S47_spAt s) h 4 0 (S47_NS s); bsr (S47_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S47_NN s))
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
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def S47_armL : List (Nat × Nat × List Nat) := [(0, dom_15, roots_15), (1, dom_44, roots_44)]
def S47_cutK (s : Nat) (ws : List Nat) : Bool := S47_armL.any (fun a => S47_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S47_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S47_cidxH s h
  !(foundH S47_SS S47_NN S47_htAt S47_idxH s h ws) && ((List.range 3).any (fun k => S47_chAt s (i - k) == h >>> (32 - S47_CB s) && S47_checkCutByIdx s ws (S47_cvAt s (i - k))) || S47_cutK s ws)

def S47_cutHit (s : Nat) (ws : List Nat) : Bool := S47_cutHitH s (hk 0 ws) ws

theorem S47_ccb_sound {u ys hint} (hc : S47_checkCutByIdx u ys hint = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z3 : ∀ i, 0 ≤ i → i < 1 → S47_Z 3 i = true := span_ok (by decide +kernel : span (S47_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z4 : ∀ i, 0 ≤ i → i < 4 → S47_Z 4 i = true := span_ok (by decide +kernel : span (S47_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z5 : ∀ i, 0 ≤ i → i < 5 → S47_Z 5 i = true := span_ok (by decide +kernel : span (S47_Z 5) 5 0 = true)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000a0a00000a0a, 10, 11), (0xc0c00000c0c00000c0c00000c0c, 9, 11), (0xf0f00000f0f0000000000000000, 32, 96)] (by decide +kernel) (by decide +kernel) low_24

theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x101000001010000000000000000, 32, 96)] (by decide +kernel) (by decide +kernel) low_24

def S60_pairsG : List (Nat × Nat) := [(4, 0), (4, 68), (8, 0), (8, 40), (12, 44), (12, 76), (32, 40), (32, 0), (32, 96), (36, 44), (36, 100), (72, 76), (72, 64), (72, 104)]
def S60_r1sG : List Nat := [4, 4, 8, 8, 12, 12, 32, 32, 32, 36, 36, 72, 72, 72]
def S60_r2sG : List Nat := [0, 68, 0, 40, 44, 76, 40, 0, 96, 44, 100, 76, 64, 104]
def S60_mpG : Nat := 0x3fff
def S60_pool6G : List Nat := []
def S60_xsM : List Nat := roots_60.map (· &&& dom_60)
def S60_goalM : Nat := goal_60 &&& dom_60
def S60_NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def S60_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20914
  | 5, 0, 0 => 0xc100210
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S60_stateW : Nat → Nat
  | 4 => 6
  | 5 => 6
  | 6 => 4
  | _ => 0
def S60_GT : Nat → Nat
  | 4 => 0x222200
  | 5 => 0xd21920611222211
  | _ => 0
def S60_GB : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 0
def S60_symsG : List (List (Nat × Nat)) := []
def S60_ori (zs : List Nat) : List Nat := pickMin 0 zs S60_symsG zs (hk 0 zs)
def S60_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S60_symsG.getD (k - 1) []))
def S60_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S60_stateB s (j / 1024) (j / 64 % 16)) (S60_stateW s) (j % 64)
    if c &&& 1 == 1 then S60_symA ((c >>> 1) &&& 1) S60_xsM else S60_symA ((c >>> 1) &&& 1) (stepS dom_60 (frcN (c >>> (2 + S60_GB s)) (S60_SF f (s + 1))) (fld (S60_GT s) 12 ((c >>> 2) &&& ((1 <<< S60_GB s) - 1)) <<< 1))
def S60_S (s j : Nat) : List Nat := frcN j (S60_SF 9 s)
def S60_SS (s j : Nat) : List Nat := S60_S s j
def S60_SD (s j : Nat) : List (Nat × Nat × Nat) := (S60_SS s j).map (fun w => (w, projBit S60_r1sG w, projBit S60_r2sG w))
theorem S60_SD_eq (s j : Nat) : S60_SD s j = (S60_SS s j).map (fun w => (w, projBit S60_r1sG w, projBit S60_r2sG w)) := rfl

def S60_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S60_S s i))
def S60_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S60_SP : Nat → Nat → Nat
  | 4, 0 => 0x3fa0cc83
  | 5, 0 => 0x3aea4290
  | 6, 0 => 0x4172534f
  | _, _ => 0
def S60_spAt (s q : Nat) : Nat := fld (S60_SP s (q / 64)) 32 (q % 64)
def S60_idxH (s h : Nat) : Nat := let q := bsr (S60_spAt s) h 4 0 (S60_NS s); bsr (S60_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S60_NN s))
def S60_idx (s : Nat) (zs : List Nat) : Nat := S60_idxH s (hk 0 zs)
def S60_CN : Nat → Nat
  | _ => 0
def S60_CH : Nat → Nat → Nat
  | _, _ => 0
def S60_CV : Nat → Nat → Nat
  | _, _ => 0
def S60_CB : Nat → Nat
  | _ => 0
def S60_CW : Nat → Nat
  | _ => 0
def S60_chAt (s i : Nat) : Nat := fld (S60_CH s (i / 64)) (S60_CB s) (i % 64)
def S60_cvAt (s i : Nat) : Nat := let c := fld (S60_CV s (i / 64)) (S60_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S60_cidxH (s h : Nat) : Nat := bsr (S60_chAt s) (h >>> (32 - S60_CB s)) 1 0 (S60_CN s)
def S60_cidx (s : Nat) (zs : List Nat) : Nat := S60_cidxH s (hk 0 zs)
def S60_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 2 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def S60_armL : List (Nat × Nat × List Nat) := [(0, dom_28, roots_28), (1, dom_56, roots_56), (2, dom_44, roots_44)]
def S60_cutK (s : Nat) (ws : List Nat) : Bool := S60_armL.any (fun a => S60_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S60_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S60_cidxH s h
  !(foundH S60_SS S60_NN S60_htAt S60_idxH s h ws) && ((List.range 3).any (fun k => S60_chAt s (i - k) == h >>> (32 - S60_CB s) && S60_checkCutByIdx s ws (S60_cvAt s (i - k))) || S60_cutK s ws)

def S60_cutHit (s : Nat) (ws : List Nat) : Bool := S60_cutHitH s (hk 0 ws) ws

theorem S60_ccb_sound {u ys hint} (hc : S60_checkCutByIdx u ys hint = true) : ¬ RunD dom_60 S60_goalM u ys := by
  unfold S60_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem S60_cutHitH_sound {u ys} (h : S60_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 S60_goalM u ys := by
  unfold S60_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S60_ccb_sound hj.2
  · unfold S60_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S60_ccb_sound hj
theorem S60_cutHit_sound {u ys} (h : S60_cutHit u ys = true) : ¬ RunD dom_60 S60_goalM u ys := S60_cutHitH_sound h

theorem S60_symsG_ok : S60_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms S60_goalM == S60_goalM)) = true := by decide +kernel
theorem S60_ori_ok {u ys} (h : RunD dom_60 S60_goalM u ys) : RunD dom_60 S60_goalM u (S60_ori ys) :=
  pickMin_runD 0 ys h S60_symsG ys (hk 0 ys) S60_symsG_ok h

def S60_Z (s : Nat) := bar dom_60 S60_goalM S60_pairsG S60_r1sG S60_r2sG S60_mpG S60_SD S60_SS S60_NN S60_htAt S60_idxH S60_ori 0 S60_pool6G S60_cutHitH s
private theorem S60_z0 : ∀ i, 0 ≤ i → i < 0 → S60_Z 0 i = true := by omega
private theorem S60_z1 : ∀ i, 0 ≤ i → i < 0 → S60_Z 1 i = true := by omega
private theorem S60_z2 : ∀ i, 0 ≤ i → i < 0 → S60_Z 2 i = true := by omega
private theorem S60_z3 : ∀ i, 0 ≤ i → i < 0 → S60_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z4 : ∀ i, 0 ≤ i → i < 3 → S60_Z 4 i = true := span_ok (by decide +kernel : span (S60_Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z5 : ∀ i, 0 ≤ i → i < 5 → S60_Z 5 i = true := span_ok (by decide +kernel : span (S60_Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z6 : ∀ i, 0 ≤ i → i < 1 → S60_Z 6 i = true := span_ok (by decide +kernel : span (S60_Z 6) 1 0 = true)
theorem S60_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S60_NN s, S60_Z s i = true := by
  interval_cases s
  · exact fun i hi => S60_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z6 i (Nat.zero_le i) hi
def S60_RootG (s : Nat) : Bool :=
  scr dom_60 S60_goalM s S60_pool6G S60_xsM || S60_cutHit s (S60_ori S60_xsM) || found S60_SS S60_NN S60_idx s (S60_ori S60_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S60_rootChecked : span S60_RootG 4 3 = true := by decide +kernel

theorem S60_proper_failG : ∀ zs ∈ S60_xsM.sublists, zs ≠ S60_xsM → unorientedCov S60_pairsG zs = false := by decide +kernel

theorem S60_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 S60_goalM s S60_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S60_rootChecked s hmin (by omega)
  unfold S60_RootG at hr
  rw [scr_no S60_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S60_cutHit_sound hcut (S60_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S60_SD_eq (by decide +kernel) S60_ori_ok S60_cutHitH_sound S60_checked s hs _ hf.1 (Run.perm hf.2 (S60_ori_ok h))

theorem S60_noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S60_xsM ∧ ws.Perm zs := by
    refine ⟨S60_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S60_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S60_xsM
  · subst heq; exact S60_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S60_pairsG (by decide +kernel) hrun'
    have hbad := S60_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S60_noCircuit

def S63_pairsG : List (Nat × Nat) := [(4, 0), (4, 68), (5, 1), (5, 69), (6, 2), (6, 70), (7, 3), (7, 71), (8, 0), (8, 40), (9, 11), (9, 1), (9, 41), (10, 11), (10, 2), (10, 42), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 11), (15, 47), (15, 79), (32, 40), (32, 0), (32, 96), (33, 41), (33, 1), (33, 97), (34, 42), (34, 2), (34, 98), (35, 43), (35, 3), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (72, 76), (72, 64), (72, 104), (73, 75), (73, 77), (73, 65), (73, 105), (74, 75), (74, 78), (74, 66), (74, 106)]
def S63_r1sG : List Nat := [4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 12, 12, 13, 13, 14, 14, 15, 15, 15, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 72, 72, 72, 73, 73, 73, 73, 74, 74, 74, 74]
def S63_r2sG : List Nat := [0, 68, 1, 69, 2, 70, 3, 71, 0, 40, 11, 1, 41, 11, 2, 42, 44, 76, 45, 77, 46, 78, 11, 47, 79, 40, 0, 96, 41, 1, 97, 42, 2, 98, 43, 3, 99, 44, 100, 45, 101, 46, 102, 47, 103, 76, 64, 104, 75, 77, 65, 105, 75, 78, 66, 106]
def S63_mpG : Nat := 0xffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 4 => 3
  | 5 => 54
  | 6 => 111
  | 7 => 58
  | 8 => 11
  | 9 => 1
  | _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x312e800
  | 5, 0, 0 => 0xd552e1412a10145473394ccd19202ca20c0cd633302c822021361abc2d220bcd81348ccca214cac43198d841744ba13320cd23324d610f026aa335cd221828a093520ca215a89462128849241c12b26c856e28389b42994ce61928829332c
  | 6, 0, 0 => 0x6df8d362dc081c6860d6cdd70c806832434b4b0c48d4a2a78b650c0c7cd332409d2b20a8b335c5c43918aa500122532834a09093810db024a151152114a86e1df171875b0c7c914aa746c9250c486a4461941d34a440248d54a82830d0426c510a10a21250224d283ea0ea3061cd0d24
  | 6, 0, 1 => 0x378cd523764ce43768de50c74cd933481e0319019b0b34b1637881cb0634de42d60c4c2f4844a9900bcd2a60544ad301c90b2a09b37308009404dc92114a103388e080624749b18ca8c251a451b72cccc2308
  | 7, 0, 0 => 0x1303841887a10a560191370460f00201e044204450300822228b13629a292af0bea505769012616a418a74ac13a4cc468a529445c3e8ef28a568818e61660aca200c0ce3a41c83b0ca2d01214180a404
  | 8, 0, 0 => 0x608204830a1c10a0004
  | 9, 0, 0 => 0x1
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 4 => 9
  | 5 => 14
  | 6 => 14
  | 7 => 11
  | 8 => 7
  | 9 => 4
  | _ => 0
def S63_GT : Nat → Nat
  | 4 => 0x140020
  | 5 => 0x942941930920831830540530520510441440244233211200150140130120032030021020
  | 6 => 0xd32d30d20c30952941940931930841840830633622600550531530521520510451450255244233222211200160141140131130120032030021
  | 7 => 0xd43d40d32d31d30d21c40951950942941940931930910850840644633622600530520510255244233222211200120
  | 8 => 0xd43d42d32942940920633244233222010
  | _ => 0
def S63_GB : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 5
  | 8 => 4
  | 9 => 1
  | _ => 0
def S63_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  | 4 => 1
  | 5 => 4
  | 6 => 7
  | 7 => 4
  | 8 => 1
  | 9 => 1
  | _ => 0
def S63_SP : Nat → Nat → Nat
  | 4, 0 => 0x25fa9d57
  | 5, 0 => 0xedbc0c5984a086513a8688a500e34983
  | 6, 0 => 0xc6a4bcaf9bda743785ce97db601432ac3d41954d1859c85e012eab93
  | 7, 0 => 0xc76a9f0d72ab66af24de649b03fb30e2
  | 8, 0 => 0x1a971b4c
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_spAt (s q : Nat) : Nat := fld (S63_SP s (q / 64)) 32 (q % 64)
def S63_idxH (s h : Nat) : Nat := let q := bsr (S63_spAt s) h 8 0 (S63_NS s); bsr (S63_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S63_NN s))
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 4 => 1
  | 5 => 24
  | 6 => 16
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0xf7df38d72cafbac81e6595d448f3430c2081
  | 6, 0 => 0xfb6b6c8da240
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 4, 0 => 0x6540e1019
  | 5, 0 => 0x2922023950384060000910298014910110002440a6005244044800b212c6444003980d2a2203000048814f2a07080c10016425800292202200048814f18a8880c10016425800292202200048814f2a07080ce31511018c8880073000524404434a8880c6540e1019
  | 6, 0 => 0x91029d4440402c84a15110100910298590942922023410390a48808848814ea220201220530b20a80590942a220214c4050
  | _, _ => 0
def S63_CB : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 3
  | _ => 0
def S63_CW : Nat → Nat
  | 4 => 35
  | 5 => 35
  | 6 => 25
  | _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) (S63_CB s) (i % 64)
def S63_cvAt (s i : Nat) : Nat := let c := fld (S63_CV s (i / 64)) (S63_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) (h >>> (32 - S63_CB s)) 6 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 7 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 8 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 9 => checkCutEntry dom_24 roots_24 4 s ws hint
  | _ => false
def S63_armL : List (Nat × Nat × List Nat) := [(0, dom_31, roots_31), (1, dom_47, roots_47), (2, dom_59, roots_59), (3, dom_60, roots_60), (4, dom_27, roots_27), (5, dom_15, roots_15), (6, dom_28, roots_28), (7, dom_56, roots_56), (8, dom_44, roots_44), (9, dom_24, roots_24)]
def S63_cutK (s : Nat) (ws : List Nat) : Bool := S63_armL.any (fun a => S63_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  !(foundH S63_SS S63_NN S63_htAt S63_idxH s h ws) && ((List.range 3).any (fun k => S63_chAt s (i - k) == h >>> (32 - S63_CB s) && S63_checkCutByIdx s ws (S63_cvAt s (i - k))) || S63_cutK s ws)

def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws

theorem S63_ccb_sound {u ys hint} (hc : S63_checkCutByIdx u ys hint = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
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
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 3 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c5_0 : span (S63_Z 5) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c5_32 : span (S63_Z 5) 22 32 = true := by decide +kernel
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 54 → S63_Z 5 i = true := (range_split (span_ok S63_c5_0) (span_ok S63_c5_32))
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
theorem S63_c6_96 : span (S63_Z 6) 15 96 = true := by decide +kernel
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 111 → S63_Z 6 i = true := (range_split (range_split (span_ok S63_c6_0) (span_ok S63_c6_32)) (range_split (span_ok S63_c6_64) (span_ok S63_c6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_0 : span (S63_Z 7) 32 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_32 : span (S63_Z 7) 26 32 = true := by decide +kernel
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 58 → S63_Z 7 i = true := (range_split (span_ok S63_c7_0) (span_ok S63_c7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 11 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 11 0 = true)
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
def goalR : Nat := 0xfffff8ffff00080ffffff8ffff00080ffffff8ffff00080ffffff8ffff00080f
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_126243__k10_aux

theorem PEqualNP.Outside.V_meta_126243__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736377111382031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126243__k10_aux.upper, PEqualNP.Outside.V_meta_126243__k10_aux.lower⟩

