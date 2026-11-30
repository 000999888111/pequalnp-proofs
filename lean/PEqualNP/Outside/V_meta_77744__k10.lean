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

namespace PEqualNP.Outside.V_meta_77744__k10_aux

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

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xee88ee88aa00aa00ee00ee0088008800ee88ee88aa00aa00ee00ee0088008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xeee0eee0e8e0e8e0eee0eee0e8e0e8e0eee0eee0e8e0e8e0eee0eee0e8e0e8e0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xeae0eae0eae0eae0e8e0e8e0e8e0e8e0eae0eae0eae0eae0e8e0e8e0e8e0e8e0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xe8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeee8eee8eae0eae0eee0eee0e8e0e8e0eee8eee8eae0eae0eee0eee0e8e0e8e0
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

def S59_pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 41), (9, 73), (10, 11), (10, 42), (33, 41), (34, 42), (35, 43), (35, 99), (40, 41), (40, 42), (65, 73), (67, 75), (67, 99), (72, 73), (74, 75), (74, 106), (97, 99), (97, 105), (98, 99), (98, 106), (104, 105), (104, 106)]
def S59_r1sG : List Nat := [3, 9, 9, 9, 10, 10, 33, 34, 35, 35, 40, 40, 65, 67, 67, 72, 74, 74, 97, 97, 98, 98, 104, 104]
def S59_r2sG : List Nat := [11, 11, 41, 73, 11, 42, 41, 42, 43, 99, 41, 42, 73, 75, 99, 73, 75, 106, 99, 105, 99, 106, 105, 106]
def S59_mpG : Nat := 0xffffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 113
  | 5 => 140
  | 6 => 20
  | 7 => 1
  | _ => 0
def S59_HT : Nat → Nat → Nat
  | 2, 0 => 0x90a23c50
  | 3, 0 => 0xf3ecde37d6b2dac9c27ac8cdb82f2c64b14351a09f2c4ecf8ff5be0c84e6cfd684b259a07c82bfe370442c806880f17f673dd5fe5dde02e750410d4942ee6cbb309d8fe92b36d67d22811c56224ca6201d4725921d12af5c1afd13761ad712ad18dfdd61126fe8d00d178de50cc3d1540a4e26d108bcb253
  | 4, 0 => 0x4b9021ea4a5db9c24769cebd46e39acb46af249544f92fcf44c4b99942af1db34058ff3e402489083ca72a5e3c72b4283b3a12f53a1130ae3954468934b69d553200310e31a6d501317a0c5a30c2dd4d2edfdd5b2eab9aa22c561b792c0ea8782ad67f3d29ae2b9d2961252c2852d33327bb51a12786db6b26e8d4d42367470b22811c5620452c5d1f68a2d61f3237a31f28014d1d4725921d04ff701b9ee8741b4de3d31a2eac1219864a601951d42a181f06ef17f30f6317e0a6c9174fd23c171b5c0615a8885f14cffba8134ce3031335f2950e65a1df0e312ba90dff3e0f0adcc1b808ed147d086e8d5407cfd5bb073c8b6405244c5f04acd09a01e643cb
  | 4, 1 => 0xf37e870bed855d19e35a7c99e05e6f8ad457814fcd7293decb3b1649c70af931c6b93ee3b7e9f2fdaf396fd6ae5f4e56ae101527a434ca209d47af5b9cebdf3d9b9d67419b1ece799affd25f97f636bd944bece092ea950892b61ed28d8a4a5686d943a084e6cfd681ce56567b7b56527a5cd9917838873075c7e87d7384227871d8454371a414766e162858696d741067215fb0656d478b60d79325606c9d495f8e68c35d8948ca5b9530ef5998a75657bb0ff05680ec38545a60fe53cab8ac5391a9cc
  | 5, 0 => 0x53c4ebd453099770516035da50415b384b9021ea49f4900d4779b67846e39acb44f92fcf43cb214b429d7f574269092140feaae14058ff3e4002b97f3fa4282b3d4085be3ca72a5e3c5ca0aa3c491d853c14a74f3b6d05193afeed40398eb0de36f927e536f38f54364564203610edea32c820543293aa1e2ecf3edc28ec2d3327bb51a1267d21e2260829e925d3b3b325ae21052473e4702280767421fd734d1f60d5da1d9ba8c31d5e91e31c67edb81ab6fc0619864a6018c34ef11879ab05184d277f174fd23c1259e79f11b3afd70f75eda70e65a1df0dff2c740b0c86d609ef5c5606768870064b03560523b45f04f3b96c00a6ede5005dca95000a06f1
  | 5, 1 => 0xd9c528c8d83e65d8d7ae5c84d779e64ed48bd08bd132d49fc9373650c805fcedc2d0d8b6c212e526b5a0fc5bb56c8625b3abf1acb305d476afed5af6ac35ea3ba37e55d6a2d4366b9ff21ea79563561f92ea95088838897d8544278d8396e9bd83473b2c7fb962d07fa02a1f7d064f197cc5d0197bbe3dfe7b5334857b2272e077f7868f778789c1773d3a93726f596072443a35720fc3ff717669b47141f37e70e59b89704a0c386f268ba56eb661d96e81eba36b6296066b475839690743aa675fdbdb661586e86459349b644fba95643d5c666424be6561442df66087586f5f8e68c35dbaaa145d8899ff5d6edeef5c62930b5c2e1cd55803b5ba5697b68b
  | 5, 2 => 0xffdc8b19f5a6efc8f3878c28eb2f5133e8f0966fe656bb69e55dcbbde5295587e4ea0f0ee40675c7dac6d604da925fce
  | 6, 0 => 0xe7f7a6c3e55dcbbde43a3b2cdac6d604d9cde658d9997022d7ae5c84b5a0fc5b9e4f9ba37ab3255872443a35717669b46eb661d96459349b5c62930b429d7f573c491d853645642032c82054260829e9
  | 7, 0 => 0xd9cde658
  | _, _ => 0
def S59_dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000f0f0f0f000000000f0f00000f0f00000e000e000e000e0008080808080808080f000f000f000f000c0c00000c0c00000a0a0a0a0a000800
  | 0, 1 => 0xe0e0e0e000000000f000a000f000a000c0c08080c0c08080a0a00000a0a00000f0000000f0000000a0a0a000a0a0a000f0a00000f0a00000c0c0c0c0c0c0c0c
  | 0, 2 => 0xe0a0e0a0c000c000f0a0f0a000000000c080c080c080c080e000a000e000a000f0800000f0800000e0e00000e0e00000a0a0a0a000000000f0f0a0a00000000
  | 0, 3 => 0xf0c0f0c000000000f0c00000f0c00000f0f0f0f0c000c000c000c000c000c000a080a080a080a080a080a08000000000a0a08080a0a08080c0808080c080808
  | 0, 4 => 0xa0a0a0a0a000a000f000f000f000c000a0a0a0a0a0a08080f0f0f0f0f000c000a080a000a080a000f0f0f00000000000c0c0c000c0c0c000a0a0a0a0a0a0a0a
  | 0, 5 => 0xf0f0f0f040404040f0f0c0c0f0f0c0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0e0e0e0e0e0e0e0e0f0f0f0f050505050f0f00000f0000000f000f000c000c00
  | 0, 6 => 0xf0f00000e0e00000f000e000f000e000f0e00000f0e00000f0f0f0f000005050f000f050f000f050f0f01010f0f01010f0f0a0a0f0f0a0a0f0f0f0f05000500
  | 0, 7 => 0xe0a0e0a0e0a0e0a0f0f0a000f0f0a000e0e0c0c0e0e0c0c0f0f0f0f0a0000000f0f08000f0f08000f080f080f080f080f0a0f000f0a0f000f000f000e000e00
  | 0, 8 => 0xf0f0f0f030300000a0f0a0f0a0f0a0f0e0c0e0c0e0c0e0c0c0c08000c0c08000f0f00000f0a00000f0f0f0f000500050f0f00050f0f00050e0e0a0a0e0e0a0a
  | 0, 9 => 0xf0c0c0c0f0c0c0c0c0c0c0c0c0c0c000a0a0a0a0a0a0a000a0a0a080a0a0a080f0f0f0f000300030c0c0c0f0c0c0c0f0a0b0a0b0a0b0a0b0f0f0f000f0f0f00
  | 0, 10 => 0xf0f0f0f0c0c0c0c0f0f0f0f0f0f0c0c0f000c000f000c000f0c0f000f0c0f000c0c0c0c0c000c000a0a0a0a080008000f0f0f0f0c0000000e0a0a0a0e0a0a0a
  | 0, 11 => 0xf000f000f000f030303030303030300000f0f00000f0f05050505050505050c0c0c0c0c0f0c0f0a0a0a0a0a0f0a0f0f0f0f0f0f000f000f0f0f0f0f0f0000
  | 0, 12 => 0xf0f0e0e0f0f0e0e0f0f0f0a0f0f0f0a000005050000050505000500050005000f050f050f050f0504040404040404040f0f05050f0f0505000000000f0f0f0f
  | 0, 13 => 0x50f050f050f050f0f0f0f0f0f0a0f0a00050005000500050f0f0f0f0a0a000008080000080800000a0000000a00000007070707070707070f0f0f0f0f0f0a0a
  | 0, 14 => 0xf0000000f000f030f030f030f0302020202020202020b0b0b0b0b0b0b0b00000000050505050f000f000a000a000f0f00000a0a00000f0f0f0f0a000a00
  | 0, 15 => 0xc0000000c000000000f0f0f000f0f0f0f0f0f0f0f0c0f0c0f0f0f0c0f0f0f0c00030003000300030f0f0f0f00000f0f03030000030300000c0c0f0f0c0c0f0f
  | 1, 0 => 0xa000a000a000a0000000000000f0f0f000f000f0000000c0c0c0c0c0c00000a0a0a0a080808080f0f0f0f0c0c000003030f0f03030f0f0000030300000303
  | 1, 1 => 0xf0f0f0f0a0a0a0a000000000a0a0a0a00000000000f000f0f0f0f0f000f000f000f0000000f00000c0f0c0f0c0f0c0f
  | _, _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x201003
  | 3, 0, 0 => 0x60e0d0c4220b21204292808204021211034060504034050411034060908074090811074051708074020111194051f1c1b410020d0c4050f040342402012041609080741d051c1b4
  | 3, 0, 1 => 0x60915074061e1c1b406051403406260120405140811405020800406051c234060b080a40b08110a4060518074061308074052808274060201254051c1b1a4
  | 4, 0, 0 => 0x21208201151d050201205052d1f1c20506052c1507506480b2120506050408205050408201150605021c1b5570502082750605025b2050631020d0c54b0502082050502081b1a51d0502532051d052d1c205020f1208205
  | 4, 0, 1 => 0x6050403406023d0120506050420035063b02082050605023f035000609080743c050208205060902152052405020820506090820075061e02082051e020820115060502084c5060201201950605330820506021208205
  | 4, 0, 2 => 0x160902082050641020820505022b0f035060502500850605541c2050605020849506430208205060502084d506050e0d205052c16080750502081119506021220035062e02012052e02012011505020820525220502080a5
  | 4, 0, 3 => 0x1d05020820505081c110752f0502082050605022b03505022b11035060902082050902082011505021708205060502081b5050208111b506052c08075052c081107506053a1c205060502442050605020823506290253205
  | 4, 0, 4 => 0x605024003506320208205064f02012050502084611506020e080c5063e02080c5050240081152a05020820506050b080a506051c0703558290208205060502210a50605024e205062902082755905280820506050815075
  | 4, 0, 5 => 0x605390807522050221205061302082050609020807506052d1c205052d1c20115063702082050602550120500060b080a4060b08200a506052b0403510050e082050605024a2050605020825506020b2120558050253205
  | 4, 0, 6 => 0x3005020820506053f080750605451c20506053808205470502082055606020120506050e080c50605260820506350208205060502085a5060514082053405020820506050218205060536082054205020820506480b080a5
  | 4, 0, 7 => 0x51050208205
  | 5, 0, 0 => 0x6050208207e60006021208205060502087f2060605022b08036000602205e5d500060504082051d060502082060605023f0820606052d021c206060502080d2060605020820696060502880820606050208070360605028508206062e0502012060605027808206
  | 5, 0, 1 => 0x62e020120506050208201960605020820076050208201107606050208207567d0605020820668060502082062a060502082060605020821206060509020820605022b0f082060605020820866060571020820600061e0208205067c0502082067a06050208206
  | 5, 0, 2 => 0x6050208201b60006052c08075060502011c20606052d0208206052d020820116063e05020820606052c021520606052c082007658060208012064822050208206062e0502082062e050208201160605022b0820605022b08201160605023d082060005020811075
  | 5, 0, 3 => 0x6052902082060605020820736052c1602082060667050208206001d05020820506050208208060605081c20076000605022b03500060902082050605022b2003606050208205e605020820115e6066105020820600060502081b50605020e082065906290208206
  | 5, 0, 4 => 0x6052b0408206060502088420606052c020820606050208208160605020846206052c0208201160605020874206002a0502085c5002a05020820506052d081c20606050240082062a050208205c606050208205f605020820115f606050208208360605020820656
  | 5, 0, 5 => 0x6054f020820659060502082760605020820796000602085c5d5060502081c2060502081c2011600060208205d500020820115d506050208206a606022b120820606056302082060605020801206050208012011606050208207b606480502212066c06050208206
  | 5, 0, 6 => 0x60502082062606052d02081b68a0605020820606050255082060006052d1c205820605020820606050208206f606050208207760605021c200360605020120036000208205d605000608205f5d5585905020820600050208208c506050208208760006290208205
  | 5, 0, 7 => 0x5606050208206060554020820606050208205c605020820115c6060502082089606050208206b606050208206d60666050208206060539020820606050208206460605020820036050208201103606052c0208076000605020827506050208202760605760208206
  | 5, 0, 8 => 0x60502720820606050208208b6000508205f6056e06050208206000502085c605000605085c5f500060508205f500050820115f570060502082061d0502081c20600060502085c500050208115c5
  | 6, 0, 0 => 0x6050208205000502082011506050208205c6060502082003659060502082065806050208206060502081c20600060208205d5060502080120606052c020820606050208205f606050208205e606052d0208206062e0502082060605022b082060605020820076
  | 6, 0, 1 => 0x502082060500060508205f58d0605020820600060502085c5
  | 7, 0, 0 => 0x6050208205
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 52
  | 7 => 44
  | _ => 0
def S59_wireAt (i : Nat) : Nat := sprW (fld (S59_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S59_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireAt (fld ids 8 0) :: S59_stateWires n (ids >>> 8)
def S59_S (s j : Nat) : List Nat :=
  let packed := fld (S59_stateB s (j / 256) (j / 16 % 16)) (S59_stateW s) (j % 16)
  S59_stateWires (packed &&& 15) (packed >>> 4)

def S59_wireSAt (i : Nat) : Nat := if i < 142 then S59_wireAt i else 0
def S59_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S59_wireSAt i; (w, projBit S59_r1sG w, projBit S59_r2sG w)
theorem S59_wireDAt_eq (i : Nat) :
    S59_wireDAt i = (let w := if i < 142 then S59_wireAt i else 0; (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl
def S59_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S59_wireDAt (fld ids 8 0) :: S59_stateWiresD n (ids >>> 8)
def S59_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S59_wireSAt (fld ids 8 0) :: S59_stateWiresS n (ids >>> 8)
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
def S59_idxH (s h : Nat) : Nat := bsr (S59_htAt s) h 9 0 (S59_NN s)
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | 3 => 2
  | 4 => 35
  | 5 => 44
  | 6 => 4
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | 3, 0 => 0xe31e55e602c2198f
  | 4, 0 => 0xe7ce1258dee241fed9cde658d9997022d8725455d0b5a0e8cd6c70fec6d4e797b305d476b2d15e40a0b1727ea08ef2bf96f6908e8b2ccdb88310071a822631967b2272e07aedfcaa5e593ea345455c843a40725229598bc928ec2d332832276c25ef4252221b4e43209cd5be203cf7e91cfa52e1167653bf1627a4a813db2ddc09ac72dc064b7ea902c08e63
  | 5, 0 => 0xf5e7a3e9eb5b37bde7f7a6c3e71e3e76e43a3b2ce405c4f6e0f56412d9cde658d9997022ce7a9e7ec6d4e797c3bc1b82c1a970c1ac0481a6aa66b14da98d49009e4f9ba39e1b256d9cd850779c087aac8b2ccdb88943f2217de4eecd7d0b423e7ab325587a7eaf22776eb15373df3082712dfd38710777e870f9870270d301b26e3f15fa4d9bd8424cb7543447db574a44ac5d1e3f7a4cc8346cb6d0203cf7e91e22578213d82ebf0f265ebe04732ef7
  | 6, 0 => 0xc1a970c1aa66b14d9c087aac7de4eecd
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | 3, 0 => 0x320842000000032080200
  | 4, 0 => 0x8010000000000000000000000000000000000000000000000000801000000000080100000000000000000000000c8100000000008410000000000000000000000000000000000000000000000000c810000000000c81000000000000000000000000000000000000000000000000084100000000008010000000000000000000000080100000000000000000000000000000000000000000000000008010000000000000000000000080100000000000000000000000c810000000000841000000000080100
  | 4, 1 => 0x8010000000000000000000000000000
  | 5, 0 => 0xc81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5, 1 => 0x801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) 32 (i % 64)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) h 7 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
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
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 1 → S59_Z 2 i = true := span_ok (by decide +kernel : span (S59_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 30 → S59_Z 3 i = true := span_ok (by decide +kernel : span (S59_Z 3) 30 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4_64 : ∀ i, 64 ≤ i → i < 113 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 49 64 = true)
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 113 → S59_Z 4 i = true := (range_split S59_z4_0 S59_z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_0 : ∀ i, 0 ≤ i → i < 64 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_64 : ∀ i, 64 ≤ i → i < 128 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5_128 : ∀ i, 128 ≤ i → i < 140 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 12 128 = true)
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 140 → S59_Z 5 i = true := (range_split S59_z5_0 (range_split S59_z5_64 S59_z5_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6 : ∀ i, 0 ≤ i → i < 20 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z7 : ∀ i, 0 ≤ i → i < 1 → S59_Z 7 i = true := span_ok (by decide +kernel : span (S59_Z 7) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z7 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 4 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S59_noCircuit

def S15_pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (3, 11), (4, 5), (4, 6), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def S15_r1sG : List Nat := [1, 2, 3, 3, 4, 4, 9, 9, 10, 10, 12, 12]
def S15_r2sG : List Nat := [5, 6, 7, 11, 5, 6, 11, 13, 11, 14, 13, 14]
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
  | 2, 0 => 0xac856b17
  | 3, 0 => 0xcebe477957e3d3b040dedb7b
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def S15_dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000aa00000000000000ff00000000000000cccc000000000000f0f0000000000000ccc0000000000000aaaa
  | _, _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0x4c548984c984
  | 4, 0, 0 => 0x8984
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

def S15_wireSAt (i : Nat) : Nat := if i < 7 then S15_wireAt i else 0
def S15_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S15_wireSAt i; (w, projBit S15_r1sG w, projBit S15_r2sG w)
theorem S15_wireDAt_eq (i : Nat) :
    S15_wireDAt i = (let w := if i < 7 then S15_wireAt i else 0; (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl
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

def S15_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_15

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000000000000000, 9, 73)] (by decide +kernel) (by decide +kernel) low_15

def S55_pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (33, 37), (34, 38), (35, 39), (35, 99), (36, 37), (36, 38), (65, 69), (66, 70), (67, 71), (67, 99), (68, 69), (68, 70), (97, 99), (97, 101), (98, 99), (98, 102), (100, 101), (100, 102)]
def S55_r1sG : List Nat := [1, 2, 3, 4, 4, 33, 34, 35, 35, 36, 36, 65, 66, 67, 67, 68, 68, 97, 97, 98, 98, 100, 100]
def S55_r2sG : List Nat := [5, 6, 7, 5, 6, 37, 38, 39, 99, 37, 38, 69, 70, 71, 99, 69, 70, 99, 101, 99, 102, 101, 102]
def S55_mpG : Nat := 0x7fffff
def S55_pool6G : List Nat := []
def S55_xsM : List Nat := roots_55.map (· &&& dom_55)
def S55_goalM : Nat := goal_55 &&& dom_55
def S55_NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def S55_HT : Nat → Nat → Nat
  | 2, 0 => 0xebcc22af
  | 3, 0 => 0xb98b0aa5b3326c71759a81dd3fa1e224180e0055
  | 4, 0 => 0xd6309a85a20fcafb6cc6394f57a150e63fa1e2243978dd60
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def S55_dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000aa00a000aa00a000aa00000000000000ff00000000000000aa00aa00aa00aa00f000f000f000f000cc00cc00cc00cc00aa00a000a000a0
  | 0, 1 => 0xff00f000ff00f000cc00cc0000000000aa000000aa000000ff000000ff000000ff00f000f000f000ff000000f00000
  | _, _ => 0
def S55_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2103
  | 3, 0, 0 => 0x9213421354821344213472164
  | 4, 0, 0 => 0x7d2135a21c35a421357a21350421347213b5
  | 5, 0, 0 => 0x7a2135
  | _, _, _ => 0
def S55_stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def S55_wireAt (i : Nat) : Nat := sprW (fld (S55_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S55_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireAt (fld ids 4 0) :: S55_stateWires n (ids >>> 4)
def S55_S (s j : Nat) : List Nat :=
  let packed := fld (S55_stateB s (j / 256) (j / 16 % 16)) (S55_stateW s) (j % 16)
  S55_stateWires (packed &&& 15) (packed >>> 4)

def S55_wireSAt (i : Nat) : Nat := if i < 14 then S55_wireAt i else 0
def S55_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S55_wireSAt i; (w, projBit S55_r1sG w, projBit S55_r2sG w)
theorem S55_wireDAt_eq (i : Nat) :
    S55_wireDAt i = (let w := if i < 14 then S55_wireAt i else 0; (w, projBit S55_r1sG w, projBit S55_r2sG w)) := rfl
def S55_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S55_wireDAt (fld ids 4 0) :: S55_stateWiresD n (ids >>> 4)
def S55_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S55_wireSAt (fld ids 4 0) :: S55_stateWiresS n (ids >>> 4)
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
def S55_idxH (s h : Nat) : Nat := bsr (S55_htAt s) h 4 0 (S55_NN s)
def S55_idx (s : Nat) (zs : List Nat) : Nat := S55_idxH s (hk 0 zs)
def S55_CN : Nat → Nat
  | _ => 0
def S55_CH : Nat → Nat → Nat
  | _, _ => 0
def S55_CV : Nat → Nat → Nat
  | _, _ => 0
def S55_chAt (s i : Nat) : Nat := fld (S55_CH s (i / 64)) 32 (i % 64)
def S55_cidxH (s h : Nat) : Nat := bsr (S55_chAt s) h 1 0 (S55_CN s)
def S55_cidx (s : Nat) (zs : List Nat) : Nat := S55_cidxH s (hk 0 zs)
def S55_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem S55_cutHit_sound {u ys} (h : S55_cutHit u ys = true) : ¬ RunD dom_55 S55_goalM u ys := S55_cutHitH_sound h

def S55_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem S55_symsG_ok : S55_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms S55_goalM == S55_goalM)) = true := by decide +kernel
def S55_ori (zs : List Nat) : List Nat := pickMin 0 zs S55_symsG zs (hk 0 zs)
theorem S55_ori_ok {u ys} (h : RunD dom_55 S55_goalM u ys) : RunD dom_55 S55_goalM u (S55_ori ys) :=
  pickMin_runD 0 ys h S55_symsG ys (hk 0 ys) S55_symsG_ok h

def S55_Z (s : Nat) := bar dom_55 S55_goalM S55_pairsG S55_r1sG S55_r2sG S55_mpG S55_SD S55_SS S55_NN S55_htAt S55_idxH S55_ori 0 S55_pool6G S55_cutHitH s
private theorem S55_z0 : ∀ i, 0 ≤ i → i < 0 → S55_Z 0 i = true := by omega
private theorem S55_z1 : ∀ i, 0 ≤ i → i < 0 → S55_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z2 : ∀ i, 0 ≤ i → i < 1 → S55_Z 2 i = true := span_ok (by decide +kernel : span (S55_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z3 : ∀ i, 0 ≤ i → i < 5 → S55_Z 3 i = true := span_ok (by decide +kernel : span (S55_Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z4 : ∀ i, 0 ≤ i → i < 6 → S55_Z 4 i = true := span_ok (by decide +kernel : span (S55_Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5 : ∀ i, 0 ≤ i → i < 1 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 1 0 = true)
theorem S55_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S55_NN s, S55_Z s i = true := by
  interval_cases s
  · exact fun i hi => S55_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z5 i (Nat.zero_le i) hi
def S55_RootG (s : Nat) : Bool :=
  scr dom_55 S55_goalM s S55_pool6G S55_xsM || S55_cutHit s (S55_ori S55_xsM) || found S55_SS S55_NN S55_idx s (S55_ori S55_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S55_rootChecked : span S55_RootG 2 4 = true := by decide +kernel

theorem S55_proper_failG : ∀ zs ∈ S55_xsM.sublists, zs ≠ S55_xsM → unorientedCov S55_pairsG zs = false := by decide +kernel

theorem S55_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 S55_goalM s S55_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S55_rootChecked s hmin (by omega)
  unfold S55_RootG at hr
  rw [scr_no S55_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S55_cutHit_sound hcut (S55_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S55_SD_eq (by decide +kernel) S55_ori_ok S55_cutHitH_sound S55_checked s hs _ hf.1 (Run.perm hf.2 (S55_ori_ok h))

theorem S55_noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S55_noCircuit

def S63_pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (3, 11), (4, 5), (4, 6), (9, 11), (9, 13), (9, 41), (9, 73), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 37), (33, 41), (34, 38), (34, 42), (35, 39), (35, 43), (35, 99), (36, 37), (36, 38), (40, 41), (40, 42), (44, 45), (44, 46), (65, 69), (65, 73), (66, 70), (67, 71), (67, 75), (67, 99), (68, 69), (68, 70), (72, 73), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [1, 2, 3, 3, 4, 4, 9, 9, 9, 9, 10, 10, 10, 12, 12, 33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 40, 44, 44, 65, 65, 66, 67, 67, 67, 68, 68, 72, 74, 74, 74, 76, 76, 97, 97, 97, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def S63_r2sG : List Nat := [5, 6, 7, 11, 5, 6, 11, 13, 41, 73, 11, 14, 42, 13, 14, 37, 41, 38, 42, 39, 43, 99, 37, 38, 41, 42, 45, 46, 69, 73, 70, 71, 75, 99, 69, 70, 73, 75, 78, 106, 77, 78, 99, 101, 105, 99, 102, 106, 101, 102, 105, 106, 109, 110]
def S63_mpG : Nat := 0x3fffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 3 => 13
  | 4 => 64
  | 5 => 449
  | 6 => 1158
  | 7 => 525
  | 8 => 31
  | 9 => 1
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | 3, 0 => 0xf762f91cebfd56dbccf36d3fcaa6f42ec21f7b55b58e1d54b589764f9b56a0bc7ee0c5697ce5cd6e707a33c65aa4c5a302b5815a
  | 4, 0 => 0xfe2b7c6df7d717d3f78ab722ee757c32ecdc9790e70e1d38e3df5c9ee310e8e2df30fd59d91eb71dd45c585bc7d58c8bbaf4fd93ba5fde71b71dd6e1b4cc0b72b359a415a91cf69da5e56f93a57dd8d1a1e011349f66e2b29f2ac4d89aa13bdc99b97cab91721f0290e98f0d9007681a83d6d4e97d43a15879f6524474162d05672816126041867c5907a19257b3310c546c0e4c5300fdd35099c102509519fd50879c6a4f56123244584e9843fa0fa141be15ff3ea781553e8e77763e1d8ded3c0586b6340570292db3fca52af72c1e25bd678c2099e2df1d5d62971622a43f12f3f7331237b3f2121220c60ec458c1086dfe44064987f9025ea90c01185d49
  | 5, 0 => 0x206448c42009182f1ff81e431f8120f71f4aaff61ee9d9081eddda771e07e2dd1dbf46d31d9fa7fe1d32cfd51d17c0c51cb9cbb71c916ac21bb173cf1b9c9d8b1b46082a1af7c40b1ab016611a5e5ebc1a54c3dd19456ef318e962b918e81432184783b517babb2317738ed81752c73e1624f64f155308ac14e5bdd214759d8f1270b53811e344cc11b7cc100f017a210e45cc580ce5238e0b48b5190aceac110a9e4b930a882d6b0a79089009db986d09c12b39098b84e109876c73096d2e8d08852fd8067ee808059936810579a2240537ab740517624c04c6d3d2042563da03eabbab03c6988803bf1eae02fbcd3c024c657a0233b9c001fde1fe00c50083
  | 5, 1 => 0x44d8f4ac44d4f61744a2fad1442f948e437afc48436120d2433b232d42ad7edb4271f66241616bd040ce37713fc9649a3f06bcce3eb19e133df62efb3dbad4563c771af23c16bbc13c048e183b2147dd3a4e652d39e5c52c396eef0d39653b4f37df31b636b4860c3683531c359cbc2f356ace783461bee633c9991633c8a291334817d2332b817c31f99e82305c336830514fb02f2340ff2eb6dd772eb00f9b2e93f5672e0e8db92db0f0472d447e032d4253a02d3326f62be89ac82b130bc82885acf12861ddeb275e96922741635c270ba70026c9690a26c4ef9d265732ac25a9d11224e9f5d024cecddc23d9bf6223d77fe522a3b9d72233ead82197ab7b
  | 5, 2 => 0x6499abe3647ec818647490ea646f4b9564048a9063d3f1256335de506119b3145ecb130b5d9453735d915ce55ce7ecb15c0bd6f05bca5a665baab0e15b84560f5a6b06195a05813159748007595c335b581900645731e052571ff35456051eac54e096a054c1651e54b75501547eda5f5449e68653bd9b35534bfb4852297a8f51d828a15163d9c250b8ade85062d4e65045bd77501d28634fa15a984f81a2644f10bbc84ee7d4294e73103b4e5bea084e55830e4cbc43a34c8682f34c17ca044bf0c6cf4be97cf84b909b204b14404c4ac25bcd4a7bb3c44a2d3a9449bbe0a24933087f48343b5947e860c046a33fe0467bb89c45f6bfdd45704d9344df60b4
  | 5, 3 => 0x8e2849a88e17156e8dd50a268d9db0be8d430f178c55e2068c55b6de8c06b5728bc7f8d68ba6f8a889e0a5288958ddc68857548e872197be86ebbd76853c170b8476a163843617e3839a0d668256a4a981ea01e7819b6d1680fadc997ff06b5f7f1efbb87eb09d8c7d4711f67bc407fe7bc0200b7b9d3dc87ab332247a1ce0757a1bcd58799ca6f57976ab1c7948610a7849d7eb781cb3d778008b3a77c4ff02767370ab7505d13e73ead352739aa5d573436b45729cba977275ca55722c0b78719cb41a6f384a316e75693f6dddc8a66dc6a5b66c129c176c0d02f26bc8a4406b3fe86e6b3acc026b2eaab76aecf2486ad5cc3d689c680967aa82556580ba68
  | 5, 4 => 0xb35135c3b1978ce8b1893394b162fd06b0e8a317b0d7d45aaff9d5d6af98fca2ae853063adb519fcad4357a0ac9661dcac4697bfac0ee485abe7a8b7ab6b3184ab27591eaa58eb72a98d4dc9a7795215a6ab22e7a679ab43a652e6b6a56402b1a4b8126fa45f4a55a3636eb6a30bb5cda2f2860ca20e4defa1f7aeb5a1c26ff2a0d8c1dfa0a8ff689f286e719ee727489e9760ed9d3109559d23c7fd9bc09f849b27832f9a4c4a5498ad3502984edc8a97bb14069648a49f9622c824952ea33f94f69524945604a79455a81994071e4d9365a3c391f21a61919bc8ac910b67de90ea751690921c1a908ad7c98ff0d70f8f540e0f8f167baa8e6a879e8e3691b4
  | 5, 5 => 0xdb23aff5dae99901d9d5a7a8d966326dd929319bd89fddc4d852d46ad7eb45f7d75cc277d74d231bd6ff7d67d691218ad58b5d3ad508bd62d438db53d427c933d3844563d305860bd2d8e988d1ffe72fd0ccfa3ecefb2b72cdb928a2cd5dbc1bcd3fef94cb77e328cab72d53ca94beeeca181eb5c9a00277c93194ccc92091d8c79bb64ec798d4ebc7951b67c6fb25d1c6855f6bc6150262c475628bc3aedf24c333d8adc21392b8bff0095ebf4f78e1bf31157cbefc21b2be31e14fbd5b1c3cbd3a8845bce74ea4bcdd7e30bbd8c01abadad4dcba851986b9e61865b957d982b8c2ba60b8880285b7f641fbb7e2fd1eb5d46836b513d444b4a905e2b376da37
  | 5, 6 => 0xff1c3760fdb96a52fcd6e2bbfc1e06b3fba704bcfb420f4efa7aabeff9b3447bf984f61ef8698f8df6fefd77f62acf85f5cca759f52c16dcf4a95246f44bd043f3f67640f3cbca3cf3beb01df3aea709f362e1f7f316c778f2fdf762f28ca627f1f1c906f1c256f2f0dedecdf0436a34f01a7c0aefc112b6efb786abef42c8a2eeaa4566ee80175dee7b3432ee5bc42fedafdf63ed8a629eecd07021ec92440eec561835eb2f1cc1ea16e2a1e9ec4998e82fce55e82420a3e7e23ee6e6869cbee64a1537e5c8e0f1e5bebd10e51d2acae3fb6966e3f9392de1a02dfee1950f83df9ad0dbdea697ffddbb4853ddb31704ddb0a983dda32748dd93d948dc7e5461
  | 5, 7 => 0xff7afcc8
  | 6, 0 => 0xe3c153a0dd9a5a20db679900db675d60db63fcb0d02eaa60cb6939a0c642f9d0c5f1c750c49f28b0c492e250bd4df460b97502a0b1ce5530ac70dc60a9f20160a7e4c750a7c28ea0a7064200a59b8b30a53ccb70a23917509f6aa8509dd85b90998c38f0902cbdb08cd06b00854aef1080350a007fce16b07f7346b07df1b5807d61da00758b70b0741a80607140c6006eb586306d061870626d023050dd50304f8a35304d4252204d253f304b53d6304a6a2d9047ad62103b2f478035754150325089003044e6502e462f202e41306028e57b00287c42f023da29301c3e763018a529900fb34bf00c479d800bc6580005da8e10058fce4003cd77c0001487f
  | 6, 1 => 0x1a1b8bba19d29c4a194883e819214d571912f25018f2c37118d3c1ac18c572b41875455e184783b517cf843817cd783317ad791317389f1e172a1add17175c101704699c169eae20167dc42d16335dda162aec6815f3aea21598caa11584d1dc15492c841541b7d4151fafb51513353814c6037e14bb8ef31495c5541470774f144ae25d14427485142af33e141904df13a921801396763613513894132c953712f5524b12eb51db12c3fb19126de68712688d45125f4e26121a474a1205425811976e23114c8b2c1138db071138232f10c719ca10be969010a010cd103ec8920fdd035d0f385cf70f0a56ad0f0463fb0ed6aa260eb7f1320e6559490e478ae1
  | 6, 2 => 0x28611bee27bbea37279ddfbe279ad36c277e256a2776297a2767f71d2759993b275234fd274b5dc1274135b527122572270a0b8626f879f426ed651f26ed22392664dcc4264cd4a225e34c6725bc552e2592321725582e4924e190be249f888d248ba0ae23e6598022e4f53622cd96fa2227d0992226aaec21a5235b20844baa204f89f5204bd1e42037e3d9202edc64201e3b991ff484211fd3fb1c1f9fb0d11f78eb041f2fd79d1e717be01dd70e601daf64fb1da936e71d82ee691d4f03f01cd79f801cc265301c707dac1c63311e1c270b541bf11aa21bdbc5a21bb22af91b8b65781b799d071b6a91cf1b3b35251b329a591b2b0ccc1a4649bf1a365055
  | 6, 3 => 0x35a9ae99350c64603435cc4733b3da11336186aa33314c903325b35f330394533279c805327727f6322b6911322020cb32039d5c31b0ffbd3163939d30ad7c693084d0d7303b321f30390c7f3008b2782ff771612fbb37062f77dd182f6b2cd02f6821fb2f4b63622f4ae3442f1e5bd42f05462b2ee415c22ed715732ec7793b2eada81f2ea589562e0730ba2dd21f1b2d8fc1b32d51aa7f2d4960222d32b10b2ca76c5a2c89de342c62c55c2c38e14a2c03cfa42bd8be422bb5d9ba2b9995122b369fb32b0c14682accef862a9f59212a995eb52a57f06c2a4fe27e2a4593132a059b0029c62ce129a73bec296333f52901ac6b28dc0eb8289e9184289c54ea
  | 6, 4 => 0x42a94ff242a611a04286955a4283ea1941d67dc041b8805b4198225a4193834f417a21c240f5e2aa40f2f2d240923edb4071b4f9406b790e403263b04018f492400cbb543fed47c13fdfc1403fa205083ef0f41a3ed86af73e75fc013e6a57443e34abed3e2383c33e0c49483d7d07093d0c760b3cfdef483cb290703c66abc43c5e90603c5256923c0ceaab3b618c4b3b5a69003a03a2fd39fb073039cc5456399eec04398c0cca3975977239716c54392b5da3392a3802390c666538f695f938eb39b238987778388d7668388091643802e94637fb76ed37eb092b37c1035737054bcc364c186a363b4c77360e0f343606beb435f52bdc35c6fd9835bf7231
  | 6, 5 => 0x51e4d69751b132bc5137684a50e423c050df226950c99b405039eeaf50114aa64ff46d214fe0447a4f8eedc64f8e1e624f23dff74eabfc1f4de213514dc5f6a94da2aaa84d5803ca4d10c3ab4cceb95f4c241f334b7665af4b6914ba4b3da8a64a9248104a6a5ed84a671a914a61367b4a3f973749f1f18349e0a7064943cf4a48f8f794489b0012488006454850451b483debcb47b943f5477ec12e47538fd94741400646fe7d4846faa63546c3c47846908de24627851b45fd7c8f45f7fa2745effd65459cbce7456e4fb64558a7f6454f925444b6d78c444ba1564444971343dd346f439f98b84338912a431e91e6430cabb2430a703342eaeb7642e9ef5e
  | 6, 6 => 0x602d728b5fef7c745fbc7e8d5fb1c9d15faf1c695f9a899f5f91332e5f0d1b735e9e62515e1db7055d8dc5f35d57034f5d4e195a5d2943e05d0b46765cb372a05c6ab5f95c3e2d4e5c3355645c2ed8435b891d1a5b4359b05b1694bf5afc5a7b5aed82ba5ac266a25a9d47cf5a51dbff5a037c6b59fcb75259a2cb2359944a9f597897e157bb5b1c57732e075742d26156b03dfe5691bf00568cf8af567d437a5666199b564f0a82557c4ecc5567f7fb551f5a2c550f835154f98a3654f7da1a54bbe82254962f2e54447b30543bd474542f12b1541eb5a0540f8eb25366ff68533845e0530aa44152e55452527e7d055274bbff526e64e45260a30c522102fb
  | 6, 7 => 0x709d4db77097b9fd707403fe704614ac6fa7bd856f9b05916f895ca76f277c5a6eaca7ae6e45affe6d72a59e6d70ffb56d09fdeb6d03e4616b89a5666b87949b6b59a89b6a6ec8da6a52c93a6a2bd05d69dbbcd169c73fc669a33311697e62106968ce4c686d86ee686d425368467c866825f18e67e65a2367856111675472096681d2396676c86965ffbf6f65db83126542081b65335723651d5dc264eb60d1646fef75646232de64571da2643d899c6429359f6407678764023ae563f89e4e6335de5063016bd562d5465962bd439a624e19ee6227d9c061df57dd618b1b6a61861bfb614808346122c1166117505d610fb31f61031e906076bfe06050c1df
  | 6, 8 => 0x80929c35808d17a98051a40f7ffa51007fbe6cdd7f41cb2a7f1f08ae7f17e54b7e36951e7df760df7db9fbfd7d847c1e7d45d74a7d2d76bd7cd73dbb7c5ecfe37bee9d4e7be319937ba6621e7b85321e7b3bbc747adaf0107a9be95879bcf9cb796780ef78a500207897bba57893a4fe77aefb2077a2ff2e7799ffed77310224772c7f2976b90ca47681e4777672451b766edcd67641f9467631583576177cac75fa8db575ec184075b6438a7540623d75300b6674e40ff87436a1ab7405177473d21d1773af640273a095687366ff9b72fc368472bb2d3d728202ba72669c4572339f1471e5b8c771879d3071384a7a7125092f70d17a1670d02a1270ca921f
  | 6, 9 => 0x8be770b48bb7e6d08bb7660e8b6cc04f8b4e702d8b48b1358b3f80d68b3ace648b2895688b1e5e678ad6431c8ac32a598aa3e2438a543ec18a2e32198a29a1f08a24116d8a02d89989dfefe289d05f9d89907a838933fcef89116b9888a5e235886e691e884fc62a883f0c6a87609d638732dbba8719a0fa86b68c6d86b60d318698d11886321267860d3ced860d2b0b8593ffeb85677cb8855b68c5853c7a2a8539838c84fe66ec84df06a784c9913984ade48e848cf1288471a54e8454d60683ecac3c83e2efcd837d420d834ffb4082ebf9dc82d99783826925878217e5d981c95339819887068192fb288163c7d9812f030180f09a5d80c6e3e980b480b4
  | 6, 10 => 0x988161f598813bbe987efe9e986c131097b8b62497b87a10978ae08e9763d0b49717426f96ff829296d548e696d20b15965ec138964b4f979646058a962c8dba962733e595fd68ef95d4c8ad9545beb094e6858f94df441694d37f4c9488f7e6944d9c2c9443864e93f51eb893e62d5d93e5683d93c435ec93a77d2c92dfb0e19260a4e1922bf2af91c51ecc918218de9180407e914d97c79135d764912f03c490f8618f90845298907ee168905c3db3903d90e68fc16be08fb8708e8ef24e5b8ee014e38eb515258e84f6c68e2700248e250e758ddd7bd38ddaf0228dd703fc8db7f2db8d9182028ccaa99d8cc6f7128c8801318c4a39d68c3a5bf58bf7d979
  | 6, 11 => 0xa817280ca7abcb31a786d596a77e2967a6ec5081a6e81188a6b3a6eca65d843ea62d1cbea5b6bc42a5b3ecb1a5a40a08a57c7755a514c1eca50811a4a4f358d7a4ddd1f7a452da6ca435b776a40e4686a3edf950a3eb6016a3121464a2c4b0d7a2aa9ee1a24cdeafa21f5f4fa21040f5a1cfd7aaa1b1a3c0a1a70ebea19f1866a0ca4b76a0a4021aa07e83bfa060c2e0a039db95a0027f2b9fece5739f981f559f25a0439f0a4f179eba17989ea1d1e79e4666eb9de53cec9d79f5369d2325fa9cb29c229c8818899c51bed29b8642569b5558df9b06b19e9ac388729ab5ee649ab11fa59aa131bf9a902d2e9a31f0289992ab48998a49af993df39a98fa4394
  | 6, 12 => 0xb4d5029cb4b72b27b4ab3b5bb495df6db45f5f5ab41fb156b40adfd2b3fdcd0eb3e5fe9eb39c3338b37b49c4b305be6fb302ff0cb2ff7016b2df0a67b24bf392b245d698b2286091b200faeab1b411b2b1ab6315b139f505b12b86a1b0e8a317b08487b7b0767f54afde70aeaf92fc43af51047caf3de031af092fddaeed807faedcdd92aea5bafeae93be78ae3b9dd4adec8526adec477badea4be6ade6b380ad4ed806ad4d4a7cad45af58ad456fbdad30b226acb2ef66ac7dcf14ac5963f5ac40febfab83d7a3aad5e1f2aa9e8cdbaa9db5ecaa9a4f71aa7d7284aa4ce450aa22445eaa10a0fea9e3bb70a9e19d0aa8bfb6dda8aa5b7ba83a13eca83898b0
  | 6, 13 => 0xc62dfeeec60b3f3bc58a5748c5689b7fc4cef312c47f0d76c472e068c4543bcac3bed313c39dbc57c3888789c3818733c35c0bb6c29a7159c251d116c24b76e7c2312d08c1d8f07cc1400afac0f6125cc0eb56bcc00f89d5bfb59e5abf746bd2bf5dc695bf03ced3beedcdcebed1d25abe741684be5a576cbe59d4fcbe093306bd1ba602bd0e3928bcff5cf9bcfc83a8bcfbebaebce93571bc1a9256bc13014ebbf54489bbc43027bbb68cc2bb954c90badad4dcbac8effbbabbe3e7ba03c5cab9e450afb9e19d08b95dfa99b8d73391b889a423b831e879b7dc7dabb7702b44b741885bb6bcbeccb65fa368b658d180b60d04d1b59ae660b5119d0eb4d7f53b
  | 6, 14 => 0xd37c2bf4d3140de9d2f0b0dcd2ecf287d2dfec97d2bde8afd2a82b4ad2079acdd1fd1463d1bb412cd1af7b48d18ab0efd161c7c5d123f4fcd0dc4314d0c3abf2d0570a11cffb0b24cfebdc4acf4b4bcdcf13bf3fcf09439ccefdd593ceb6fecbcea7de16cea5b18dce4c1e4fce4862ffce1b9111cde0b2d7cdad83c2cd88705ecd6a4ed3ccb6bf3ccc43ab09cbece6c4cbc2438acb3b73b2cb297488cb26042dcafa285ccad32717ca94beeeca8a3f6dca6a8519ca5ecc38ca5617c5ca162a4fc9f34011c989f727c979c267c95a1882c8ff3bb7c8eb8c92c85a6c17c83cea58c7f2b88bc7d4cfe6c79785cfc77537efc7610a74c71dee19c6fd6178c67e91a8
  | 6, 15 => 0xe1b55d34e1b1d38ce19a16f6e1942263e17db5a5e16d5abfe15acc7be151f44ae14b1489e1172acfe0b3fa25e076239fe0581ab4e01369a8df67b9b0df48954cdf22fb2cdf00d57cdeee869adee3700aded24992de26b59edde3615addb8fba9dd8a222edcb9da2edc957b17dc9247a5dc5f42d1dc41eaeddbee5ae6db8995e5db13dc8edaae5727da9c0a8dda1dee12d95cbb9bd89a0fdbd84a2cd4d7fa1539d7ec1eecd7e4acf4d7d86c73d79fb587d753a6ccd7432986d73c2d16d7309303d6e6c1b6d6b8a2ebd6873a5fd65e646ad638914bd6357959d63094c4d6205398d5de43c8d5cb674cd58413cdd5826dd5d4b440b3d49883b0d3c18742d381aef9
  | 6, 16 => 0xf1265f6ff0e69adef0e0de99f0d8a148f0a1a995f037922af026324af0144d69efe4884aefc6d5ccef3af109ef26f768ee82e96dee788198ee674d5eee441d87ede5921fedbab513ecb4d194ec56ed62ec427309ec189237ec0f3292eb8c48bbeb4e61b7eb14be5deae55e30eac5c268eab7731eea8d3fdcea7c8531ea72c28ce9e77dcde9c57391e9b33336e9a8dd8ee99a1f07e964b937e93a7c29e9009875e83c35b9e77219c9e6e2ea56e6a45113e6a0abc8e6661ab1e62a0139e52d514be4864fd3e47fe2fee473c298e4530db4e4477ce8e42f2cace422d113e3df5281e3b06d11e3adf414e39cf41fe37b1021e3747ad0e30cb738e30a778be24cca69
  | 6, 17 => 0xfede0884febbb276feb24bb7feacc3e5fe96ff5efe7b2333fe5c74e2fdf55405fde803e0fdac6838fd91cda9fd490094fcb2440cfcb1dca3fc625588fc602501fbeece94fbba3392fbb601a2fb8b58e6fafe57a4fadd69d7fa7d7647fa69a763f96cfdf4f9487498f9200447f91f8cf9f913ef97f8f1e141f8bee954f8bbdb51f8b81791f89f147af881555bf867347ff865c345f83d389ef7d51d6cf7b4caadf78e0c43f7734c80f73eb069f692f1b1f62135c8f5be5826f571db87f50e9041f4ba3235f4b36c94f4a63c97f41822aff405b8a0f3993c93f3505664f34589acf3309748f310461ef2890cbaf284be26f23ec7e7f1e87c3df1968bf3f1743114
  | 6, 18 => 0xffe01c5cff90ac93ff67e417ff5e7c32ff461cecff394fb8
  | 7, 0 => 0x213d0eb41f5a6e161f3f13fa1f29f4641e11c3ee1dd84e381d8849071d1c82df1cb3daa01ba4410a1b2b0ccc1b083b931a9c2cfa1a4657bc1a3d29ae1a221b5f1a10d8f719b5836f194ff85a186eeb71175489f71748008b1723c42e1700baa216e06d6c1656242415c45c6715817993151fafb514918c82135336fc1228ea0f11fb9b051138db071133451f1111076c10b5c03810a32a830ff9b4950ff69c160fbfbb940f8e18210f69fe8f0e76f61f0e554d310e301a2d0d2a36ae0d22c07c0d1742e50cadaf8f0b67a0b80ab9dad90a31d4fa09e0560f08826cc1083ef50905841590051e66cb03ead5ab03b2d4cc03679b1702fad6d102d3cdcc01be8721
  | 7, 1 => 0x43e6200b43e151e442d719ef4272e58d4215bd7d41fbb7b841954ff9411811e74063a1983ef1f27e3e6dfba63d1012583c7116693c29d5943bc878be3bb6c6f53bb1aca63aab64563a53c3583a11bb2739f1ba6739a9fcf539698aa8382f707437cc0b2537bc6ed737a735ab378b2a3837556c273736f9a636b1472f354e703034b158b934a0028b344858b533f40c8e33579fe132ee9c5a32ee290f3257d2bd318689aa3115c78c3114268f3080a62b2f9b83bd2f2a666e2e43133b2d88960c2be890ab2a57f06c28b0c579281ca7d227c16f8927befb442759993b2751d3762697e8a6268357e725a06037249c439b242388ec230afcd321442fbb2141b643
  | 7, 2 => 0x5c8c93235c40c8025b2ea9d55ab9df535a66df7759f29c9759de1cab59b6febb59616ed1589d98e7588a05c9583052a457b4c290574581d05656d94256432a8755e5f7f455e2e3cc553226d154b3f8fb5450444653588211534a60c75252cda05238b42d51be42995193f54651261cea508f486f508e11c750766a3a506d2f9c4f50bfb54f1df9b84f1d4a8a4ee7ca0c4eb81e434e46c3b94ca7f7804c79ca814c10b7e34be972db4bd8c5124b9e99a74b1be1334a4629254a461ae84a18f75c4a0f3656492308e0491947da48bddb68481d8a02480f588746abf79646480db34606820545b12fd5459a9f6645523ebe44fa0ee944ca9309442f8a7144034ea0
  | 7, 3 => 0x7e8bc68e7dedb8257dc37e747d70c0917cbee2737ba70d547b8b6d157b25643f7b0cd27d7ac02b0d7a32fc937986643078cbae147897bba57869153f77716025776d4a3d743125b673b6edf47380095b732b423772be1e77722bc3d471d07ca07168f84470da77fc706a5a187065f8156f3349a86e93cc4d6db2c1ee6d06cb8a6cca85bd6c9127b16b59a89b6a80805f69af616d68b0cc4268a20ad96851781f68381a8e678cc6406755e5316739299266d0083c667397b16627fbfa65721eee655320ee652e3e1f6522187b6452a28e6344734f62b949e86273c7bd625c132161c0735e61562fa25e4edd165e0732795d9938845cf0f3c85cd0be0a5c9b51aa
  | 7, 4 => 0x9f82cae19f69f52c9f5539789e0c0bde9d91cd3d9d8bd2d19d83de9e9c7dfb1f9c1bd2849bce82d49b96604b9b0db4ad9a9053da9a7099869a5d28869943fbbc992861a498c54cf79791fca99772425596d678d895a596cd954bc6ed94c77cc794bcbbec946c2b2994483efc936993799353cc4391fb5bc191be64bb906b3c488fc2821f8fb859eb8f52f4678ef3590b8ecfac998e7dd9948e5fe9698e5d05eb8e3c128f8df93b8f8d693f878cfd1bf38c73a10c8bb7e6d08b96d0138b1e5e678ac1f8548a8fd3848a8f990f88b153de87a195fe8734e8a1869d0c928643acb0861f09538551c242851ba7b78345557f80f477dc80a8edac80a2d7a57ea56485
  | 7, 5 => 0xb9a03374b8d61784b8a0f827b88d3ea8b6e3e474b66c4cb1b5d0eae6b5c5e686b5765e35b4c8f1dcb4c862e1b4bb0b98b485f76bb4465a4db41fa4ceb3e566eeb2d293b5b2c1bb80b2565e3eb20c13e1b1bcb467b1b0cb74b0f874f0b0e70fbdb0aae7f5afc3644faf8e9f3baf44eff1aeff5ec7aeecf633adfa1dbfad8f0ce5ad7123f4ad5953abac4698c0abe90a15aaa9c567aaa21efaaa9d04abaa90b5b4a9a3e1e8a87ffe0aa8097be5a7de80e0a78f9a9ca7424183a6b10b63a666ca06a6403555a5fabf58a4e7c4d3a4e029afa473f423a3f94722a38770d5a337dd7ba2d6cd4aa225af67a205f57ca1ca6833a119edf1a0d4638fa03bd43e9fa26a32
  | 7, 6 => 0xd98114e4d9660bcdd89ab972d885eb6dd72ffdb8d5bb6041d544326cd51a4ddcd4ced099d4bb51d0d3f0aeded3ebc1ead3e6491ed37445c4d2e6fa5ed2df8146d28dd89cd1ef7768d1d99dc7d1c68ba5d1b86869d19eea05d0e7f1edd0c279edcf8f816bcd85be64cd3a351bccdd20b9cb987a80cb7f376bcb77eb28cb131b06ca838ab4c9d29163c9359ea3c8d116d2c89fd233c880e03ac838a6dec7d59901c7ac024fc7732d84c732c35fc6c301bec6a01a95c663182bc58dba48c5052eddc474d653c458fe97c406b2bec3e3a88dc244dc54c206d7acc127598dc0c6f7d0bf5887a1bcfd38a6bcbaede9bb9f4f58bb652286bae5df50ba4cef42b9f0f164
  | 7, 7 => 0xf84dbdc2f7474a22f7471e5bf73ca3f5f6efe83ff68cee03f636c076f625d425f5debaa7f4d8d728f408d5b8f3f1910ef2e06376f203166ef1da7ff7f132a566f0d70d67efc9b1d7ef5143ffef0dc6d7ee698a83edcd642ced8e5d74ed55185ded2193a8ec37a8a4eb86191aeb267b0cea9f0c51ea2214bdea20978de9ce0a8ae964b937e8c8270be87b59cbe871bc35e7b38d80e6a3e32ee5f9c30fe5833360e51224f2e4e1993be4b5364fe3c489fde3bd063be364f421e34af87be2bf6959e25db32ae2125b22e1f8e74fe1b985dae196beb4e0684220e0669cf0e009c8a8dffc7207deb35f72ddad7bf3dcfe1ad6dc4560cbdc215dc5dbd6e996db3f7d4c
  | 7, 8 => 0xfece17eefeb0f725fdfbfd39fdca2d26fd99d49efc7d957dfbbbee27fbb29ff4fb13c062f9c1467df9b4a13ff8e22325f84dd18d
  | 8, 0 => 0xee17d85bebaa5577d9e66a7cc853e5fac742b862c63cd4e3b1606fc2b0028674ad042f43a54a46d9a3f1d6579ce3352698d72b3f96692c988d034d138425b93b825c72ab7ef30aa06f7009996bd4974164cd913457a7aa6b39b575da36d61ca92e54f1832c92a79027bad6fd204bc7c71c7fdeee0e7410130bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | 0, 0 => 0xfefef0f0fefef0f0f8f8f8f8f8f8f8f8eeee0000eeee0000eee0eee0eee0eee0ffffffff00000000fef0fef0fef0fef0eeeee0e0eeeee0e08888888888888888
  | 0, 1 => 0xaaaa0000aaaa0000eee0e0e0eee0e0e0ccccccccccccccccaaaaaa00aaaaaa00fff0fff0fff0fff0fffff0f0fffff0f0ffff0000ffff0000eeeeeeee00000000
  | 0, 2 => 0xfff0f0f0fff0f0f0eeecececeeecececfffafaf0fffafaf0aaa0a0a0aaa0a0a0ffffaaaa00000000aaaaa0a0aaaaa0a0ffffaaaaf0f0a0a0fff0faf0fff0faf0
  | 0, 3 => 0xeeeeeeeeeeeeeeeeffffffff55555555ffffff00ffffff00ffffff55ffffff55aaaaaaaaaaaaaaaafffffffffff0f0f0aaaaaaa0aaaaaaa0aaaaaaaaaaa0a0a0
  | 0, 4 => 0xfff1fff1fff1fff1ff00ff00ff00ff00eeeeeeeee0e0e0e0f0f0f0f0f0f0f0f0ee00ee00ee00ee00e0e0e0e0e0e0e0e0ff88ff88ff88ff88f8f0f8f0f8f0f8f0
  | 0, 5 => 0xaaa0aaa0aaa0aaa0ffaaffaa00000000ffaaf0a0ffaaf0a0ffaaffaaf0a0f0a0ffaa0000ffaa0000aa00aa00aa00aa00eeeeee00eeeeee00fffff1f1fffff1f1
  | 0, 6 => 0xcc00cc00cc00cc00fff0aaa0fff0aaa0fffffafaf0f0f0f0ff00aa00ff00aa00fffffffff0f0f0f0ffffaaaaffffaaaafffaf0f0fffaf0f0ffaaffaaffaaffaa
  | 0, 7 => 0xffffffaaffffffaafffcf0f0fffcf0f0ffccffccffccffccccc0ccc0ccc0ccc0ffccffcc00000000ffccf0c0ffccf0c0ffccffccf0c0f0c0ffcc0000ffcc0000
  | 0, 8 => 0xfffcfcfcfffcfcfcccc0c0c0ccc0c0c0ffffffffaaa0a0a0fffafa00fffafa00ccc8c8c8ccc8c8c8fffafafafffafafaffffffccffffffcccccccc00cccccc00
  | 0, 9 => 0xeeeeeeee444444445555555555555555ffffffff000000ffffffff00fff0f000fffffff0fffffff0000f0f00000f0f00ffffffffccc0c0c0eeeaeaeaeeeaeaea
  | 0, 10 => 0xffffffffdd55dd55ffccffcc55445544ffff5555ffff5555cccccccccc44cc44cccccc44cccccc44ff000000ff000000ffffffffcc44cc44ff55ff55ff55ff55
  | 0, 11 => 0xffffffffff55ff55ff00ff0055005500ffffffffff555555ffffff0055555500ffffffffddddddddcccccccc44444444ffffccccffffcccccccc0000cccc0000
  | 0, 12 => 0xffffffff55554444ffddffdd55555555ffffffff55445544ffff0000ff000000ffffffffccccccccffffffffffff5555ffff000055550000ffff0000ff550000
  | 0, 13 => 0xffffffff88008800ffff8800ffff8800ff88ff8800000000ff880000ff88000088008800880088006666666666666666ffffff5555555555ffffffff55555500
  | 0, 14 => 0xffff1111ffff1111ff11ff11ff11ff11f1f1f1f1f1f1f1f19999999999999999ffffffff888888888888888800000000ffff8888ffff88888888000088880000
  | 0, 15 => 0xffffffffeeeeeeeeffffeeee00000000ff00ee00ff00ee00ffffeeeeffffeeeeffeeffee00000000ffee0000ffee0000ffeeffeeffeeffeeffffffff11111111
  | 1, 0 => 0x8888888888008800ffffffffff000000ff888888ff888888ffffff00000000008888880088888800fefefefef0f0f0f0ffff0000eeee0000ff00ff00ee00ee00
  | 1, 1 => 0xcccc8888cccc8888cc88cc88cc88cc88ffffffffcc00cc00aaaaaaaa00000000ffffffffffff0000ffff000000000000ffffffffff00ff00ff00ff0000000000
  | 1, 2 => 0xaaaaaaaa88888888aaaa8888aaaa8888eeeeeeeecc00cc00aaaaaaaa88008800aa88aa88aa88aa88bbbbbbbb11111111ffffffffaaaaaaaacccccccc88888888
  | 1, 3 => 0xfefe0000fefe0000a8a8a8a8a8a8a8a8c8c8c8c8c8c8c8c8ffffffff00110011ffff0011ffff0011f0f1f0f1f0f1f0f1fffffffff1f1f1f1cccccccc00000000
  | 1, 4 => 0xffff0000ffff1111ff00ff00ff11ff11f0f0f0f0f1f1f1f1fe00fe00fe00fe00ffffffff00001111ff00ff11ff00ff11f0f0f1f1f0f0f1f1fefefefe00000000
  | 1, 5 => 0xffffffff00008888ffffffffffff8888ffffffff00770077ffff0077ffff0077aa88aa8888888888eeeeeeeeee00ee00aa888888aa888888cc888888cc888888
  | 1, 6 => 0xfffafffaf0f0f0f0ffff0000ffaa0000ffffffffffaaffaaffffffaa00000000ffffffff00550055ffff0055ffff0055aa55aa55aa55aa55ffff0000ffff8888
  | 1, 7 => 0xffffffff11331133ffff1133ffff1133ffff0000ffff0055ccc8ccc8ccc8ccc8ffffffff00000055ffffffff00440044ffff0044ffff0044aaffaaff00550055
  | 1, 8 => 0xaaaa5555aaaa5555eeaacc00eeaacc00ffffaa00aa00aa00eecceeccaa00aa00eeccaa00eeccaa00cccccccc88008800ffffffff000055ffcccc8800cccc8800
  | 1, 9 => 0xff00ff44ff00ff44ccccc8c8ccccc8c8ffffeeaacc00cc00ffffaaaacc008800aaaa8800aaaa8800aaaaffff00005555ffffffff00005555ff00ff55ff00ff55
  | 1, 10 => 0xeeeeeeeecccccccccc88cc88cc00cc00aaaaaaaa55555555ff00ff00aa00aa00ffffffff005500ffff00fa00ff00fa00ff00ff00ff00ff55ffffffff00004444
  | 1, 11 => 0xcccccccccc00cc00aaaaaaff000000ffaaeeaaeeaaeeaaeeffff0033ffff0033aabbaabb00330033aa88aa8800000000aa22aa22aa22aa22ffff0055ffff00ff
  | 1, 12 => 0xffffffff33333333ffff3333ffff0000ffffffff33330000ffff3333ffff3333aaaaaaaaaa22aa22aaaaaa22aaaaaa223333333333333333ffff0000ffff00ff
  | 1, 13 => 0xfffcfffcf0f0f0f0ffff0000ffcc0000ffffffffffccffccffffffcc00000000ffffffff00330033cc33cc33cc33cc33ffffffff55775577ffff333333333333
  | 1, 14 => 0xffffffff11551155ffff1155ffff1155ffff0000ffff0033aaa8aaa8aaa8aaa8ffffffff00000033aaaaaaaa00220022ffffffff00220022ffff0022ffff0022
  | 1, 15 => 0xcccc3333cccc3333ffffffffff00cc00ff00cc00ff00cc00ffccffccff00ff00ffffffffffffcc00ffff0000cc000000ffff0000eeaa0000ffffffffeeaaeeaa
  | 2, 0 => 0xffff0033ffff00ffcccccccc33333333ff00ff00cc00cc00ffffaaaaffff8888ffffffff003300ffffffffff11115555ff11ff55ff11ff55ff00ff00ff00ff33
  | 2, 1 => 0xffffffff000000ccaaaaaaeeaaaaaaeeffffffff000000aacccccceecccccceeff0000ffff0000ff000000ff000000ff000f0f0f000f0f0fffffffff555555ff
  | 2, 2 => 0xccccccccccc0ccc0aaaaaaaaaaa0aaa0fffff0f0fff0f0f0ff00ff0000ff00ffaaaaaaaaaa00aa00ffffffff00555555ccccccc0ccccccc0aaaaaaaa000000aa
  | 2, 3 => 0xffffffff44444444dddddddddddddddd4444444444444444aaaaaaaa00008888ffff0000ffff00ccaaaaaaaaaaeeaaeeffff0000ffff00aacccccccccceeccee
  | 2, 4 => 0xffff0000ffff00ff00ff00ff00fffffffffff5f5f5f50f0f0f0f0f0f0f0fffffffff555500005555000055550000ffffffff550055005500550055005500
  | 2, 5 => 0xffff4444ffff4444ff44ff44ff44ff44ffffddddffffddddffddffddffddffdd55555555ffffffff00000000ffffffff555555550000000000000000aaaaaaaa
  | 2, 6 => 0x5555555544444444dddd5555dddd55555555444455554444dd55dd55dd55dd555544554455445544f5f5f5f5f5f5f5f5cccc4444cccc4444cc44cc44cc44cc44
  | 2, 7 => 0x11111111111111117777777777777777ffff555555555555ff55ff55555555555555555555005500ff555555ff5555555555550055555500dddddddd55555555
  | 2, 8 => 0x111100001111fefefefefefefefefcfcfcfcfcfcfcfcfafafafafafafafaffffffffffeeffeeffffffeeffffffee0011001100110011bbbbbbbbbbbbbbbb
  | 2, 9 => 0xffeeffeeeeeeeeeeffccffccccccccccffeeeeeeffeeeeeeffccccccffccccccffaaaaaaffaaaaaa00ee00ee00ee00ee0000000011111111ffffffffffffeeee
  | 2, 10 => 0x770077007700772222222222222222ffffffff77777777ffff7777ffff7777ff77ff77ff77ff7700000000eeeeeeeeffffeeeeeeeeeeee0000eeee0000eeee
  | 2, 11 => 0xeeeeaaaaeeeeaaaaeeaaeeaaeeaaeeaaeeeecccceeeecccceecceecceecceecc00000000777777770000777700007777ffffffffff88ff88ffffff88ffffff88
  | 2, 12 => 0xffbbffbbffbbffbb00550055005500550000000088888888ffff8888888888880000888800008888ff88ff88888888880088008800880088eeeeeeeeaaaaaaaa
  | 2, 13 => 0xffeeffeeffaaffaaffaaffaacc88cc88ffeeffaaffeeffaaffaacc88ffaacc88ffffffffcc88cc88ffffcc88ffffcc8833773377337733773322332233223322
  | 2, 14 => 0x550055cccccccccc88cc88fffafffafffafffaffffffffffffffaa0000005500000055cccccc88cccccc880044004400440044ccddccddccddccdd
  | 2, 15 => 0xeecceecc00000000ffffffffeecceecceecc0000eecc0000ffffeeccffffeecc113311331133113300000000ffaaffaaffffffaaffaaffaa0000ffaa0000ffaa
  | 3, 0 => 0xffaaffaaff00ff00ffaaff00ffaaff000000000055ff55ffffffffffaa00aa00ffffaa0000000000ffffffffffffaa00000055ff000055ffffffaa00ffffaa00
  | 3, 1 => 0xffffeeaaffffeeaaffffcc00ffffcc00ffccaa88ffccaa883333222233332222ffffbbbbffffbbbb0000555500005555ff33ff33ff33ff33bb33bb33bb33bb33
  | 3, 2 => 0xffffaaaaff00aa00ffffffffffffaaaafffffafafffffafa00ff00aa00ff00aaffffaaaacccc8888ffffffffcccc8888ffccff88ffccff883333777733337777
  | 3, 3 => 0xffeeffccffeeffcc111133331111333300000000ffffaaaa0000000000005555ff00ff00ff00aa00cccccccccccc88880000444400004444ccccddddccccdddd
  | 3, 4 => 0xffffccccaaaa8888ffccffccaa88aa883333333322222222ffffffffbbbbbbbb0000000055555555bbbb3333bbbb3333005500ff005500ffcc88cc00cc88cc00
  | 3, 5 => 0xff00ff00ff55ff550000000044444444ccccccccddddddddffffff00aaaaaa0000ff00ff00aa00aaffffccccffff8888ffccffccff88ff883333333377777777
  | 3, 6 => 0x333300003333eeaaeeaacc00cc000033003300330033bbbbbbbb333333330055005500ff00ffffeeffeeffccffcc1111111133333333ffff0000ffff5555
  | 3, 7 => 0xffff33330000000033330000333300003300330033003300bbbbbbbb000000000000000000ff00ff000000003333333300cc00cc00cc00cc00aa00aa00aa00aa
  | 3, 8 => 0xffffffffffff3333aaaa2222aaaa2222ffffffffff33ff33ffffff33ffffff33ffffffff22222222ffff2222ffff2222ff22ff22ff22ff223333333300000000
  | 3, 9 => 0xffffffffaa88aa88ffffaa88ffffaa885577557755775577ff33ff33333333333333333333003300ff333333ff3333333333330033333300aaaaaaaa22222222
  | 3, 10 => 0x330033aaaaaaaaaa88aa88fffcfffcfffcfffcffffffffffffffcc0000003300000033aaaaaa88aaaaaa880022002200220022aabbaabbaabbaabb
  | 3, 11 => 0x33ff33ff000033ff000033ffeeaaeeaa00000000eeaa0000eeaa0000115511551155115500000000ffccffccffffffccffccffcc0000ffcc0000ffcc
  | 3, 12 => 0xffffccccff00cc00ffffffffffffcccc00ff00cc00ff00ccffffffffaaaa8888ffaaff88ffaaff885555777755557777ffffcc00cc00cc00ffccff00ffccff00
  | 3, 13 => 0x11115555111155550000000000003333ff00ff00ff00cc00aaaaaaaaaaaa8888ffffffff00003333ff00ff33ff00ff330000222200002222aaaabbbbaaaabbbb
  | 3, 14 => 0xffffff00ff00ff00ffffff00cccccc0000ff00ff00cc00ccffaaffaaff88ff885555555577777777003300ff003300ffaa88aa00aa88aa00ee00aa00ee00aa00
  | 3, 15 => 0xcceecceecceeccee0033003300ff00ffaa88aa88aa00aa001111111155555555ffff0000ffff3333ff00ff00ff33ff330000000022222222aaaaaaaabbbbbbbb
  | 4, 0 => 0xaaaaaa0000000000ffffffffaaaaaa00eeeeeecceeeeeecc555555ff555555ffffffffff00cc00ccffff00ccffff00ccffffffff00aa00aaffff00aaffff00aa
  | 4, 1 => 0xaaaaaaaaaaaaaa00000000cc000000ccccccccffccccccff000000aa000000aaaaaaaaffaaaaaaffffffffffcccccc00333333ff333333ffeeeeeeaaeeeeeeaa
  | 4, 2 => 0xeeeeeeeeeecceecc5555555555ff55ff0033333300333333005555550055555500000000ffffff00fffffff0f0f0f0f000000000000000ffcccccccccccccc00
  | 4, 3 => 0xaa00aaaaaaaaaaaaffaafffffffffffff0fff00000ffff0000ff00ffffccccffffcc003333333333ff33ffeeeeeeeeeeaaeeaaffffaaaaffffaa00
  | 4, 4 => 0xff00ffaaff00ffaacccceeeecccceeeeffffffff0000cccc00330033333333330055005555555555cc88cc88888888880000000000cc00ccccccccccccffccff
  | 4, 5 => 0xaaaaaa00aa00aa000000333333333333aaaa8888888888880000555555555555cccc8888888888880000cccc0000ccccff00ffccff00ffccaaaaeeeeaaaaeeee
  | 4, 6 => 0xff00ff0000000000ff000000ff0000ff00ff00ffccffccaaaaaaaaeeeeeeeeff00ff00ffaaffaacccccccceeeeeeee000000ff00ff00ffcccccc00cc00cc00
  | 4, 7 => 0xff00ff0000000000ccccccccffffccccccccccccffffaaaaaaaaaaaa0000ff000000ff000000aaaa0000aaaaffaaffaaaaaaaaaaffffffffffffff00
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2c080040040681703419405c0d0600c400c0200400400c170580c404c10034124044100340f400c060140440280801000400c1503414400c0e0340c400c0701000402406020044
  | 4, 0, 0 => 0xc070080d06d4030900108c00500c2809c0d06d403008010341b500c090842007d40305c0d03014500c1d11c4606d41d130170341b5028130d80d06d435024100341b5068170341b03140305c1f0340c500c1c05c0d06d43b0e8240dc1b5074170341b06140902c0607c085
  | 4, 0, 1 => 0xc320400d04940a008080341b500c0b01c1f00140b020010341b502c2e0b40d06d4030900501000504c340900d0494110d0240340f500c0a0081f00142e0b4240342a500c310c00d0bd44d074170341b500c0508c22001403110170341b500c170a40d06d40a04c100341b5
  | 4, 0, 2 => 0xc1d05c4306d4090202308800500c1d0380d06d42c0ac240342a500c1d05c480354390e0240dc1b5098080142200141e074170341b500c0b0181f015426090080040051241d05c0d06d411024100341b51141d05c0d06d40a02c1f02000500c170341b129403104171001b5
  | 4, 0, 3 => 0xc3e0f43c06d4030fc170340c500c1d05c1606d4030744203414502c3b0e80d06d435024360341b500c1d05c1f0014090902508c005028080100d06d4260902501400500c090080607d403054170341b500c070100d06d409090080100050cc320400d03d41a12c170341b5
  | 5, 0, 0 => 0xc090f4243a81b600c30090050342a61e009090230341b600c59098243001b6394e4098240341b6078090d0240341b600c09098a50341b60cc24014230341b600c091e4240dc936024c80900d06c8c618c640982437c1b600c771d8240341b63acdc098240341b600c320d02403412600c091d82407c00600c090989a0341b6
  | 5, 0, 1 => 0x24260904f0341b622409450240341b602476090080341b634009098240341b600c090842407c6b600c2b140240341b618c09098244181b60d4320240b0341b63b409414242601b600003024260906a504c091f4240341b60243b0982407c00600c640982403516600c770982407c0060283d0ec240dc1b60240808c220341b6
  | 5, 0, 2 => 0x3cc09098240341b600c261d4050341b602424020040341b602426090950341b600c09400240341b61dc26090080341b6190260900d06c9760243d090080dc1b6024260901f020006024260901f03494600c0909824034e36028260901f02000600c09098240006a600c0909824034e26078090c0240342a62e809098240341b6
  | 5, 0, 3 => 0x242e0982407c0060e438098240341b63703b098240341b6024a0090230341b600cdc0f4240dc1b600cf5098240341b6024260900d06d1c602488090aa0341b600c32090230340f6360260900d06c8c63dc09098240341b600ca4090050341b60000302424034b1522c8a0c0240342a62440909824034d562c82e098240341b6
  | 5, 0, 4 => 0xc41148241001b622ce8098240341b600c81200240341b600c090982414c1b600c7d090050341b600c2407c0508c00621009098244441b6024260900d3748c60c02e0ac240342a600c091d4230341b6024260900d3281b600009450240341b51fc09098242609761a009098240341b607832098240340f607864098240341b6
  | 5, 0, 5 => 0xc7a090230341b607859098241601b62ec09098240341b600c260901f0149e6210090982403419600c090901f2382a600c59090231601b600c2b098242f01b6218e4098240341b61140905c260341b600cbe098240341b618c093f0240dc1b600c3f074170341b615c09098240341b600c1d05c0d06c006044090d0240341b6
  | 5, 0, 6 => 0xc1d05c0d06d0a6024261d40d06c8c600c260901f0149d61240905c260341b600c090901f08c9e62d4092202403513609824094050341b600c1d108170341b628c09098240341b60283204c0b0341b609008014230341b600c090d0243381b600c1d42c240341b600c02090050341b600c7c0982423c0f600c260182407c056
  | 5, 0, 7 => 0x780905c260341b600c3809824034f460b02b098240341b600c1d05c1f0341b600c3e02c3d0341b602424094230341b616c09098241681b618c09200242601b6024260900d06cd56024262082407c00619c09098240341b600c310c0240342a634c09098240341b6024340901f0348c60982407c0523000600c090182407c236
  | 5, 0, 8 => 0xc092002407c00600c1d05c0d06c4e62bc09098240341b623432098240340f60247b0c0240342a60001a074170341b51fc090982402000600c090982407c87600003098243fc1b50c813098240341260242407c2323000604c09090230341b600c090901f0dc93600c090901f08c9d60000909824034d5500c3102c300341b6
  | 5, 0, 9 => 0xcc260901f01400600c0b0901f01400600c32040240340f600c090982007c006000030741706ce1500c090980e0341b630409098240341b600c090982407cab60781d148240341b600003074170344e504c090d8240341b640c09098240341b600c090d02407c0061e0091d8240341b600cbd098240341b600c0905c261200d6
  | 5, 0, 10 => 0x242e098242f01b600c09098240351a61a409098240341b600cb20c0240342a626409098750341b632409320240341b60242607c0808800600c1d05c0d06c14618c090c0242602a600c7c098240140062cc2b098240341b600c6e0982407c0061e077098240341b600c1d05c0d1181b61e0090982407c0060cc320d0240340f6
  | 5, 0, 11 => 0x243b09824034f461f8091f4240341b600c090982407c8363b4092202437c1b618c09098243081b62ccb2098240341b600c24014230341b618861098240341b600c1d05c0d06d09624409090230348c600c0905c2610c1b600c3e0f4240dc1b623459098241601b60cc090901f08c00602480090080341b600c0933c240341b6
  | 5, 0, 12 => 0x7809090230341b60246d0982407c00600d07098240341b602430090080342a600c09084200341b600c320f4240dc0f600c091d8750341b618c09098241681b6234f9098240341b6324090d0240341b600cb60c0240342a604c09348240341b600c640982407c0062b88a098240341b607826090050341b63e00909824034946
  | 5, 0, 13 => 0x280b0c02e0341b604c09040240341b640809098240341b622c8a090230341b600c091e42408c0060243d0903706cda600c7c0d0240340f60f4380903706c8c607809098241501b6028300b8240342a600cf0098240341b600c77098750341b600c790ac240342a600c090987507c00602466098240341b644809098240341b6
  | 5, 0, 14 => 0x24a4090080341b60982407c08014006024260900d3781b6024261d4080341b600c090982407ca9600c7a0f4240dc1b600c7a0982407c0062d409350240348c600c09404240341b600c091f42407c006024260900d36c1b600c7c0982416096600c410e0240dc1b604c09098243381b600d19098240341b617409098240341b6
  | 5, 0, 15 => 0x242407c0808c00600c0905c2607c00600c640982445c1b6024260900d230d96224034540b0341b617009098240341b60780a02c0d06c4e600c090082407c0063c409098240341b60cc3d0e0240dc1b618c09098243101b600c300ac240342f632432098240340f622cc5098240341b60ec3a098240341b600c09098a10341b6
  | 5, 1, 0 => 0x4c090f4240dc1b604c090982407c00600c24004230341b633009098240341b63a409098240341b600c09288240341b60cc32024100341b600c550d0240341b600cac098240341b600cd8098240341b623426090050341b600c260901f23c0f60001e0280b0344e50000342c240341b50247d090080341b600c1d05c0d06c0c6
  | 5, 1, 1 => 0x7838098240341b61f809090230341b600ca7098240341b600c3f0ac240342a600009098244181b500c32320240340f600d1b098240341b602402090080341b6024260182407c0862d4090b8240342a600c091082603414600c1d1482407c006024260901f0209e600c81090230341b60000305c0d06d0a50680902c170341b6
  | 5, 1, 2 => 0xc6c0982407c00600c76090050341b6224092202407c0060247b090230341b642009098240341b600c09214260901f600c0905c500341b600c07090230341b6024b70c0240342a62fc09098240341b6024260901f0209d64108a098240341b600c0909c750341b600c0508c220341b600c28098750341b600c0905c260581b6
  | 5, 1, 3 => 0xc24014040341b618c09090232601b600c3d090050dc1b614409098240341b600c260901f01400600c0a0081f0341b600c09098240350e60f43b0e0240dc1b6224e0220240341b6024260901f2408c60d4090d0240341b6024170980d06c18600c3f148240340c6210090982407c006244090f4240dc8c60782b098240341b6
  | 5, 1, 4 => 0xc3f0d0240340f600cf6098240341b600c1c148240341b600c77090230341b600c090901f08c0061bc090982407c00600c0a0901f08c00600c0b01c1f0341b60240b0901f02000600cee0f4240dc1b63b4090ec240dc1b600c9b098240341b600c2b0901f0342a6024300b8240342f61cc090982407c72600c1d05c0d1001b6
  | 5, 1, 5 => 0x22c8a0f4240dc1b6024260900d2e01b600c0911c261181b622c8a0982407c00600c3d0e0240f01b604c09320240341b63ecfa098240341b600003024243a81b500c520901f0340c643c09098240341b6078090f4240dc1b6078090982407c00600c1d05c0d06ce162b409098240341b62cc090c0240342a61e009098750341b6
  | 5, 1, 6 => 0xc59098243fc1b61dc260900d06c8c618c64414240341b600c590c0241602a600c5505c260341b6218090982407c0063ac38098240341b602426090d73581b62c8260900d06c8c6024760900d06c8c621071098240341b602424020230341b6244090982403494602824020230341b602426090d737c1b600c590982430c1b6
  | 5, 1, 7 => 0x30740d06d09500c09344240341b6000030242609074543409098240341b6028130d0240341b600cb9098240341b600c09098244601b600c260901f1609662d0090c0240342a60c02b0900d2302a6380260900d06c8c600c7a0c0240342a6024260900d06d10600c090c024034b1619409098240341b600c340901f0340f6
  | 5, 1, 8 => 0x243d0ec240f01b600c090982407ca861cc64098240341b617c09178240341b600c810982407c00639ce6098240341b633409098240341b600c321f4240340f61fc09098242408c600c3209824034c7607860098240341b600c710982407c7060000309824034c753f859098241601b60280b07c080341b600c1d11c170341b6
  | 5, 1, 9 => 0x24409200240348c6024260900d06cf260b82d098240341b61f8090982407c00600ce405c260341b600c9f090230341b63ac090f4240dc1b600c091e4242382a600c3209824034cb60cc300ac240342a600c380982407c00604c090c0240342a6234090982407c006370260900d06c8c60000305c0d06c0c527009098240341b6
  | 5, 1, 10 => 0xc09098244301b6074840280b0341b60680a05c260341b602482090230341b6024ef0f4240dc1b600c2601c2407c00600c52090290341b600c591f4241601b6024260901f26097609824020010341b6024260900d2481b60900508c0d06c8c60280b0f43b0341b600c2607c0508800600c0a0c8100341b600c32098243180d6
  | 5, 1, 11 => 0x3b0090f4240dc1b600c090982407c74600cb0098240341b600c09098241501b61e026090050341b600c09298240341b6024260901f23c8c600c0907c2308800602456098240341b61341d148240341b600c413f4241601b600c41074170341b60247b0f4240dc1b60247b0982407c00600c2b0982407c00600c80090050341b6
  | 5, 1, 12 => 0x9808014220341b6
  | 6, 0, 0 => 0x2426090d706c8c001c03164263f4241601b718c03024260915c06dc030242408c0d06c0071bc09098240341b001c00024260904e3852a600c7a0f4260900d06dc030254d098240341b707809098240341b475c0302426092080341b73b409098240341b231c0004c090982406ce1600c090c02e0900d0a9c03074520900d06c4e700c0905c260341b051c0302635098240341b7
  | 6, 0, 1 => 0xc790e0260900d06dc1e024260900d06c00718c03024300900d0a9c03024260901f00070782803024260900d06dc73024260900d2601b722c8a098240341b499c03024260900d06d5a700c09098240341b5a5c8b00c090c0240342a704c09098240348f06dc0000c1d1482406ce1621009098240341b429c09098240341b231b7700d8b024260900d06dc0000c1d148240344e6
  | 6, 0, 2 => 0x24260900d06c97231c000243d0ec240dc1b60011f024260900d06d80302426091360341b700cb60c0260900d06dc09098240200d06c2a700c1d1c4260900d06dc89024880901f0341b700c64098240341b44dc03024170980d06d09700c32098340900d03dc0376409098240341b723409098240341b49dc000242e0900d06d26600dd50e0260900d06dc030c80909824034967
  | 6, 0, 3 => 0xc09098240341b76dc7300c090982407c00715409098240341b231cb500c2b098240341b72340909824034df06dc090c026090080341b700c7c024260901f001c030242457df00341b7210090982407c0d06dc030242408c0d1601b70cc3d0e0260900d06dc0302c3d0e0240341b7244090982407c0d231c03024260900d06e31700c0959c260900d06dc03024260901f035137
  | 6, 0, 4 => 0x22409220240341b139d23024260900d06c4e700c260901f0140d06dc030252e098240341b7104ec024260900d06dc1e024260900d1601b722c03600260900d06dd1f024260900d06d1d700c1c024260900d06dc0380809098240341b70008d098240341b49d88b228260900d06c00722c03390260900d06dc030242408c0d06c8c700c09098240341b4edc031f0090982423c1b7
  | 6, 0, 5 => 0x123024260900d139809098240341b2311d7028300b8260900d06dc84024260900d06c4e700c64098240341b6edc03024260900d6d01b724409098240348c139c1e024260900d06c8c755403024260900d06dc091e47b098240341b700c09090230341b03dc03024260901f08c00700c790ac260900d06dc09098240341b231ba700c09098240341b5e1c00394090982406ce16
  | 6, 0, 6 => 0x21809098240341b001c13024260900d0dc1b700c09098243100d06dc03024260901f0340c70001e024260900d231800224092202406ce1604c090f4260900d06dc0302430140240341b7024260901f0201b001c03024260900d82c1b7024300b8260900d06dc03164090d0240341b70001e098240344e49d8095d42e098240341b700089024880900d139803024260901f035407
  | 6, 0, 7 => 0x1e003024260900d06dc000242408c0d06d2a600c09098240341b761c0000c260900d06d7860240b0901f0200d06dc03098240140d06c4e73b4030e0260900d06dc32024340900d06c8c700084024260901b385800024260901f020006000090d0240341b231803024210900d06c2a700091024260908c38581e024260900d06c0f732409098240341b629c0021009098240344e6
  | 6, 0, 8 => 0xce6098240341b385c03024260900d06d8571f009098240200d06dc030c809098245780d7104090ec260900d06dc0000c26090050344e6244030243d0903706dc03025b2098240341b7024260900d06c8c6e5c03104090f4240dc1b70fc09098240341b231c9100c090982407c007024260900d06c8c6cdc030242407c230341b700dfb024260900d06dc030282407c230341b7
  | 6, 0, 9 => 0x3098240341b76180000003074170341b500c09098246d80d06dc031c4090982407c00700c211b0260900d06dc03098240345806c96700c260901f0140d001c1e024260901f0341b700c090982407cdf06dc030254b0982407c0d723409098240341b251c03024260900d06dfe700c09098240341b7f5c03024260901f2401b700c096bc260900d06dc0000c260900506ce16
  | 6, 0, 10 => 0x780a098240341b139c03024790982407c007000030242408c0d1398031c4260900d06c70723432024260900d06dc0002426091bc06ce1600c59024300900d0a9c090c0240341b2302a700003098241601b6dd803024260901b0011d700c09090230341b139c00024260900d06d7a6024260900808c0d06dc035a809098240341b71e009098240341b4fdc0316409098245701b7
  | 6, 0, 11 => 0xc090982407c0049dc097543b098240341b7000090c0240348c0a98091e43b098240341b7000260900d2304e49d800024260900d06d9d600c09098240341b679c1e024260900d06c4e722403454260900d06dc8b228260901f0341b7000030242408c1b385803025870900d06c2a700c09098245780d001c03024260900d06dc6700c091e43d0903706dde600c097b4240341b7
  | 6, 0, 12 => 0xc32024100900d06dc6361009098240341b700c090982407c0d259c09098240341b2310a739009098240341b231c0007809098240344e600c09098240341b7d5c03654090d0240341b700c09098240341b825c030242407c2303400700c090d0240341b385c000780a098240344e600c090f4240dc1b49dc000982406c8c38527622d84024260900d06dc003ac09098240341b6
  | 6, 0, 13 => 0xc09098240341b851cb500cb6098240341b73b463024260909806dc03024260900d2a01b7244090982403437231c840243d098240341b7024260900d06c8c24dc0363c09098240341b70cc32024340900d06dc910243d098240348c760009098240341b231c03024260900d06d81700c09320240341b629c03024500900d06d2070001e024260901b38580902c3d0ec240341b7
  | 6, 0, 14 => 0x3f859024260900d06dc3d0ec38098240341b723409098240341b001c0000c3d0903706d27600c59024260904006dc6200c09098240341b713403024260900d06dcb300c09098240341b7000030982407c0049d886024260901f0341b7074840240b0900d06dc1e02450098240341b722c8a098240341b139c03164e4098240341b700003024500900d48180359009098240341b7
  | 6, 0, 15 => 0xc09228300900d0a9c0909946090080341b700c09098240341b735dcf00c09098240341b70008b228260901b385803098240140d0dc1b700c09098240341b859c8900c090982407c00700c090c0240348e0a9c036b009098240341b700c3d098240140d06dc030e0260900d06c0070008b228260900d139813024260d0240341b700c260915e7700d06dc0316580098240341b7
  | 6, 1, 0 => 0xc090982407c001adced0243b098240341b700c09098246b40d06dc03024260900d06dec700d2f024260900d06dc8900ce0098240341b73b4030243d0903706dc63024260909806c97721809098240341b139c32024260901f0348c722433190260900d06dd1f024260900d06c4e702479098240200d06dc0000c090900d0a9666224031900b0900d06dc03024260900d06e117
  | 6, 1, 1 => 0x243d0982435c1b231c0000c090900d06d94623409098240341b231c00218090982406ce1600c59098241601b259c0021809098240344e6024260900d2601b25dc03024260900d6881b723409098240345806dc000900d06d2649d2a600c090c0240342a385cb50242e098240341b700cb2024260900d06dc033b83d098240341b70011f024260900d13998e024260900d06c8c7
  | 6, 1, 2 => 0xc090d0240341b629ce702426220240341b716c1e024260900d06dc63024260909806dba700c77024260900d06dc03025e00900d0dc1b718c09098242601b499c0000c091d8240341b600c09090230349806dc091e42e098240341b700c3f0ac260900d06dc7f24409098240348c7224090982435c0d06dc00024260900d06d52600c2b098240341b001e0300c09098240341b7
  | 6, 1, 3 => 0x7809098240349806dc03074520900d06c0c700c09098520901f001c09098240348f06c8c702450098240341b231d25024260900d06c4e707809098240343706dc090f4240343706c8c700ce8024260900d06dc03024261d40d06d3f7024260901f0348c001c1e0243d098240341b700c09098240341b885c030243d0982437c1b7000032c8260900d06d88d024260900d06c0f7
  | 6, 1, 4 => 0xc32024260901f001c0000c240344e49927600c590247d0900d06dc030e0260900d06c93717c1e024260900d06dc0049409098240344e600c810982407c0d06dc03024260900d06de57024b70c0260900d06dc03390260900d06dbe700c090c02b0900d0a9c7f00c26090050341b760183024260900d06dc03024260900d06d5b700ce0024260900d06dc03024260900d8c01b7
  | 6, 1, 5 => 0x24265102407c08035c034f409098240341b7234090982407c0d06dc89024880900d06d13722c8a0f4260900d06dc03024260901f00126700c090c0240342a4a9c63024260909806c00700c300ac240341b0a9c09084260900d06c8c7000030901b3852649d8030c8260900d03ce1700c320243d0903706dc03190260900d06ce1700c09098240a40d06dc0000c77098240341b6
  | 6, 1, 6 => 0xe1b024260900d06dcfb23409098240341b71fc030242408c0d06dc63024260900d37c1b700009098240341b77d803025ea098240341b71341d024260900d06dc035e409098240341b700003148240341b42981e024260900d06d22700c380982407c0d06dc8b024260900d37c1b7000030c02b0900d0a980000ce0098240341b600c41024fd0900d06dc8b228260900d0dc1b7
  | 6, 1, 7 => 0x243b098240341b001c8b39c09098240341b700c090f4240dc1b001c03024260900d06d8c72b803024260900d06dc034b409098240341b723409098240341b139c030981f014220341b700d54024260900d06dc03024260900d8401b71fc03024260909006dc03024260900d06dab7000090982406d2b38587e024260901f0341b700c09098240341b4d5c00024260900d4ac4e6
  | 6, 1, 8 => 0xc09698260900d06dc00234090982406ce1648409098240341b139c1e02426220240341b700d58024260900d06dc6339c09098240341b700cdc024260900d06dc03098070901f0341b70008d024260900d13980000c320900d03d26600c09098240341b7c5c031f0090d0240341b765803024340900d06dc0000c640900d06d26622409220240341b6edc030e0260900d06c4e7
  | 6, 1, 9 => 0x6fc09098240341b385c03164260905806ce1702426090080341b499c0048409098240344e624403024260900d25dc03024260900d06def700c09098240341b831c0000c380982406ce1621009098240341b031c03024210900d06c6b70247b0982407c0d06dc09098240341b231b17000030e0260900d139803024260900d06de9700c2b0982407c0d06dc0302424020230341b7
  | 6, 1, 10 => 0xc090982407c8c001c0302426092050341b700003098240340f62980302424014230341b700c090c0260900d24dc09098240341b03207700003370260900d06d8730248a098240341b700c09098240341b595c0302450148240341b700c090f4241603706dc000780909824138e1600c0907c230880d06dc03024260901f16000700c3d0e0240343706dc036c009098240341b7
  | 6, 1, 11 => 0xc320c0260900d03dc03024260900d06dee700de7024260900d06dc0000c2b098240344e680403024260900d06dc63024260901f2601b700c640c0260900d06dc637dc09098240341b724403024800900d06dc030243d624240341b700e18024260900d06dcb302430098240341b700c32098240340f0a9c030c8260900d03d8a700c090f4240dc1b231c030ac260900d06c4e7
  | 6, 1, 12 => 0x30900508c0d06d80302426091980341b732432024260900d06dc03024260900d5d81b700c091d82407c0d06dc09098240341b231667000c9024260900d06d88b00c09090230341b7024260900d501bc06dc03024300982457c0d700c09098240341b665c030243d0903706c0f7000030ac260901b38589100c090d0240341b700c090982407c0f001c09098240200d06c007
  | 6, 1, 13 => 0xc265142407c0506dc6300c09098242401b722c1e024260900d06dc1e024260911e0341b764803024260900d06dc030259f098240341b70243b098240341b24dc0369c09098240341b700c090f4240dc1b24dc0000c090900d06d4a600009220240341b6ed87f024260900d06c8c700c09098248c80d06dc03024260900d8881b700003164241601b49986300c09090230341b7
  | 6, 1, 14 => 0xc3d0e0260900d06dc03024260901f23c1b70006302426090981398090ec260901f0341b700c770982407c0d06dc3f0242e098240341b700c09098240341b671c030243d0901f0dc1b700c0905c260341b385c090b8260900d06c00718c1e024260900d06dc6300c090982437c1b7000090f4240dc1b4a9803074520900d1001b7000090982407c004a9863024260909806c4e7
  | 6, 1, 15 => 0xc09098240341b75dc03024260901f0004e700c095142407c2306dd9504c09098240341b704c09098240341b385c031f032098240340f700c0978c260900d06dc0000c090903706db5600c0909824034d606dc03164260905806c2a73ac090f4260900d06dc00024240341b49928600009098242304e385803024260900d06e2e723409098240349806ddc300c09098240341b7
  | 6, 2, 0 => 0xc09098240341b811c03024260900d6801b700c1d148240341b385c03025f4098240341b7024300b8240341b0a9c1e024260900d1681b700003025890901b6f580000c09098245015660c8130240b0900d06dc090ec260900d06c4e700d97024260900d06dc030243d0903706c4e700c590c0260905806dc9100c090c0240342a700c09098240341b87dc09098240341b44c8c7
  | 6, 2, 1 => 0xc090900d2381b0a9c0000c09320240341b62d0090c0260900d06dc300ac260900d06c8c70247b0f4260900d06dc000243b0982406ce161fc03204260900d06dc0302426090d706c007000090c02e0900d0a98030f42b098240341b700c7a0c0260900d06dc03024260900d06dcb7000030d0240341b49d8000243b098240344e6000030243d090371398093bc3d098240341b7
  | 6, 2, 2 => 0x13024240341b499803024790c0240342a721009098240344006dc0310409098241001b700c09098240341b251c09098240341b231bb7024260900d5001b231c8d024260900d06ddf70243d0ec240343706dc031c4260900d1601b7024260901f0200d06dc09098244780d06c8c700c32024c80900d06dc0a0982407c080341b722463190260900d06dcb500c090c0240342a7
  | 6, 2, 3 => 0xc7c164260905806dc630243d098242601b702426090080341b139c0373809098240341b73b0090f4260900d06dc03098240140d06d3f700c71098240341b03dc000242406ce14992a600df6024260900d06dc03024300900d0a9277000090900d139264a9803024210982407c00769003024260900d06dc91024260900d231a37024260900d06c8c6d5c09098240341b2300c7
  | 6, 2, 4 => 0xc09098240341b88dcb500c64098240341b700c09098240341b7e5c0002426090080344e600c09098240362b06dc031f0091f4240341b700c09098244781b475c03024260900d06dda700c090982407c001c9c0316409090230341b718c09098242603706dc03024260900d06dd177ac03024260900d06dce5024260900d06ce1700c090982403400559c090b8260901f0341b7
  | 6, 2, 5 => 0x24409098240348c385c13024260900d06c2a704c09098240341b629c1e16409098240341b700c09098240341b6b9c0000c09098244791d600003024260341b42580315426148240341b700c09098244e00d06dc0000c300900d0a927622409220240341b385c030ac260900d06d66700009098240201b385803024790982403493700c09098240341b749c000242408c0d06c8c6
  | 6, 2, 6 => 0xc09098240341b8b5c03024260900d06de2700c0b0c02b0900d06dc030243d0982407c00700063190260900d06d8030242408c0d06d3f704c090c0260900d06dc030c855098240341b70242e098240341b139c03024260900d7a01b700c09098240341b721c84024260900d06ce17024260901f0200d001c030901f014230341b700c097e8260900d06dc030244705c260341b7
  | 6, 2, 7 => 0xc090982407c98001c030c8090d0240341b700c091e4260908e06dc000242e098240344e600d04024260900d06dd5900c09098240341b700c09098244d00d06dc0354409098240341b70000302424138e14998090f43b098240341b700c090982407c37001c03028320d0240341b700c09098240341b5edc330c02b098240341b760803024260900d06dc0a0f43b098240341b7
  | 6, 2, 8 => 0x22c8d024260900d06dc0310459098241601b700c090900d0dc1b24dc09228260900d06c97700c09098240341b6cdc0371009098240341b707484028260900d06dc03024260900d06e0e700c09098240341b5c5c0350809098240341b7000090b8260901b38580378409098240341b700c090f4242603706dc0302633098240341b700c26090050341b385c03024260900d6201b7
  | 6, 2, 9 => 0xc092282408c0d06dc09098245700d06c8c700c09098240341b21dc03024260900d8d01b71fc63024260909806dc6323409098240341b707809098240341b68dc0909824579dd0341b7024260900d06c8c259c0302553098240341b700c09098248800d06dc03190260900d37c1b700c260915c5f40d06dc0039c090982406dc0600078024260900d06d80000c2b0900d06c2a6
  | 6, 2, 10 => 0xc09098240357206dc0302476098240341b700009098246d80d06d803024260900d06d77700c38098240341b6d5c030243d0ec240dc1b747c03024260900d06ddc700c09098240341b700e00024260900d06dc0909824035bc06ce1700c09098240341b779c032c8260900d06d66700c09098240341b651c030256e098240341b700084024240341b499800244090900d231266
  | 6, 2, 11 => 0xc0989c260900d06dc0000c240140d06d2661f013024260900d06dc03024260800d06c00700c09098240341b641c030fc090d0240341b700c09098240341b2ade1d00c64098240341b718c03025ed0900d06dceb024260900d06db5707809228260900d06dc0961c26090d70341b700c090d0240341b001c03024260900d3741b73e08d024260900d06dc030242408c0d06ce17
  | 6, 2, 12 => 0xc55098240345806dc031b8260900d06c00700003148240341b0318030c8090c0240342a7658030259b0900d06dc8918c09414240341b71fc03024260901f001c03024260900d4c41b700c09644260900d06dc1e024260900d06ce1702426090080343706dc0302426091600340073b403190260900d06dc090f426090080341b700c09098240341b525c030256f098240341b7
  | 6, 2, 13 => 0x210090c0260900d06dc0909824035b406c8c700c090982407d1e06dc09098240341b2313f700cc5024260900d06dc9102430098240348c700cdc0f4260900d06de0600c09098240341b700c09098240341b891c03024300982403513700c791e8260900d06dc035f009098240341b70982407c050341b231c09098245717f0341b700c09098880901f001c91024260900d2302a7
  | 6, 2, 14 => 0xd432024260900d06dc03024260901f03497700c09090230341b4a9c000900d06c8c499276024260900d06c8c68dc030256c098240341b700c09140240343706dc03098240140d06c2a700c090982407c08001c8b228260900d06ce1700ce4098520900d06dc1e07409098240341b700c09098245701b001c09098820901f0341b70243d0b8260900d06dc09098240344006c8c7
  | 6, 2, 15 => 0xc09098248980d06dc03024260920d0341b700c3f024300900d0a9c0302426090aa0341b700009098240348c68d800078090900d06d26600c090982430c0d06dc09098240348e06c8c700c090c0240342a001c03025c1098240341b707809099320900d06dc030c026090050341b7024260915e0341b231c0013409098240341b6000b3024260900d06d800024260900d06e136
  | 6, 3, 0 => 0xc092002407c0d06dc6302587098240341b700c09098240341b55dc0302430098240340c700c32098240340f499c031041d148240341b71fc09098240200d06dc86024260900d06ce173ec03024260900d06dc6207809098240341b7244030259b0900d06dc03024260901f014007025b2098240341b231c1e024260900d06d2a700c09084240343706dc090901f08c0d06c8c7
  | 6, 3, 1 => 0xc59098241601b6ddc03024340901f0341b70008b228240341b4998030c8340900d06c0f722473024260900d06dc0000ce60982406ce1600c260901f0141b001c63024fc098240341b700c09098240341b7f1c00024340900d06d2a6000030d0240341b03d809098246d80d06c8c700c09098240341b5e9c00098240341b49d28600c09098240341b20dc030256d098240341b7
  | 6, 3, 2 => 0xc09098240362806dc330982407c050341b700c090c0240348c0a9c0302c2407c050341b718c03024260901f001c0000c320d0240340f607809098240341b0a9c0000c260901f0140060242e098240341b599c1e02461098240341b722c030243d0903706dc03024300900d1602a700c090f426090d706dc8b00c090982407c00700003024261d40d06d88d16409098240341b7
  | 6, 3, 3 => 0xc3f0c8260900d03dc03164097b4240341b70243b098240341b6d5c03024260915f034007024260900d06c8c4f9c0961c240341b2302a7078090c0260900d06dc030243d0903706db5700d8e0c8260900d06dc78024260901f0341b700c32098240340f001c03024260900d06d7370000302426090004fd8eb00c09098240341b700c64098240341b001c6300c090f4240dc1b7
  | 6, 3, 4 => 0xc09098240341b541c03024fc0900d0dc1b700003024340900d13988b228260900d06c2a700225098240341b49d80302629098240341b700c090901f08c1b001c090981f020220341b70246d098240341b001c030252c098240341b700c090d0240341b139c03380260900d06dbb700c090c0240340f0a9c0902c300b8240341b700c7c098240140d06dc03024260900d06e0f7
  | 6, 3, 5 => 0x90c0240342a4a9803024260900d06df273b403025050900d06dc9100c0909824035137000260900d139274a997e00c09098240341b70cc090901f08c0d06dc030c8091f4240341b700c09098240341b529dd400c09098240341b722c8a0c0260900d06dc03164260905806d267000030242407c2300180309824014230341b700003024340901b385803024260900d7401b7
  | 6, 3, 6 => 0xc090982485c0d06dc03600260900d06c0f713409098240341b429c03024260900d4c01b700003098240341b541803390260900d06c0f723409228260900d06dc03024260900d06d37700c09098240341b695c031f009090230341b700c09098240341b58dc03024340900d23c1b700c090c02407c0d0a9c4121009098240341b7000260901b385274a98030253a098240341b7
  | 6, 3, 7 => 0xc090c0240342a139c63024260900d06d13716c03024260900d06dc030e0260900d06ce170c02e0ac260900d06dc030254f098240341b700c59098241601b001cb524409098240348c7024260900d06c8c629c8b024260900d06d1370001e024260344e49188d024260900d06ce172d403024260900d44dcb522409220240341b700c09098245741b001c8d024fa098240341b7
  | 6, 3, 8 => 0xc09098240341b2a5c03024260901f1001b700cdc098240341b6d5c0302562098240341b700c2b098240348e06dc0364c09098240341b700c09098240341b6c5c03025cc098240341b700d8e098240345806dc1e0240b0900d06c4e700c094f0260900d06de25024260900d06e2a700c09098240341b549c03024260901f03493707809098240341b4a1c03025860900d06c2a7
  | 6, 3, 9 => 0x79003024260900d06de1207409098240341b700c09098240341b4cdc8918c090982437c1b700c320982407c0d03dc03024260900d06d4170fcb4024260900d06dc03190260901f0341b717c03024260900d06dc000780902c240344e6000090900808c0d06d80000c090c0240a8e160000309824138e149d81e024260900d06d207000090900d06d2b49980370809098240341b7
  | 6, 3, 10 => 0xc091d8240341b4fdc030ac260900d06ce1700c590243d0903706dc03164090982407c0072240922024034df06dc090982407c1b230007244090982403490231c03025890900d06c2a700c79098240140d06dc031f0090982403496700c09320260900d06dc03024260901f2381b700225024260900d06d809099450901f0201b700c26518240140d06dc9100c09090230341b7
  | 6, 3, 11 => 0xc32098240340f139c09098240341b231b8700009098242601b6e9803024261d41f0341b700c64098240341b139c09098240341b24cda7000090f4240dc1b231800024260901f2300062441e024260900d06dc03024260900d06d477000030e0240341b49988d024260900d06d2a700c09098240361e06dc9102426350240348c700c59024260908f06dc0a0c813098240341b7
  | 6, 3, 12 => 0xc090982407c004fdce46fc09098240341b700c09098240341b77dc03154260900d06d2271fc03024260900d25dc030254c0982407c1b71f009098240341b231c03024170980d06c00700003190260900d139984024260900d06c8c70001e024240344e499803024260900d06da8700003390260901b6f98030c80966c240341b700003098240341b871813024260900d06d267
  | 6, 3, 13 => 0xc813024340900d06dc030242408c0d06d27718c09098242601b385c0004c090d0240341b600003154260900d48980302479090230341b73b489024880900d06dc03098240348f06c0f700c09098240341b725c031dc260900d06d3f7000030c8260900f38580302546090230341b71cc09098240341b231d6b00c09098240341b700003190260901b385803024260900d06da17
  | 6, 3, 14 => 0x7809098240341b49dc030247d0901f0341b700c310c0260900d06dc03024260900d06e15700c380c0260900d06dc7f00c09200240341b70006302426090df06d83f04c09098240341b700c3e0f4260900d06dc03164260901f1601b700c09098240341b8b1c6302426414242601b704c09098240341b001c0000c2b0900d06d26600c32098240348f03dc03024260900d06dd67
  | 6, 3, 15 => 0x3090230341b49d8030fc1d148240341b700c265102407c05035de622409098240341b700c090c024034980a9c03025890900d06dbd700c09098240341b32dc03024260900d50156700c7a0982407c0d06dc89024260900d06c97700c092283d0903706dc1e024260900d06d29700c1d148240341b001c030248a0982407c00752003024260900d06dc0000c090982407d3e6
  | 6, 4, 0 => 0x982407c080140d06dc030243d0903706ce1700c59098241601b139c41024260900d06c8c700c09098243180d06dc090846d098240341b700c09538260901f06dc03024260901f000e1700c090f4380903706ddc500c09098240341b700c09108170980d06dc03024260900d7e01b70001e024260900d4a5803024260900d3001b700c096a4260900d06dd7400c09098240341b7
  | 6, 4, 1 => 0x247b0c0260900d06dc8907809098240341b700c09098240341b8bdc71024260900d06c8c7000090901b230e14998030c02b098240341b750c03024260900d06dc035d42b098240341b7000090900d2304e49980000c59098241604e600063024242601b4998ed00cee098240341b702426090080341b4fdc030258d098240341b70001e098240341b49d8090ec260900d06ce17
  | 6, 4, 2 => 0x3b40302426090df06dc030c8260900d0dc0f700c320f4260900d03dc03024020901f0341b732403024260900d06dc031903d098240341b700c09098240341b5a1c03025440901f08c0d700c1d024260901f001cb5024260900d06c8c700c090982407c004f9c090982407c0d2302a7000030f4380903706d8006fc090982406ce1600c090f4260904006dc91024260900d231267
  | 6, 4, 3 => 0x18c09098242601b0a9c03074520900d06d0a700009098240344e4a1800024260900d06c94600c0909824034c206dc0302426091700341b7000030242407c00499803098240140d06d2672d403024d40900d06dc091e4260900d06c8c700c090f4260908e06dc03024260900d06df3700c09214260900d06dc090901f020230341b700c0905c2607c0d06dc03024300900d0a9667
  | 6, 4, 4 => 0x242e098240348e06dc000680905c260341b604c090982407c0d06dc84024260900d06c00718c090c0260909806dc09098240200d06ce1724409098240348c001c030c809098240340c700c6c098240341b001cf800c09098240341b700c090f4240dc1b4a9c7c1f809098240341b7000090982406ce14a1803024260901f0012a722409220240341b001c000243b0900d06d266
  | 6, 4, 5 => 0xc09728260900d06dc03074520901f0341b700cb20c0260900d06dc3d0e0260900d06c8c700c09098240345a06dc030c809090230341b7078090985e0900d06dc00024260900d06dda6024260900d37c1b231c6300c090d0240341b700c09098247fc0d06dc03024260900d6681b700c0905c260341b139c09098240349006c8c70fc84024260900d06dc6300c09200240341b7
  | 6, 4, 6 => 0xc09098248640d06dc0909824034d606c8c70242e098240341b385c030243d098245741b707855024260900d06dc8d24409098240341b700003024170981b385803024260901f0a800700daa024260900d06dc1e02426148240341b712c84024260900d06dc0000c0905c260344e600c09098240341b74dc03098240140d06c0070243d098240341b369cb3024260900d06d667
  | 6, 4, 7 => 0x39c09098240341b231c031c48a098240341b700c59098241603706dce7024260900d06dc070243b0c0260900d06dc1e024260900d06d26700c09098240341b585c03024170980d1181b702589098240341b231c031643d098241601b700c09098240341b365c03024300982407c0071cc09098240341b1c9c1e0c809098240341b700c410e0260900d06dc13024260900d06c4e7
  | 6, 4, 8 => 0x9090080341b499803024260900d06e1a700c09098240341b4e5c0004c09098240344e600c3f024260900d031c09098240341b231567
  | 7, 0, 0 => 0x24403024260900d06c2a800c590c809098240341b80000021809098240341b600003098240341b38527700c090982407c050341b800003024262202406ce170000302426220240344e77980316409098240341b800c09098880900d06c4e800003024260915c0341b700003024260900d06c96700c09098240341b3852780000022c8a098240341b600c090982407c080341b80009100c090900d06d26700c59024260900d06db78
  | 7, 0, 1 => 0x18c03024260901f0341b8000030982407c050341b700009098240341b23126700c09098240341b38556839c03024260900d06ce1800063024260900d06d2a700003024240341b4992772440302430098240341b800c09624260900d06ce1822c03024260901f0341b800032024260900d06c8c700c59024260900d06d26822403024260900d06ce1800c0909824034980dc1b800c090f4260900d2601b8000038f009098240341b7
  | 7, 0, 2 => 0x9098240341b23000718c03024260900d06c4e800003024260900d2381b700003024260915e0341b700c59024260900d06c00822c03024260900d06c4e800c09098244780d06c4e80000000c240341b49927600003024260900d06da372d40302430098240341b82240307409098240341b800c090f43b098240341b8000090c02e098240341b700003024260900d1001b700003024260900d06d3f700003074260900d06d277
  | 7, 0, 3 => 0x30254c098240341b76589100c09098240341b800c09228260900d06d26800000024260900d06d2b60006300c090982406ce1700c09098520900d06ce1800003024260914006ce1700c090c0260900d06d2780006300c09098240344e70008b00c090982406ce17000030242407c230341b700c091e430098240341b80008900c090900d06d2670008b00c09098240344e700c09098240341b0a927800003024260911e0344e7
  | 7, 0, 4 => 0xc09098240341b000e180000007809098240344e600c1d0c809098240341b800c09228260900d06c00800003164260900d1601b72240302430098240341b80001e024260900d06c4e700003024260900d06d3e700003098240341b49e3a70000000c38098240341b600003024260915d0341b70000023409098240341b6000030c0260900d06d27700c09098240341b38526800003098240341b0a927700c32024260900d06ce18
  | 7, 0, 5 => 0xc3f07409098240341b800c090f4260900d06db582d49100c09098240341b818c03024260900d0dc1b800c1d024260900d06c00800c09098240341b0013e818c030243d098240341b8000090982407c0d06c8c722c03024260900d0dc1b80000000c2b098240341b600c09098240341b4992a822c030243d098240341b800c59024260901f0341b8000030254e098240341b700059024260900d06d2a7000030c8090900d06d267
  | 7, 0, 6 => 0x3164090982406ce1700c3202430098240341b80000316409098240344e700009098240341b2304e700c09098240341b0012a800003024240341b499b97000038f409098240341b700003024240341b00126700c32024260900d06c2a800c09098240341b230e1800c32024260900d06d8a800c09098240341b385c0800c59024260900d06c4e800c090982407c0d06d3f800003024260900d06d8a700c09098240345806ce18
  | 7, 0, 7 => 0xc1d024260900d06d0a81fc6300c09098240341b800009098240341b3852a700c09098240341b0a80080009100c260900d06d27700003024260901f06c00700003024240345806d2672440302426350240341b800c09228260901f0341b824403024260900d2401b800000024260901b230e1600000024260900d2304e600ce4024260900d06ce1800003024260900d06e3a700c09098240341b03ce180000018c09098242601b6
  | 7, 0, 8 => 0x658030c809098240341b8000031f009098240341b70019600c09098240341b70018400c09098240341b700c09228260900d06c4e800003024240341b03d26700c3f02430098240341b8000000243b098240341b600003024260900d06db872249100c09098240341b80000000c090f4240dc1b600c090c0260900d06c0080000000c090982407c00600003024260900d06e3e700c090982407c0d06ce1800003024240341b231267
  | 7, 0, 9 => 0x8b22409098240341b700000024240341b4992a600c09098240341b00070800003024260900d138e1700c090c0260900d1601b800c09098240341b2302a800003024260900d06d287000030248a0982406ce172d48900c09098240341b800c09098240341b138e1800c09098240345806c2a800c1d024260901f0341b8000030248a098240344e70001d024260900d06d2a70007300c09098240341b700c7c0c809098240341b8
  | 7, 0, 10 => 0xc59024263f4240341b81cc03024260900d06c00800c090c0260900d06c0f80000002426090080341b600009098240343706c8c700c1d024260900d06c4e8000090f4260900d06c8c700c09098240341b03c2a800c090982407c0d06d2a80008918c09098240341b700c59024260900d0dc1b800c090c0260900d06c8c800003025e0098240341b700c590243d098240341b8000030242407c0d06d26700003024260901b385be7
  | 7, 0, 11 => 0xc090901b385266000090c0260900d06d2a70000000c090900d13926600c090982407c0d06c2a824403024260900d06d26800c09098240341b1392a80008900c260900d06d27700003024240341b49a36700009098240341b0a92a7244030c809098240341b822403024260900d37c1b800003024240341b13926700003074090982406ce170000310409098240341b70000307409098240344e70000961c260900d06c8c7
  | 7, 0, 12 => 0xc090c0260900d06c4e800003098240341b49e2a700c090f4260900d06ce1800c090f438098240341b824403024260900d06c0080000302479098240341b700c09098240341b0a84e800c09228260900d0dc1b83b48900c09098240341b800c092283d098240341b800003024260901b3852a7000b500c09098240341b700c090c0260901f0341b800003024260900d1392a7000000242e098240341b6000031c409098240341b7
  | 7, 0, 13 => 0x30c8260900d06d27700c1d0243d098240341b8000030f438098240341b700003024260900d37c1b700003024300982406ce1700003024260900d2401b70000302586098240341b70000302430098240344e700c71024260900d06c00800c09098240341b49927800009098240341b4aa3e700c09098240349806ce1800003024260901b0a8e17000090982435c0d06c8c700c09098240343706ce1800003024260900d0a84e7
  | 7, 0, 14 => 0x3024260900d06db7700c09098240343706d2a8000ed00c09098240341b700003024240349806d26700c090f4260900d06d2a800c090982407c230341b800003024260900d06d567000e700c09098240341b7000030243d0900d06d2670000302589098240341b700c09098240341b001278224030c809098240341b800009098240341b4a928700003098240341b49927700009098240341b4aa3f700c7c024260901f0341b8
  | 7, 0, 15 => 0xc090f430098240341b8001e600c09098240341b700c09098240349806c2a800003024260900d06c977000037dc09098240341b700c09098240341b13920824403024260901f0341b800063024260900d06c8c722403024260900d06c00800003024260900d06e2a700091024260900d06d2a700003024260901b385bd700c09098880900d06ce18000090982407c080341b718c0316409098240341b800003098240341b001277
  | 7, 1, 0 => 0xc090d0240341b600c09098520900d06c00822c03024260900d06ce1800c090982407c0d06d2780009100c090982406ce1700003024260900d06d1d700c091e4260901f0341b80009100c09098240344e70001e00c09098240341b700003024260900d06dba700c32024260900d06d26824403024260900d06c4e800c09098240341b0006b80000315409098240341b700c090c0260900d2601b800003024260900d139207
  | 7, 1, 1 => 0xc09098240341b001268000030982407c0d06d27700c3f0c809098240341b818c0302426414240341b80001d21009098240341b700003024260900d06db9700000098240341b49d2a6000030fc09098240341b700c59024260900d06c96800c32024260900d06c00800c090c0260900d06d66818c03024260900d06ce1800c09098240354006ce18000030c8090d0240341b70000302426091600341b7000090f43b098240341b7
  | 7, 1, 2 => 0xc09098240345806d26800059024260900d06c8c700003024300900d06c2a700003098240341b1392770008b00c090900d06d26700c1d024260900d06c0c80008900c64098240341b700003024260901b38527700003024260900d13929718c0307409098240341b800003024240341b49a37700003024260900d13927722403024260901f0341b800089024260900d06d2a700c09098240341b13929800c09098240341b139278
  | 7, 1, 3 => 0xc090c02e098240341b80008900c090982406ce170000360009098240341b70008900c09098240344e700003024260900d06d0a70000339009098240341b724403024260900d0dc1b8244030243d098240341b800c410243d098240341b80000000c260901b38527600c09098240341b23126822403024260900d06c4e80000000c090c0240342a60000000c260900d1392768e00307409098240341b80006300c090900d06d267
  | 7, 1, 4 => 0xc32024260901f0341b800003024260915f0341b700032024260900d06d2a7000030c8260900d06c0f700c09098240341b23000822c0302430098240341b818c03024260900d06c2a80000302639098240341b700c09098520901f0341b800003024260901b38556700c09098240345806c008000e700c090982406ce1722c03024260900d06c2a800003025890982406ce1700003024260900d06c93700c09098240341b03d268
  | 7, 1, 5 => 0x1fc9100c09098240341b800009098240341b230e1700c55024260900d06c4e80000363809098240341b700c09098240343706d27800063024260900d2601b700c59024260900d06ce1800c09098520900d06c4e800c090f4260900d06d27800c09098240341b03c00800c090982407c0d06d2680000000c32098240340f600c091e43d098240341b80000000c64098240341b600009098240341b4992a718c0302430098240341b8
  | 7, 1, 6 => 0xc09098240341b1391d800003024260900d139267000030c8090982406ce1700c1d16409098240341b807803024260900d06c4e800003098240343706d277000030c809098240344e700c090982407c0d06c008000030f4260900d06d27700c09098240341b13926800009098240341b0012a70000315409098240344e70008d00c09098240341b700003024261482406ce1700c32024260900d06c4e80000302426148240344e7
  | 7, 1, 7 => 0x24240341b2312660000000c59098241601b600c09098240341b0004e83b4030243d098240341b800003164090900d06d26700c32024260900d23c1b800003024260900d1391d700003098240341b49e3b700003024260900d23c1b70000302450098240341b70001d024260900d06c8c70001e00c09098240344e7000030243d0900d0dc1b7224030243d098240341b800003024260901b38526700003024260901f034007
  | 7, 1, 8 => 0xc09098240341b2304e818c9100c09098240341b800c5902430098240341b800009098240341b2302a700000024260900d06d28600c09098240345806c4e800c59024260900d06c2a800c090982407c0d06c0f800c09098240341b385be800003024260901b000e1700c090982407c0d06c8c800003024260900d0004e700c09228260900d06ce1800c1d024260900d1001b800c090982407c0d1601b80000302421098240341b7
  | 7, 1, 9 => 0xc0905c260341b600c09098240341b0007280000302587098240341b700003024260901b230e1700003024260901b385c0700c09098240341b03c4e800c32024260900d0dc1b8000090982407c0d06d2a7000030248a0900d06d26700003024260900d2304e700c320243d098240341b8000090c0260900d06c8c700c1d024260900d06ce1800003024260905806ce1700c09084260900d06c00800003024260900d1604e7
  | 7, 1, 10 => 0x24260900d1392a600c09228260900d06c2a800c090f4260900d06c00822403024260900d06d1380003204c09098240341b700c090c0260900d2381b800c090982407c0d06c4e80000004c09098240341b600009098240341b1392a700003390090982406ce1700c09098240341b3852a800003024260901b03ce1700003024fc098240341b700003024260900d03c4e700003024240341b38526700c09098240349806d268
  | 7, 1, 11 => 0x3024240341b4992a70000302426090d70341b700c090c0260900d06ce180006300c260900d06d2770007f00c09098240341b700c09098240341b0a8e1800003024260901f06ce1700003024260900d06d66700c0922830098240341b80000000c1d148240341b600c09098240349806c00800000024260901b3852a600003024260901f0344e700c7c16409098240341b800003074090900d06d26700c09098240343706c008
  | 7, 1, 12 => 0xc090c02b098240341b88e08900c09098240341b82440316409098240341b800c090f4260900d06c0f800c4116409098240341b83b46300c09098240341b800c09140260900d06c4e800c1d02430098240341b80000000c0909824138e1600c09098240343706c8c800c090f4260900d06c8c800003024260901b138e1700c0909824034580dc1b82246300c09098240341b822403024260900d06dbb800c090f4260900d1601b8
  | 7, 1, 13 => 0x30c02b098240341b7000090f4260900d06d2a70000021009098240341b600c09098240341b385bd80000024409098240348c600c090c0260900d06d2a80000022409220240341b600c09098880900d06c00800c090f4260900d06c93800003024300900d06d26700091024260900d06c8c700c09098240341b0a92a800003024260900d06d1370000302450098240344e700c32024260d0240341b800c09098240343706c0f8
  | 7, 1, 14 => 0x18c03024260900d06d26800003024260900d06db5700003024260900d06c0c718c030c809098240341b822c03024260900d06d26800003024260900d06dbb700003024260900d5001b70000000c26090050341b624403024260900d06da3800c090982407c0d2601b800003024260911e0341b700c090982407c0d0dc1b87986300c09098240341b818c03024260900d06c97800c090f4260901f0341b800009098240343706d2a7
  | 7, 1, 15 => 0x30254b098240341b70000000c09090230341b622c03024260900d06c00800003024260903706ce1700003024260900d2604e724403024260900d06ce18000030243d0982406ce1700003164260900d06d27700003024260900d0dc4e7000030243d098240344e70023800c09098240341b700c09098240349806c4e800c09098240343706c4e818c03024260900d06dba800c090f4260900d06c4e800003024240341b499b87
  | 7, 2, 0 => 0x630248a098240341b700003024260900d1392272440307409098240341b800c09098880901f0341b800c4107409098240341b800089024260900d06c8c70000007809098240341b600c09098240341b1392281fc03024260901f0341b82240316409098240341b818c03024260900d06c00800000098240341b23127600003024260909806ce17
  | 8, 0, 0 => 0xc09098240341b499c030c809098240341b700c09098520900d06dc8900c09098240341b700003098240341b49d803024260900d06d27724403024260900d06dc0302430098240341b700c09098240341b0a9c03024260900d06d2a700003024240341b49980307409098240341b700c09098240341b385c030248a098240341b700009098240341b23180316409098240341b7
  | 8, 0, 1 => 0x6300c09098240341b722c03024260900d06dc0302426220240341b700c09098240349806dc03024260900d0dc1b700c090f4260900d06dc0000c090982406ce1600003024260900d139803024260900d06c4e700c090982407c0d06dc00024260900d06d2a600c09098240341b03dc03024260900d06c8c700c09098240345806dc03024260900d06c007
  | 9, 0, 0 => 0xc09098240341b6
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def S63_wireAt (i : Nat) : Nat := sprW (fld (S63_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S63_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireAt (fld ids 10 0) :: S63_stateWires n (ids >>> 10)
def S63_S (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWires (packed &&& 15) (packed >>> 4)

def S63_wireSAt (i : Nat) : Nat := if i < 576 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 576 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S63_wireDAt (fld ids 10 0) :: S63_stateWiresD n (ids >>> 10)
def S63_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireSAt (fld ids 10 0) :: S63_stateWiresS n (ids >>> 10)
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
  | 3 => 7
  | 4 => 74
  | 5 => 723
  | 6 => 2231
  | 7 => 957
  | 8 => 16
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 3, 0 => 0xc1cd74fbab93509d7e36b53d677396c82f680c8e1b81a6830c902b6d
  | 4, 0 => 0xd9cd69ded5cf81d1d4dac55ad3c56a70d0c9152bcc6a4f6fc3980175c3863518bc4fb47bad0279c4ac7425f6a6fb626795002ea99108c8388c3de7958c025b928b91e2f08760a78084e0227e8465bc40804ae4af801c4342800f72427901d47176bf075b74efcaca74375d0573f51e7073ebd857712c5df06de5ba0668c18ba467faa8e462dd0db562b0887f6170659160eb6cd260b80bca5d18408158eadbf058af814b5543122253d454974ef714824a17edf4488d7b344690983b44b90c70429feed33050ba4627fb0e0c26f94392249928b22212b5f220509d65204bd1e41edd5bae1ca9abf8109283b20d713fdc0be3888d0ab760db0551345b045ec39c
  | 4, 1 => 0xfdb6b1d5fd2559e3f39946b0ef1c7628e71269a5e5c7103ede2f5ecbde2885a2dd51ca83da252e60
  | 5, 0 => 0x1600e42c15baa1d51594088d158eef32156ac7f91454f0971393c16f131b44ae1310fa5711d209ac11c3c2ac1189bd321187c06d115a237c10e00a6c10bd1b0a1059de62103bf24e0f9b5b690f9ae98c0f9787800e7410130ded8a2a0c85ae4a0c8001670c0d96460bcd19f10b67a0b80aafb2c00a7c28ea0a706420097ba7a908d7df1f0885c619086649740843d48307a32f41074b9a57072ed62606fbf47806e5f7290680f5b0065755550617121905fd73a405ba6f5d0476b2ab04633c5803679b170366946e03575d4002d0b18a0294951d025a8e880209ceca01ed91c201a529760177355d01279dd300fdc5af00f92b1f00e46d3500de6ecb0095eac3
  | 5, 1 => 0x27eb932927a79873279ddfbe2768b83f2753c96a272b401c2704fa6726c0a6a926a92347269d869e268bfd1f268357e72661c4512652db5b2593cd0b2526bba6251df6692515fdc724d232ae24c8b6c7249c439b22fe8af222d062c1226c9b77222152c421fc4b8521d3a0a221b797a32104d94120ba994120950ded208649b72067deac20465c1d1f25bd8e1ede94bd1e93bde91e74e2261e404add1dcfcbf71d43076f1d2307761d1e00001d08d1851ce6dcec1cb97c6e1c5b5f761bffda3f1ba2b3281b96e8931a2d5a5019f002ca19665a4d18df4450182f83c717f3567717cf843817a8922e177139a1174cf6011737239816dac7c116374f96161ad547
  | 5, 2 => 0x3c321b513bb6c6f53ba4364c3b3d86213ae81c293a945dc63a6d97f93a533b3c39ef9e853992638038e595bf38a9b09f37bc78f436721ee2364fff58361fd45c361fb9c13606a26d352afd4a34f6d25b34ad1f6f344fcd673423ad9a341e88c834079f453343c09031e63dd231d24fdb31988c2231280acf3115c78c30fa074e30f07c603033a7392fe1d3e52fcbef682f8b548d2f5c3d4c2eb77eda2e796a8e2df7b7c02d83415f2d6f14e72d62937c2d0d77ce2c2d87fc2bde2b9e2baa42282b92fb812b370ff12b32ade62b277d922ac839752a7654b62a65ee432a0bb12e2991b50a295f4ab628a6dcf128a6d01c28a031c3289c54ea288399c428327ca2
  | 5, 3 => 0x54311ac653be88a253b421bf53a221ae533d1e6a528ff363524f9e1b5204db0c51fd986251e8573d51403626504bf8594ec5af014e3534e24d3a56684cc4683b4c5311274af711774ae0b40c4a7800ef4a74ddc34a4010574a3f973749f1f183482a9eb6480e1d72480b669d4777b6f64762a195472a016846b3bea846480db345fcbe8a45f7fa27459a9f66458ff8974583484f4570553345123b1a44fa0ee944c4fc3b44bad9d64374adb742d7240c4269dbc042400ab640b5fefa40ad6781406450a74059c3b9403263b03fad27923fac556c3f4f62703f37e7793f0bc4ef3e6a57443e4780e93e2b895f3d9c56533d759acd3d41445c3d3d6dcb3cb10e1b
  | 5, 4 => 0x6bbfc15c6bb6efdd6b765cba6b2617106a5c883669a0a914692a5e536892f834681cf0e467e95ded67a8a205673aa921673933af66eeb734669fdb6b665f18fe6627955c65f6508a655bc78664ae030f640a556663eda4896374b33a6365de5b6237ccca61df57dd61d58198611dc3d460ea9b66607fda036067e6a45f8937fd5f71dd5e5f404e4b5f2efd1f5e5c1fbe5e0f6d205e03560a5df4bcb05d955afe5d2432825cd0be0a5bd1dbea5bcfb66d5b9eaec05b1694bf5a08e3e4596f303d5933d96a59289bc259056c5858e7262e58c6102258a859e658921445579f07ae56e2741055e2f6f45580b69c5552fa7354e79a4754b3f8fb5469edf9545e6cca
  | 5, 5 => 0x847c1bbe84730f05846350648454d6068360198f8348babb82ac7b5e8266743d8248db6381767f2e8166842f8161733281574182814866ab8071bd4a80227d057e5e98057e56e9ee7e17983c7df25be87db7a1087d8f1fb07d42c6e37cc955087b9691b67b4262f17b2bf5ac7b1e2cec7aec44777a8fb64f7a8f36947a43170779b73a0f7949c97178224d32780a8acf775634e676b90ca475fa8db575df4da575c4502d754fda5e74deadf574a15a487455030772a6893e72a090427282d1787257af7e712cdae67074a8087070fbc1700762756fee372b6fd4178b6f8f60526e96c7bc6e5bac5d6dfc872b6de236296d9959d26cc00a646c9e08376c23cb07
  | 5, 6 => 0x966d15359668cdbe96165f7895dca9b095d4c8ad95423fc094f3b77494e00c3694a209e09440515f93fdd43d93a48e38938c8335938c689a930c2ff092ee236d92e6940892d12a439297ac23923e719d91aa334d9153d7f390eb4fa590b4c6ab9058503e900e20438fb8708e8ef24e5b8ec3b4178e3ce9ca8e0c58818ded328a8d982d838cfd26108cd061388cb67a1b8c238c508be018168b68b0f38b3771798ac1f8548a9c29928a7dce5989930c0789907a8388ce33fc88a1ebe4885d3c15881af27c87a9761287a07e0187806b8f8760a78086b4e7fd86b34d4c8575803d856375cf85294d1c85207d528512b83185099fcd84d069c6848e75ed847c314e
  | 5, 7 => 0xad756a90ad595dc8ad45af58ad253738ad1e7f56acfb3812acaf7502ac37f714aba4bf77ab1e77eeaaeb9acbaa431bc7a808c69ca7de80e0a7a55b23a7424183a6f68d7fa63393f3a6207f1aa5fc0085a54c846ba514c1eca50811a4a476565ba4212712a4200575a413552da3e13f3ca31d3d50a30989a7a2a25a14a20ec56fa17d767ea046047f9fb05d299e6507179e4f72089e4dd0669ddbee739dd0ff809d8720509d4be1759cfcc8399cf4e2e69ca513649c7012b29c641dda9c3724d29ba92da99a9053da9a7d098e9a5b2c5b99933a2e98f764bb98d18bba982a9d2897daa79c97b5ad49977d00049762d0dd975fdadf97347fc996b6cda396b3ae09
  | 5, 8 => 0xcc487af4cb7ccd8dcb6b5633cb693604cb3b2a29ca838ab4ca5fe02cca541b37c99a67f3c9178b95c8def8dbc8bf5238c8456e8fc80a2902c78e66f1c735abb4c7065be7c5e479ebc56a5c7cc32d45a5c2f38f10c2318ba9c20a33f2c0a28d29c06c112ec03ef3cebf26e0c7be32f2ccbdbaa707bd8760f7bd6751dfbd5d9f84bd404339bcd97b4cbca650b5bc4b8447bc28d3a6bbaf4bf2bb9661d2bb1d12d2ba935449b9806e80b93b13e0b93570d2b8d61784b89380b6b8717099b851e45db77907e5b74e3d1bb6f53284b69819ecb679996cb59c00f6b56a08fab4ad09cfb3e898a0b236a1e1b139f505af6e2ae7af6a473baf5a3996aea42a14ae04e232
  | 5, 9 => 0xe3138a55e2129b0ee20b56c5e1c510d3e147cf7fe121e93ae0d39aade0ad9a5be00e074fe004efe1df7b7dcbdf77a2c9df59dccedf1266f0df0dcf9fde9dd29bdde3615adceea4e3dcb3da95dbd3e1a9dab82172daafedbeda1dee12d9ae03f3d9924f87d968c379d963402fd8cdb068d884a0afd70f3f4bd6b55fdad6463803d5cf81d1d599a3ffd4ec416dd4decef0d4bb51d0d44b9a78d3a29534d39c95cbd2dfb7efd2d12aa0d2beb6a8d2b183fdd2ae96d8d20bf443d2079acdd1b36ed3d112de56d0c279edd078bcb5ce90e02dce6e37f5ce5b6525ce1b9111ce09ca9ecd9badafcd84ea25cd805adfcd3a3f38cd26d49acd1d0d86cca8bea7cc4a6ec2
  | 5, 10 => 0xf9f58271f9d0ccb3f9bffa8df7ae8723f7a738faf7474a22f6f18eccf6b08c82f68cf820f5f75110f5a3edf5f5782a22f55e42b6f549e2c3f453e74ef3b55378f3b14f7cf2104f9ff209e1c4f17c52dbf1590028f10f01a5f101f7d5f0d8a148f00d2685efe3e4d1ee9b4bd8ee7a69acee34d70dedc77af4ed5899e0ed55185deb660a52eb64e16beae1770deab7731eea6d282eea0a74fae9bc7544e9b2cc70e93d0ff4e8d55fcce87b59cbe878b72fe81156a6e7cff474e7c0b1c7e7b38d80e793ce64e766ce63e7373eace70cf635e6e77fb1e6b6f07fe67330d2e61ab122e5f9c30fe5aee018e586a350e56ec557e4b63109e4aaef7de47ea41ce3e230dd
  | 5, 11 => 0xffe5cf25ff171a7dfef9ab8efded03c8fd8fdc97fd7fa003fcbfae65fca1a516fc8ec3ebfc3fc17efc061a49fc028164fbbbee27fb91cb6afb5b9a2ffac731b0fa7680a3fa269c82fa1a91e5
  | 6, 0 => 0x79ff10a0756edc8072c7034072c559906eece5c065cabf1061b429c061b28010603e21e05ffcecc057ea83d0578fb5a051e66cb0515448204f41d4104d8c10304d0bb3a04ce7a5604c940f004c5bf6d0440146f0431d6190429aa540423e88803fa393303f80ac203ead5ab03a8cf7203a151400391081a0375e90e036bde340361a46c0334809303303e77032d3d50032510d802f6193402dd6af802b90eac0281d93502720e0f02653adc025cfc4a0257c0c602441bc90232bd2a020328f701b7c7eb01a931e701a2664f01767406014d5f6a01401e41011a2bcc00fddd1a00e73c4a00d5510100cc83ea005e672d00506ecd000df2860000c3cb00009519
  | 6, 1 => 0x116b946e1155fdd11155aea71133451f10f63bd110e9a09310bca32b10737e79105fbee7103e88a80fe06a850fda18e10f8543e80f71baa30f69fe8f0f61f9b00f59db680ea248a40e9b7f9f0e7542180e7410130e26d5c40dccff2b0d4f8ddc0d3c6dec0d22c07c0cec025a0c9ddb450c9c95e90c8ae8150c85ae4a0c8001670c78eb500c7364380c5d8f340c2e04050bd580630bba5cae0bb7c1130b82bf600b7005e90b67a0b80b543d180afbb70a0afb44090ae680030a7c5cea0a72e44109ea64ec09ceee9d09cc6e5709bf2b5e09a051cc0998077609919063092e5e20092c02ed091d41840919abb308f4272908d1c95407cdb6f107cb1c5b07a6589f
  | 6, 2 => 0x18a45bf71888412d1886b293186eeb71185ccfc7185b3be318514e3617e880e817da5d3617b257c2179baa5d177a2efa17500d49172b971c170061ed16e112dc16e06d6c16daa68916c8c5ea16b35c8e16a72f001698e935165ed615162f4910161ad54716086d5715ebb0f515ce2a5215a285ac1579431c14a8224414a6737e14918c82148fd50c148cdd51147cd4911432249f13f395af13aaf271139cd00b135336fc131e146c131b495e1318d49912fd842412c4b46212c012cc12c0022a12b0247d12a6fa7f12a5c905125e7a85125cf3a7124bb34b1240568412379f5d11f7ed3111e9538611c9fd8611b569f61198bd8b118a311011806b391170ec7f
  | 6, 3 => 0x1edd3daf1e9a7c751e91a03d1e7bcbf31e68eed01e60461b1e4836761e3537ed1e1db27a1def83c61debf73c1dd858551dcfcbf71dae67fd1d6f70101d65dc221d3a191e1ce6dcec1ccc9ccf1caa8bf11ca081171c8933ef1c7fdeee1c7a56041c6690381c10e20f1bff83e21bf2d1e11bafb0971ba8b39b1ba2b3281ba09aea1b57ca161b42de9d1b3c50ad1b3bb7d21b3b61b81ad35a6b1ad1cb891ad174c61ab2f8c11a55fc331a2d5a501a0c74b01a03016119e4930c19ac16e71991a2841989fb2b197d94771960d89f19559314194ff85a1944cbd7193f561019251900191c1c8018fa168a18f1e0fd18e8483218beda1b18b5029718ae8b6218a7b913
  | 6, 4 => 0x25ccf8ed25b3728425a276cd25a0603725876bb025527a4e252681ef251df669250651f324ff646024aba3c0249c439b249508b32482d1d024695dff240fde5823f9cc9523f68be523f28f7123a78724231c57582303710122c1546122b857392299ead8228c0f3d228017fb225952d1224204df2228ca0c2216ddb921c2f60b2198733621655ee921606a33213f5255213d0eb42124245721050d4120faaafe20e40af520d77b7120a38aa520734409206a49212067deac205ebced204bc7c72048523d20465c1d201dbfaa1fc6ef301fa75c1a1f8732871f7c51da1f64519e1f4ce3761f2f55f01f29f4641f1f4cf61f1dd3fa1f18ba8f1f15b77b1ee25fff
  | 6, 5 => 0x2bbe27f12bb17dde2babbe1d2ba3fbf52b9dc8a42b9a81c92b62e46c2b35a6df2af51f372aedd1b82ad013c32ac839752a82c5162a65ee432a40b1372a3c57ff2a3b3cf52a33a2c82a1794b92a0ec17f29c04c5f29bf5d4629af1ab8297141df29428cf329394b1729240fe228c04fb4288399c428717ecc286eeca92860118328460148284460c728246e2b27d9491727bad6fd27b01f4c2791bebd2790808627794eb82779466327714f2e275b78a72751d376270e8edd270e7bea2704fa6726e451af26c5a00126b7b45b26a5321b269f94ef269a3ffe268357e726626c6e265d16ff26515116264147cc26346faf2624da0726020cca25db531325d9cfb2
  | 6, 6 => 0x332b41f63311e446330d8c7c33084b3c32f8447232a61dc93257d2bd32460968322fbdc43228c252322784173224b373320bb60831edb59331e64bf831988c2231937e67318b96a43163164631435e0c311f632a31164b223115c78c3111d1df30d5288630d3ff3d30b620c5308bb1b83052084c3045695f2fe7252d2f833cbe2f82a7f42f6d5f1e2f4c8b752f33000c2f2ec6c02f2a666e2ef9103f2edb20142ed83c962eaf02ff2ea24dfd2e578dfe2e555d722e54f1832e445a682e4120dc2e35a9f72e2134a22e1309a92de506b72de32fda2dd3c6d32db5ac152d48c75a2cf2137b2cf047fa2c92a7902c86559d2c2d87fc2c1206be2c08483b2bcfa11f
  | 6, 7 => 0x398bca2f39698aa8396903633948af9339434d66394083a2391cfeb0390e6d32389d4b80388182333874ce31385f9050383dfaeb381b060038053b6e37d59b2537b065a83792f1ee3734dee036e6b62c36d61ca936c99f2536c6809936c5666836b1472f369dd9d9369a9b743691c9b536742bbc366df95b36647ac73621155c361fb9c13607daa33606a26d35d1b9fe35bc8ab835ad27a93580dfe634ff19f134ec0cc434cd7e0f34c9215f34c75bfc34ad1f6f34957a79345783fc3451931d344fcd6734427a283413edfc33d4fc9833cc95a833c72be033c50f4b33c0eaf733bb047133b73e5d33a424d033a130a3338a95b03384bfce336f35d33343c090
  | 6, 8 => 0x3fe0a6013fd070233fbf58193fb3151e3fa897c93f6cf9733f63061f3f44a7083f220c0d3f0ba97e3edc9d5b3ed7819b3e8194483e8152c73e7b585b3e5656093e4d5e2c3e4c4b2f3e4bb3cc3e4839753e358d0d3e0ff8913e0d03e83e07097c3df3fef73de333d03dcb2d553db6355b3db48dad3d9edce23d9906ac3d793f2f3d73ce193d46bd2a3d237e553d1012583d08573f3cfe4c653ccf5cee3cbe085e3cacb5713c7cf27f3c79df733c49b97f3c29d5943c1d9ad63c1b55e13c0299c73bd0276c3bb8587f3b98673e3b8600503b7fd9643b601f103b35191d3aebd0313ae81c293ac20a7e3a85422d3a77fec43a11bb2739f2b82139b575da399e8d8e
  | 6, 9 => 0x475da35947488340473ed11c473dfc2f472f8b60471d7a2046ea44e24675f6034670734a46480db346186ff54606820545e712d945e3a36845d4feaa45cfaf394560416b455b605a4553513c454eae3e4544ac134511c58e45069b8e44f66f7544f4a1ad44ca930944a5e2ef447c87244465efc14427630544258c634405527243ecce7043d5d69243d4942443b31426438081a6436dd5f243188d4a4310e9ff42bd7e65429ad84f428cffc3425b9c42424a84c9422233f6420008de41aa0ead416ca5fc415b9e0c412b59c8410f17fd4106fb4140fb401840e4a6a840b70ae940ab8cb44072d8a0406f49774044bf024037cb0f403190ce400e60763ff03934
  | 6, 10 => 0x4f7a95724f38ca094efe79084ef6478b4eda5bcd4e5c033e4e32d3ae4e293d414df42af64dd48a564d9694514d57011c4d4c7fb24d22c1f84cd88f9f4cc241514cb836774ca9892c4ca7f7804c9278834c6440c04c55b44b4c424c404c2592044c185ce84c0050654bfb7f024bb33b094ba28b634b4354634b276fc64b25d0694b1d55a54b05a8554afdd4ff4adbad944ada43744a9030b24a461ae8498c789d49515e71492308e0491947da49115724490eaa0f490742bf48ce269b48ce066a48bddb6848aa7723489a80f848960df848866e9c4859b78b4831c70d482e4c6948248b634814bc8c48140e2447c91ef147bd782e47935c6c47658fff47621b9f
  | 6, 11 => 0x56432a87562a4491562636ed560808d455f194e055b8776655a9e777559066bd55757cf5554e6e10554428875543998c55302d3f552cadf75522d4ed54f59c4154df066054d4fb8654d4ec7854d4c79854ccee3454b3f8fb5464e1ac54609d9954433e355430aed753d64c6053d1ada453bf3c8453a119b4535b87cf534be975532339a852d0ca9152ab173b5294df9f5280967f527fa130527e5969527b24c35255a45052407f6c523dbcba522ba69b5206aea15204db0c51d5f89d51ba31625168c97c5143d4eb5123833b50f956dd50c9862250b96f5e508f486f506b0bf7503df16c502b0e9c5015effc500962404ff928484feee4514fc7306f4f9a8bf8
  | 6, 12 => 0x5d2280c45d1276025cd0be0a5ccaffee5cb1d9fd5c9f988f5c9b51aa5c7eb63a5c6868425bf80c025bdc01935bcc294e5ba695335ba5cd265b97d6ac5b7573715b584e8d5b4ab61c5b2595195b1dab545b13b6d15b08afd25aeb88a25ae076ee5ad62e755ac1d7a75aa4ddbc5a7da7835a6c280f5a675dfd5a5d447b5a39ed5e5a3827075a0757f95a066c8959cb16d259c59d0e5977521d5958afbf59514e2f59289bc259200e3358a6066458a246f4589c1498587eac3d5878bb975862b4e65824dd12581d66da57bbb6d757a7aa6b5798e9a55791169857720920576cb032575cf008574581d0573377ec56ee7bbe56b189fe56af04425665e3bf5650c559
  | 6, 13 => 0x6672e605665acfdc6623a8de6620b9a765c8ca4265c484d865ac6c6a659ce573657edb3a656eb5c2655a34e76534f69664cd913464bfc9d4648f7e7c6487459a6481093e645edf386432fcb6640a6fb763b93043636c9cb66368920e633854b662f163f862c012ff62b949e86285d1676220edc4620f3a9561e7ab1361c8ddb461c4beaa61c48d7161b0254b6137998761053b7a60b92f1b60b84319606507926049b5eb5fcab7895f97ef685f8ff3165f8271a55f602ca75f51f2685f2a6a525f2437665f1502615f0c8eb45ee444df5eccf95e5ec4a3115ebc6e595ea430e45e985a945e7cec025e5374815e0732795dc6ac865db8b4c35d4c48435d2fe775
  | 6, 14 => 0x6d2d61226d2add816d1c59076cc06e656ca3eb806c88000a6c62e9936c5f8c1a6c54ef556c24a00b6c13b12b6c12d0176bf7323c6bdbd4ac6bd497416bbe6fb96b7690ba6b6b172f6b5a6e2b6b3025c06b2672546afec15f6ad6ebab6acd21256aad85646a80805f6a7877ce6a78526e6a6837866a25242d6a041fc069f87e5769f3110a69ebfeaa69dd1d5369b6a16469b0d54e698eeabf698bc3e86972944f695b5d7468e9967b68d7d29368b0cc4268a20ad96892eed5688c90d6684fb4d667f3389867d442a167d07dfe67bc0fcb67ad4e626751bf5d67414933673e38696716f5c16712053966c0e46f66b7e48d6693469c66835f69667fe584667397b1
  | 6, 15 => 0x7541659e752c7d097528246a74fbd0b274ac76f074a526417491dc557466f8957441651a73e10b9f73dcf90273b6edf473b464877397f032735b9e34733379fe730a037c73090f4772e10e2d72de74f772cc96af72c2317d72b5b0f17285209a722bc3d47204ca6471d3b8d871d3667371d07ca071abd180714cd55f713db0987137075d7130425c70ed401c70dbc02970da77fc70d7dd8270d2920270b8314370aa1652704caf9f704afff3703bbd117030a9f2701d254c6fe5bb856fe329586f91448b6f7009996f6295e36f59cd216eca4bdd6e7d1bf46e78d0fe6e4b47886e2905596e0e48b76debe8ed6db1bc7c6d70b9b26d52959f6d42cf496d359757
  | 6, 16 => 0x7cbad2357c7c041a7c74b8417be490d87bca25fc7b99748e7b783a357b25643f7b0074737aff2cbe7afd35317af014fb7ae957697ac02b0d7a9611387a62a4417a5591577a49aa557a30a7c87a0b74e079e1427879cb6e96798503227949c971792d092479248260791f656c78dc4e6f78d3a2bb78cb7dbe788de57978860b45784d6f01781f83427803295777dee38f77bbb50c77ab346377a655417771f808776d4a3d77417192772015017716ccbb770ad24676f9c49f76f1fbbf76d2fed276788dc6765bfb47764b7240764305fb7629a77f7609eca07609d36675c7fc9775afae1575ae8c4875ab720075aad75a75958487755f0ca47557aef875492868
  | 6, 17 => 0x83bc7aa28394b48a832f0efa82d27c5f82c635d0828974768281b30d826cfe1c825c72ab8246457a82136dd081f8ffee81abf0e881a9bf24819d91ca8166842f8157418281526ef1814e04218116619c8114eca080ebf79180e4249d80d4275780bca9ca80a8edac8077a8b2801e8bae801bf1927ff3232e7fc15de27fb431357f98e1957f7d5c317f5709597f30f1697f2a5a2c7f1f82377f1687c07f033e347ef30aa07eeff23b7ea5718f7ea217567e9b61897e736b707e6a2a057e226acc7e1fa71c7e0fced57dedb8257de9bf9a7dcde1167dbc3c947dabb7157da6f4657d8367bf7d7fb3747d70c0917d1c29e87d0a66bb7cf8fbae7cc955087cbee273
  | 6, 18 => 0x8b8e42c48b2f37078ac1f8548ab77aee8aa2139c8a5f27628a4b66a28a27966789cd3bdd8995add9898b5d51896c55e28957699589514a31894382ad88f690768899d9448878e51a886e731c885d3c15884e7ec58840821b882ec42b87fedbc487fb787f87eb484e87d6dc4387a2a0a987a0c9ef8748490a8734e8a18722f79f8705feff86f816ad86b66a0e86aa618086a5773086908ac68685af7a865890b286402c2a8638fc42861f095385ed323b85e8bd4685e86f1d85c938d985b80035856016d3855b49a68551c24285306cfa852a4cdc84c45efa84ac8bc5848b31a78489b7ae847c314e845d05cb84383ce68425b93b840c2d9f83d27e8883c429e8
  | 6, 19 => 0x9354264e9343274b9334ac1392d0d0ac92b9634c92949156928329b8921caa709212ba4291f71392918ef465916e07f790c7292f90b93761907a04049077e13f906267d49058503e9044e8829040c98990402c4f8fcc7aaa8fbd75ce8f23d7648f1a078a8f173dc08ef4f2ea8ecfac998ebce9b68eba63e78eaa67218ea3f7b88e817ea38e7de2fe8e7dd9948e5d05eb8e4fb1648e4a3e328e489ad78e449de78e2058cd8e09941f8e07e04e8dd04f088db2cb6c8d8ff2cb8d891d1d8d812d608d6849748d356f7e8d1932d88d0a437b8d034d138ccb17448cbbba9e8c910b328c7df7b08c759ea48c5293a08c4e15dd8c2441e68c014fc58bd234f18b96d013
  | 6, 20 => 0x9b5998d49b0851059a9f3d559a932c099a7fed9a9a5b2c5b9a4e19e69a4a123b9a4385b19a304c609a05c27599f7669b99f7193399d6786399b545a199afaf8a999b9763995d59d09958c4bf993d434c98efa10798d72b3f98c8f46d98b3d17a98a5e6a098815e3898753d98984a2aac9836cfac9830857a97d0908097aca8c1975fdadf975269c4972ddbe7972b4ca896e31c9396ae9fe3969d403296801a0a96692c9896389b8f95f0526c95e8064a95e7025695b8dd9c9571ea47954bc6ed954ab8c5953eac7e94f85b4294f6c92494ec854494ba060c94840c6394728ec6946acadf941c322893eddade93bda54e93acecae93a96b2b938c689a93633917
  | 6, 21 => 0xa2acf23da29a9fc7a2432104a2329f64a2257428a21e368ea1eea3b3a1d2a8e2a1c12e5fa1b11021a191b987a0c4b0f0a0b70f04a084017fa07df073a03bd43ea03b3b76a02ba050a00980049fecc9369fda1a139fc4a0bd9f6ad3579f5bfcdf9f59d50a9f5539789f5089d99f494e999f4717c79f3e141a9f22cfeb9ec7f4009eab96b69e607d019e5558889e48b4ba9e255eab9e167e9b9e03c7b59deaf2459de8b91e9de50c509dc71bb89db26a3f9db22cb89d9b9cf09d99ffdb9d91cd3d9d8eaf569d8bd2d19d7b0b559d2ea3919cf8cc289cf0d8719cf0b14e9ce335269cdc02bf9cb20b979c9d10c69c9832349c97165a9c7cf0c89c3724d29ba15ac6
  | 6, 22 => 0xab79309cab3ad2d2aafc780caaf44d9eaaad06e0aa32eef8aa2e1246aa24213baa01768fa9fd964ca9c75bc2a9ad6283a9aaa9aba98d0f90a9650199a95c2633a93edde6a9388d68a91654bfa8b0ad9da8a3f079a89e4d69a876457ea8382fffa7fd011fa7949caca754ff93a7424183a703a029a6df9ceea63ea94ba63e26fca61db612a60dec55a605ce54a5fbb4b4a5fabf58a5eb7caba5dd2a3fa5999d76a5950bc7a58d21bca54a46d9a50602e1a4da5b35a4cec7f4a49fd87ea49837d5a49542c6a490757ca47d6d9ba4660c56a4212712a3f1d657a3e8c5f6a3e7e37ba3e2d1c2a3e13f3ca3c0e872a3be1fd5a3a600d3a352c72fa337dd7ba2db7855
  | 6, 23 => 0xb22ccb15b20f2561b1e954b9b1d9d15cb1bbf386b1ae7bcab1896794b1740864b1681593b1606fc2b0e45fdab0e30d23b0d494cbb0bda171b0bbad6db08bdefbb07c9693b03151bfb0028674affe497dafe5353aaf963bcdaf84754baf811195af66512baf4f90c3af0321aaaf005676aeffc1ddaeff5ec7aef4ed87ae92914aae8adb5aae4a9a98ae487938ae124606ae0aa250adf7aad2adea97b9ade5e90fad9df727ad80cfedad77b649ad5953abad367b4dad33df48ad2b4b8ead042f43acf1fc10acbfc222acb6e29cacb38099acafa902ac89ddbeac649734ac539e04ac0f1455abefebe3abe90a15abe7dcb7abe2d763aba4bf77ab96660fab8c8b25
  | 6, 24 => 0xb8d7fa19b8b8789eb8ab76fdb88d101eb87f0923b879158db86c0e9db85a8b81b7f0402cb7dd55b5b7cff2f6b785a6d9b75ba417b73dd9c8b725fb4ab71c4d63b6f49d6db69eeb57b693c419b6604bd2b614990ab60964c4b60296c6b5f3c50db5de3e89b5906f5cb581120cb5765e35b55d4b7ab550a457b52b54a1b51f832db5197659b516723eb512d062b50cc32db4f19dc6b4cefb6db4c8f1dcb48c5e83b481a1beb46aeb75b442bc86b42986f2b4165300b3e898a0b3d43565b3d3a66ab3ce6da7b3cd3a6bb3cbbb7db3a31f2ab3913af4b390e3cbb35ca7cdb32bbc16b3297ff3b2f961dfb2f0aa77b2e6b4f0b2cbb281b2b1736fb2adec1bb25df8ab
  | 6, 25 => 0xbff25aa5bff03d5ebfd845e9bfb3ef04bfa54007bfa52b0fbf71a8f5bf4f27f0bf28e148bef7ca43becbff57bebc8007beb2e893bea5ae9abe67aa02be5cdb19be35c87fbe32f2ccbe2f229ebe235370bde12eaebdccdab8bdcb7a3fbda6dbbcbd6751dfbcc384adbc9b6b51bc3ae94bbc37f252bc364d79bc13f06abbfba74ebbbc8ee3bba67938bba597a5bb91ce22bb7b9959bb6e812ebb6aa190bb670470bb4f43d3bb308cffbb1d12d2bad89715bab7fd1bba935449ba8c0fa2ba7b1bb0ba5fec69ba3f7de4b9f0f164b9d12158b9cc0600b9cb2f05b9b4b6bdb99b871cb98b2c35b98a739ab95e70fbb95bef5fb8fc34edb8f8c724b8ea221cb8dd2d03
  | 6, 26 => 0xc732781ac7148f52c70bed6cc6fe8e92c6ea5468c6c301bec68fe5c1c68f4e73c67f35d6c677168cc65ee0fcc659e26cc64b2212c63cd4e3c6334298c61b96e2c60803d9c5e2f490c5ce4547c5ab2375c59dcc2dc577c44bc562cb46c54b3755c539590dc5177a46c4dbb732c4aa2ee0c49b0f31c475c780c3b69263c3963e99c336dbccc30861c5c2fe28dac2eeec16c2e1e265c2c4d73ac2b00080c291d30ac287c830c244dc54c22c943ec1c8dca8c1b8455fc19cb2a6c1985a6bc185e42bc1654d27c1501fddc13f803bc134e24ac1100c0bc101074dc0d875dec0d73932c0cf5452c0c4ca41c0a28d29c085c768c069bd99c04e8ae9c037e561bffa9dc4
  | 6, 27 => 0xcd5f6427cd42bfc0ccd7aab5cca4f163cc854f22cc38821acc2f224bcc013380cbe266d0cbdbbcb2cbd9aeebcbb7b09bcb987a80cb94bb10cb92cbabcb7fe9a0cb7ccd8dcb797930cb6a549bcb593fb0cb57d374cb55c559cb1a9a85cb1a5ec2cb023dd0caf09669cab722accaa3be09ca69d308ca465ea9ca463f70ca227345c9cd93abc98ece3dc9821236c960d014c95bfcc1c9581da2c942a719c9376178c9359ea3c929df7ac91ed2e5c908514fc8fcd1b7c8fa632dc8d0c243c8c6b769c8b0f513c89d70d9c87e765cc8732ab8c853e5fac8415900c840e22cc83ca634c8101125c7da0e63c7cd0a21c7ab7fd1c79bea4ec772dd71c7545f18c742b862
  | 6, 28 => 0xd5bd12ead5b1404cd5419c37d536da24d51a4ddcd4e75e12d4d7862ed4259165d3a29534d3898764d376d747d371c53bd3662dded3312196d2f70573d2e96cddd2d30968d2beb6a8d294e239d27097bed25237f7d233082fd221a092d2054d16d2038dbfd1d81eedd1b86869d1af5a1fd1aef84dd1991c25d190fe37d0dcdb1cd0d626b1d0ca7fd5d0c279edd0bc2562d0b7940bd0ab28dfd09e2c87d0994a97d08e0d8ad067d621d046be94d0244f7bd0232dfdd019ebf8d014f4e0cffb6d4dcff1cf73cfcdbd76cfc866fccfa59d19cf9befefcf984908cf92c5a7cf76e1d5cf47d23fce7966b3ce5b6525ce4f005ece16c52bce0468d0cd8d9f60cd812612
  | 6, 29 => 0xde0434e0ddfe008bdd9cd453dd8b4903dd6a52addd302b10dd195b1edd16ee24dd04b1f8dceb3546dcbba717dcb3da95dca80649dca65754dca50c3fdca306a8dc7ddfd3dc3a7864dc31fda0dc1cd26fdc0f42f9dbf2f061dbe7e7b1dbbba4c5dbb0fce0db7e710edb6169acdb5e9dc7db5d2df7db4e4526db3396d3dadc8f16da8cf1d2da591032da0bdc15d9e66a7cd9e4c153d9b58364d9b57ebfd9660bcdd8ca8576d8714f56d8276ab2d80e9482d8021ba3d7de37e5d7af9aded7a0ccb9d79e92c3d793a466d785dd24d76a1a5ad7573262d72ffdb8d72c7ddad7228ec5d69a0481d685098ed684df35d6836c8ed640a975d63b4141d626d3bed61b5240
  | 6, 30 => 0xe6003babe5e99473e5c52256e5ba1893e5754594e5726a47e571cdede56360b3e55ffc4ce550cf8ce545c9b4e54013f1e5050698e4f9c6d8e4eed1ffe4e7499ee4d9e280e4d31505e4cd1a05e47a20dae45ddb5ee458c2e4e428b83ae3f81cbbe3d3b80fe3c079d8e3bd063be3437176e2fceb98e2eb3d42e2ca45f6e2c849c4e276ee63e25d6cb8e25509ffe20b19c3e1f431c4e1d7f82fe1616872e13c6ef7e139274ee0fd18cde0e91d16e0c388a0e08cc857e089a221e07f9747dff04dc0dfc1d5d6dfb7cafcdf86331ddf80db0cdf78a4d0df66a48edf229466df171427df07b590df0535dfdee93251ded58f39ded08aa8decc4b7edecb3683de2aa606
  | 6, 31 => 0xebdc9ee2ebc16127ebb4ad0debaa5577eb86191aeb707e3ceb64e16beb603685eb419beaeb40c30beb3a8ed7eb35a072eae19eceeac15193eab7a71eea915ca3ea239845ea1c4b60ea128e6aea08cd64e9ad60f2e99e5639e99e3f8be9947e85e9938c6ee9714847e94c5742e9391213e91f8985e91c1b9be8d092d2e8d05ed2e8d02760e8c23f51e8a97bfce89c722ce87b59cbe84e90d5e83320fde811ccd6e80032cfe7cff474e7c4a316e79e6986e793ce64e7869d54e733d936e721faeee70c5cd3e6f6078fe6efb18be6da2657e6cc292ae6c3445ee6bed109e69d2dfce68d392ae68a24f0e6874266e6856006e681b8b0e64e1250e6239bc0e607e03c
  | 6, 32 => 0xf21cc104f1ff2859f1db1d18f1cab528f1b57ab1f18e8484f17ecdf9f15b97cbf1494039f116dd85f10a7f1af0b4bd8df08bd545f038df61f0337091efe7ec97efcd53baefcbf660efc9b1d7ef80da63ef5143ffef4b879eef17e626eef6bd4eeedaf613eed4f560eeceadbdeecdde6ceecc7b78eecbe2abeeb3b761ee9e8f20ee82689bee6636d4ee5c8788ee4b06d9ee2fa34eee17d85bede49018edcd642ced977d0aed8e5d74ed69bee6ed5899e0ed55185ded4ce141ed232e2bed1e75b6ed0ee649ed0edcdced0741b8ecfde8fcecdff646ecd8a7b5ecb96d0bec9e553dec9c6081ec99a0fdec973bd4ec90cb0bec3f2ae4ec2cea49ec2bf8e0ebeef234
  | 6, 33 => 0xf9627b39f911afb4f8dfa657f8d93fe5f883d0cff86971d1f8573749f84dbdc2f835075af82deae2f8261376f81bc138f7eb5994f7ea18c9f7e4778ff7df4b13f7d49cb9f7c0b87bf759014bf7474a22f746a3f8f73a769ef6be6132f6aa0a3af6a904e8f6983848f688bd35f6528dabf6015527f5d5b3caf5bd2a40f5af96bdf5ac1c27f57a41c9f55e42b6f54a16c3f52f2fa6f505c99cf4d3d093f4cb7af1f45f40f2f453e74ef440783df43c1f6df40fa745f40beff2f408d5b8f3e63ca5f3e4d07df3ca367df3c59772f3c02ba3f38ab7a0f3687bfbf3678953f3489be9f3367b07f32e458bf3141941f2f26d20f2dd7d12f2bdd68df298abe4f2397944
  | 6, 34 => 0xffeecf0dffeb162cffc8a5efffc3794fffc227d0ffb833a5ff841f27ff534873fef6b803febff95bfe959f44fe826924fe78ac4afe7471b0fe59e7bdfe410404fe34925afde99111fdd95b77fdad3246fda269fdfd8fc342fd8ad734fd7e0234fd7c18adfd4bf4b5fd168855fcc47e23fcb635e9fc7d957dfc5b7a13fc4c50defc1e2f5ffbd7d7c1fbbbee27fbb7a62dfbb438bdfb88d906fb865ce2fb838de0fb7a613dfb75e36dfb0caa08fb084bc9fafc6b78fad28014fac731b0fab96cf3fa896ad7fa3e4b95fa269c82fa239a7bfa067f2ef99408d0f9712622
  | 7, 0 => 0x10ebeb2610a86dc3105f8f23102f2ef80feb40440fe34c8d0e35a79f0d82831b0d7f539c0d7069880cc41ccb0c7364380c4fcdec0c1909160c0096840bf4285e0b21e4020ac3049c0a9110570a89645809948952094447840911d74608f4272908ee855908a0a0b60841238b0800a9ae07b403ed079614d70727066e07185a9806fac62f06edf200069ce6e00682586906784d8f0603e21e05bd16be05b0f1af05a5078405887f6b0548c7df05390b3205232a4a050de74505052e5e04a94a98049617bf04607c130439016703c6096903bbfe8f0390688f031afc87031a80c402c5ae53029a6db60210c75b020fe531014eac5b00acfde0008773a6004d9b3e
  | 7, 1 => 0x224204df21e00d6a21136b6c20ea1eee20d3cc4720ba697c20881d5120734409204bc7c7201dbfaa1fe2902a1fc91f531fc29eaf1fbf14791f90e2991f7c51da1f6e414b1f570b501f2faccf1ec995251ebcbb301ead13091da2b6a41d75cd6a1d5650581cfe01c51c5e76ed1c3b45051bdbf9a21b92c58e1b8d09c81b8b22771b8015711b42de9d1aa45bc81a2689941a194ad51a0c655f19f66f3e1972919a196a79111932c7c519309b1818c30495185a101d185005431823a1bd18210b9e1814dfa817d83d3217d5617b16fcf62d16b35c8e1504ae42148e274414841c6a141501b713a6c4f41380803912b531b61285dc4b120a59e711bbfe8811a70310
  | 7, 2 => 0x31b9b3563182875730ca9b9930bd22de3008e6782f99c3b52f8b3da02f654e4f2f4adfff2f46088b2ee464ff2eda5a252ed5c9a72e54f1832df2d29d2d7e83be2d60350c2d55aad02d4955ee2c9e463a2c6846c32c4e637b2bf8247a2be614882be177f42bcfa11f2b9deb192b72ada12b68a7102b629e192b5e82b92b405cec2ae6f6e22ac747722a7a0c092a1f2e012a0ec17f29f0c10a29e1136329a2c9bd2901e06b284205bb2766a3ba2734720a27292d4d26c61a86266339d926592eff2633e43025475d6e251f3f3125153ec5250a8f2924f8a51324dfa21324a0efe62496e50c23e8697823973c152376b87c234bf8352328682322dcf4b622d7a956
  | 7, 3 => 0x438081a6435799ec433787f4432afd47432759d742808eda417aab5b411d112e3fefe83d3f8f8aef3f2b7e0d3f0b31163e91feef3e7addf63e4839753dd2bab03d8cd4ba3d8aa8fc3d5e6bd13d226d743cd2ee573cbd7f663c74aae63c351b353c1c53963b93a7be3b5f9b433b2fb04f3b0eb77039d1b93a39c6b0c9399551b5395261ea3951551839377bff38c0b963388884e2385f817937fc8fe537c428eb3758b2223741fc4b370a61c936e4634336a3a7fd369a9b7436647ac73613cc4335e1603235053a2634b780b23462a31a33f37b6933f085fe33d9bf5433b73e5d33a458d0335212723297b74232814ed232641d11323075f23207c25c31c3be30
  | 7, 4 => 0x5501a36f54cc4d5e54c4d1f2541f3e4853d1ada4530d77b352d7169e52adfe4e52a522de524ff54c51dba66d51bc16db51889df9513b914c51379c4a50f20bfe507dbd1f50154ae5500962404fbf57694fb5f2c14fabe7e74f4e93f74f32015f4eda5bcd4e4c04554e144f0d4df3b4cd4d7f65ee4c75b25f4c55ef5e4b9e687d4b5e4d3f4b4354634b276fc64ae29c4a4aa3da7b4a9106df4a63a82449d1a27a49c3c06049b47f75498c789d49331d9148c5b71148aa7723485a087248294e4047d27fa447d1e41946f94c454697bea84690c1e246693d334658a1fa4639cc634634c66045c5989345c57d844485d2b6446d0d02442a3bc443aa08274391bc72
  | 7, 5 => 0x66f3f66066e82bef66b80b8e663a0ffd6620b9a765c37fb06591f0d8654071576508169064cd913464c6bce96437a76063e2df9763d8d4bd63cc1156636d40b962da60b362d8cb98625a17a56258be426228bd5f61e9316a61beef9461847d176117845d6109b91360be40c160734f7f5fa682e45f9198ca5f6d6c005f1ccd2d5efd329d5e4ca7005e4b1fa45e2738125d8be2c85d3dd03a5d0b7a765cdbd98a5cd1ceb05c1b83955b2644555b2595195a9d7bcf5a6631d159fa84fe59a7923958f2debd58832a0f585ba9a357e5484657e0ace957950ca256fc2dcd56e35e7556b2edf45617665955d230dd55b8e085556171de554e6a31553430dc552440f4
  | 7, 6 => 0x7557aef87542534e7535c84f74ffc53b7436d5ab73245b627317019972f900bf72de74f772ad2b9772769343726edbc3722f3ea572184e937216a8ac718980e9718813607154bb157139d88371387e7a70b83143709e28d4705cde3b700f94716fe168016f5bff936f4e5e9b6f18517b6f12e2cf6eed1be06eca4bdd6ea838c86e7b4d226e78d0fe6e6cd5596d970b306d5098dc6d2add816cfc900a6caa52d46c921eed6c54ef556be42ce96b83491c6b35c94b6b2672546ad6ebab6a7877ce6a4619e46a242046697e961069611db26955aed369436b8468d2c6d068cf1ca56878c8496875e2f768323dec6826258e67bdef0d677e51ef67744715672c5a6d
  | 7, 7 => 0x8472b202843604508425b93b841ebbd083f0064783bd7a228365f29583453e518330fcc482fa4b2182a72e968269648f81b23fac8167b6348166842f80f2a44a80d73faa80bf22f1804a422b803abd4a80241d6e7fe8f91c7fe6e1fa7fb667f57f91aa0d7f1a86fd7ec354807e7a39bc7dfe4e297d656b327d51dc927d50016c7cb250dc7ca750d67c3e38447c3401917c29f6b77bf2181e7bac6d5d7ad5f0067a7367267a6abb017a6714017a61a1277a60b0277a39cdf27a0006cc79d0399d7993729079053a8778f3c0ed78e3b47978b7e15b7840514477acca0577940df577165ca4770152f676f7481c76eb912f76703aea75fb925b75ab82c87594bef9
  | 7, 8 => 0x9670b11b9663b1b095cabbe495b6cab89574702194f17d7c94e772a294b9105e94a59d20944377a493f5b309939fb9a1935742559333c0a293324a0c92355c27922c668d920b2eab91fea84591f9300391913c46913d0ea090e5739590db68bb9036e610902031ea8fb62fa98f91f3ba8f5602f68f075de58e930f068e7774ee8e6d6a148e4a3e328e44c0e08dcab6438db1c47c8c99db018c8835318c4a925d8c258c228c0e909c8b7707998b5f157d8aecba908a71241a89b1e68b898b5d518931331a87aa4cbb8758e35c8751483887486f7886f816ad86f5978b86e0b0a986d4d7d086c3b03685a2b23e851b637085128ddd8511956985078a8f84daec94
  | 7, 9 => 0xa83c1b3ba8349c16a810cecaa806c3f0a7d07e08a7b0b167a7a4a730a7870ed9a7611cf1a7494f3aa6d11bd2a5d5fc26a58b8280a5127799a5086cbfa4e85830a4e2ed5fa4558a62a2fd19e0a2f8ad75a2257428a17e5cc8a176c1a4a1058be4a0d77ad3a03b3b769fb1fa999f7932929e950c369e1ab9b39dd923a29d59b45a9d588f2f9d4e84559d2db1119d08d79e9d03888e9c0ed9a89c001ead9bfabf169bf613d39bee78af9b899e3f9b0645af9afdac109afcb9169ac2aa4f9a7a5b299a6fbb979a47398e9a3ac6af9a0a806d99f7c89199cd19bb9938acb998a5e6a09898c2cb988e21c298659bb797e26ec897bdb566975f1b14972737f796c81fc2
  | 7, 10 => 0xbcfb1599bce469febb7abd19bb627d67bb4be8ebbb33e32bbb22200bbafd67c1ba8dff45ba076a05b98a739ab97c5ee4b90d3a35b8f47ec0b8ece39cb8a62e67b855edc9b799e721b65d6b64b64a4f78b5b0760bb54c3dccb4f34c52b453dc36b35d1922b2eebc3ab2d18eb4b2c1f90cb24c2792b213f321b1e5dd8fb1cf1177b14a1066b06bb34bb02dfae5b02790b8afdea4aeafccb39daf7859f1af0dc9fdaeef46beaedb4042aebee079ae8adb5aadd9d3a8adaf1361ada15e2aad7f3eaaad77b649ad042f43aca7469dac92888dac408cd1ac32f7beac0f72ccabbaf2ffab0f5769ab043cbaaa45ab56a992c7fba98d6ad2a98d0f90a96eb818a964ad3e
  | 7, 11 => 0xcb57d374cb55c559cb49e30bca01ed6ec9e59001c96e4c42c949d476c8fc09efc8aa5c87c871cfb4c844ee55c8360da8c835d5dcc8101125c7f4178bc7efefe6c78588a0c75f2983c6ea5468c6729015c64dfbebc619e221c5f22536c5e06c6bc5c33eadc5659524c548186cc5476c58c506c693c4e3aa87c4cf3ed3c4547d8ec429cbf5c3c95b54c3b133e1c31a63f7c30584a6c2d431bcc281e713c27a5eb2c1eb7bb3c1df7fefc1d2cc09c1bbcd4ec13b4d51c0fdb6a0c0eb6e1ac0c6fe72c0622e50c0582376c03ef3cebfb0fbecbf6e874ebf654925bf5100b8bf46f5debf34c05cbe94dbc8be4b1d39be41125fbe35c87fbda2251fbd6f6478bd4d7781
  | 7, 12 => 0xdda12672dd568e63dd2a6f77dccf916fdcb31078dca59f88dbdc0a97dbd6f4d1db55272adadc58f8daa4fb64daa1a24fda63a1bdda47ce37da30ac85d9b3dae1d9951c8bd91aa5d1d9064381d8f1ae05d866c847d856cff9d7c5a233d7a752bdd772f0edd7515354d7271de4d65f10d2d6186889d5a66f8fd5379ffdd4d5c483d4a94451d482e567d4267265d4179aa1d3144819d2e60cf7d2e580e3d2a85f4ad28431ded27a8b24d1f4b2d2d1eaa7f8d17ee560d145e89dd0ab28dfd09ce78fd014f4e0d006b3c6cfec104acf78d5c1cf44770dcf11627cced0282ecdc13e5fcdb44bc3cd822d1acd799622cd1c9ce0ccf9cc15ccf92b43cbe3f658cb94bb10
  | 7, 13 => 0xf03ad29cf01746c1efda713def250e54ef1ece18eee912e5eed62b88edc2208fedaeac85ed231be4eca043f3ec3b5971ec3a6e4eec16f67cebef2634ebdb50a7eba45ecceadf3822eab59900eaade011ea9caa0fea12891de9e2c3ace9de054be936dbe8e91c1b9be86f7098e831896de7c9f7bbe78dd3d7e733d936e7126db9e6ca247fe677a7fee64e1250e63722e6e62620b1e61c15d7e6083825e600b12be5bd353ae4afc7a3e48016fee422b678e3d096f1e3b89dcde3ae92f3e30b8310e2974920e28b1831e25509ffe22f03c1e212a704e202400ae1202df0e0b42e25e0a645b3e0354365e01fd6dce00b67acdfc48d0adf72b4c1df64be9bdf171427
  | 7, 14 => 0xffe6ebf3ff638fb3fea9eba2fe2d73e2fdff8214fdfe2851fde9c511fd9a4923fc7b69bffc71bca4fc60950afbc83a74fbb7d641fbb7c3c8fb75caabfb0a6be0fac9505ffa933e0bfa72af9dfa640fbcfa44832dfa30e118fa0d6b18f9f58c4ef9a8de2af99664d4f8972ff5f882393af822e116f815dd1af803cf42f6e1774af5da4433f598e477f5631b73f51dbbbbf4db92faf4424e84f406bb75f3b7d1eff3aa68a7f3a686b0f35d09aff353ea7cf3481180f2c1052af2955918f28940baf2236585f21e610ef1db1d18f1c53e48f1b9005df1a046c3f18f7599f157118cf0d84188f0d6b2ddf0c6f6c7f0c077c0f0a78b93
  | 8, 0 => 0xfca45aa7e50ac2afc224757bacb924e58166842f8071c7b87974cc85796ac1ab552177dd4ec968ed4d5615d9459ad366225609b921e1bada1a971b4c0ff5fcaa
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 3, 0 => 0xc8500c9300000405204130000000410c920400000400c92040004052041300001881044030000000400c9204
  | 4, 0 => 0xc9104720414004040000000540c9200000845008530000188104403000000054402200000000000000473041400404000004052041300001881044030000000000c010400000000c01040018420480300000000010c10300000410c920400000531052020018c2048030000000000c9104000005308520000188304c0300000c0520c1300000000000000400000540c920000000324c82000000053085200000845008530000000544c820000000501092030000052041200000005250c201001842048030000000410c9204
  | 4, 1 => 0x40018810440300001881044030000000410c92040018c20480300000000010c10300000520c120000000000c910400000320c920000188304c030000000400c920400188104403000000000000004001881044030000000000000040018c2048030000000520c1200000000010c1020018810440300000005304120000000400c9204000005250c20100000320c92000000053081200001881044030000000000c010400000000c410400000400c92040008053081300000000010c101000000010c10300000000c9104
  | 4, 2 => 0x10c1030000053109200000000000000400188304c03000004052041300000000010c1030000053109200000c8500c930000000400c92040000053081200
  | 5, 0 => 0xc0102000000010010000188304c030000000000c0104000000000000300000520412000000000000001000005408520000000000c410400000520412000000000100103000000000000200000000000020000040080200000000010c1030000000000004000004350c20000000000c010400000000000010000000000004000000010510200191058c130000000000000040000000000004000000010c10300000520c120000000540c1200000000000000100000540c9200000000000000100191058c130000000000c0104
  | 5, 1 => 0x30000000000004000000010010300000000000040000000100103000000010510200000324c8200000000000000400000530812000000000000004000000000000400000001001030000000000004001910588530000100100413000000000109102001881044030000000000c010300000000c410300000540c12000000000000004000000010010000000000c91040018c5148030000000000000040000000105102000000010410300000544c8200000000010c103000000010410300191510023000019151002300
  | 5, 2 => 0x18c544413000018c5250430000000530812000018c4250530000000304c020000000530412000000000000002000c0504c83000000000104103000000010c103000000000000100000000000020000000000001000000000000300000000c410400000000c01040010050504300001055310930000190514803000000000000004000000010510200000530852000000000000002000000000000100100520c130000189058c1300000000010410300000001001030000000109102001883050030000000000c01020000054402200
  | 5, 3 => 0x200191058853000008120100300000000010010200000540c920000000000c010200104515003000000000000001000814008030000000520c120000000405002000000053085200000000000000300000000c01020000050109200001952110030000190534803000018c2048030000000425082000000000000003000005448420000000000c0104000000000000000180324c83000018810500300000c8500c930000000324c820000000540c12000000000100103000000000000200000530852000000000000001
  | 5, 4 => 0x320c920000191058413000018c20480300000000000000300000314c420000000000000010000053041200000000010c103000000000000300000000c41040000000000004001881044030000000540c1200000005304120000000000000010019052441300000000000000300000000c4104000000000000400000530812000019053441300001910584130000188544c53000010553109300001855308030000000000c010400000000c41040019152002300000000010c101001910588530000190504c83000000000000003
  | 5, 5 => 0xc01020000041504200000000010c103000000000000400190534853000000054402200000005110920000000000c010400000000c01040000000000001000000000000100000520412000000000000004000000000000200195211003000000000000003000005204120000100504c43000000052041200000000000000300180544c83000018c4250030000000000c0104000000010c1010000054041200001005050830000000000c01020018853441300001905244130000000500c920000000530812000018153084300
  | 5, 6 => 0x10018d05841300000002148420000191058c9300001910588130000000000c010200000000c0104000001044020000189058c13000018810440300000000010910200000000000040000040500200000004350c20000000000000020000000000004000000000000300000540852000018d0588130000000000c41030000021484200000000010010200000000000040000010440200001890584130000000000c0104000000000000200000000c41040018905841300000c8500c930000000000000010000000100102
  | 5, 7 => 0x10c10300000000c010200000000c010200000000000040000000104103000000010910300000000000020018c544813000000052041200000000000000400000000000040000000000003000005404120000188304c030000000000c0102000c0520c1300000000000000100000000000040000054081200000000010c103000000010010200000544c820000000000c01030018d05909300000000010010300188304c0300000005304120000000540c12000000052041200000005308520000000540812000000054085200
  | 5, 8 => 0x1041030018c544413000000000000001000000010c10300000000c010400191530843000000000000004000000000000400000001041030000054081200000000000000200000540c920000000001001030018d0588530000000001001030000054041200000005310920000080504c8300000000000000400000000000040018d058853000000000000002000000010010300000000c0103000005408120000000000000010010052041300000000000000100041400403000000054041200000000010c1020000000000001
  | 5, 9 => 0x10010300191058c9300000000010c103000000000000100000000c01040019053441300000000010010000000000c0103000005310920000000000c81000000053109200000000000000200000000000040000054085200000000010010200000000c8100000000010c10300000000c4103000005308520000000000000030000053041200000005404120000000544842000000000000002000000000000400191058c130000000000c410400000000c910400191058c13000000000000001001910588130000000540c9200
  | 5, 10 => 0x4000805048430000000000000040000000000001000000000000200189058c13000000000100103000000010010200189058c13000018905841300000000000000400000001001020018d0584130000000001051020000000000000000414004030000000000000040000000000003000852110030000190524413000000000100103000005308120000041101003000000000000002001915100e3000000053041200000005204120000000000000040000000000004000000000000400000540c1200000000010c101
  | 5, 11 => 0x805308130000000214842000000000000004001881050030000188105003000000000000004000000010c10100000000c4103000000000000400000530412000000000000000000000010010200190504c43000000000000003000000010010200000000c01040010551109300000000010010200000000000010018d540063000000000000004000000000000100189058413000010451508300000000000000400000000c010400000000000040018c544413000000054085200000000010c1010000041504200000000010c103
  | 5, 12 => 0x10c102000000000000400000000000040000053081200000000000000400000000c9104000005204120000000000c810000000520c120000000320c9200000000010410300000000000030010553109300000000000000300000000000010018854441300000000010010300000000000010018c2048030000000520c1200000000000000400000000000040000053109200000000010c10200000510c12000000000100100000005408520000000000c010400000001001030018d05841300001915100e3000008451480300
  | 5, 13 => 0x41504200000000000000100000540412000000000000001001952110030000000000c0102000005408120000195211003000000020480200000000000000400000000000020000000000002000000000000100000540412000000000100103000000000000400000000c01020000000000001000005404120000000000c0103000000000000100180544843000018d5204030000000000000040018c5250030000000001041030019105841300000805308130000191058413000000000000004000000000000300000000c4103
  | 5, 14 => 0x1905344130000000000c0102000001044020000000540c920000000000000020000000000004000000000000400000000000040000000000004000005008520000000000000010000000000001000000000000400000000c010400000000c410300000544022000000054081200000002048020000000000000030018c50484300000000010010200000000000030000000000004000000010c102000000000000000000000c910400000000c4103000000000000400190524c03000000053109200000000000000400000000c0102
  | 5, 15 => 0x1001020000000000004000c0520c13000000000000003000000000000100000000c9104000000010c103001915308030000190524403000018d0588130000191510023000000000000002000000000000400000304c02000000000000004000005310920000000000c010300191520c530000000000c91040000000000001000000000000400191058c930000191058813000000051081200000000000000100191058c9300001910588130000190524c43000000000000003000000000000100000001001030000000109103
  | 5, 16 => 0x510c120000000001001030000054041200000000000000300000001041030000010440200000000010c103001885344130000190534063000018d540803000018c10500300000000000000400000314c420000000000c8100000005408120000000000000040018c5244130000100520c13000000000104103000000000000400000000000030018830500300000000000000200000000000030019421500300000000000000400000000c0102000000000000200000540412000000054085200000000000000400000000c0104
  | 5, 17 => 0x2000c0504c430000000000000020000054041200000000000000200000000c81000000000000004000000000000200000520c120000191058853000018c1044030000000000000040018554080300000000000000200000000c010400188544413000000000000003000000000000300081201003000018810500300000000000000400000000c010200000530852000000000000004000000010c1030000000000000000000010c1010019053481300000000010c10300000000000030018c524413000000000000002
  | 5, 18 => 0x1881044030000000000000020000000000000000000000000400000324c8200000000000000400188544c13000000000109102000000010c1030018810440300000c4514c030000000001001030018c20480300000000000000300041101003000008521100300000414004030000000540c1200000000000000400191058413000019151002300000c4514c8300001915100e30000000000000030000000000003000000000000200000540412000000000000004001915100e300000005304120000000530412000000000000004
  | 5, 19 => 0x1885444130000000500852000019153006300000005308120000000000000040018d0588130000000000000040018d05881300000c8500c93000000000000004000000000000300000000c0104001890584130000000001001020000000000002000000010c10300105511093000010551109300001005001230000000000000010000000000004000000000000200000000c010400000000c410400000000000020000020480200000000010010300000000000040018d059093000000052041200000000000000400000000c4104
  | 5, 20 => 0x400000000000040018d0590930000000000c41030018d059093000000000000003000000000000400180544843000000051081200000005404120000000540c9200000000000000200000000c010400188504c430000000000c010400000405002000018c524403000000053041200000005308520000000520c12000018d0584130000000304c02000018d0584130000000531092000000042508200001915300230000000000c410400000000c010200000000c4104000000000000400000510c920000000000c0104
  | 5, 21 => 0x188534413000000000000004000000000000400000314c4200000000010c1030000052041200001915204030000000000c010200000000000040000000000004000000000000100000540c9200001905040630000000000c01030018c544853000000000000004000000010010300000530412000000000100103000000010c103000005204120000000000c010400188304c03000018054484300000000010c10300180544843000000000000000000000000000100000000c0102000000000000100194325003000000053041200
  | 5, 22 => 0xc010200000520c1200000000000000000000000000010000000000001000000000000200000540c920000000000c010400000530412000018c524413000018d05885300000005204120000000544022000018d05885300000005310920000000544022000000000000001001905048430000000000c0104
  | 6, 0 => 0x105102000005244120000000000000040000000000001000000000000400000500c52000000000000004000001050020000000000000020000051508200000000010010300000000000040000000000002000000000000200000000000040000000000001000005310920000000000000030000000000001000000000000400000000000030000053485200000000000000200000540852000000000000001000005050820000000000000020000000000004000002108520000000324c820000000304c02000000000041100
  | 6, 1 => 0x40080200000000000000400000000000010000000104100000000000000500000000000010000000000003000000008410000000058c820000000520c12000000000000002000000000000400000514802000000000085100000000000000100000000c0103000005308120000000000000040000000000001000000000000400000000000050000000000002000005148020000000001001000000000000001000000010c10200000500c520000000524412000000000000001000000000000100000544c820000000544c8200
  | 6, 2 => 0x2000005140e2000000000000002000005050c2000000000000004000000000000100000000c510000000304c0200000005110920000000544c820000000000c0102000005110920000000000000040000053109200000005408520000000544c820000000000000020000021484200000000000000100000000000010000051101200000000000000400000524c02000000010440200000005110120000000524c0200000004150420000000000000020000000000002000000000000400000000000010000041504200
  | 6, 3 => 0x100000000000040000052406200000004000a20000000000000000000010440200000000000000300000401052000000000000003000004000a2000000000000004000000000000100000000000030000041504200000003050020000000000000030000000000003000000480a2000000000000002000003050020000000001001000000000000003000000000000100000000000000000000000000000005050c2000000000000001000000480e2000000000000002000000000000400000000000020000000000004
  | 6, 4 => 0x510c920000000000000040000000000004000000000000200000544852000000000000004000005408520000000510c9200000000584120000000000000000000050006200000004150c20000000214842000000000000002000000000000100000544062000000000000003000005000620000000000000030000005841200000001044020000000544062000000000100103000005408520000000000000010000000000002000005240620000000000c81000000000000001000002148420000000540c12000000000000004
  | 6, 5 => 0x100000510812000000000000001000005048420000000058c52000000051081200000000000000200000058c520000000540c9200000004350c20000000000000000000050484200000000000000100000510c120000000000000020000050012200000000590120000000000000030000000000002000005140a20000000000000000000000100103000000010010200000000000010000054402200000005444120000000059012000000020480200000000000000200000324c820000000000000020000054485200
  | 6, 6 => 0x1000005240e20000000000000030000002812200000005100e200000005440220000000000000040000000000002000000080a20000000000000030000000000001000000180e2000000054085200000000000000400000058852000000000000003000000000000200000000000030000000000002000002148420000000510812000000000000002000000000000200000000c4103000004004020000000000000010000041500200000005404120000000001081000000010440200000000080e2000000053041200
  | 6, 7 => 0x544c52000000000000001000005308520000000304c020000000544c520000000501052000000000000003000000590020000000000000010000054041200000005010520000000000000020000000000002000005250c20000000000000000000000000004000005250c20000000000000010000000000001000005448420000000544842000000000000001000000010c10000000314c4200000000010c103000000180a20000000000411000000000000002000005100e200000000000000400000000000010000041500200
  | 6, 8 => 0x5340220000000000000040000000000000000000000000000000514c820000000534022000000054081200000000000000400000510c9200000000000000200000540412000000053006200000000000000200000000000020000053081200000000000610000000514c82000000000000002000005440a200000000000000100000214842000000000000000000005308520000000540c92000000000000004000000000000200000059002000000000000004000000000000400000400c920000000000000020000000000001
  | 6, 9 => 0x59052000000000000001000005108120000000514c020000000000000040000010041200000005304120000000000000010000000000004000000000000300000514c0200000005448420000000000000040000000000001000000000000300000000000020000000000004000000000000100000520c1200000005448420000000304c0200000000000000300000000000020000000000002000005204120000000520c1200000005310920000000000000040000052105200000000000000300000540412000000000000001
  | 6, 10 => 0x400000000000030000051002200000000000000200000000c910000000510022000000000000001000000381220000000501092000000000000002000000000000200000000000030000005840200000005440220000000210852000000000000001000000000000200000530812000000042508200000000000000400000530812000000054402200000005308520000000540c920000000058402000000000000003000000590520000000000000010000000000004000000000000000000000c01020000000000000
  | 6, 11 => 0x400000520c1200000000010c10300000520c120000000000000020000000000004000000000000400000000000030000000000001000000000000100000000000030000000000001000000010d100000000000000300000520c120000000000000020000000100103000005408120000000000000030000053081200000000000000100000000000020000000000004000000000000300000000c410300000540c9200000005308120000000540812000000000000001000004050020000000540412000000000000003
  | 6, 12 => 0x1000005100a2000000053481200000000010010200000540852000000051508200000005100a2000000003812200000005348120000000515002000000000000002000000010c10300000000000030000000012100000000000000100000000000010000051508200000000000000000000530412000000000100102000000000000000000000000000000020480200000000010010200000000000010000000105100000000000a10000000505042000000053041200000005050420000000000000040000053101200
  | 6, 13 => 0x100103000000000000100000500c92000000000000004000000010c10300000000000000000010500200000000000000100000000000020000000000000000000000000000000000000040000000000002000000000000400000544412000000000000001000000000000200000000000010000010500200000000000000200000000000000000000000003000005308120000000000000040000052406200000000010c103000000000000400000540812000000005901200000000000000100000000000000000053041200
  | 6, 14 => 0x5204120000000000000010000000000004000005310920000000058c1200000005150c2000000000000002000000180e20000000000000040000000000000000000010c102000000000000200000000000040000000000000000000000000100000000000010000000000004000000000000400000314c420000000000c01030000000000002000000008110000000415042000000020480200000004150420000000058842000000000000003000000080e2000000000000001000000000000000000000000020000000000001
  | 6, 15 => 0x3000005150c20000000425082000000053109200000000000000400000315002000000040002200000000000000400000001041030000020480200000005150c20000000324c8200000000000000400000000000040000052041200000000000000300000000c0104000004010120000000000000040000000000003000000008010000000530852000000000000000000001044020000000058c1200000000000000000000000000010000031500200000000000000200000304c020000000059042000000000000002
  | 6, 16 => 0x1000000000000200000000000030000000900200000001044020000000104402000000054484200000000180e200000000000000400000000000020000054402200000000180e200000005000e2000000000000003000004000220000000504c420000000000000040000052441200000000010010200000000000020000020480200000000080e200000005000e200000000080e20000000000000010000041504200000000010010200000000000040000000900200000000000000100000000811000000000000001
  | 6, 17 => 0x100000534802000000000000001000000000000100000300c1200000005348420000000000000030000000000001000000000000400000320c9200000000010010200000314c4200000000010010300000058c92000000053406200000005408520000000000000020000054085200000000000000100000540802000000000000002000000000000200000058c9200000005340620000000000000040000000000001000000010010200000411052000000000000001000002148420000000514c82000000040006200
  | 6, 18 => 0x54484200000005101220000000001041030000050508200000005304020000000300c120000000000000020000000000003000000000000100000000000030000050006200000000010c10100000000c410300000000000010000000000002000000000000200000000000040000000000003000005008520000000304c0200000001044020000000000000010000000000003000005008520000000000000020000053109200000004210920000000534802000000000000004000000000000300000000000040000041105200
  | 6, 19 => 0x40000000000004000000000000400000000000040000000000000000000000000100000504c420000000504c4200000000000000100000540852000000000000002000005000a20000000000000010000000000004000000000000400000304c0200000000000000000000304c0200000005408520000000000c01020000051500200000005000a200000004310d2000000000000001000000000000000000510122000000021484200000000000000000000000000010000050508200000004350c2000000010440200
  | 6, 20 => 0x41504200000000000000400000000000020000000000001000000000000100000000c5100000005444020000000520062000000054440200000005344120000000544c1200000000000000400000000000040000000104103000000010510000000304c02000000054480200000005141220000000000000010000000000001000000000000400000304c02000000053109200000005344120000000544c12000000000000003000000000000200000544802000000053109200000000000000400000314c420000000300c1200
  | 6, 21 => 0x54484200000005100e200000000000000100000520c1200000005204120000000435092000000000000002000000281220000000520412000000040006200000000000000200000000000010000000100100000000000000100000534842000000054041200000005404120000000000000020000050012200000000000000200000534842000000000000003000000010010000000544c8200000000000000200000540c1200000000000000200000500122000000000000002000000000000100000520122000000001900200
  | 6, 22 => 0x2000004000a200000000000000100000325002000000054081200000000000000000000000000030000020081200000002150020000000000000040000000000004000000584120000000314c420000000000000020000053085200000000000000300000435092000000000000003000002108520000000530412000000042505200000000000000400000524c42000000000000000000000000000300000405002000000000000003000005200220000000324c82000000054484200000000000000300000524c4200
  | 6, 23 => 0x100000000000030000050085200000000000000000000510c120000000524022000000000000004000000000000300000214842000000000000005000005240220000000325002000000000000001000000000000100000000000020000000000001000005408120000000540812000000010440200000000000000200000000000040000054041200000000000000100000104402000000005909200000000010c101000004150920000000058c0200000005404120000000000000040000021100200000005000e200
  | 6, 24 => 0x531092000000040080200000000000000400000058c920000000314c42000000000000001000000000000200000314c4200000000000000300000000000030000000000001000000010010300000000000040000000000004000000000000000000324c820000000520c12000000053109200000000000000300000001011000000000000002000000000000400000000000030000002900200000000000000300000534852000000000000004000000000000400000520c1200000005148020000000510c12000000053485200
  | 6, 25 => 0x100102000005448120000000540812000000052441200000000010c103000000000000200000534402000000000000001000005308120000000505042000000054081200000000000000200000534402000000000000003000000180a2000000050012200000000010c100000000000000400000540c12000000000000004000000000000400000000000020000052041200000005244020000000324c8200000000010010200000000000020000003812200000005244020000000514802000000000100103000000080a200
  | 6, 26 => 0x4000005244120000000201002000000042508200000000000000400000000000030000000000003000000000000400000000000020000000000002000000000000200000001001030000020480200000005440220000000540c1200000000000000200000000061000000000000001000000000000200000000000010000000000002000002048020000000000000020000000000002000005444020000000520c1200000004010120000000544812000000000000004000000000000100000000000030000000000000
  | 6, 27 => 0x40000000000003000005400220000000000000010000000000004000005000620000000000000020000000000005000000000000300000544842000000000000004000000000e10000000000000000000020500200000000000000400000000c0104000004008020000000310c5200000000000000000000540c92000000000100100000000010c103000000000000400000405002000000050012200000005244120000000000000030000000000004000000010410300000000000030000000000004
  | 6, 28 => 0x540c12000000053402200000000010010300000000000040000052500200000004350c20000000511092000000000000003000000000000100000001001000000054402200000005110120000000524c0200000005304120000000540c12000000000000003000002048020000000000000010000000000001000005110120000000524c0200000000590020000000530852000000020500200000000000000100000000000020000000000001000005304120000000000c910000000544c520000000204802000000000000001
  | 6, 29 => 0x1210000000524122000000001812200000000000000000000000000020000052504200000000000000100000000c410300000531052000000000000001000005250420000000304c020000000000000010000000000001000000000e10000000008122000000053109200000000000a10000000000000040000000000001000005041220000000000c81000000052101200000005000a20000000401012000000051109200000000000000300000000000040000054484200000005250020000000000000020000000000002
  | 6, 30 => 0x50006200000004004120000000214842000000054406200000005240620000000000000020000000000002000005040e20000000520412000000010440200000000000000400000304c020000000000000040000000000003000005240620000000000000040000000000004000000010910000000001001030000000000000000005040a20000000000000000000005880200000002048020000000000c0102000000000000200000324c820000000000000010000000000004000000000000300000001001000000000000002
  | 6, 31 => 0x304c02000000000000004000000000000000000500c920000000000000020000053109200000000000000200000018122000000000000001000000000000200000510c92000000054485200000000000000100000000000010000000100102000000000000300000000000040000000812200000000000000000000540c92000000000000004000005448520000000514022000000052041200000005000620000000000000040000053081200000000000000400000544062000000000000003000000000000400000540c1200
  | 6, 32 => 0x4000005444120000000000000040000000000003000000000000100000544412000000000000002000000000000400000058c52000000000000003000004000e200000000000000400000540c9200000005440220000000000c0103000005110920000000058c520000000504c420000000000000030000040500200000000000000100000000000040000005881200000000000000400000000000030000000080100000000000000200000324c82000000005881200000000010c10300000520402000000000000004
  | 6, 33 => 0x3000005010520000000415042000000053041200000005250c20000000304c020000000000000000000041500200000000000000400000000000030000053109200000000000000200000514c0200000005100e200000004310d200000000000000400000515002000000000000002000004150020000000000000010000051500200000005100e200000004110520000000000000030000000806200000004000a20000000000c0102000000000000400000544c1200000000000000300000000811000000000000001
  | 6, 34 => 0x310c520000000000000040000041504200000000010010300000425082000000000000002000000000000400000000c410300000000c810000000000c0102000004350c200000000000000100000000000040000054085200000000000000300000000000010000000000004000000000000200000544c52000000050504200000005404120000000000c8100000000000000100000540c1200000000000000400000000000030000050105200000000000000300000314c420000000544c52000000000000001000005250c200
  | 6, 35 => 0x5250c20000000000000010000000000001000000000000300000520c12000000000105102000004050020000000000c510000000000c110000000000000000000000000002000000000000300000540c92000000000000004000000000000400000000000000000000000001000000000000200000000000040000000000004000000000000300000008062000000040500200000001004120000000000000030000053402200000000080620000000000000030000000000002000000000000300000000000010000053402200
  | 6, 36 => 0x5408520000000058c42000000040006200000000000000400000544c8200000000000000400000530412000000021484200000005100220000000314c4200000005440220000000000000050000000000001000000000000300000000000000000010440200000000000000400000000000040000005905200000004050020000000544022000000000000003000005010920000000000000010000000000001000000000000300000059052000000050109200000000000a100000000000000100000100412000000000000003
  | 6, 37 => 0x5408120000000520c120000000520c12000000000000001000005050420000000000000010000054402200000005308520000000520c120000000000c0103000005340a200000000000000300000000000020000000000002000000000000100000540c9200000000000000300000000000030000000000002000000000000300000000c0102000005448420000000405002000000000000002000005344120000000000c010200000001001000000000000003000001050020000000320c920000000510022000000000000002
  | 6, 38 => 0x30000050406200000005100a20000000534812000000000000003000005408420000000059092000000053041200000000000000400000504062000000000000004000005304120000000520412000000000000002000005100a2000000000000003000005348120000000000000010000000000004000000000000300000000401000000053440200000000000000200000314c420000000500122000000051402200000000000000100000000000030000000104103000005140220000000000000010000050504200
  | 6, 39 => 0x20000000000002000000000000400000000000030000000000001000002048020000000511092000000000000004000004000e200000004350c20000000000000020000000100100000000000000200000058852000000000000001000005204120000000000000020000000000002000000588520000000500c9200000002008120000000500c92000000000000000000000000000100000000000020000000000004000005308520000000000000040000005909200000000000000300000000000030000000105102
  | 6, 40 => 0x1000000000000100000200812000000000000001000000000000400000039002000000020480200000000010110000000000c4100000000010c10100000000000010000000000004000005204120000000000000020000054041200000000000000400000000c0102000000280e20000000544c920000000540c12000000054402200000005308120000000544c920000000544c92000000053041200000004310520000000504062000000000000001000000000000400000000000020000054041200000000010c103
  | 6, 41 => 0x200000540c920000000524c4200000002148420000000504c8200000000000000200000000000020000042500200000000000000400000000000010000000000003000000000000400000544c82000000000000001000000000000100000000000000000020480200000004000e20000000310c520000000504c820000000324c8200000000010010000000504c8200000005308520000000540062000000000000000000000000000400000000000010000052041200000000000000100000315002000000000000003
  | 6, 42 => 0x81220000000534802000000000000004000000000000300000540c120000000000000010000000100100000000010c103000000000000200000000000020000000000004000000000000300000000000010000000000003000000000000300000058c9200000005408120000000534062000000053441200000000000000100000425002000000040040200000004050020000000000c0100000000000000100000540c120000000058c9200000004350c2000000053406200000000000000200000544022000000000000001
  | 6, 43 => 0x1001030000000000002000005050820000000000c0104000005308020000000324c8200000000000000100000000c01030000053085200000000000000200000524412000000000000004000000000000000000000000010000054402200000005008520000000531092000000000100100000000181220000000304c0200000005448420000000000c010200000000000040000000041100000000000000100000534802000000053109200000004150c2000000050085200000005304120000000000000030000000000001
  | 6, 44 => 0x300000514802000000000000001000000000000400000504c420000000000000040000000000003000005148020000000000c41030000000000002000000004110000000504c420000000500c52000000000000002000000000000100000544c82000000000000001000000000000100000540c120000000500c520000000000000010000000012100000000000000300000540c1200000004350c200000000000000100000001001030000000000001000000000e100000000000000300000505082000000000000001
  | 6, 45 => 0x4000000000000000000000000040000053484200000000000e10000000000c010200000425082000000000000002000000010c103000000000000000000000000010000041504200000000000000200000059002000000000000002000000000000100000214842000000000000001000000000000400000000000030000000000000000001044020000000324c8200000000000000200000000000020000005905200000004150420000000531092000000000000001000000000000400000000c01020000000100100
  | 6, 46 => 0x5300a20000000000000040000000109100000005050c200000005448420000000400c120000000000000020000000000003000005050c2000000000100102000005308420000000400062000000030500200000000000000100000001001030000000002100000000000000000000000000030000000000003000000000000100000540c920000000001001020000040006200000005308120000000000c010300000000000010000053484200000004050020000000544c8200000000000000100000544c82000000000000001
  | 6, 47 => 0x1001030000000000003000004250820000000001001030000000000002000004000a200000005304120000000000000030000000000001000000000610000000314c4200000000000000200000000000020000000000002000000000000300000000000010000000000003000000280e20000000000021000000005840200000003050020000000000000030000000000000000000000000100000000000040000000100103000000000000100000000000020000002900200000005448420000000000000010000041504200
  | 6, 48 => 0x40000040500200000005308520000000510c920000000000000020000000000004000005240220000000058c120000000510c120000000540c9200000000584120000000001001020000000000003000000000000100000524022000000032500200000000584120000000540812000000000000001000004050020000000214842000000000000004000004250820000000544842000000000000000000000000000100000104402000000000000001000004350c200000005408520000000000000040000000101100
  | 6, 49 => 0x30000000000003000004000a20000000000000030000000000003000000000000000000400022000000005900200000000280e2000000010100200000000590120000000000000010000005901200000000000000100000314c42000000000100102000004150420000000000000030000000000003000000000000200000520c120000000000000040000000000000000000000000000000540c9200000005348020000000510c920000000510c12000000000000004000000000000100000000000010000000000000
  | 6, 50 => 0x50000000000002000000000000200000000000010000052041200000004050020000000000000010000000000002000000000000300000000000040000000000003000000000000200000530412000000000000001000004004020000000000000020000000000004000005108120000000524402000000000000003000000000000200000510812000000042508200000000000000400000000000000000005908200000005048420000000001001030000052440200000000000000300000504842000000000100102
  | 6, 51 => 0x400000544022000000053441200000005308520000000530812000000005900200000004008420000000000000040000000000004000000000000100000000000010000000000001000000010c10100000544412000000000000002000001004120000000540402000000000000001000000000000200000000000040000000000001000005448420000000000c810000000000000010000000000002000005100220000000000000000000000000001000000000000100000540c920000000000000030000000000001
  | 6, 52 => 0x5204120000000058c5200000000000a100000004008020000000524402000000000000003000005010920000000000c810000000000c8100000005001220000000514c820000000510c120000000514c820000000000000020000000000003000005408520000000000000010000050012200000005340620000000000c11000000053041200000000010010000000214842000000000000003000005100a20000000001001030000000000004000000000000200000000000040000000085100000001044020000000544c8200
  | 6, 53 => 0x5448420000000000000010000000000001000005308520000000540c5200000002050020000000514c02000000000000001000004250d20000000000000010000040081200000000000000200000000000040000000085100000000000000400000514c02000000000000004000002048020000000205002000000051012200000000000000100000000000030000000000003000000000000100000000000040000054484200000001044020000000520412000000000000002000000000000200000000000030000000000004
  | 6, 54 => 0x400000000c810000000000000010000000000004000000000000200000000000030000000100100000000000000400000525002000000000100100000005440220000000524c02000000000000001000000000000100000540c120000000540c120000000314c420000000000000020000000000002000005204120000000001041000000005840200000005250020000000314c420000000000c8100000001044020000000058402000000054402200000004350c200000005308520000000000000020000000084100
  | 6, 55 => 0x1000000000000300000000000020000000000001000000000000100000324c820000000000000020000000000003000000010c102000000004010000000000000020000000000002000005250420000000520c5200000000000000300000520c12000000000000002000000000000200000000000010000000000001000005200e20000000000000010000000000004000000000000400000520412000000000000003000000000000200000525042000000000000004000005308120000000415042000000000000001
  | 6, 56 => 0x2000004350c20000000540c12000000000000002000004000a20000000540852000000000000003000000000000400000001001020000000000004000000000000400000105002000000054485200000005150820000000530022000000000000002000005404120000000540c12000000000000003000005150820000000544c8200000000000000300000544c8200000005440220000000530812000000000000001000000000000200000001001020000054041200000000588120000000001001030000000000002
  | 6, 57 => 0x1000000000000200000000c410000000400c520000000058812000000041504200000005408520000000058812000000000000003000001044020000000104402000000000000004000000010010000000304c0200000000181220000000000000040000010500200000000000000200000531092000000000000002000000000000500000000000030000000000004000005308120000000000000020000000000001000000000000400000000c01040000000000003000000081220000000530812000000000000003
  | 6, 58 => 0x40002200000005150c20000000000000030000000108100000005150c20000000000000010000054480200000005150020000000544c820000000515002000000000000004000005408120000000000000030000000900200000000010010000000058c1200000004000620000000000000040000000000001000000000000200000544c8200000005444120000000058c1200000004350c2000000000100103000000380a200000000000000100000000000010000040002200000005444120000000000000040000042109200
  | 6, 59 => 0x400000425082000000000000004000004000220000000000000020000054041200000005000e2000000000100103000000000000400000000000030000000000002000000000000100000001041030000052504200000005000e20000000000000030000051002200000000190020000000415042000000000000000000000000000300000000c4103000000010010300000000c010000000001001030000054041200000000000000400000000000040000000000000000002048020000000000000010000000900200
  | 6, 60 => 0x10440200000000000000400000520c1200000000000000400000000000040000000000003000000000000100000000000040000053085200000000000000100000425082000000050105200000000000000200000540c920000000540c9200000000000000300000405002000000040500200000000000000200000000000020000054085200000000000000300000544c8200000005404120000000008062000000000000004000004000620000000000000030000000000001000000010410300000214842000000010440200
  | 6, 61 => 0x2000001044020000000001001020000051012200000001044020000000000000030000000000001000005304120000000320c92000000000000003000005101220000000000000040000042508200000000000000000000314c42000000000000002000004310d2000000054481200000000000000200000425082000000000000004000000000000000000314c4200000005008520000000000000010000040500200000005010920000000540412000000053481200000001044020000000000121000000050109200
  | 6, 62 => 0x504842000000054402200000000000000400000304c020000000540c920000000028122000000000000001000004210920000000531092000000000000003000000000000300000000c4103000000000000200000540c9200000005408120000000000000040000042505200000005000a20000000000000040000000000001000000000000300000540852000000040500200000000000000200000000000020000021484200000000000000100000000c0103000005000a20000000530412000000020480200000000010c102
  | 6, 63 => 0x210000000000000030000000000001000000010d100000005140220000000540c12000000000000004000005408120000000000000020000000000000000000010c1030000054440200000000000000200000544402000000053085200000005140220000000000000000000000000001000005344120000000544c120000000544802000000054406200000005344120000000544c120000000058412000000000000004000000000000000000544802000000000000002000005400a20000000544842000000000000003
  | 6, 64 => 0x520c120000000500c92000000000000002000000010c1010000000105100000005404120000000059092000000050012200000005040620000000000000010000000000001000005304120000000000000020000050012200000000010c103000000010c103000000000000400000000000020000000000001000000000000000000059092000000000000003000000000000300000000000040000050406200000005048420000000000000010000000100102000000000000100000000000040000000000003
  | 6, 65 => 0x211002000000054484200000004000e200000005050c2000000000000000000000000000100000524c420000000540812000000000000001000002150020000000524c420000000000000010000054484200000000000610000000001001020000040085200000000000000100000435092000000005885200000000000000100000500c920000000520412000000000000002000000010010000000000021000000005885200000000000000200000000000030000040041200000000000000400000500c52000000000000001
  | 6, 66 => 0x2000000000000200000000000010000053081200000005404120000000000c010400000000000030000021100200000000080a2000000000000002000000000000400000000000040000000000005000000000000100000544c9200000005308520000000000c010300000544022000000021500200000005440220000000000000010000000000003000000000000300000000000010000000000001000000000000100000544c920000000000000030000000000001000001004120000000000000020000042505200
  | 6, 67 => 0x10010200000000c1100000005250020000000000c010200000000000000000000000001000005448420000000504c8200000005348520000000000000030000000000002000000000000000000000000030000000000001000000010010300000000000020000000000001000005348520000000504c820000000520412000000000000004000000000000400000000000050000051101200000000000000400000214842000000000000002000005204120000000540812000000000000002000000180a2000000000000004
  | 6, 68 => 0x10c102000000180a2000000054081200000005344020000000000000040000000000004000004250020000000514c02000000000000001000000080a20000000001001030000054402200000000010410300000000000010000042500200000000010010300000000000010000000100100000004350c2000000000000001000000000000400000000000040000000000001000005440220000000000000020000000000004000005308520000000000000010000000000001000000000000300000314c42000000000000003
  | 6, 69 => 0x4000004150420000000104402000000000000004000000010c1010000052402200000000010010000000000c01020000054481200000000000000100000401092000000054481200000005308120000000000000030000000000004000000000000100000204802000000000000003000004150c2000000000000002000000000000400000000000020000053440200
  | 7, 0 => 0x8510000000000000020000000000004000000010010000000001001000000000000002000000000e100000000000000200000000811000000000000001000000000e1000000000108100000000000000100000000c8100000000000e100000000000000300000000000010000000000000000000008010000000000c510000000000c5100000000000000200000000000010000000000004000000008010000000000c8100000000000000400000000121000000000100100000000000000200000000c0100000000000a100
  | 7, 1 => 0xc110000000000021000000000109100000000000610000000001091000000000040100000000000000400000000c810000000001001000000000081100000000000e1000000000000002000000000e100000000000000300000000000040000000104100000000000000200000000c510000000000801000000000000001000000000000400000000000020000000104100000000000000200000000411000000000109100000000004010000000000841000000000000004000000001210000000000000020000000081100
  | 7, 2 => 0x401000000000000002000000010810000000000c1100000000000000100000000000020000000000003000000000000300000001051000000000000004000000000000000000000000040000000006100000000000610000000000c810000000000c0100000000000000100000000000010000000000001000000010d10000000000000030000000006100000000010c100000000010c1000000000100100000000000210000000000c0100000000000a10000000000000010000000000001000000000000400000000c4100
  | 7, 3 => 0x300000000c1100000000000000200000000c110000000000000010000000000002000000004110000000000000020000000006100000000000000300000000c810000000000c9100000000000000300000000c91000000000000002000000000000200000000c810000000000061000000000012100000000000000200000000000030000000041100000000000a1000000000000002000000000a1000000000012100000000000000100000000841000000000101100000000004010000000000c1100000000010c100
  | 7, 4 => 0x841000000000000003000000000000300000000000030000000000002000000000000400000000851000000000006100000000000e100000000000210000000001001000000000000002000000000000200000000c910000000000121000000000012100000000004010000000000000020000000000003000000000a100000000010110000000000c41000000000000003000000000a100000000000a10000000000000030000000101100000000000000400000000c11000000000000004000000000000300000000c1100
  | 7, 5 => 0x811000000000000002000000010c100000000000e100000000000e10000000000c4100000000000000400000000811000000000000004000000000000100000000801000000000080100000000010510000000000121000000000040100000000004010000000000121000000000108100000000010d1000000000006100000000010d10000000000000030000000104100000000010510000000000000040000000000002000000000a10000000000c01000000000000001000000010110000000000021000000000002100
  | 7, 6 => 0x1001000000000081100000000000e1000000000081100000000000e10000000000c91000000000000002000000000e10000000000c4100000000000000300000000c510000000000c410000000001001000000000000001000000000000100000000c01000000000080100000000000000100000000000030000000000003000000000000000000000000010000000041100000000000000300000001091000000000000002000000000000100000000121000000000084100000000000e10000000001001000000000081100
  | 7, 7 => 0x200000000000040000000000002000000010910000000000c81000000000084100000000008510000000000000020000000006100000000000e1000000000000004000000000000100000000021000000000041100000000000000100000000c01000000000000003000000010810000000000c01000000000012100000000010910000000000000020000000000003000000000000000000000000000000000002100000000010910000000001041000000000000004000000000000400000001001000000000000003
  | 7, 8 => 0x10000000000001000000000000300000000c81000000000000001000000000610000000000000040000000000004000000000000000000000000040000000000003000000000210000000000000030000000000001000000000a10000000000c5100000000010c10000000000401000000000000001000000000000100000000c1100000000000a10000000000000000000000041100000000000210000000000000010000000041100000000000000200000000121000000000000001000000000a1000000000104100
  | 7, 9 => 0x4000000008510000000000000030000000000002000000000000200000000c9100000000000000400000000c81000000000000004000000000610000000000061000000000105100000000000a1000000000000004000000004010000000000021000000000002100000000000a100000000000000300000000c110000000001011000000000101100000000010d1000000000100100000000000000300000000c110000000001001000000000002100000000000210000000000c510000000000c81000000000006100
  | 7, 10 => 0x20000000000004000000000000300000000000020000000000004000000010c1000000000100100000000000e100000000000e10000000000000040000000000002000000000000100000000c4100000000004010000000000021000000000012100000000004010000000000000020000000000004000000000a100000000000a100000000000000300000000021000000000104100000000010110000000000c1100000000008410000000000000010000000000001000000000000200000000000040000000108100
  | 7, 11 => 0x1000000010d1000000000085100000000010010000000000000010000000000002000000000000200000000c01000000000081100000000000e10000000001001000000000000004000000000e100000000000e10000000000c410000000000000010000000085100000000010d100000000000000200000000c4100000000008010000000000000000000000041100000000010410000000000c01000000000006100000000004010000000000841000000000000002000000010910000000000851000000000000001
  | 7, 12 => 0x109100000000000000300000000000000000000000003000000000a1000000000000001000000000000300000000000040000000100100000000000000200000000000040000000012100000000000000100000000000010000000000003000000000000300000000c010000000000c4100000000004110000000000000020000000105100000000010410000000000c0100000000010410000000000c91000000000108100000000008410000000000121000000000084100000000010910000000001091000000000085100
  | 7, 13 => 0x30000000000001000000000a10000000000000010000000002100000000000000400000001081000000000000002000000000000100000000411000000000000000000000000000300000000000030000000100100000000000000100000000000030000000109100000000001210000000000411000000000002100000000000000200000000c010000000000000010000000012100000000001210000000000c5100000000000000200000000000010000000012100000000000000400000000000030000000000004
  | 7, 14 => 0x300000001051000000000000004000000000a100000000000a100000000000210000000000000030000000108100000000008110000000000c11000000000002100000000010810000000000c1100000000010d1000000000000002000000000000200000000000030000000041100000000000210000000000000000000000000004000000008410000000000121000000000080100000000000000000000000c810000000000c8100000000010010000000000c8100000000000000400000000411000000000006100
  | 7, 15 => 0x40000000000004000000000a10000000000000020000000006100000000000210000000001051000000000000004000000000a1000000000101100000000010c1000000000080100000000000000300000000c1100000000000000000000000851000000000000002000000000210000000000000020000000000003000000010c100000000000000200000000000000000000000000000000000000300000000061000000000006100000000000000100000000c8100000000000210000000000000010000000006100
  | 7, 16 => 0xc41000000000000001000000000000400000000000010000000000001000000010d10000000001041000000000000003000000010d1000000000040100000000008410000000000c9100000000000000400000000851000000000100100000000000000300000000000010000000000001000000000000400000000000020000000105100000000000000200000000c510000000000000010000000000001000000000000100000000411000000000006100000000000000300000000401000000000040100000000010d100
  | 7, 17 => 0x100000000000040000000000004000000010410000000000c410000000000c010000000000c010000000000c410000000000841000000000104100000000000000200000000851000000000000002000000000000200000000841000000000000003000000008510000000000c9100000000000000400000000121000000000000001000000000000300000001001000000000100100000000000a100000000000e1000000000000001000000000000200000000000030000000105100000000010510000000000c4100
  | 7, 18 => 0x411000000000041100000000000000300000000021000000000100100000000010410000000000121000000000000002000000001210000000000c0100000000000610000000000000010000000084100000000000000200000001091000000000080100000000000000200000000c51000000000000004000000000210000000000851000000000000004000000000000200000000000010000000000001000000000610000000001011000000000100100000000010c1000000000000002000000000e1000000000000001
  | 7, 19 => 0x1000000000000400000000021000000000002100000000000a1000000000085100000000010010000000001011000000000012100000000010810000000000000020000000108100000000000e1000000000002100000000000210000000000c510000000000000010000000041100000000001210000000000c9100000000000000200000000000040000000000002000000000000100000000000020000000000002000000000000200000000000010000000000001000000010810000000000000020000000081100
  | 7, 20 => 0x3000000000610000000001091000000000000001000000010d1000000000000001000000000a10000000000021000000000100100000000000610000000000000020000000000002000000000000400000000c1100000000010810000000000c41000000000000002000000000210000000000c5100000000000e100000000010010000000000c510000000000021000000000000004000000010c100000000000000200000000c810000000000121000000000000001000000000000100000000061000000000006100
  | 7, 21 => 0x10c10000000000121000000000105100000000000000100000001011000000000000003000000000a10000000000000020000000000003000000010510000000000000010000000006100000000010d1000000000000004000000000000200000000000040000000040100000000010d100000000000000100000000c9100000000010c10000000000000030000000081100000000000000400000000000040000000000001000000000000100000000000040000000105100000000008010000000000000020000000000002
  | 7, 22 => 0x1001000000000000003000000010010000000000c11000000000000000000000000000200000000c4100000000000000200000000000040000000000003000000010510000000000c41000000000006100000000000000100000000c9100000000000610000000001041000000000104100000000000000000000000c81000000000000004000000010d10000000000841000000000084100000000000000000000000000000000000085100000000008510000000000000010000000000002000000010c1000000000000004
  | 7, 23 => 0x3000000000000100000000000030000000000003000000010910000000000000010000000000004000000000000300000000c9100000000000e100000000008110000000000c910000000000c0100000000000000200000000000040000000000001000000001210000000001041000000000000001000000000e10000000000841000000000000001000000000e1000000000000004000000000a1000000000080100000000008510000000000000040000000104100000000000a10000000000000030000000000004
  | 7, 24 => 0x40000000000001000000000000300000000000010000000109100000000008110000000001011000000000100100000000000000100000000c51000000000108100000000010810000000000000040000000101100000000000000100000000411000000000000002000000008010000000000c5100000000000e10000000000121000000000000002000000001210000000000401000000000000002000000000a100000000000e100000000010d1000000000080100000000000e100000000010c1000000000000003
  | 7, 25 => 0xc010000000000000040000000000003000000000000300000000061000000000000003000000000000000000001001000000000002100000000000000400000000811000000000101100000000010010000000000c910000000000811000000000000004000000010010000000000c51000000000000004000000010810000000001081000000000002100000000008010000000000c51000000000000003000000008010000000000c410000000000000000000000000004000000000000100000000000010000000108100
  | 7, 26 => 0x100000000000010000000000002000000010110000000001051000000000105100000000004110000000000c110000000000000010000000012100000000000610000000000411000000000000004000000010d100000000010d100000000000e10000000000c8100000000000000000000000000030000000100100000000000000100000000000030000000012100000000010c100000000000000100000000000000000000000004000000000e100000000000000100000000c510000000000000010000000000001
  | 7, 27 => 0x10c10000000001051000000000000002000000000000300000000000020000000000004000000000a1000000000002100000000000610000000001051000000000000004000000000610000000000c5100000000000a10000000000c9100000000000000300000000000040000000000001000000010d10000000001091000000000000001000000000e100000000010c100000000000000000000000000020000000000001000000010c1000000000000004000000000a10000000000000000000000000001000000000e100
  | 7, 28 => 0x100000000c0100000000000000200000000000020000000000001000000000000400000000c9100000000000000300000000000000000000006100000000000000300000000c91000000000104100000000000e100000000000000300000000000040000000000001000000008410000000000121000000000000003000000000610000000000000040000000000003000000000000100000000811000000000085100000000000000100000001011000000000000001000000000a10000000000021000000000040100
  | 7, 29 => 0x2000000000a100000000000000200000000000030000000109100000000000e100000000008110000000000c110000000001001000000000000001000000000000200000000801000000000012100000000000000100000000c91000000000080100000000000000000000000411000000000012100000000000e100000000001210000000000c810000000000c4100000000000a100000000000610000000000000010000000101100000000000a1000000000101100
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 13 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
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
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 13 → S63_Z 3 i = true := span_ok (by decide +kernel : span (S63_Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 64 → S63_Z 4 i = true := span_ok (by decide +kernel : span (S63_Z 4) 64 0 = true)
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
private theorem S63_z5_448 : ∀ i, 448 ≤ i → i < 449 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 1 448 = true)
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 449 → S63_Z 5 i = true := (range_split (range_split (range_split S63_z5_0 S63_z5_64) (range_split S63_z5_128 S63_z5_192)) (range_split (range_split S63_z5_256 S63_z5_320) (range_split S63_z5_384 S63_z5_448)))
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
private theorem S63_z6_1024 : ∀ i, 1024 ≤ i → i < 1088 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_1088 : ∀ i, 1088 ≤ i → i < 1152 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z6_1152 : ∀ i, 1152 ≤ i → i < 1158 → S63_Z 6 i = true := span_ok (by decide +kernel : span (S63_Z 6) 6 1152 = true)
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 1158 → S63_Z 6 i = true := (range_split (range_split (range_split (range_split S63_z6_0 S63_z6_64) (range_split S63_z6_128 S63_z6_192)) (range_split (range_split S63_z6_256 S63_z6_320) (range_split S63_z6_384 (range_split S63_z6_448 S63_z6_512)))) (range_split (range_split (range_split S63_z6_576 S63_z6_640) (range_split S63_z6_704 (range_split S63_z6_768 S63_z6_832))) (range_split (range_split S63_z6_896 S63_z6_960) (range_split S63_z6_1024 (range_split S63_z6_1088 S63_z6_1152)))))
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
private theorem S63_z7_320 : ∀ i, 320 ≤ i → i < 384 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_384 : ∀ i, 384 ≤ i → i < 448 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_448 : ∀ i, 448 ≤ i → i < 512 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z7_512 : ∀ i, 512 ≤ i → i < 525 → S63_Z 7 i = true := span_ok (by decide +kernel : span (S63_Z 7) 13 512 = true)
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 525 → S63_Z 7 i = true := (range_split (range_split (range_split S63_z7_0 S63_z7_64) (range_split S63_z7_128 S63_z7_192)) (range_split (range_split S63_z7_256 S63_z7_320) (range_split S63_z7_384 (range_split S63_z7_448 S63_z7_512))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 31 → S63_Z 8 i = true := span_ok (by decide +kernel : span (S63_Z 8) 31 0 = true)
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
def goalR : Nat := 0xeee8eae0eee0e8e0eee8eae0eee0e8e0eee8eae0eee0e8e0eee8eae0eee0e8e0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 10 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_77744__k10_aux

theorem PEqualNP.Outside.V_meta_77744__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425011936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77744__k10_aux.upper, PEqualNP.Outside.V_meta_77744__k10_aux.lower⟩

