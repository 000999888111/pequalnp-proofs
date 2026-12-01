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

namespace PEqualNP.Outside.V_meta_97369__k11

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

def dom_63 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_63 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_f0v1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_f0v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f0v1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f0v1
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (39, 35), (39, 37), (53, 37), (57, 41), (47, 43), (59, 43), (107, 43), (47, 45), (61, 45), (53, 49), (57, 49), (55, 51), (59, 51), (71, 67), (75, 67), (71, 69), (75, 73), (89, 73), (79, 77), (93, 77), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (117, 85), (103, 99), (107, 99), (103, 101), (117, 101), (107, 105), (121, 105), (111, 109), (125, 109), (117, 113), (121, 113), (119, 115), (123, 115)]
def r1sG : List Nat := [7, 7, 25, 15, 27, 75, 15, 29, 25, 23, 27, 23, 29, 53, 39, 39, 53, 57, 47, 59, 107, 47, 61, 53, 57, 55, 59, 71, 75, 71, 75, 89, 79, 93, 89, 87, 91, 87, 93, 117, 103, 107, 103, 117, 107, 121, 111, 125, 117, 121, 119, 123]
def r2sG : List Nat := [3, 5, 9, 11, 11, 11, 13, 13, 17, 19, 19, 21, 21, 21, 35, 37, 37, 41, 43, 43, 43, 45, 45, 49, 49, 51, 51, 67, 67, 69, 73, 73, 77, 77, 81, 83, 83, 85, 85, 85, 99, 99, 101, 101, 105, 105, 109, 109, 113, 113, 115, 115]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f0v1.map (· &&& dom_f0v1)
def goalM : Nat := goal_f0v1 &&& dom_f0v1
def NN : Nat → Nat
  | 5 => 9
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe3c6c133c315d1bd87872675812c81d672ef8df56c180a37372fa9c6329f34b02cdb9136
  | 6, 0, 0 => 0xe1057eaeca47ecd1c315d1bdaa06d85da936a064a24d846ea00511688ecab0b68be14fa6541eaaa147120f6d3464ce8733fb34922d3d5f911dc59403
  | 7, 0, 0 => 0xc315d1bd
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa00000000aaaa8888aaaa8888aaaa0000aaaa0000aaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aaaa0000aa000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaa0aaa0aa00aa00aaa0aaa0aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a080808080a0a0a0a000000000a0a0a0a000000000888888888888888888888888888888888888888888888888808080808080808088888888888888880000000000000000222222222222222222222222222222220a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00aa00aa00aa00aa00aa00aa00aa00aa0000aaaa0000aaaa0000aaaa0000aaaa00000000aaaaaaaa00000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffdb3fb4ffffffaf5faebffffff8100020fffd7d7fff5fcfffb97fffee7bfff8007ffe000fffffffdb3fb4fffb97fffee7bfa8fe87cb3f94fa8d687cb3594fa88007cb2000ffffffaf5faebfffd7d7fff5fcaf257d57e15fcaf257d55a15b4af257d01000205cdeb2ae5facb5cda92ae5ea4b5cd8002e5e000c57397e3cce7bc57397a34ca6bc5739781000203a8c681c33184a3214d51a053450da82a81ea03057017834c06b0007ff8001fff0000007efffdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff803f00ffffff861b8c2ffffff8000000fff03c7ffc0fcfff181fffc639fff0007ffc000f03fc1f803f00f03181f9c4639f00fc07803f00f000007800000f0000078000000fce3e061b8c20fc03c07f80fc0f003c07e00fc0f003c00000000f003c00000000cce32061b8c20cc00006180000cc0000618000c03181e1c4639c031818000000c0318180000003fce7e1e3b9c6f331cdf9e473df0ffc3f81ff030ff03f87fc0ff000fff8003fff0000007ffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1916207125325898e1621801626207105005870b105540191c2c9945005898e161d4019262058f5006498e10294016162098d5
  | 6, 0, 0 => 0xc931c2c40162c4c70816698c96263858862c4c5881c318c9316207186325898e16158c8e16209916324c70816258b0e162099b6325898b100d8b131c2c4066324c70b105d8c961c2c4026325898e10118b131c2c4006
  | 7, 0, 0 => 0xc9626385886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 52 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 52 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 28 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 28 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f0v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f0v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f0v1 == dom_f0v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f0v1 goalM u ys) : RunD dom_f0v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f0v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f0v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f0v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f0v1 roots_f0v1 goal_f0v1 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f0v1 goal_f0v1 := by
    have h0 : isConstB dom_f0v1 goal_f0v1 = false := by decide +kernel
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
end S_f0v1

theorem low_f0v1 : Lower dom_f0v1 roots_f0v1 goal_f0v1 8 := S_f0v1.noCircuit

def dom_f1v1 : Nat := 0xcccccccccccccccccccccccccccccccc
def goal_f1v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f1v1 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f1v1
def pairsG : List (Nat × Nat) := [(7, 3), (7, 6), (15, 11), (27, 11), (75, 11), (15, 14), (23, 19), (27, 19), (23, 22), (54, 22), (27, 26), (58, 26), (31, 30), (62, 30), (39, 35), (39, 38), (54, 38), (102, 38), (58, 42), (106, 42), (47, 43), (59, 43), (107, 43), (47, 46), (62, 46), (110, 46), (54, 50), (58, 50), (55, 51), (59, 51), (71, 67), (75, 67), (71, 70), (102, 70), (75, 74), (106, 74), (79, 78), (110, 78), (87, 83), (91, 83), (87, 86), (118, 86), (91, 90), (122, 90), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (118, 114), (122, 114), (119, 115), (123, 115)]
def r1sG : List Nat := [7, 7, 15, 27, 75, 15, 23, 27, 23, 54, 27, 58, 31, 62, 39, 39, 54, 102, 58, 106, 47, 59, 107, 47, 62, 110, 54, 58, 55, 59, 71, 75, 71, 102, 75, 106, 79, 110, 87, 91, 87, 118, 91, 122, 95, 126, 102, 106, 103, 107, 118, 122, 119, 123]
def r2sG : List Nat := [3, 6, 11, 11, 11, 14, 19, 19, 22, 22, 26, 26, 30, 30, 35, 38, 38, 38, 42, 42, 43, 43, 43, 46, 46, 46, 50, 50, 51, 51, 67, 67, 70, 70, 74, 74, 78, 78, 83, 83, 86, 86, 90, 90, 94, 94, 98, 98, 99, 99, 114, 114, 115, 115]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f1v1.map (· &&& dom_f1v1)
def goalM : Nat := goal_f1v1 &&& dom_f1v1
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb3fab8212b35581d
  | 6, 0, 0 => 0xb3fab821
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccccc0000cccc0000cccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088888888888888888888888888888888
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffff6f3fd8ffffff09280043fea2a3fffea00f0ff00f494ff22abcbcabfc3cbc55cdcd5e4fcd9f315d5f0f0d5ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffc003fc0ffffff00000003fc0003fffc000f0ff00f000ff0003c3c03fc3c3c00cccc0e0ecc8b300c0f07040dd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa101820201800404040065
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 7 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f1v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f1v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f1v1 == dom_f1v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f1v1 goalM u ys) : RunD dom_f1v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f1v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f1v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f1v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f1v1 roots_f1v1 goal_f1v1 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f1v1 goal_f1v1 := by
    have h0 : isConstB dom_f1v1 goal_f1v1 = false := by decide +kernel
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
end S_f1v1

theorem low_f1v1 : Lower dom_f1v1 roots_f1v1 goal_f1v1 7 := S_f1v1.noCircuit

def dom_f2v0 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_f2v0 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f2v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f2v0
def pairsG : List (Nat × Nat) := [(25, 9), (27, 11), (75, 11), (25, 17), (27, 19), (25, 24), (27, 26), (58, 26), (57, 41), (58, 42), (106, 42), (59, 43), (107, 43), (57, 49), (58, 50), (59, 51), (57, 56), (58, 56), (75, 67), (75, 73), (89, 73), (75, 74), (106, 74), (89, 81), (91, 83), (89, 88), (91, 90), (122, 90), (106, 98), (107, 99), (106, 104), (107, 105), (121, 105), (121, 113), (122, 114), (123, 115), (121, 120), (122, 120)]
def r1sG : List Nat := [25, 27, 75, 25, 27, 25, 27, 58, 57, 58, 106, 59, 107, 57, 58, 59, 57, 58, 75, 75, 89, 75, 106, 89, 91, 89, 91, 122, 106, 107, 106, 107, 121, 121, 122, 123, 121, 122]
def r2sG : List Nat := [9, 11, 11, 17, 19, 24, 26, 26, 41, 42, 42, 43, 43, 49, 50, 51, 56, 56, 67, 73, 73, 74, 74, 81, 83, 88, 90, 90, 98, 99, 104, 105, 105, 113, 114, 115, 120, 120]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f2v0.map (· &&& dom_f2v0)
def goalM : Nat := goal_f2v0 &&& dom_f2v0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2c42165f
  | 6, 0, 0 => 0x2c42165f
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff05013ff843ff80fc3e4fafeffffffffffb3f5bb7b59ba7bdb97f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00003ff003ff00f83e0f83e31ce7b1fe730f5937b58ba19cb91f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28406080806
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 38 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 38 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 6 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f2v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v0 == dom_f2v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v0 goalM u ys) : RunD dom_f2v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f2v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f2v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v0 roots_f2v0 goal_f2v0 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f2v0 goal_f2v0 := by
    have h0 : isConstB dom_f2v0 goal_f2v0 = false := by decide +kernel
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
end S_f2v0

theorem low_f2v0 : Lower dom_f2v0 roots_f2v0 goal_f2v0 7 := S_f2v0.noCircuit

def dom_f2v1 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_f2v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f2v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f2v1
def pairsG : List (Nat × Nat) := [(7, 5), (7, 6), (15, 13), (29, 13), (15, 14), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (29, 28), (31, 30), (62, 30), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (47, 45), (61, 45), (47, 46), (62, 46), (110, 46), (53, 52), (54, 52), (61, 60), (62, 60), (71, 69), (71, 70), (102, 70), (79, 77), (93, 77), (79, 78), (110, 78), (87, 85), (93, 85), (117, 85), (87, 86), (118, 86), (93, 92), (95, 94), (126, 94), (102, 100), (103, 101), (117, 101), (110, 108), (111, 109), (125, 109), (117, 116), (118, 116), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 7, 15, 29, 15, 23, 29, 53, 23, 54, 29, 31, 62, 39, 53, 39, 54, 102, 47, 61, 47, 62, 110, 53, 54, 61, 62, 71, 71, 102, 79, 93, 79, 110, 87, 93, 117, 87, 118, 93, 95, 126, 102, 103, 117, 110, 111, 125, 117, 118, 125, 126]
def r2sG : List Nat := [5, 6, 13, 13, 14, 21, 21, 21, 22, 22, 28, 30, 30, 37, 37, 38, 38, 38, 45, 45, 46, 46, 46, 52, 52, 60, 60, 69, 70, 70, 77, 77, 78, 78, 85, 85, 85, 86, 86, 92, 94, 94, 100, 101, 101, 108, 109, 109, 116, 116, 124, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f2v1.map (· &&& dom_f2v1)
def goalM : Nat := goal_f2v1 &&& dom_f2v1
def NN : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 86
  | 6 => 215
  | 7 => 51
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa3259493
  | 4, 0, 0 => 0xfe737077fe5775edf4268e37da282d28c8819c3fadad1c3698bf37bd8e88fb7988a882197e0c241b764966b45a145c4456969f0c1f015129067d653f
  | 5, 0, 0 => 0xb826e496b73fe168abc8fc7baacea591a7b34113a620a793a5473ddfa49d9258a40dc746a019fcee9fe66c1b9e72f7909aa9441b948a8d2393151abd8e19a4998a614b3d8a1ec3368870878d846eb6237d32d28f7855c9fc78260ffe77dbe818778e44ab753a657e721619216db1effc6d075a856b26349d6a968b7e689a3b555d4e8e8459043e265874d9df57e86fa8571b492955682133541016f75351d3af5152c38d4ff0ac56494c22c94630be4b4308f60f42e4fdb836215fc032d66cd4310f33622fd6dbed2fbb085628d8be622785276c22ef459e1ea7d6ac1be5991917974728167c828110e4c93910de68000c935a400c04ee5a08b37ef704250527
  | 5, 0, 1 => 0xff07a3adfdb2af17f2d270fdf0a20298e33de15ddf8e6dcbdf81550cdd6fe876dc73094dd25d971dd0274c58d014b8a6cd0be7daccf95428caecc4fbcac82fa7c2b4c521bf5f7330bef12063b952c1b5b94be779b9160ae3
  | 6, 0, 0 => 0x49d7470546866dec4673da3a453e3ce145317956451ee5a44515691643be062d41d79def4037b3163da8f6bb3d6759ab3a718f1638b6225535c8a9e534f007a03455d42833ebb54c32de63142fc6b62b2f339a852ea133132e31f3df2d8395452d667f0e2c568fb02ad9a26f2aaa17ea2a4c2da029877c8a258a04db24eeb2b524dc1f0324284c0c232cd747219958ec212dc7251fd8d28f1faaf9d81f8423d01accb1d61ab440f91a01adde163b7c19160bc1e314e049d014d2ea571401519513d5de6313b704d21186bf60110865af10c927420fb371190fad59fa0ef99bfb0e7057ca0d8c11b00bed445507f8b38105e6606d056404d504776854010c1674
  | 6, 0, 1 => 0x9c28ab6f9b9067ea982d953b976b779a973ad64395cdef7693bb0f2993b189d492c0719791087dda8d016d748cc189fc8caef64a8b2a1576891735298783eeb986ec8b9c86bcc79f8566ce8a84aa541b818dbb867fcf1dab7d50b5fb7b6dbec37a840f4079d53150792921fc778e44ab7755a62c7743127a7527dd84750505697436ce0772ca279a71e64d8571b05b1a707e3e616fd36d386ce1412a6a6e0fdd6a5b7c2b6a0fa684689a3b5567f270ec67b3a6e56768e3356729a4c866c4484364b167f662e8fe085f996aa955ed8f5f5568213354989ac953a9a432520f18e651fcff65504e924e50324936501fb5844e8758dc4e3bb2014bdd00db4bb58271
  | 6, 0, 2 => 0xebfd89a3eb8c9185eb79fdd3e7fd9bf5e6e95152e4e23777e4111190e392e64ee2bc1cfae151a073e013221ddeb62937dd0163e4dcd237c6db13361bda04c6a8d678350bd64a44f0d556d468d5062817d47924e9d3bd49b4d3b73730d0fe1f24cfdaa827ce933adfcd1d3059c9f8927cc9785509c9571fa7c846cb0bc70f6020c70cbb3cc6a5880ec633eabec53172f2c2af44c8c2795659c04dd398bff9b0fabfab445dbf8e215fbe564fc7bce625cbbc5df583b8216995b7b8c561b60e8948b569b89bb35274e0b2e169b2b22c4874ad1533ffac4e0ce5ab0ef458aacea591a9358e68a7e099d2a7b34113a55d324da0921e519e1389269ce6eb729cd457c0
  | 6, 0, 3 => 0xff960beeff941c8cfdced27cfd069345fb9c81dffaf3b2f8fa33b4a5f8fd4a45f860c6daf712a31df68a7228f57c8355f4869610f08f3bd3f07a7c9df02a19b1effa382fef70aa78eeb4eb90edbcecdaed9f71d2ed8cde20ed5ff6fa
  | 7, 0, 0 => 0xff960beef1b14976ea565400e6536ca3cbbc4ad3c846cb0bc633eabec42d0a76b8c0a513b191b244ac4e0ce5a49115739ce6eb729cd457c09490eef9945ad7e08f2bf5c983ed653c7a869de1778e44ab680898d36768e33561206e645d07c8f35255f3c951fcff654e88ff2c451569163ddc239c3dd71ade3a718f1635a7e167339498332ad9a26f2a9d22e22833aac822e78ad821f923fa212dc7251fd8d28f1b36016f1b236dbd18b5750b16d195b6160bc1e313f6dfe91055c2ef0c9d57d60575c16f0362e1220204b036
  | 8, 0, 0 => 0x778e44ab
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a00000a080a080a080a080a080a080a080a080a000a000a000a000a000a000a000a000a0000000a0000000a0000000a00000008080808080808080808080808080808050f050f050f050f050f050f050f050f050505050505050505050505050505050505050505050505000000000000000003030303030303030f0f0f0f0f0f0f0f0303030303030303030303030303030303000300030003000300030003000300000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000f0000000f0000000f0000000f0000000a000a000a000a000a000a000a000a0003000300030003000300030003000300000f0f000f0f0f00000f0f000f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000000000000000003030000030300000f0f00000f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f00000f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f000f00000000000f000f0000000000050f050f00000000050f050f00000000000f000f00000000000f000f00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0000000000000000000000000c0c0c0c0c0c0c0c00000000000000000505050505050505000000000000000000000f0f00000f0f0
  | 0, 1 => 0xf000f00000000000f000f00000000000f000c000f000c000f000c000f000c000f000c000f000c000f0000000f0000000f000a000f000a000f000a000f000a000f0000000f0000000f0000000f0000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0e0e0e0e000000000e0e0e0e000000000e0e00000e0e00000e0e00000e0e00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0a000a000a000a000e0c0c0c0e0c0c0c0e0c0c0c0e0c0c0c0e000e000e000e000e000e000e000e000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080c0c08080c0c0c0c0c0c0c0c0c0c00000c0c00000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c00000000000000000c0c0c0c080808080c0c0c0c080808080c0c0c0c000000000c0c0c0c000000000c0c0c0c0000000000000000000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a080a080a0a0a0a0a080a080a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a000000000a0a0a0a000000000
  | 0, 2 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f08080f0f08080f0f08080f0f08080f0f05050f0f05050f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f00000f0c00000f0f00000f0c00000f0f00000f0000000f0f00000f0000000f0f00000a0a00000f0f00000a0a00000f0f00000a0000000f0f00000a0000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000f0c00000f0c0f0c0f0c0f0c0f000f000f000f000f0c0f0c0f0c0f0c0a080a080a080a080f0c0f0c0f0c0f0c00000000000000000f0c0f0c0f000f000f0c0f0c0f000f000f0c0f000f0c0f000f0c0f000f0c0f000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0000000f0000000f0c00000f0c00000f0c00000f0c00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0f000f000f080f080f080f080f080f080f080f080f050f050f050f050f050f050f050f050f000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000f000f000f000f0000000f0000000f000f000f000f000a000a000a000a000f000f000f000f0000000000000000000f000f000f0000000f000f000f0000000f000f000a000a000f000f000a000a000
  | 0, 3 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a00000000000000000f0f0f0f0a080a080f0f0f0f0a080a080f0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f0a000a000f0f0a000a000a000f0f0f0f0a000a000f0f00000a0000000f0f0f0f0a000a000a000a000a000a000f0f0f0f0a000a0000000000000000000f0f0f0f0a0000000f0f0f0f0a0000000f0f0f0f080808080f0f0f0f080808080f0f0f0f030003000f0f0f0f030003000f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0a0a000000000f0f0f0f000000000f0f0000000000000f0f0f0f000000000a0a0a0a000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f08080f0f08080f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0c0c0f0f0c0c00000000000000000f0f0c0c0f0f00000f0f00000f0f00000f0f0c0c0f0c0c0c0f0f00000f0000000f0f0c0c0f000c000f0f00000f0000000f0f0c0c0a0008000f0f00000a0000000f0f0c0c000000000f0f0c0c000000000f0f0c0c000000000f0f0000000000000
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0000000f0f0f0f0f0f0f0f0f0f0000000000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0a0a00000a0a00000f0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f0f0f0f0f000000000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f000f000f000f0f0f0f0f000f000f0f00000f0000000f0f0f0f0f000f000f000f000f000f000f0f0f0f0f000f000a0a0a0a0a000a000f0f0f0f0f000f0000000000000000000f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0f0000000f0000000f0000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5d9bdda9cedff591bc82884de84c9adda1cad7f4c189c21c0c5c4818882080c48049255814a937b3e763de3f3a3a264225631200a2642204200005909887bdffff59098828844c8480888208044837c7779d7e3b731c743983e3a331074018143a0118341880e1a3110100080408006c277856a13706c037856a01706c0378420000000000014a017001addfbdffff001add814ad7f001add8000d7f00189c0000c5c000241800012300024180001230000007bdffff0000007bdf280000000535bb370000005211200000000014a017
  | 0, 1 => 0xce202067c1000ce38bc67c1c5cce38bc6681c48cc389c63c1c5cc838886281c48fffffffffffffffffffadeedffffffff8420000ffffffadeedffffe5227fff280f93fc87a95fe8eefefff7fbf7feefeffa5e0c5ceefefff7fbf7fce38bc67c1c5cb7f777df7fbb7a6f677d77bb37a6f677d77bb37a6f677d631b20a6f677856a937a6f6778420000a6f677d77bb37a6e422577b200a6e4220420000a036405211b2086303447418145d9bddfbdffff5d9bdda9cedff5d9bdd80000005d9bdda9cedff5d999c29cecdc5d810029ce080
  | 0, 2 => 0xfdbfddfbdfffffdbfddfbdfffffb7fea7eb5fe8f93fc87bdfffff93fc87a95fe8f93fc80000000f93fc87a95fe8f93d887a95ec8f93fc87a95fe8f93d887a95ec8f925007a95280eefefff7fbf7feefefff6b1f68eefeffe7e1c5ceefeffa5ead7feefeff8420000eefcbe77fbe5cee3efc77d1f7ceefefff7fbf7feefeffe6a1c48e83ec87291f68dfbbfdefcfdffdfb9bc6fcfcdccebafde7cbd7fee7cbe77f1e5ccef8bfe7ebc5fce38bc67c1c5cce38bc6681c48ce38bc25c0c5cce38bc0400000ce38a867c1c48ce38bc67c1c5c
  | 0, 3 => 0xfff777ffffbb7fff7778420000fffffffffffffffffffadeedffffffff8420000ffffffffffffffffdbe7fffedcfffdbe7ff5edcfffdbe7eb5ec8fffdbe25e0c5cfffdbe0420000fffdaa7fffec8fff777ffffbb7ffedaa7fff6c8ffe763ffff3a3ffe5227fff280ffe5227fff280ffe5227eb5280ffe5222dee080ffe5220420000ff3ffc7fd5ffcff3dbc7fd5edcfffffffffffffffffffffffffffffffffeb5fe8ffffff8420000ffffea7eb5fe8fffffffeb5ec8fffdbe7eb5ec8fffdbe7eb5ec8ffe5227fff280ffe5227eb5280
  | 0, 4 => 0xffffffffff280ffffffffffffffffffffeb5fe8fffffffeb5ec8fffffffeb5280ffffffe7e1c5cffffffe6a1c48ffffffd77bb37ffffffd631b20ffffffadeedffffffffadee080ffffffaca4de8ffffffa5e0c5cffffff856a937ffffffaca44c8ffffff8420d7fffffff8420000ffffea7ffffe8ffffea7eb5fe8ffffea0420000ffffffffffffffffdbe7fffedcfffdbe7ff5edcfffdbe7eb5ec8fffdbe67e1c5cfffdbe2deecdcfffdbe0420000fffdaa7fffec8fffdaa66a1c48
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c000000e00001c000000e00c000c00c000c0c000c00c000c00000000000000000000000000f3fff3ff3fff3f27e337f39f12f27e330000000ffc9ccfffffffffc9ccf8c64edce080c60c040c3fc7ff9ffe3ff31c7c3983e3e33007c018003e00181c080060e131c1c098060e10fc7ff87fe3ff0fc03f87fe01f0fc03f80000000fc00c87fe01f003ffffffffff003fff87fffff003fff8001fff00383c0001c1c003ff38001ff30007c380003e30000007ffffff0000007ffe0000000000739b120000007f39f1200000007fe01f
  | 0, 1 => 0xce000067c0000c038306701c10c038306001c00cc380c60c1c0cc038006001c000db7ff87ffbff0db7ff80c60ed0db7ff80000000d81cc80c60ed0d800007fe0000037c00001be00c363f07f9b1e0c363f00c000c0036330739b120c303c07c181c31f7f39f3fbf30036330739b120036330001b000036330001b00003633000000000363300000000000000738000000000073800000000000000000036000001b0000303007018100d81ccfffffff0d81cc80c60ed0d81cc80000000d800c00c600c0d800c00c600c0d800000c6000
  | 0, 2 => 0xfdbfccf8c7fedf03fc07801fe0f27ff37801fe0f03fc07fffffff03fc07801fe0f03fc00000000f03e007801f00f038007801c00f001c078000e0f000007800000f000007800000ce3e3f67f9f1ece3e3f6001f00ce3e3f67c1c1cce3e3f00c000cce3e3f0000000ce383c67f9c1cce3e3c67c1f1cc03e336739f12c03e336001c00c03e006001f00cfb9fce7c7cfdcfb83c67c7c1cce383c67c1c1cfe7e3f7ff9f1ecff83fe7ffc1fce383c67c1c1cce383c6001c00ce383c00c000cce383c0000000ce380067c1c00ce000c67c000c
  | 0, 3 => 0xfff6337fffb12fff6330000000ffc1ccfffe0edffc1cc80c60edffc1cc8000000ffc00c7ffe00cffc00c7ffe00cffc00c78c000cffc00c7800000ffc00c00c000cffc00c0000000ffc0007ffe000ffc0007ffe000ffc80c7ffe40cffc7c3fffe3e3ffc0007ffe000ffc00078c6000ffc0007800000ffc00000c6000ffc0000000000fe3ffc7fc1ffcfe383c7fc1c1cf03ff37f39ff2f03ff37801fe0f03ff37801fe0f03ff30000000f03fc07801fe0f03e337801c00f038307801c00f000007800000f000007f38000f000007800000
  | 0, 4 => 0xfffffffffe000fffffff8c7fedfffffff801fe0fffffff801c00fffffff800000ffffffe7c1c1cffffffe001c00ffffff8739b12ffffff8001b00ffffff80c60edffffff80c6000ffffff80000e0ffffff80c000cffffff8000000fffffff8c64edffffff8001fffffffff8000000ffffc07ffffe0ffffc07801fe0ffffc00000000fffe3f7ffff1efff83c7fffc1cfff83c7fc1c1cfff83c7801c00fff83c67c1c1cfff83c00c600cfff83c0000000fff8007fffc00fff8006001c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x242f623
  | 4, 0, 0 => 0x242f70634456e2f1f470452d1f48c58242a42f5b247842f245b7742f246e584242f603b4242f677942f2455804242f3d60424702f6442f24567542f24566c48c5b212a4
  | 5, 0, 0 => 0x5b2f24799050070242f3b675008c2470581550045246e2f695007045242f685007045182f675007045242d695002f245b6e8750070242f673d5002f245b6e86500245b6e2f5450045242f5b60500452f24558a500705b242f33500242f677087500452f245b095
  | 5, 0, 1 => 0x8c5b242a8750070242f5b4c500452f246e0d50070452f185d5008c2f2455815007045242f675008c2f24700e5002f247058825008c2f2458085008c2f2479565002f24795b9a5002f2470589a5002f246e5b3b5008c5b242f72500452f5b6e185008c5b1524795
  | 5, 0, 2 => 0x70452f245d5005b2f24707650070242f5b535008c5b2f24065002f247058995008c5b2f18795008c242f70595007045242f0b58c705b452f246008c2f705818500452f5b246f5005b2f246c7950045242f67605008c2f245b745002f2458706c500452f245b6e5
  | 5, 0, 3 => 0x2f24705b855002f245b6e1250070452f1f9a5008c5b2f24795008c2f24705850070241c2f675005b2f247975500452f6e241e5007024122f675002f245b70805008c70245b325008c2f58247d5008c2f0d24795004524702f655008c24582f295005b45702f375
  | 5, 0, 4 => 0x8c2f24705650070452415675002f705824935002f245b446e5005b2f0424795005b242f2b795002f247058045002470582f2b5008c5b2415725008c5b2f217d5005b2f7024835008c5b2f247a50070455b242e5002f5b6e241c5008c5b2f7022500705b2f24515
  | 5, 0, 5 => 0x4524082f6750070242f54675002f243b556c50045245b6e1550070242f52675005b2f7924935
  | 6, 0, 0 => 0x8c705b2f2419670452f245b0068c452f24558b68c452f24080d65b452f24088d68c70240d2f5465b4524702f7e68c5b242f708868c705b24265468c705b2f24476705b45242f0265b452f18706c670452f240d9a6705b248c2f5268c2f24705b586705b452f24176
  | 6, 0, 1 => 0x705b4524152b68c705b2f241d65b2f2470458268c5b2f247d8768c5b452f240868c705b242f5468c70245b2f4d68c702f185b3b68c705b451a3a68c2f240d7087670452f5b249168c5b242f2987670452f245b9a62f245b3b706c6705b2f24934368c702f245b136
  | 6, 0, 2 => 0x705b4515249368c2f24705b6a6705b45242b9565b452f70247c67045245b2f946452f24705b8a68c5b2f247079670452f240d0c68c5b4570242a65b452f24700a68c5b2f2470876705b242f2b526452f240d706c65b452f24706d68c5b4524297f6705b452404156
  | 6, 0, 3 => 0x705b452f243965b452f24040865b4524082f2b67045245b2f666705b24042f546705b242b2f5468c705b452f18670452f245a9a68c702f240d3b68c70452f1e5f670452f245b0c65b2f24706c8465b452f24706c68c5b2f241c7968c5b2f70244968c70452f0d186
  | 6, 0, 4 => 0x702f24125b9a68c70242f5b4b65b2f7087249365b452f0824936007045242f675705b2f5424936452f24705b98670452f241e9a68c702f245b3b68c705b15241c65b2f2404708765b242f2b70876705b2f241c9068c705b24121568c5b2f2470076705b45242f8e6
  | 6, 0, 5 => 0x8c2f24705b4167045245b2f2d68c5b2f08241c6452f24705b89670452f245b5c68c5b2f24081268c702f245b116705b452f04186705b45182f2b68c70455b2f1f600452f245b6e58c705b242f1465b452f246c9c68c70452f240d65b452f24708d6702f241c5b9a6
  | 6, 0, 6 => 0x705b45242f166702f5b3b24936452f245b9a6e68c702f245b1b68c5b452f207d6702f245b9a446705b242f54506705b452f243865b2f248c70846705b452f189368c2f245b708168c705b452f246702f24045b3b670242f2b5b3b6452f245b556c68c45245b2f616
  | 6, 0, 7 => 0x70452f0d249368c5b2f70242168c2f2470875865b452f70247b6705b2f24429768c705b2f181c68c705b2f121868c705b2f24106705b452f248f68c5b2f243f8768c70245b2f4e670452f24040d67045240d2f2b65b2f241c706c65b2f2412706c6702f245b3b966
  | 6, 0, 8 => 0x8c705b2f243168c2f243b705568c5b2415708767045242f5b676702f245b45966705b452f24936705b452f23936008c5b2f247958c5b4524081568c705b2415546008c2f24705858c452f70245768c702f243b6b6704524155b9a6705b452f24046705b45242f2b6
  | 6, 0, 9 => 0x8c705b2f1c4a68c5b2f24707168c705b2f241268c702f240d4668c704524276965b452415706c68c5b452f247365b452f2470036452f24085b9a68c705b242f34670242f545b9a670452f5b249b68c70452f245e68c702f0d241c68c702f5b243c68c702f240d126
  | 6, 0, 10 => 0x5b2f2470878267045242f699a68c702f245b466705b24452f5068c5b2f2408876705b4524158e67045248c2f6768c5b2f24700568c70452f24356705b452f181768c705b45151868c5b452f243668c5b24082f5462f2470875b9a68c705b2f241c68c5b2f7024406
  | 6, 0, 11 => 0x452f245b706e6705b2f2404126705b24122f2b68c5b2f4524796452f248c5b6e68c2f2470455865b452f24086c670452f185b9a65b242f54706c6702f248c5b446705b2f8c244368c705b242f0f68c705b2f244865b4524702f2868c705b2f184768c7024155b3b6
  | 6, 0, 12 => 0x7045242f2b6768c5b2f1870876705b452f240168c5b24702f4f68c5b2f2408076705b452f242568c70245b2f3e6702f243b5b9a6705b45242f2c68c705b24151468c7045240d1568c5b452f081865b2f246c70876705b2f04241c6705b241c2f2b68c705b182f546
  | 6, 0, 13 => 0x8c705b45241568c705b242f306705b2f4524906705b2f1c249368c2f24085b3b6705b2f12249365b452f7024926
  | 7, 0, 0 => 0x5b452f248c709c78c702f245b456b7705b45248c2f957008c5b452f24086008c705b242f546705b452f248c047705b45248c2f2b7705b2f248c454278c7045245b2f2770070452f245b9a68c705b45242f1578c70452f5b241e78c705b452f241878c705b2f45241c78c705b2f244512770452f248c5b5a7
  | 7, 0, 1 => 0x8c705b452f2468c5b2f247045877008c70452f240d68c5b2f2470453f78c705b24452f5478c5b452f7024207008c702f245b3b68c5b4524702f7f7008c705b452f1868c705b2f45244a7705b452f8c24237005b452f24706c68c452f24705b5578c452f24705b8b7008c5b2f2470876705b452f8c24937
  | 7, 0, 2 => 0x8c5b4524702f2978c70452f5b245f7008c705b2f241c6008c705b2f241268c70452f245b0d75b452f248c706c7705b2f248c4597700705b452f249368c5b452f247008700705b452f2404600705b45242f2b68c7045245b2f69770452f248c5b9a78c702f245b453b78c705b452f243a78c705b24452f267
  | 7, 0, 3 => 0x8c705b45241568c5b452f70247d78c705b452f241a7
  | 8, 0, 0 => 0x8c705b452f246
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 52
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 52 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 52 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 157 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 157 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 29 128 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 157 → wireDOK i = true := (range_split wireD_ok_all_0 (range_split wireD_ok_all_64 wireD_ok_all_128))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 157 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 157 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f2v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v1 == dom_f2v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v1 goalM u ys) : RunD dom_f2v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
theorem z6_208 : ∀ i, 208 ≤ i → i < 215 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 208 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 215 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
theorem z7_48 : ∀ i, 48 ≤ i → i < 51 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 48 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 51 → Z 7 i = true := (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_f2v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f2v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v1 roots_f2v1 goal_f2v1 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f2v1 goal_f2v1 := by
    have h0 : isConstB dom_f2v1 goal_f2v1 = false := by decide +kernel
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
end S_f2v1

theorem low_f2v1 : Lower dom_f2v1 roots_f2v1 goal_f2v1 9 := S_f2v1.noCircuit

def dom_f3v0 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_f3v0 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f3v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f3v0
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (23, 19), (23, 21), (53, 21), (23, 22), (54, 22), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (53, 49), (54, 50), (55, 51), (53, 52), (54, 52), (71, 67), (71, 69), (71, 70), (102, 70), (87, 83), (87, 85), (117, 85), (87, 86), (118, 86), (102, 98), (103, 99), (102, 100), (103, 101), (117, 101), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [7, 7, 7, 23, 23, 53, 23, 54, 39, 39, 53, 39, 54, 102, 53, 54, 55, 53, 54, 71, 71, 71, 102, 87, 87, 117, 87, 118, 102, 103, 102, 103, 117, 117, 118, 119, 117, 118]
def r2sG : List Nat := [3, 5, 6, 19, 21, 21, 22, 22, 35, 37, 37, 38, 38, 38, 49, 50, 51, 52, 52, 67, 69, 70, 70, 83, 85, 85, 86, 86, 98, 99, 100, 101, 101, 113, 114, 115, 116, 116]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f3v0.map (· &&& dom_f3v0)
def goalM : Nat := goal_f3v0 &&& dom_f3v0
def NN : Nat → Nat
  | 3 => 5
  | 4 => 37
  | 5 => 154
  | 6 => 266
  | 7 => 53
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xaf24f1fe9eeb30e97d05accd7aa3643956e6c43a
  | 4, 0, 0 => 0xfe6fa246f459a970ee85da81ee025b61e8d075a6e288a9b7e0e472d8d9610c6ed77916bdd0777f96c240e324b7dfd27eb44ee7e1b32d274db277cbfeb15a2e2aadcf6119adabc099aa589703a72e606f97b913fa909247e28e2fff4e758157af604eb32f5f9b0913596561813ebda3713cc4ac9b3c06e67f35902f5f2f1aa14127f58ef11a78920318aee81912260d6507035b6b
  | 5, 0, 0 => 0x6f7f564d6f3bb3076d6bd31d6b6dc04b6b1f59596923ee6868c624e96884851b66e151fa6453355f621b2b9561479fd06010aa065dd10e125d2fd4a158cdaaf950dd66c64f7f892d4e5808d64d73834a4bad121f491cca74436311e5416ddff63f7be8dd3e344ccc3c06e67f39b8c591399c7c9137b2257f359fda4c345c4620325178ea311a832030f0bbd12fdd826a2e052d182c6360e32a2628a228697eb3281fb66d27addf09270d4bbe26a0ac6a2094134d1e7d5c641cb6eb391c6c2ee11c342d5f1a8ff6801a8d57971a3b20c411f465c10f13a5ed0d015bc60c3290570afb9a8d0ae17bef0a66a68405f82d590311f39b018ef676013e99b100b7668e
  | 5, 0, 1 => 0xe447bdf1e4041aabe3b87d27dc14ff22dbdd283fdb6f08a9d98fa132d7e15889d724de3cd70510c7d6b5d9a9d644339ed3b8717fd27427d7d1f83c45d16497a2d124fcb1cd12d88bc9734a45c6b9c262c5e4881dc2e9bddbc03468d2be84721bbd999494ba67679db522ff6daf65dda7ae429eb7ae4298e5ab8618aeab364481ab06141ea7a3c73da7381604a3ec2bfda2d7bce3a08f81ea9df943d29d78f2da976a28b3963332e994487f0a929bb01892745fd4926c8cfc913e41ec8f670b5c8ea36dae8cc734f88943e026877b0b418585048d847a91b983960c2d81cf9b027d5aadcc7d2dae4a7a0b52e376fc4f597490a9937476f16971813e5a70080eb3
  | 5, 0, 2 => 0xfe73f207fe6fdf46fafce264fa26ca06f9baf987f85e73d1f6f3b1a5f69802a6f656f1b5f61544ccf410b416f3bc1d77f18b5626f06f35cdee5c8fefec5e7a3dec0370b0eb05b1d2eaa7adaaea843c4bea66d964e98cecc8e7819c75e763da39e7574441e731d678
  | 6, 0, 0 => 0x3c3d264b3b599c6235ebdb1f33667d2f3341a17b32e893f1325178ea3209f7793130c06d30e2d8933043864e3002755d2fabe2c92ef647ad2eecd1df2db5dc152d67a11f2d4818122b77c5032af813c62aa6d88b2808139726246a642453315223b27e0d233ec52a22e1edeb22ce04c7212d201d204719ad1e953ba91e9356e71df341991d0ebc0d1cdbd4301cc099d81bfd3ae51b6350521b484ae21b18b5591a8bdb2c1952442e1679325415c082ca13f4bb98135bb315133b24da131b89ff12458945121836660c3290570ac11f230a873cc60a31f3bc09e38cca08f17d23089ffb580748b88c0701ff7906ea489006852ed1061a9d680487eff802f67d7d
  | 6, 0, 1 => 0x87e201bb87ddf3b7871f06f2855895c7844d40218429f35f830bf16281f9c08281b5fac78115eaae80e72d51803d25857e80bc397a7cde497a6b6dfa787462de77dfd074777b015576a87b86759efe4e7585905b7397a84e715da92771124a5e70bc6fb66cf23d516cae810a69dabea869890612694c224b6916e99968cd889f67b5ed0d66230fa7648f811a6215025b61ed27e961479fd0600c1e205e2222885c687ea05c626dbb5be622085a6c670758cdaaf95796b52f53e6a46c5350ae7f51a41a345046869a502dcdb24d92f9744a2f218e498829894793a8cf45de13ff44f98e7344a71e35448cff97436a1d7f43331d483df470a03cbd77433c7be125
  | 6, 0, 2 => 0xb97b9e20b7ba73fbb79241e9b78bc250b71cd538b5960a8cb526ce84b51f9fbdb2732fcfb21e7b39b1058defb0416f6db0210863af65dda7aea76b96ae5a9738ae502b49adc1b5a0aaf6c3c8aa5b7656a9bfcdfea92ad9f5a7bb3d48a734d341a4cadd01a4c9dcf2a3ec2bfda2950c92a2949423a23008c3a1781452a150c0dba0402ca79e2ec57d9d7881689c418b9e9c0a52839bc2cea09af323789a144bcf99bc2dae987eb3f598072cce976a28b39722a742964b175a955c3617949063219448a6619200431f91a2a4cf8fcfa1958dd99ae18d34cd578d26eea68b3ec6a38acf676e8a88ea6e8a5c6e5e89ecf73a89a464e2892b0cd58851203988038c7e
  | 6, 0, 3 => 0xf5553c20f526de13f351bd23f14104b0f00a0ee6efa19a37ef74ba11ed4705c3ed1c3c47ec86e0dbea91abdce98666cbe8b754d0e864b02be7502c09e60c1539e4b197c6e49b4503e31e49d0e22db8d3e179eab3e1731b03e1038400e0f02fa4e0e399acdff7b4f8df10a409df07a79eddd0b1d4dd6ce82adba676ffdb2df87dda74ca88da3b0592d67658f0d4fb5e14d43c27c9d37f63fbd2b039bfd115ac5bd1113d14cfdeb691ceaab60ccdf402b2cd6d5ff7cc1810a4cb338b18c96d19edc956324ac8f81690c7754bf9c7602b96c672b8a0c59eeef3c47575e1c3f524e9c36b6d7dc2be2f1fbe261561be2142d3bd418fd5bd0224b1bb7b1eaabb306252
  | 6, 0, 4 => 0xffeb1552ff900bc5fc954183fc654a6afbd0c757f9dfec7af9ca762cf745183cf7171c35f6f3b1a5
  | 7, 0, 0 => 0xf37c9e23f2ea7586f14104b0e9966451e2a0d0dfdf07a79ed115ac5bc6c61331c3f524e9c31ca3f0c011e1c9bf4e2246bd38f1b2bac16e56b7ba73fbb68e7a1cb51f9fbdb428ec75b2f75502b2627b4ab21fe686aaf6c3c8a9ee15ada6c5a37ca58cde349d7881689af323789a7bae4496c8d3028dd4fbcc8b4f9ddc844d4021804e6ddf6d7cb93558cdaaf95802c1395796b52f5282f16345de13ff44f98e7343331d4840d177d8402cf1653f0460183e3373a030e2d8932eecd1df26e9d1fd244efdbf2262d878213f52f7207a2e380b50bdc7
  | 8, 0, 0 => 0x58cdaaf9
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a800a800a800a800a800a800a800a000a000a000a000a000a000a000a000880088008800880088008800880088005f005f005f005f005f005f005f005f005500550055005500550055005500550055005500550055000000000000000000500050005000500050005000500050003f003f003f003f003f003f003f003f003300330033003300ff00ff00ff00ff0033003300330033003300330033003300300030003000300030003000300030000f00ff000f00ff000f00ff000f00ff000f000f00ff00ff000f000f00ff00ff000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000f0000000f0000000f0000000f00000003300ff00ff000000ff00ff00ff0000003300000033000000ff000000ff0000000000ff00ff00ff00ff00ff00ff0000000000ff00ff000000ff00ff00ff0000000000ff00ff0000000000ff00ff0000000000f000f00000000000f000f0000000000000000000ff00ff00ff00ff000000000000000000ff00ff00000000000000000000000000f000f000f000f0000000000000000000cc00cc00cc00cc000000000000000000550055005500550000000000000000000000ff000000ff
  | 0, 1 => 0xee00ee00ee00ee000000000000000000ee00ee00aa00aa00aa00aa00aa00aa00ee00ee0000000000ee00ee0000000000ee000000ee000000ee000000ee000000e000e000e000e000e000e000e000e000cf00cf00cf00cf00cf00cf00cf00cf00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc008800cc008800cc00cc00cc00cc00cc000000cc000000cc00cc00cc00cc00c000c000c000c000cc00cc00cc00cc008800880088008800cc00cc00cc00cc000000000000000000cc00cc00c000c000cc00cc00c000c000cc00cc0088008800cc00cc0088008800cc00cc0000000000cc00cc0000000000cc00cc00000000000000000000000000cc00c000cc00c000cc00c000cc00c000cc000000cc000000cc000000cc000000c800c800c800c800c800c800c800c800c000c000c000c000c000c000c000c000c000c000c000c0000000000000000000af00af00af00af00af00af00af00af00aa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a000a000a000a000aa00aa00aa00aa000000000000000000aa00aa00a000a000aa00aa00a000a000aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa0000000000aa00a000aa00a000aa00a000aa00a000aa008800aa008800aa008800aa008800aa000000aa000000aa000000aa0000
  | 0, 2 => 0xff000000aa000000ff000000aa000000ff00000000000000ff00000000000000fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc000000000000000000fc00fc0000000000fc00fc0000000000fc00cc00fc00cc00f0000000f0000000fc00cc0000000000f000000000000000fc000000fc000000fc000000fc000000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00aa00aa00aa00aa00fa00fa00fa00fa000000000000000000fa00fa0000000000fa00fa0000000000fa000000fa000000fa000000fa000000f000f000f000f000f000f000f000f000f000f000f000f000f000a000f000a000f000f000f000f000f0000000f0000000f000f000f000f000a000a000a000a000f000f000f000f0000000000000000000f000f000c000c000f000f000c000c000f000f000a000a000f000f000a000a000f000f00080008000f000f00080008000f000f00000000000f000f00000000000f000f00000000000f000000000000000f000f000000000000000000000000000f000c000f000c000f000c000f000c000f000c000f000c000f0008000f0008000f000c000f000c000f0000000f0000000f000c00000000000f000000000000000f0000000f0000000f0000000f0000000f000000000000000f000000000000000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00aa00aa00aa00aa
  | 0, 3 => 0xff00ff0000000000f000000000000000ff00ff0000000000aa00aa0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff000000ff000000ff00f000ff00f0000000000000000000ff00f00000000000ff00f00000000000ff00f00000000000ff00000000000000ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff008800ff008800ff00cc00ff00cc00ff000000ff000000ff00cc00ff00cc000000000000000000ff00cc00ff000000ff000000ff000000ff00cc00cc00cc00ff00000000000000ff00cc0000000000ff00cc0000000000ff00cc0000000000ff00880000000000ff00cc0000000000ff00000000000000ff00c000ff00c000ff000000ff000000ff00c00000000000ff00000000000000ff00aa00ff00aa00ff00aa00ff00aa00ff008800ff008800ff008800ff008800ff005500ff005500ff000000ff000000ff00550000000000ff00000000000000ff000f00ff000f00ff000f00ff000f00ff000000ff00ff00ff000000ff00ff00ff000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff000000ff000000ff00000000000000ff000000ff000000f0000000f0000000ff000000ff0000000000000000000000ff000000f0000000ff000000f0000000ff000000cc000000ff000000cc0000
  | 0, 4 => 0xff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00000000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00aa00aa0000000000ff00ff00ff00ff00aa000000aa000000ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff003300330033003300ff00ff00ff00ff000f000f000f000f00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ff00ff00ff0000000000000000000000ff00ff00f000f000ff00ff00f000f000ff00ff00f000f0000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00ff00ff00aa00aa000000000000000000ff00ff0088008800ff00ff0088008800ff00ff000f000f00ff00ff000f000f00ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00aa0000000000ff00ff0000000000ff00000000000000ff00ff0000000000f000f000000000
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6e9eed3dfdba7bb4f7f2296e42d7e45844b080916112c202458402000916112c2013020244204c081f7ffd3020244204c080910800f0782b070016e0017c00007dfff00000000000f5f82b5f03c1e0ac1c0f078200003c100ac000f0782b070016e02d7c000000b070016ff7ffc005b80b5f0016e0017c005b8005f00001f7ffc00007dfa000001f7ffc000059bdf0000124200000000b07
  | 0, 1 => 0xffffe08003ffffb6f7fffe91ffe83f0f87d4f8fffffffffecfdfdbbdfb3f7f6ef7ecfdfdbbdfb3f7f6c362cfdfdbbdfb3f7e4ad7ecfdf82000b3f7f6ef7ecfdfdbbdfb3e116ee02cf8402000b3f7f6ef7ec0d8590d8b3f7f6ef7ecfdfdbbdfb3f7e08001ba7bb4f7f6e9eff7ffdba7bb4f7f6e9eed3dfdba7b800006e9eed3dfdba7bb4f7f6e880d3c81ba7bb4f7f6e9eed3dfdb07834478
  | 0, 2 => 0xfc3e1f53e3f0a07d4a0ffffffffffffff82000ffe91ffe83ffffff4f8ffe91fd283f0f87d4f8ffffffffffffffb6f7fffffe08003ffa47ffa0fc3e1f53e3fffffffffffffffffffffffff4f8ffffedbdffffff82000fffffffffffffffffffffffffffffffa47ffa0ffe91fd283ffa402000fffffffffffffffffffffffffd3e3ffa47f4a0fc3e1f53e3f0a07d4a0ffffffffffffffb6f7f
  | 0, 3 => 0xffe91fd283ffa436f20ffe9008003fffffffffffffffd3e3ffff82000ffe91ffe83ffa47f4a0fffffffffffffffffffffffffd3e3ffff82000ffff1fd3e3ffffff4a0ffe91ffe83ffa47ffa0ffe91fd283ffffff4f8ffe91fd283fafbfdffffebeff7ffff5fc7f4f8fd691fd283f0f87d4f8fc3eff53fff0f87dffffc3e1f53e3f0f87d4a0fc3e1f53e3f0f800000fc3e1f53e3f0f87d4f8
  | 0, 4 => 0xffffffffffffffff4f8ffffffd283fffffffffffffffd3e3ffffdbbdffffff6c363ffffb6f7fffffedbc83ffffb6478ffffedbdffffff92b5fffffe99083ffff82000ffffe0817fffff82000ffff1fffe3fffc7f4f8ffff008003fffffffffffffe08003fffffffffffffe08003fffffffffffffedbdffffff82000ffffffffffffa47ffa0ffe91ffe83ffa47ffa0ffe91fd283ffa47ffa0
  | 0, 5 => 0x3fffffffa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x268e641cec1831006322082240427e7ceff9cdd1719ae31345c600000c13198e313ff39fc73bcf0c5fffff3c3164632c70c5818c8ff0f9ff0f38ffe707fce308fffff38c22704241fff83fff07c1e0fc1c1f078000007c000fc001c0703e06073fe0fffc1c0103f07003ffffffc00ff83fff003fe003fc00f7000f600001ffffc00007ff00000018fbd800001b9cd00001ae310000003f07
  | 0, 1 => 0x3effe00000fb399473b3ec007fc00e0f81c0f8063dc0fbd8e3ce9f9cd30f3a6e734c3ce981c930f3a60320c3ce838c430f3a40424c3ce8000030f186e710c3089b90930c006e400c30000000303386e330c0c8180c820b3a4e73400c6038c40031800000fb399c73b2e8e7ffffcba399473b2e8e6018c8ba39800002e8c451cc8ba08947092e80051c00b8391463a288e2504e4a03814038
  | 0, 2 => 0xf80e1f00e3e0007c000f7fffeffffdfff80000f7c01efc03c3fee00f0f0c0180003c0f8780f8efbffdffffbeff9473befbfe00003be0077f00e83e1d03e31cf763ef6c73dd81bcb1cf7600f0c73dc018cb1cf700000c73198fb131c3163e32c70018f8031c0063e00c7001800031c0000000c03d98e3d300f6600f0c03d9803c3000060000c03c1803c30000600003effe7fffcfbff9473b
  | 0, 3 => 0xffc0180003ff0014700ffc0000003fcff7fefeff3fdf03e3fcff00000ff001ff803fc007c000f8ffbfe7f7e3fefc1f9f8ffbf03e3e3fe80000f8fe1f03e3e3cefc000f8c01fe403e3007c100f8c01f0003e0fe7c0f8f8001f0003faf9fc7fbf8be3f07e7e5fe7c0f8f9401f0003e3f8fc1f9f83fff03ffe0f87fffff83e1f03e3e0f87c000f83e1803c3e0f800000f83c1f03c3e0c87c0c8
  | 0, 4 => 0xffffff1feffffffc0f8ffffff0003ffffe3ef6fffff803c3ffff9b9cdffffe60323ffff9473bffffe51c03ffff94038ffffe018cbffff90109fffff918cbffff9c109ffffe003ffffff80000fffe1fffe3fff87c0f8fffe000003fff77fff6fffdc00003ffcefffcdfff3a00003ff39fff3bffce651cefff3980000ffc23ffc27ff08fff09ffc01ffc03ff007c700ffc01f0003ff0063e00
  | 0, 5 => 0x3fffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x28592c32c6d1e3391e4436f1e2c3282c443
  | 4, 0, 0 => 0x283952444286f522c48328394642852396d452391b69483283747452283970452393e5e45228396f4831e2c75428437f2c4282c4a6e439651e49428813947428396f11439421e484
  | 4, 0, 1 => 0x1e2c5e7d428422c4845239286948339451e41e394a75452396f1b428812c434396f521e4832c1e6e428522c6d483282c45452813921428422c7d4282c4a75452286f16483282c5a4
  | 4, 0, 2 => 0x5228390b428652c49483523721465811e2c4283952594
  | 5, 0, 0 => 0x39521e5e7d500392852424850052286581165009083651f2c500523928865e5005228165e7d50052398128205009065282c4a50065282c4a7d500908328142c50090390f1e4a500906539284b50083652c1e95500286581522c500835265283850052288139775
  | 5, 0, 1 => 0x9065391e4a50065391e4a7d500522839305e5009065071e2c5003928655249500522839656f50052391b5e7d5009065285b2c5009083653b1d500396581521e50083282c2b43500392865527f5005239652882500391e4a659e50065391e4a98500906528184a5
  | 5, 0, 2 => 0x90282c4a5e5008365284f2c50090282c434a50083282c439e500832c4328985008328522c75500835239219e50083522837775008339284f4350065284a482c500005228396f400522839756f5005239285e8e50065282c344a500523965811b500522839836f5
  | 5, 0, 3 => 0x90830f1e2c50083521e39755008352391b6a500906539254a5006528052c4a5009065522431500392852437f50065282c4a4e50052395e288750065394a481e50083522816755009083282c43500282c43837d500651e39344a50083652c2b1e59083655239286
  | 5, 0, 4 => 0x65391e4a4e50083282c34435009065391c4a500523928810f500392865811150090651e2c4a500831e2c659e50083651e2c98500833965285150083521b39755003928115e7d50090391e4a5e500832852396e50090391e434a500908328184350052283983725
  | 5, 0, 5 => 0x906528132c500908365181e500902883422c5005239285e7d5009083282f43500908328582c50065394a1e955009065161e4a5009083651e2c500651e2c837d50090284a422c5009065284d31500908328472e50090651b2c4a5006539051e4a50052280739755
  | 5, 0, 6 => 0x906539131e50083281139755009065523d1d5008328522c6e500832865502c50083651e2c345008328052c435009065394c2350083282c434e50090394a421e500523928095e50052392865815005239288d5e500832839479e5005239286508500522890396f5
  | 5, 0, 7 => 0x90280f2c4a5002839524a7550083391e434e500901e2c835e5008352283976500523928107d50090831e2c43500835228390a500392852485e5009083652d1e500522839346f500522839719e5005239288162500906552322350065282c2b4a500832839525a5
  | 5, 0, 8 => 0x5239285e8150083651e2c4e5003928815243500655283393e5009083651c2c500906539541e500833965501e500832839524550083282c439b5009039284c5e5006539284f4a500906528334a50090831b2c43500523928647d500392852427d500835239286a5
  | 5, 0, 9 => 0x905228325e50039285265785005239287e5e50052288339735009028072c43500282c4a659e5008352283975500652c4a28985008365051e2c50028522c5e7d5
  | 6, 0, 0 => 0x9065392852846523928835e9d6009065282c4a5523928659e8168365521b39346906539835225683652805522c690836539522a690522816835e68365282c524e6908339280f116836552281693683392865527a690832816524369065282c834a69065523923886
  | 6, 0, 1 => 0x9039280f524a6835239280f9e69039286552796655228073934690653928114a683652890523668352390f2898683392811659e66552398328876836539112898683655239280169039521e835e69039288352616906539281e4a69083391e524365239285e907d6
  | 6, 0, 2 => 0x8365391e524e683653952285669083651e392c690523928836769065391e834a690836539521c6655239288304683392852439b69052391b835e69083651e522c6836552280516683523928650069083391b5243683652816524e6523928906581683652852392b6
  | 6, 0, 3 => 0x90836516521e68365391b524e690523928075e6903928075243683655239281a690836539283b6009065391e4a53928524a659e69083651b522c690835239280f66539524a2898683653905521e65239280f837d69052395e28886908365392811665392811837d6
  | 6, 0, 4 => 0x9083282c654366552288339896655239280507665392807524e690836552161b68365523926986908352653921690653928524a683523928659e6653928524a7d6908339285214690652807522c6836552392898683655239051b6836539521e95683652852395c6
  | 6, 0, 5 => 0x8352286539996835228903975690655228318a690652852395b652392883658d6009083282c4358365392811926836552392894690655228071668352280f3934683655239284068365281139346908365523928665523928837d690836552391f665392883528b6
  | 6, 0, 6 => 0x653928524a48690655239071b6836552392829690833928437c6908365521d41690392811835e665283934524a69083392811436836528522c2b683523965289668365399052276836539522855690653907521e683523928629e690836528521566552392883096
  | 6, 0, 7 => 0x90835239206c65239835e2898683392852439e68339524328986836552283934683522865393769083280f522c66552392807916906539284a8c690836528112c6835228653974683653928520368352392865666908352282e776836539284e9c6908365281e2c6
  | 6, 0, 8 => 0x523928655e7d6908365391e576835228393475683523928050f683653928051168339280f524e6905239285e8f683653928114e66539288352486903928524a5e683655228349a68365392852926523928835e9e683653928524f6906528835233690392843524a6
  | 6, 0, 9 => 0x906528392c4a690653983284c690523928835e65239285e837d6908352280f16683655228399369083392852436908365281116639285243837d665523983289769065282c524a6009083651e2c58328522c659e683522839779e68365522c289869083653952196
  | 6, 0, 10 => 0x833928905263683523965289f690836528522c690523928830d66528522c837d69083390f521e6523928658381690836539111e665392805524a690836528113a6005239285e7d583523928209e690833965522266539284a524e690833928520c68365522839026
  | 6, 0, 11 => 0x836552391b1a6836552392805690833928116869065528339246908352390f1b6836552283935690836539111b683653928524e69083286539476906552832832690652816524a6653928905280683522816659e6005239286581565523928837e68365521628986
  | 6, 0, 12 => 0x90523928070f652283934835e690835239283c690653928071168328393452436655239832886683653952289569083655228166905239280767665522816837d69065391e524a6835239280f0e68339521e659e6655239287da06836539521e9869083652852186
  | 6, 0, 13 => 0x90522865397169083285239586836528522c346905239288310690655239283d683655239283f6908339522853690836539521e690522883396066539521e837d690836528523a6903928524a42652392883659d69065391b524a68352391b659e6836552391b986
  | 6, 0, 14 => 0x9065392852136655228833930690522839315e683392865529b690835239286b6908339285268690652883394d65239289083646903928528342690523983285f690836539112a690836552391b66552391b837d652392807659e6655239072898683392852657b6
  | 6, 0, 15 => 0x908328392c43683655228391769065523928856906552392807665523928077d69028522c835e6836552281634652392883658e69083282c5243690832865522f690836552282d66552392883916908365282c5d69065392811846835228396575683523928650e6
  | 6, 1, 0 => 0x906539522854683392865525068365521e3934652392805835e6836539285212683392805524363928524e835e683392843524e690653928520660083522839755
  | 7, 0, 0 => 0x9065523983282370090653928524a60083523928659e60083655239289869052392883658f78365523990282679083652852392c79065392883524a70090835239280f60090836539281168365523928900578365392890524e79083652852395d79083523928650f79065392883528c79083523965286c7
  | 7, 0, 1 => 0x90836528522c68365392890529c79083523965282079083653952285770090523928835e60090833928524369083522865397779065522883393179052392883655e79083392865524370083655228393469083655239284178352392890656270090836552392869083655228391670065523928837d6
  | 7, 0, 2 => 0x90836552391b60090836539521e66552392890837d70090836552281669083655239281d79083655239281b79083392865527c79083522865392e7908365392852117008365523928056655239289083a070083653928524e68352392890659e79065522883398a78365523990289879083653952281e7
  | 7, 0, 3 => 0x8365522890393478365522890399a7009065523928076906552392883077906552398328887
  | 8, 0, 0 => 0x9083655239286
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 52
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 38 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 38 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 161 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 161 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 33 128 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 161 → wireDOK i = true := (range_split wireD_ok_all_0 (range_split wireD_ok_all_64 wireD_ok_all_128))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 161 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 161 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f3v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f3v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f3v0 == dom_f3v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f3v0 goalM u ys) : RunD dom_f3v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f3v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
theorem z5_144 : ∀ i, 144 ≤ i → i < 154 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 144 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 154 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
theorem z6_256 : ∀ i, 256 ≤ i → i < 266 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 256 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 266 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
theorem z7_48 : ∀ i, 48 ≤ i → i < 53 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 48 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 53 → Z 7 i = true := (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_f3v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f3v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f3v0 roots_f3v0 goal_f3v0 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f3v0 goal_f3v0 := by
    have h0 : isConstB dom_f3v0 goal_f3v0 = false := by decide +kernel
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
end S_f3v0

theorem low_f3v0 : Lower dom_f3v0 roots_f3v0 goal_f3v0 9 := S_f3v0.noCircuit

def dom_f4v0 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_f4v0 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f4v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f4v0
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (75, 11), (15, 13), (15, 14), (39, 35), (39, 37), (39, 38), (102, 38), (106, 42), (47, 43), (107, 43), (47, 45), (47, 46), (110, 46), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (75, 74), (106, 74), (79, 77), (79, 78), (110, 78), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (106, 104), (107, 105), (110, 108), (111, 109)]
def r1sG : List Nat := [7, 7, 7, 15, 75, 15, 15, 39, 39, 39, 102, 106, 47, 107, 47, 47, 110, 71, 75, 71, 71, 102, 75, 75, 106, 79, 79, 110, 102, 106, 103, 107, 102, 103, 106, 107, 110, 111]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 14, 35, 37, 38, 38, 42, 43, 43, 45, 46, 46, 67, 67, 69, 70, 70, 73, 74, 74, 77, 78, 78, 98, 98, 99, 99, 100, 101, 104, 105, 108, 109]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f4v0.map (· &&& dom_f4v0)
def goalM : Nat := goal_f4v0 &&& dom_f4v0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1aacac27
  | 6, 0, 0 => 0x1aacac27
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffcb043ff921ff80f2bf17e1e335e3bd7effffffffffeac6def3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff80003ff001ff80f03f07e1e330e39c76603f6defb76ac24e71bb
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28406080806
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 38 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 38 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 6 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f4v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f4v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f4v0 == dom_f4v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f4v0 goalM u ys) : RunD dom_f4v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f4v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f4v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f4v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f4v0 roots_f4v0 goal_f4v0 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f4v0 goal_f4v0 := by
    have h0 : isConstB dom_f4v0 goal_f4v0 = false := by decide +kernel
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
end S_f4v0

theorem low_f4v0 : Lower dom_f4v0 roots_f4v0 goal_f4v0 7 := S_f4v0.noCircuit

def dom_f4v1 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_f4v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f4v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

namespace S_f4v1
def pairsG : List (Nat × Nat) := [(25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (117, 85), (87, 86), (118, 86), (89, 88), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [25, 23, 27, 23, 29, 53, 23, 54, 25, 27, 58, 29, 31, 62, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 89, 87, 91, 87, 93, 117, 87, 118, 89, 91, 122, 93, 95, 126, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [17, 19, 19, 21, 21, 21, 22, 22, 24, 26, 26, 28, 30, 30, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 81, 83, 83, 85, 85, 85, 86, 86, 88, 90, 90, 92, 94, 94, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f4v1.map (· &&& dom_f4v1)
def goalM : Nat := goal_f4v1 &&& dom_f4v1
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x98713691
  | 5, 0, 0 => 0xdd793b70cb87d66c987136917d375cc17a3225c43116aa302e15ddf4
  | 6, 0, 0 => 0x98713691
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff000000000000fff00000fff00000fff00000fff00000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa000055550000555500005555000055550000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ff000000ff000000ff000000ff000000000000ffff000000000000ffff0000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9283ffe4a0ffffffffffffff2afc57cabf15cd5e3eb3578faabcdb3aaf36ce5736dfd5cdb7fa8c9202a3248054324c550c93132a1c14ca87050d503a83540ea0006d7c001b5f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0003ffc000fc0ffe3f03ff8f00fc03c03f00cc0e3e33038f803cdb180f36c603300fc0cc03ffccff03f33fc0fc324e7f0c93933f1c1ccfc7070ff03fc3fc0ff000fffc003fff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa101c3055
  | 5, 0, 0 => 0x283860a0544070c14028a101c3055141828812a284070c1145080e141a8a10182825
  | 6, 0, 0 => 0xa101c3055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 52 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 52 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 11 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f4v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f4v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f4v1 == dom_f4v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f4v1 goalM u ys) : RunD dom_f4v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f4v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f4v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f4v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f4v1 roots_f4v1 goal_f4v1 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f4v1 goal_f4v1 := by
    have h0 : isConstB dom_f4v1 goal_f4v1 = false := by decide +kernel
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
end S_f4v1

theorem low_f4v1 : Lower dom_f4v1 roots_f4v1 goal_f4v1 7 := S_f4v1.noCircuit

def dom_f5v0 : Nat := 0xffffffff00000000ffffffff
def goal_f5v0 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f5v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_f5v0
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (23, 22), (25, 24), (27, 26), (29, 28), (31, 30), (71, 67), (75, 67), (71, 69), (71, 70), (75, 73), (89, 73), (75, 74), (79, 77), (93, 77), (79, 78), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (87, 86), (89, 88), (91, 90), (93, 92), (95, 94)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 75, 15, 29, 15, 25, 23, 27, 23, 29, 23, 25, 27, 29, 31, 71, 75, 71, 71, 75, 89, 75, 79, 93, 79, 89, 87, 91, 87, 93, 87, 89, 91, 93, 95]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 22, 24, 26, 28, 30, 67, 67, 69, 70, 73, 73, 74, 77, 77, 78, 81, 83, 83, 85, 85, 86, 88, 90, 92, 94]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f5v0.map (· &&& dom_f5v0)
def goalM : Nat := goal_f5v0 &&& dom_f5v0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x78e29855
  | 6, 0, 0 => 0x78e29855
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00040ffd20ffd28f57f2f57f8ceb8dceb97abadfabaf7ffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00000ffc00ffc00f03f0f03f8ce38cce386a9a4ba9a7507db707dfb
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28406080806
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 40 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 40 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 6 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f5v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f5v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f5v0 == dom_f5v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f5v0 goalM u ys) : RunD dom_f5v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f5v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f5v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f5v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f5v0 roots_f5v0 goal_f5v0 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f5v0 goal_f5v0 := by
    have h0 : isConstB dom_f5v0 goal_f5v0 = false := by decide +kernel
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
end S_f5v0

theorem low_f5v0 : Lower dom_f5v0 roots_f5v0 goal_f5v0 7 := S_f5v0.noCircuit

def dom_f5v1 : Nat := 0xffffffff00000000ffffffff00000000
def goal_f5v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f5v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_f5v1
def pairsG : List (Nat × Nat) := [(39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (57, 41), (58, 42), (106, 42), (47, 43), (59, 43), (107, 43), (47, 45), (61, 45), (47, 46), (62, 46), (110, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (121, 105), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [39, 39, 53, 39, 54, 102, 57, 58, 106, 47, 59, 107, 47, 61, 47, 62, 110, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 102, 106, 103, 107, 102, 103, 117, 106, 107, 121, 110, 111, 125, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [35, 37, 37, 38, 38, 38, 41, 42, 42, 43, 43, 43, 45, 45, 46, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 98, 98, 99, 99, 100, 101, 101, 104, 105, 105, 108, 109, 109, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f5v1.map (· &&& dom_f5v1)
def goalM : Nat := goal_f5v1 &&& dom_f5v1
def NN : Nat → Nat
  | 4 => 3
  | 5 => 21
  | 6 => 116
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc10c093890221406545a9ee6
  | 5, 0, 0 => 0xea777ce8d9324af8d7a19db6cf771bf3ce0e0724c6284701bab72acfaef745b19e9c353d98ae698495c544908adfaaf3501428324426142c4056e9d13c5d348d36a72f7436924d2b2ded0161209942630e06d850
  | 6, 0, 0 => 0x906709378fcd079e8d952c488bd989a68acac8aa8958a9e288fc9afc873f5e3c839c46237cbb6c797b9467a879e3b22c73df07c2707f1c2b6e8ccbce6cfa49786b919e3f6a2f4d6569c242d16588c4be6427d13160c1ddca5fec84315c7bf61d5a05047059af004658aa0cbc5712236d56ff4b1152e5dee950554a1350472c164fff45e94d3ce688404207883f5108ec3e9b161e3dfe299f383c1b6736a72f7436924d2b34090de92d022ed62c90e00f2c33def42ba3e1322aea2d3e2577059a2521017024828bfb23da1c1222e5b2a1229feb301dff9ad91a4be0371998863e18f030d31563c30f11415b8c0cc119390bb408b20ae270e10425978703cf935d
  | 6, 0, 1 => 0xff7ea445fcc502aafc1e9ee6fb12b5ccf9b064f2f95bbc38f5608555f46541bef41254fcf37fdab9efac01dbeda73898eba32916ea629a9fe6933afae1bb2ac5dfd661a0df805d76dac54aecd6174e82d5f4ecedd08a6e91cfc31f15ce5df471cda6acb3cbf4701acaa03edec9ff26a3c94d6281c8856ac4c61364b8c158522ebf845626be67c8e4b5977840b44640b3ab4a9eeca670e2f3a48dc592a437c1689b35203f9a4cd6549a09ac79997cc1fb97a66858978c6d959693ab9495b0624795777c589405af4492d9d32290ef1899
  | 7, 0, 0 => 0xf9756ac4f706c734f4abe9e7ea629a9fe45eebaae1c7b3dcd2ada230cd91ca6ac9fac007c61364b8ba74a072b648f976b3b7c718b10cd980b08f2fb1ac0f804ca5577523a2ca2f1f8acac8aa7c9abd0a77c4ad9372fc60976e18d5af6a2f4d656546a5d6647d624763abc7ff5712236d55529a4853d16d6150554a134fff45e94976b306420722b64042078836924d2b2ee7accc22945cfb202476e41ae073761467de181159fc4910587c110eed89270e9d490d0bb408b2
  | 8, 0, 0 => 0x36924d2b
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee000000000000eeee000000000000ee00ee0000000000ee00ee0000000000e0e0e0e000000000e0e0e0e000000000cccccccc00000000cccccccc00000000cccccccc00000000cccc000000000000cccccccc000000000000000000000000cccc000000000000cccc000000000000ccc0ccc000000000ccc0ccc000000000cc00cc0000000000cc00cc0000000000c0c0c0c000000000c0c0c0c000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaa0a000000000aaaaa0a000000000aaaa888800000000aaaa888800000000aaaa000000000000aaaa000000000000aaa0aaa000000000aaa0aaa000000000aa00aa0000000000aa00aa0000000000a0a0a0a000000000a0a0a0a00000000088888888000000008888888800000000555555550000000055555555000000003333333300000000ffffffff00000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f000000000f000f00000000000f000f000000000000ff00ff0000000000ff00ff00000000000f000f00000000000f000f000000000000ffff000000000000ffff000000000000ffff00000000000000000000000000003333000000000000ffff000000000000000000000000ffffffff000000000000000000000000cccccccc0000000000000000000000000000ffff00000000
  | 0, 1 => 0xfff0fff000000000f0f0f0f000000000fff0fff0000000000000000000000000fff0ff0000000000fff0ff0000000000fff0fcf000000000fff0f0f000000000fff0f0f000000000fff0f0f000000000fff0ccc000000000fff0000000000000fff0000000000000fff0000000000000ffccffcc00000000ffccffcc00000000ffccffcc000000000000000000000000ffc0ffc000000000ffc0ffc000000000ffaaffaa00000000ffaaffaa00000000ffa0ffa000000000ffa0ffa000000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00000000000000ff00ff00000000000000000000000000ff00cc0000000000ff00cc0000000000ff00cc0000000000ff00000000000000ff00000000000000ff00000000000000fcfcfcfc00000000fcfcfcfc00000000fcfcfcfc000000000000000000000000fafafafa00000000fafafafa00000000f0fff0ff00000000f0fff0ff00000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0c0c000000000f0f0c0c000000000f0f0000000000000f0f0000000000000f000f00000000000f000f00000000000eeeeeeee00000000eeeeeeee00000000eeeeeeee00000000aaaaaaaa00000000eeeeeeee000000000000000000000000eeeecccc00000000eeeecccc00000000eeeeaaaa00000000eeeeaaaa00000000
  | 0, 2 => 0xffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000ff00000000000000ffffffff00000000f0f0f0f000000000ffffffff00000000f0f0000000000000ffffffff00000000cccccccc00000000ffffffff00000000cccc000000000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000a0a0a0a000000000ffffffff000000003333333300000000ffffffff000000000000000000000000ffffff0000000000ffffff0000000000fffff0f000000000fffff0f000000000ffffcccc00000000ffffcccc00000000ffffcccc00000000ffff000000000000ffffcccc000000000000000000000000ffffaaaa00000000ffffaaaa00000000ffff000000000000ffffffff00000000ffff000000000000ffff000000000000ffff0000000000000000000000000000fff0fff000000000fff0fff000000000fff0fff000000000fff0f0f000000000fff0fff000000000fff0000000000000fff0fff000000000ff00ff0000000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9207ffa9353cabf15e55ffc0cd5e3ae6afc8feaf1b7f579dfbbabc6dfd5e636c2af1b7e0010920abc00055e21242af1b7f579dfbba286c551477e0225186b129d23b573db62b99f93d5cf6d80000800573d322b99d93d5cf6d8ae67e4f5739202b9891115cf6d8ae67e4f522d842911f9011470c88a2720f0304960181782ea3092751981b05439207ffbdb7d50e480a86204432a1c519503700ca87146540dc00d503a86a800fc00000000000000006df80056cac001b7e00109200000000001482c000001ffef6df00000055e35a6c000000000520b
  | 0, 1 => 0xffffffe6afecfffffffe0010920ffffe57fffff53fffffffffffffffff3affffdbfffffffffffadf4fff9207ffa9353efbf7ff7dfffbfbefdf80042483efbf7ff7dfffbf7bff77bdfff3fdeffddef7ffcff2afc57957ff03cabf15e55adc0f2afc500042403cabf15e55ffc0f2afc57956b703caa401e54a4c0efdefff7effeffbf7bfe0010920df7fbeefbff9ff3578eb9abf23fcd5e3ae6afc8ff3578ea0010020cd5e3ae6afc8ff3560819aaa014c00e006007c803fffffffffffffffffffab9dfdbffffffe0010920fffffffffffffffff6d9ffefedf
  | 0, 2 => 0x3fffffffffadf4fffffff957ff83ffffffe55ade0ffffffe6afecffffffff9aba934ffffffd5e77eefffffff5798db0ffffffab9dfdbffffffeae72d64ffffffa28decbffffffea872964ffffff80042483ffff95fffffd4ffff3affffdbffffffffffffffffffffffffeb7d3fffffe0010920fffdb67ffbfb7fffe481ffef6dffff9207ffa9353ffe4800000000ffffffffffffffffffffffffffffffffffffeb7d3ffffffe55ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f00001f80000003600001ffc0000c300007c0f80f001e079cfb903c00781e000000f001e000000003c00001e00000000000001cfb800000000073e00000000001c038033db60198f91c0cf6d80000000033c300198c0180cc0180660e01033000019800000036c00003e46000d800000f9000030c0000300603000601803807f30927f99c1b8fc3ff87ffffffff0ffe1f86304633f1c799f83f04c007006000fc00ff03f87f800fc0fc01e07e0001000fff8007fffc003ffe0000000000ff80007fffc000001fffffff00000001e73ee4000000001ffff
  | 0, 1 => 0xfc0ff86607c0fbf03fe00000000fc0fc07e07ff03f038e1f81f03efc0e387e07c0fbf00001f800000fc00007e000003cf3f1fe79fff9f3cfc780000003c03f01e01fff8f33ff6799fff1fc03fc1e01ffc6f00fc07807ff03c03f01e000000f00fc000000003c00001e01cf80f0000078000003c00001e000000cfce3fe7e7feff3f38fe0000000cf3fbe679ff9ff3ff8ff9fff03fcc0e386607c0fb3038e00000000cc0000660700e33000019800000c00e006007c0000ff6de07fffff03fdb78198f91c0ff6de000000003f00781ff3ee40ff6d807e3e47
  | 0, 2 => 0x3ffffffffe0000fffffff807ff03ffffffe000000ffffffe607c0fbffffff9800000ffffff81e73ee7fffffe0780000ffffff8198f91ffffffe0660000ffffff8000c01bfffffff863046ffffff80000003ffff01fffffc0fffe387fffc0fbffc01ffffcfb9fff007fff80003ffc01e0000000fffdb67ff8f91fffc001ffffffffff0007ff80003ffc0000000000fc0ff87e07fffbf03fe1f81f03efc0ff87e000003f03fe1e01ffc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2a724bc42a714ba466a4d924
  | 5, 0, 0 => 0xcca8939254033527095850070acd8b0940335254e03500a4a9c92bd403352711c9500a4a8739254033525454950070aa98b05401538a61c9501362a9206140335254e4959b159a93855801c2aa5cbe50114e15873d403352550d85
  | 5, 0, 1 => 0x335230e4950134e45270d40335254dca50070ac5b109404d2aa4c395
  | 6, 0, 0 => 0x9acd4950a29a69c2b154bd69acd4c52a85a2b35270a5169a70aa986e5a2b35230e1a69b14e150e25a6b352708c769a70ab352e5a69c2a154c369b14e1552a999a938548d869acd49c2a1599a938322d868acd49c0431a6c566a450c6
  | 6, 0, 1 => 0x9b159a92a29a6b35314e2069b14e15530d99a92a14e1a69b1549c0e3199a92a7255869b14e292ad180335254e4959b159a93855a6b32b14e2769a70ac566eda29c2b354c0666a4e150b61a6c52a70b4369acd49c2a7d99a938541056
  | 6, 0, 2 => 0x9b14e155221a2b35254e1a68acd495042999a9385428469b14e1552198e15530e2d869aa4e150a1da6a92b14e3068a70a82530da6c52a294c369b1599c1cad99a938562d8666a4ac5386da6b3391549368acd49c2a09a69c2b0e2cb6
  | 6, 0, 3 => 0x66a4e158a11a6c52acd49868accaa938b199a93914ad069b1549c2a1da6c552707b569b1599c2a75a6c538cd49068acd4951469a6c566a46a4666a4e158a01a6c5667048c68a54e1a530d99a92a2a2d868acd495380599a92a722c96
  | 6, 0, 4 => 0x5270a878b61a6c538552c368aa4e15041da6c5525438a69acce150a25a2b338a4acf666a4acd3925a6c52aa619869b14e151d0da6c52aa4e3669aa4e155d31a2b35334e2368acd49c2a89a6c56654b2d666a4ac53921a6c538a61906
  | 6, 0, 5 => 0x9acd4953329a6b35314e1269b14e15130da6b3385534b666a4a9c352599a93856258666a4ac53949a2a938558d768acd49c348da2b3385545569b1599c2a25a2b35254e4e69acd49c0a31a2a92a1ce1a65270acd8ac999a938562c66
  | 6, 0, 6 => 0x8acca893869a29c2aa61be69b154952ee1a29c2b0e6d569b14e0c530da6c55270a9e68a70ab352f9a2a92acce3765270ac56759a6c566a4e0c66670a898b61a2b35254d5368acce150425a6c5665448a68acd4951539949c2b16c326
  | 6, 0, 7 => 0x8acd495382d999c2b154d468a70acd66fda6c538544886
  | 7, 0, 0 => 0x1159a9385413009b159a92a29a6c56670aa912f359a938562857013629c2aa61b009b159a93855a6c55270ab30ef359a93914a9179b14e1566a52bc566a4e4d2a51e2b3525669ca6f362b338a4a8e79b1599c52555bcd8accaa938b5e6c552719956ae026b35270a856
  | 7, 0, 1 => 0x9aa4e158ace63cd8acd49c2a35e6c5665549c2cf1549c2b359b1701362a938543b4d8acd49c2a91e2b338566a950f359a93914ac778acce159aa6ab808acd4953869a2a938566b3aef362a938cca8f79b154956670bb8066a4e158b61a6b3525629c32f359a92b14e4a7
  | 7, 0, 2 => 0x26c566a4e1518f3549c2b159ae79acce158aa533809b159a93831a6c538559a986ecd49c2b362c479b154956671c3c566a4acd3869e6b338562a996e026c56670a89666a4e159b16c3cd8acd4953829e2b35270acd04f159a93934ad17
  | 8, 0, 0 => 0x26c566a4e156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 89 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 25 64 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 89 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_64)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f5v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f5v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f5v1 == dom_f5v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f5v1 goalM u ys) : RunD dom_f5v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f5v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 32 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_f5v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f5v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f5v1 roots_f5v1 goal_f5v1 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f5v1 goal_f5v1 := by
    have h0 : isConstB dom_f5v1 goal_f5v1 = false := by decide +kernel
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
end S_f5v1

theorem low_f5v1 : Lower dom_f5v1 roots_f5v1 goal_f5v1 9 := S_f5v1.noCircuit

def dom_f6v0 : Nat := 0xffffffffffffffff
def goal_f6v0 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f6v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f6v0
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (57, 41), (58, 42), (47, 43), (59, 43), (47, 45), (61, 45), (47, 46), (62, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 15, 29, 15, 25, 23, 27, 23, 29, 53, 23, 54, 25, 27, 58, 29, 31, 62, 39, 39, 53, 39, 54, 57, 58, 47, 59, 47, 61, 47, 62, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 21, 22, 22, 24, 26, 26, 28, 30, 30, 35, 37, 37, 38, 38, 41, 42, 43, 43, 45, 45, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f6v0.map (· &&& dom_f6v0)
def goalM : Nat := goal_f6v0 &&& dom_f6v0
def NN : Nat → Nat
  | 5 => 19
  | 6 => 99
  | 7 => 45
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xddb6f1b2d77d7672d11c3fa7bebd0a01a6baece78de548db896534c3875716c38653e7797c4b653665d816955e83f50649f117f6300084262dd3f4412c5152372bd2f234148534340b2c7a5e
  | 6, 0, 0 => 0x9ad2a149984c4a5a982c304990e9fde890ca1f068cd651368bd321ec8a83038c87e6a8a68355bd3c81ca9fa9807a81497f8c196c7f7751ff7e785f027b6754357894e17178059fd77302aed6714966846f62a62062d95cc261ebe6d460d9ab445e6fd1c654a2f05f5464705f4f93fc054cba66994b7389984b4ca2ce4976090b4825eaab4722bb6147148c3f42fbcc0040e29542409c80ee400e21f73eab25c13e8fc8473d1a391e3446f46931a5d7e73172a4923125151e2fe5750f2ee7d59e2bd2f2342a77363d24c87ade22732535212306d5201fd78b1b4072e01a34ea9c188d282f161755481527774f0eedfc0f0e3f4ebf089a2966088cc5440707f671
  | 6, 0, 1 => 0xfddac6dbf67c8bd5f46fdec5f1f806b6f191fbbbeeaaea61ebfc3042e9e63573e9677a08e7bf4c18e02a082cddc2beaaddbab085dcfcb0e5dbac9285daa9633bd77d7672d0dc2b55d0a0e0f8cf173a1dc9105fc1c1fbaf7dc0d5ba60bec79c60bdc46d16ba0790c5b9d4d13eb74bd6f6b3bbead3af69ff91ac1b876ba9ae17a3a0999bab9d25eef39bd5d093
  | 7, 0, 0 => 0xf9ef1938f36f4ddff28d7480f2432729ebfc3042e55ae525dcfcb0e5dbac9285daa9633bd67a694dd5ee8c59d0a0e0f8cf5e78a6cbd5475fca7854b8c72feddcc1dec014ba81a323b85956ebafbc4fefaceef6ceac5e6bc0a6d32bbda29434ce99126fad984c4a5a9064da008e59a8ce7f544f497e80be25714966846921aa2f68e32a2f5a4e6eef595f1f664eb4768c445014123e8107db3be3c7d52be064622bd2f23422885e6e20d7ffa51571c4470eedfc0f
  | 8, 0, 0 => 0x2bd2f234
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee00000000000000000000ee00ee00ee00ee000000000000000000e0e0e0e0e0e0e0e00000000000000000cccccccccccccccc0000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000cccccccc000000000000000000000000ccccc0c0ccccc0c00000000000000000cccc8888cccc88880000000000000000cccc0000cccc00000000000000000000ccc0ccc0ccc0ccc00000000000000000cc00cc00cc00cc000000000000000000c0c0c0c0c0c0c0c00000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa000000000000000000000000aaaaa0a0aaaaa0a00000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaa0aaa0aaa0aaa00000000000000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a000000000000000008888888888888888000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ffffff00ffffff000000000000000000ff00ff00ff00ff000000000000000000ff000000ff000000000000000000000000ffffffffffff00000000000000000000ffff0000ffff000000000000000000000000ffffffff000000000000000000000000ffff0000
  | 0, 1 => 0xffff0000000000000000000000000000fff0fff0fff0fff00000000000000000fff0fff0ff00ff000000000000000000fff0fff0000000000000000000000000fff0f0f0fff0f0f00000000000000000fff00000fff000000000000000000000fff00000ff0000000000000000000000ffccffccffccffcc0000000000000000ffc0ffc0ffc0ffc00000000000000000ffaaffaaffaaffaa0000000000000000ff00ffffff00ffff0000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff0000000000000000000000ff00ff00aa00aa000000000000000000ff00ff00000000000000000000000000ff00f000ff00f0000000000000000000ff00cc00ff00cc000000000000000000ff00aa00ff00aa000000000000000000ff000000ff0000000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfc000000000000000000000000fafafafafafafafa0000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0000000000000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f0f00000f0f000000000000000000000f000f000f000f0000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeee00000000
  | 0, 2 => 0xffffffffffff00000000000000000000ffffffffff00ff000000000000000000fffffffff0f0f0f00000000000000000ffffffffcccccccc0000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaa00aa000000000000000000ffffffff888888880000000000000000ffffffff0000ffff0000000000000000ffffffff000000000000000000000000ffffff00ffffff000000000000000000ffffff00000000000000000000000000fffff0f0fffff0f00000000000000000fffff0f0000000000000000000000000ffffccccffffcccc0000000000000000ffffcccc000000000000000000000000ffffaaaaffffaaaa0000000000000000ffffaaaa000000000000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff0000aaaa00000000000000000000ffff0000aa000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffaba7ffea8f2aff07e2bf8cd5f4ff1f5d7abcdeded9d77abcdede99557abcdeded9d77abcdedc90000abcdeded9d77abcdeded9d77abc8a86d9c20abcdeded9d77a28de06c0970894d4de195575737d7b6ffff5737d78040005737d7b6ffff5737d7b6ffff57329236fea85737d7b6ffff5227d0362bf8451747b0f5d70305c5a49d77a8c82849000054321212628832a0b00e0a280d554f81d5570d500f81d4070d500a01d400000545b6bfff00054580015700000036bfff00000036bea8
  | 0, 1 => 0xfffaba494000ffffffffffffffffffff6bf8ffffffc94000fffffffffffffffaba7ffea8fffaba7f6aa8fbeffdffbffffbeffdffbffff7bff7fefffff2aff5fe2bfff2aff07e2bf8f2aff07e2aa8f2aff07e2bf8f2aff0480000f2aff07e2bf8f2aff07e2bf8f2aff07e2bf8f2aab07e2aa8efdfeffdfdf7efdfefc94000df7fdff7ffffcd5f4ff1f5d7cd5f4fe1d557cd5f4ff1f5d7cd5f4fc14000cd5f4ff1f5d7cd5f4ff1f5d7cd5a0a71f480c00f407021d0ffffffffffffffffffc94000
  | 0, 2 => 0xfffffffffea8ffffffff6bf8fffffff9f5d7ffffffeddd77ffffffffffffffffffff6bf8ffffffeddd77ffffffc94157ffffffc94000fffffa7ffff8fffffa494000ffffffffffffffffffc94000ffffffffffffffffffc94000ffffffffffffffffffc94000fffaba7ffea8fffaba7f6aa8fffaba7ffea8fffaba7f6aa8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0006dfe00000ff06c01f8000f0f61f1c603cceced8d3503ccece1810403ccec800c3103ccec80000003cc0c6d8d0403c0c0ed8c3103c0006d8c00000cec6d8134000ce06c0130000c0c6181040333d3807efb0333d3800000033303007ec20330c0807e31033000007e000003d30070fa0003d00000f80003030070c20300c0800c31fccc2c7f8104fc33131272ca33f0f08e0e390fffff81ffff0ff00f81fe070ff00001fe00000fffffffff000fff8001ff0000007fffff0000007ffe00
  | 0, 1 => 0xfff000000000fc0fff7ff1fefc0fff7e01f8fc0fff000000fc0f0f7ff1c6fc00007ff000fc00007e0000f3cffcff8dfdf00ffc7f81fcf33ff3fe7ffbf00ffffe01fff00ff07e01f8f00ff07e0000f00ff00000f8f00ff0000000f00f007e01c0f00ce07e0130f003d07e00f8f000007e0000cfcfeffdfdf7cfcfef800000cf3fdff1ffffcc0f0f71f1c6cc0f0f618104cc0f0f0070c2cc0f0f000000cc0c0c71f104cc030371f0c2cc000071f000c00f007001c003ffffedffff03ffff800000
  | 0, 2 => 0xfffffffffe00fffffffe01f8fffffff1f1c6ffffffed8d35ffffff807efbffffff8000f8ffffff800c31ffffff8001ffffffff800000fffff07ffff8fffff0000000ffff0f7fffc6ffff0f000000fffcecffff35fffcec800000fff3d3fffefbfff3d3800000fff0007ffe00fff0007e0000fff000007e00fff000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10da12564d404c68a47965010da125065401c24b5dbf500709075afd402924216bf500a4e095afd404c68a4b8e500a4e1294b5402938481ad500a4e1284c540436848da6500a4e342501664368a4e1260131a293e29401c25314b95
  | 5, 0, 1 => 0x29384833f500a4e125afd402938499bf5
  | 6, 0, 0 => 0x990da293849a6345270745698a494338bda6293848105698d0e12041da6345248108686d149c2539a64324d1495686a4e12634da6345270109698a4e128619a629384a1ad6990da1226b1a64368705aa6527094c86cda1b452708d06
  | 6, 0, 1 => 0x86d0e12021da1b45248088668a4e128601a64368a4521686d092938ada19c24d14bc6687094353219a29390c944668a4e4c2505a1b45270089686d0e124d49a643384913e668a4e1204fda634250ce25698d0e432491a629384a1846
  | 6, 0, 2 => 0x98d0e124725a1b45270920652709436929a6345270902668a4e121cfda1b439309276987093452e9a1b42530e28668a4e12860d949c24b663f698a4e1204b5a1b45248cd16990da1c2475a629384a1b56990d49c2479a1a938480856
  | 6, 0, 3 => 0x68a490886fda1b45270901698d14922d1da6293848135668a4e0986fda64338482876990d4920a21a6436848388686d094c526d9a29250ce466990d49c0a25a6436870389698a4e4324b9a64368a4409698d149c247d949c24061ad6
  | 6, 0, 4 => 0x527092d86fda634530ce0f698a4e125b2da61c250d6bb6987090786b5a62924221ad6527094c6909a19c25314bd6987094352c1a62938261ad698d0e4352419a29384a1cd686a4e34253da634250d4986527090586fd9a1c241e1bf6
  | 6, 0, 5 => 0x86d14cc24699a29384814d6990c92938dd9a29384a1bf6990d49228e19a293849fd4698d14c3245da6435270636668a4e120209a61c250da3b6990d49c2415a64368709076990da292421802938496bf5987092946b5a64368a4e096
  | 6, 0, 6 => 0x21a939309326990ce345235949c24d16bf6
  | 7, 0, 0 => 0x990d49c6848638098d149c24099a29384a6437ef31a29384a182798d0e1286a64bcc86a49343851e6433849a297cf321b438a492a7990da1252709bc3527094c68c5e629384a1b45ae0264368a4e12686d149298728bb4527094c8751e1b4527094c02e02629384a1ad6
  | 7, 0, 1 => 0x990da29247043cc86a493438e1e1b4524a61c32f0da293930911798d149286723bcc86d149c2429e6435271a126cf321b45270921798d149c864a2bcc68a4e432439e1a9384a634a6f321b438a490b7010da2938480b4c86d092938b1e1b4384a629a4f321b438494877
  | 7, 0, 2 => 0x1321a93849a05786d149c984a83c3687094c5299e634524a19c2ce01a29384a1bf698d0e1286a51b80990d49c2415804c86d0e120ec0264368a4908698a4e1286d25bcc86d149c2425c04c86d149c12d3219c24d14a27
  | 8, 0, 0 => 0x264368a4e126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 48 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 48 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 85 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 85 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 21 64 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 85 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_64)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 85 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 85 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f6v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f6v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f6v0 == dom_f6v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f6v0 goalM u ys) : RunD dom_f6v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f6v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
theorem z6_96 : ∀ i, 96 ≤ i → i < 99 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 96 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 99 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 45 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 32 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 45 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_f6v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f6v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f6v0 roots_f6v0 goal_f6v0 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f6v0 goal_f6v0 := by
    have h0 : isConstB dom_f6v0 goal_f6v0 = false := by decide +kernel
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
end S_f6v0

theorem low_f6v0 : Lower dom_f6v0 roots_f6v0 goal_f6v0 9 := S_f6v0.noCircuit

def dom_f6v1 : Nat := 0xffffffffffffffff0000000000000000
def goal_f6v1 : Nat := 0x111f333f557f777f111f7f7f557f7f7f
def roots_f6v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f6v1
def pairsG : List (Nat × Nat) := [(71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (89, 73), (75, 74), (106, 74), (79, 77), (93, 77), (79, 78), (110, 78), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (117, 85), (87, 86), (118, 86), (89, 88), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (121, 105), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [71, 75, 71, 71, 102, 75, 89, 75, 106, 79, 93, 79, 110, 89, 87, 91, 87, 93, 117, 87, 118, 89, 91, 122, 93, 95, 126, 102, 106, 103, 107, 102, 103, 117, 106, 107, 121, 110, 111, 125, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [67, 67, 69, 70, 70, 73, 73, 74, 74, 77, 77, 78, 78, 81, 83, 83, 85, 85, 85, 86, 86, 88, 90, 90, 92, 94, 94, 98, 98, 99, 99, 100, 101, 101, 104, 105, 105, 108, 109, 109, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f6v1.map (· &&& dom_f6v1)
def goalM : Nat := goal_f6v1 &&& dom_f6v1
def NN : Nat → Nat
  | 4 => 1
  | 5 => 24
  | 6 => 120
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa40e3eba
  | 5, 0, 0 => 0xf63e5e15f38f5cafde0a18d7dce26d48d231146fc16f97ea9d77e9b29c6cc4689474034393f5a30d87338e71809ae7516deb73c46ca1a6984e4adf873c6499863afa33f9397ddcaf36af7bd0352a742b30be3ff62ce3d7411789e39b050ea152
  | 6, 0, 0 => 0x7d0c4b617b9399c16ef4b5a46d544ad66a5029be67167f806622efd364905a4a5efb6e2d5bf4bf8b59cc29a2592b045a57eadb8c544998e9490a823f47e36669462417a144370866411fedf13fda55f93cb3b9bc3ca4dd883c45ddc33be42b313b5391633b352e4f38d9510737d6639c377817d836ee063036d51dba36146b6335bd293834fa7c69330991393268e9853235bcd431a8372e31995afa3144246a3116439c2e9d5d042e8e80d02e789a662e04a1e22dcdce792b922fc82b38d06c2933f38c24a83b61246172f5241beb8523e030821f6351381a43527d19dc288016f3908416d53b39159e1a391403b28d0dba91340641ce9003d63fed00cb5f28
  | 6, 0, 1 => 0xfb21b36df20e475eee02f186eb1c86e8e7ac680ee6ad9345e60e7cd8e2942ebce0c467caddefe4bfdc967933d8c9bb8fd6108e87d5e350f1d48a50bed231146fd0f12b51cf4aa9d1c4f21019b8de6bceb8c4bdfcb7c2b566b732cdabb5810015b5802c48afb14047ab450c12aa757d87a8623e2ea76aa35da3dc9563a2927e609fe10ca59fdc854d9e264a2b9e176df79d56bba09cfaa2079a4be1768efd6fed8c9061178b4ac91f89a9f67989046be8874eeb7c86c4589586c0a14983da36ab82546d14824590e08184de89809ae7517f6e02767e9e73eb7e7a045f7daadd3e
  | 7, 0, 0 => 0xfb21b36deff2de1cee02f186d71fe5ddd231146fcf4aa9d1ce09e31dc3914e5bc32f6706bd13a488ba5b5b1ab911468eb67f3abaa88e80d89879eaa297ba44bf979ea54e904caacd8c90611786c0a14982546d14824590e08184de897f7be8277e7a045f7d667b207cbdd8d075c63d81735844cf693091ae684e787a63c0042a5e9a93065ca77ffa4ab52bce45f4c416416072713e68f6632ea5092f2c22c7a4136374d7115ea7e3076109d7050fb74600cb3b3a00a38311
  | 8, 0, 0 => 0xd231146f
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee00000000000000000000ee00ee00ee00ee000000000000000000e0e0e0e0e0e0e0e00000000000000000ccccffffccccffff0000000000000000cccccccccccccccc0000000000000000cccccccc888888880000000000000000cccccccc000000000000000000000000cccc0000cccc00000000000000000000ccc0ccc0ccc0ccc00000000000000000cc00cc00cc00cc000000000000000000c0c0c0c0c0c0c0c00000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa000000000000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaa0aaa0aaa0aaa00000000000000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a00000000000000000888888888888888800000000000000005555ffff5555ffff0000000000000000555577775555777700000000000000005555555555555555000000000000000033333333333333330000000000000000333300003333000000000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff000000000000000000f000f000f000f00000000000000000000f000f000f000f00000000000000000000ffff0000ffff00000000000000000000aaaa0000aaaa00000000000000000000333300003333000000000000000000000000ffffffff0000000000000000
  | 0, 1 => 0xfff0fff0f0f0f0f00000000000000000fff0fff0000000000000000000000000fff0f0f0fff0f0f00000000000000000fff0ccc0fff0ccc00000000000000000fff00000fff000000000000000000000ffccffccffccffcc0000000000000000ffc0ffc0ffc0ffc00000000000000000ffaaffaaffaaffaa0000000000000000ffaa0000ffaa00000000000000000000ff0fff0fff0fff0f0000000000000000ff00ff00ff00ff000000000000000000ff00ff00aa00aa000000000000000000ff00ff00000000000000000000000000ff00cc00ff00cc000000000000000000ff000000ff0000000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfc000000000000000000000000fcf0fcf0fcf0fcf00000000000000000fafafafafafafafa0000000000000000fafa0000fafa00000000000000000000faf0faf0faf0faf00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0000000000000000000000000f0f0c0c0f0f0c0c00000000000000000f0f00000f0f000000000000000000000f000f000f000f0000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaa0000000000000000eeeeeeee000000000000000000000000eeeecccceeeecccc0000000000000000
  | 0, 2 => 0xffffffffffff00000000000000000000ffffffffff00ff000000000000000000fffffffff0f0f0f00000000000000000ffffffffcccccccc0000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaa00aa000000000000000000ffffffff888888880000000000000000ffffffff000000000000000000000000ffffff00ffffff000000000000000000fffff0f0fffff0f00000000000000000ffffccccffffcccc0000000000000000ffffccccffff00000000000000000000ffffcccc000000000000000000000000ffffcc00ffffcc000000000000000000ffffc0c0ffffc0c00000000000000000ffffaaaaffffaaaa0000000000000000ffff8888ffff88880000000000000000ffff5555ffff55550000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff0000aaaa00000000000000000000ffff0000000000000000000000000000fff0fff0fff0fff00000000000000000fff0fff0ffc0ffc00000000000000000fff0fff0ff00ff000000000000000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9207ffe440f2afc57e2bfe2cd5e3af1f5e1dabc6dfed9dbbfabc6dfed9dbbfabc6dfed9dbbfabc6dfc901110abc0006d9c000abc6dfed9dbbfa286c56c09ba289461ae195a1d573db636feeef573db60040000573db636feeef57392036fe440573db636feeef522d84362aee2451c3230f4e0d030496249caafa8c6dfc901bbfa8c249c901110a8c249c9011105439201262440543920126244032a1c50e0a1e20d503a81d401d0d503a81d401d00000000000000006df8001bbf0004960000aaf000000000000000000036beeef
  | 0, 1 => 0xfffffff9f5f1dffffffc941110ffff3affffe5dffffffffffffffff9207ffe440fbefdfffbfffffbefdfffbfffff7bff77efffeff7b9207efe440f2afc57e2bfe2f2afc57e2bfe2f2afc57e2bfe2f2afc54801100f2afc57e2bfe2f2a9007e2a440efdefffdfdfbfefdeffc941110efdefffdfdfbfdf7fbef7ffeffdf792077fe440df7fbef7ffeffcd5e3af1f5e1dcd5e3ae1d5a1dcd5e3af1f5e1dcd5e3ac141010cd5e3af1f5e1dcd582071f4400c00e007021e00ffffffffffffffffffffffffffffffffc941110fffffffffffff
  | 0, 2 => 0xffffffffff550ffffffff6bff2fffffff9f5f1dffffffedddbbffffffffffffffffffffff6bff2ffffffedddbbfffffffc941110ffffe57ffffe2ffff3affffe5dfffffffffffffffffffffff550ffffffc941110ffffe57ffffe2ffff3affffe5dfffdb67ffeeeffffdb67ffeeeffffb69ffff550fff9207ffe440fff9207f6a440fff9207ffe440fff9204940000ffffffffffffffffffffffffffffffffff6bff2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0006dfe000000d806c01fe0000c3061f1e1c03cfffed8dfff03c007ed8d99b03c007800c00303c007800000003c0006d8c0000000006d819980000006c019800000006181818033db6007e667033db60000000033006007e003033000007e000000db00070664000d800000660000c300070604030006000c003fccfffff81ffffccff9ff81ffcfcc249ff81998fc3ff81272664fc3000127200033f1c78e0e1e30ff03f81fe01f0c003801f001c03f007800e003000fff8001fff000db60000667000ff800006640000007ffffff
  | 0, 1 => 0xfc0ff871f1e1cfc0ff80000000fc0e387ff1e1cfc00007ff1998fc00007ff0000f3cfc7ff8dffbf00fc07f81ff8f33ff67e7ffe7f330007e7e000f3ffc7fe0ffe3f00fc07e01fe0f00fc00000660f00fc00000000f000007e01980f000007e00000cfce3ffdfdf9fcfce3f8000000cc0e387df1f9ccf3fbe71ffe7fcf300071fe000cc0fb871f1e7ccc0e3871f1e1ccc0e386181818cc0e380070604cc0e380000000cc000071f1818cc000071f0000c00e007001e0003fdb7edfffff03fdb7807e66703fdb7800000003f007edff99b
  | 0, 2 => 0xfffffffffe000fffffffe01fe0fffffff1f1e1cffffffed8d99bffffff807e667ffffff8000660ffffff800c003ffffff8000000ffffc07ffffe0fffe387fffe1cfff007ffff99bfff007fffe000fff0078000000fff0007fff980fff0007fff818fffdb67ffe667fff0067ffe003fff249ffff998fff0007ffe000fff0007e00000fff000007e000fff0000000000fc0ff87ff1ffcfc0ff87f81ff8fc0ff87e01fe0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6aa90524
  | 5, 0, 0 => 0xd55513445404628d4bbe5014551b24c940516aa8d9250145aaa1a81402a286d94c50145a9b24994035546c8d2500d551b240140516aa8d8b50144a352eed40513649ac250145a9b241d40516aa890950144a3536f1404636521535
  | 5, 0, 1 => 0x118a513705404636d483e50144a1b4cc94035546c94c5a319aaa365180518cd48175006ca518b094051546c9065
  | 6, 0, 0 => 0x8cd4a2a36bda8b55450d886a26ca466309a31b29455406a31951b1ee1a8c63651a856a318a1b7509a33536513d66a2a8d9406199aaa36468d46a2a8a35372da8b55450da06a318a35845da8b5546c6916a2a8d946341a8b536512cf6
  | 6, 0, 1 => 0x6aa8a513735a8c66a6c72d6a318a096b09a8b5361ca1168ca8d94675da8c66a6c38a6a2d551b1445a8c628a8db968cd551b2885a8c66a503896a2d550928459aaa2918dcc6a26ca3554eda8c66aa848a66aa8a1b9d31a8b5546ca126
  | 6, 0, 2 => 0xa2d551b9c49a8c628d4dae68c6ca006b09a31b28d613e68cd4d94001d9aaa3600a116546ca516b15a335546c00a6a2d55143139a8c6365030568cd55140025a8b528a8dca6a3195142ce9a335546ca526a26ca116b09a8c63629ac26
  | 6, 0, 3 => 0x8cd55513689a8b554504ce6a2a8db528dda8c636d611068cd4a5136a5a8b5546c5476a31951b2879a8b5546ca1f6a26ca466af5a8c63651a846a319a942ac1a8c628d55176a2d55143605a8c63651ab66a2d55463649a31b2945abf6
  | 6, 0, 4 => 0x8cd551b2801a31b28d553e66aa8a003739a3355450cd56a2d4daa28b19aaa36521d86a318d946b09a8946b08dce6a319a9b281da8b5546ca116a319aaa362980516aa8d925a2d4a073739a8b55428dce6a319aaa2825a8b5546ca0c6
  | 6, 0, 5 => 0xa2d551b2809a89b280dac26a2d4d94061da8b5546c18a68ca8d940019a8b5545018968ca8db5294da8c636503426a2d4a463699a8c66aa86a36a318d940c1da8aa3618a116a31951b0c29a8b5286e7266a3195140c25a3355544a1a6
  | 6, 0, 6 => 0xa2d551b2921a31b290a8d76a2d551b2325a8aa2918db26a319a9b2875a8aa286e7326a318d944909a8c66aa8d946a2d55141221a8b55450dce6a318d941f099aaa3744a446a318db55441a8b5546ca476a2d551436719aaa36500036
  | 6, 0, 7 => 0xa2d551b280da3353744a286a31951b2819a8aa2818dce68cd551b2751a8c636d4a2b68ca8dd128d1a89b28d613b6
  | 7, 0, 0 => 0xa2d55148c6cc3d18ca8db5283de8c66a5151b60f45a9b29195257a2d551b8c508bd18cd551b288de8c6546ca350cf1951b2945ab37a2a8d948cd683d18cd551b2829e33536528aa4ef19aaa3744a5476aa8d94a31ac3d18c6ca355509e8c66aa8d941af4633536515077
  | 7, 0, 1 => 0xa319a9b545073d16aa8a463739e8c66a6d5145af4632a36d4a3870119aaa36500300a318d946b0980518cd4d940ec028b5546ca1160146335546c53466aa8a513755c0518cd551412cd551b294634378ca8d94a2d6bbd18cd4a2a3655e8c63651aaa48f19aaa2944d997
  | 7, 0, 2 => 0x516aa8d9406d19aaa36528807014632a365033516aa8dc62925c0518cd551b28c028b55450dce6a3195146a6cb3d16aa8d948c0de8aa365233562f45a9b291954f78cd4d94a2aab3d18ca8a3536e9e335546e89426f463355450d897
  | 8, 0, 0 => 0x28c66aa8d946
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 52 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 52 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 89 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 25 64 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 89 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_64)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f6v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f6v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f6v1 == dom_f6v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f6v1 goalM u ys) : RunD dom_f6v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f6v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
theorem z6_112 : ∀ i, 112 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 112 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 120 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 32 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_f6v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f6v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f6v1 roots_f6v1 goal_f6v1 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f6v1 goal_f6v1 := by
    have h0 : isConstB dom_f6v1 goal_f6v1 = false := by decide +kernel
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
end S_f6v1

theorem low_f6v1 : Lower dom_f6v1 roots_f6v1 goal_f6v1 9 := S_f6v1.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (57, 41), (58, 42), (106, 42), (47, 43), (59, 43), (107, 43), (47, 45), (61, 45), (47, 46), (62, 46), (110, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (89, 73), (75, 74), (106, 74), (79, 77), (93, 77), (79, 78), (110, 78), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (117, 85), (87, 86), (118, 86), (89, 88), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (121, 105), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 75, 15, 29, 15, 25, 23, 27, 23, 29, 53, 23, 54, 25, 27, 58, 29, 31, 62, 39, 39, 53, 39, 54, 102, 57, 58, 106, 47, 59, 107, 47, 61, 47, 62, 110, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 71, 75, 71, 71, 102, 75, 89, 75, 106, 79, 93, 79, 110, 89, 87, 91, 87, 93, 117, 87, 118, 89, 91, 122, 93, 95, 126, 102, 106, 103, 107, 102, 103, 117, 106, 107, 121, 110, 111, 125, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 21, 22, 22, 24, 26, 26, 28, 30, 30, 35, 37, 37, 38, 38, 38, 41, 42, 42, 43, 43, 43, 45, 45, 46, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 67, 67, 69, 70, 70, 73, 73, 74, 74, 77, 77, 78, 78, 81, 83, 83, 85, 85, 85, 86, 86, 88, 90, 90, 92, 94, 94, 98, 98, 99, 99, 100, 101, 101, 104, 105, 105, 108, 109, 109, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | 7 => 10
  | 8 => 29
  | 9 => 10
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x93f2c81c
  | 7, 0, 0 => 0xd73bfe7ecd7df607ad2bb15b9b5d7cde93f2c81c43d896af3052a6bd2d9e0e66238652030c986601
  | 8, 0, 0 => 0xf5d61f9df0b66818e2ef0a0cdef9e882b777bc68b684263fb2e4ab56ae8d46c698a979c093f2c81c8c93b32b8c64ca908acb497c85e721cd815a10047f7b7ef578b65c5c688bed2e5cff19a95949aab4573ab455555c23463c8a0aae319ff18c2b6e7f0e27f698c6193058b307a4541a0635c33f
  | 9, 0, 0 => 0xd9f421b4d32eff1bafd4c6059702ad6d93f2c81c7082cca7469259933d67accb3b58b66c397a255d
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffccccffffccccffffccccffffccccffffcccc00000000ffffcccc00000000ffff8888ffff8888ffff8888ffff8888ffff3333ffff3333ffff3333ffff3333ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccccccccccccccccccccccccccccccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa0000aaaa000088888888888888888888888888888888777777777777777777777777777777775555777755557777555577775555777755555555555555555555555555555555333333333333333333333333333333330000ffff0000ffff0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffffffff80042480000103ffffff2504443fffffff250001ffffffffffffffffffffffffffffffffc941110fffffffc940007ffedb3fff777fffbfb7fffffffffe481fff9103ffd49a9fffa51fff240fffc881ffea4d4fffd28f2afc57e2bfe2f2affe07e2bfc66af1d78faf0ee6afc8ff8fae5f3578ebc7d7877357e47fc7d72f578dbfdb3b77f579dfbbdb3af7abc0006d9c000abc42486d9c102b9edb1b7f777ab99f93db7fffd5cf6d8dbfbbbd5ccfc9edbfffeae72406dfc880ae624446dfd28030496249caaf0302f05a49d7bfe7db4edb1aa87e7e87d2db1422a309272404442a330361240001518493920222151981b09200005439201262440543102212628400036fc000ddf80056cac000b5c001b7e0006efc002b6560005ae00092c000155e0005a0b0002d7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffffffff80000000000003fffffe0000003ffffffe000001ffe00fffff337fffcfb9fffe75fff0078000000fffe7dc8000007ff8033fff001fff83807fff1c7ffffe1fff9993ffc608dfffb15ffe000fffc001ffe0000fffc00f00fc07e01fe0f00ffe07e01fc66071c38f8f0e6607c0fb8f8e1b300001c7c60633038071c7c40807800fdb1b336079cfb9db1a7503c0006d8c00003c00006d8c00019edb003f3338198f91c03f7ec0cc01801f800c0cc1c0201f8e206600000fc000066000000fc00030006000c0030300700800c38fe7ffcfff9ffe7e7fc7fbff9e3bf33fe7fe07ff3f33e3fdfe071df98493ff03331f99c1b8ff0204fc3ff81272664fc318231272c50007ffc000fff8007fffc000ffc00001e000666c0039f720004ea001b6c0000cce0003e470001fb
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x58a901e3860a7
  | 7, 0, 0 => 0xb151e3880c0ae58a8f143068272c3c70a184c13962a3c7020611cb15203c70c14e58a8f203068472c5478e182413962a3c70c1049cb0f1c4061308e58a8f1c105947
  | 8, 0, 0 => 0x2c5478e144060182c5478e140c80b80058a8f1c2810372c5478e043050782c5478e143081182c5478e182810082c5478e084061482c5478e084060b80058a8f1c3010472c5478e140860382c5478e181c80882c5478e143010180058a8f144060d72c5480f1c0c5078005878e144061372c5478e18288128
  | 8, 0, 1 => 0x58a901e3818470058a8f1c2859472c5478e140861482c5478e203050982c5478e184050082c5478e144010382c5480f1c3018482c5478e144019182c5480f1c3050680058a901e3860a72c5478e064050882c5478e184010480058a8f1c406097
  | 9, 0, 0 => 0x58a901e3850372c5480f1c3050780058a901e3860472c5480f1c2860380058a901e3860a72c5478e182880282c5478e184050882c5478e144061482c5478e144060b80058a8f1c305027
  | 10, 0, 0 => 0x58a901e3860a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 53
  | 7 => 53
  | 8 => 60
  | 9 => 60
  | 10 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 105 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 105 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 23 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 23 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def CN : Nat → Nat
  | 6 => 1
  | 7 => 102
  | 8 => 362
  | 9 => 49
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc5f88a3d
  | 7, 0 => 0x981000489742a81990e800bb8dd291a98b542f348acb497c8ac2e93d8573016e855bc43384ba38c282fb3d10825abb56819b6a9d8170a6f4801a3af27fc57c687b503eea7b21564f7987d53b76c8b214764ba016747f68f1738d8fb6716b020b6e6dd8316df7f25e6df0a49969dd1d9965a7770c6467f4166134d3854ec8fed54e28c11d4dbbcbcf4da5adb24d5543894c2c44674ac762924806367346a2c83d45a1803542dd77af42199afd3d975d893d7b499d3c5961be3a51b5ae397a255d37bca47035e710013359eeea329ceceb322b7f162d698723205c7d4b1ec6b9e71b9b52a6137801da11aa3835103259ff0c001aae0882b995080c236704c608fa
  | 7, 1 => 0xfe74753bfd32ef0efb289082f4f24efeedcf3fe0eca640bee864d4f0e78ee978e171b4c1daa698e7d9f421b4d5d94cefd313935fd0cca314cdb67441ccb1ce4fcbbefa55c5fec116c27a8ad3c16203c8bf8c6f59ba54543bb9b7fb25b4801c1ab0ac5656b0907c85afd4c605accc3093ab8c9ed1a8861fbea6344827a5ae08dfa540b1fea3666839a2167598a1eb06a7a00d58569d9bbbfa
  | 8, 0 => 0x2d8c361e2d51a29f2cba46602c7ef51c2c24388a2b5903602ada5f492a8a4f0c2a102c2729f582fb27bf0f62276fb2fb26379d1424ee3e6823b82a8f238749262332ccc82112e16020f043e8207763d51fc006cb1dc932111d5b13751bdaa6871b77c9541a05121819ff83a31756166a1723181816b63e901660efb0161e799215fd9d4c151583ee1512e0b614ba1d8613a974671337430a12a926da12a75c8f1259c16a1241de1911aa383510473bb80dc6d3e20c98ed460c76df7b0a9ce4ac0a0bf20509c6793a096ffb3d08de54660715c43206c9779006bad77104089e2d0403650b03d09c0d033246f0028db08501e9c04b0168904c0102141d010095d3
  | 8, 1 => 0x597bf86c58b26883584337b157ab91cd53f1aa2753bbbf2d52a92718521b2eb2520ea6b051d8e426515b7a8050e66f344fb251044ec8fed54e7e1cef4ddaf9584d801d484d171dca4a04bea349b2ad8e488cf5824860f30547b12b9a46a2c83d46925993466c4cf545dccc4d4552d59c44eefae844ee938d44e3d930443546af4050d222403dd5413f473da13e90b1373e7e385f3d67accb3d627ab43d569eb93d03d7dd3b6f4d5c3b5b28503b58b66c39a63f4c397a255d380fac3e36b848f535863663354ee55234990fd034402e2b3437cdec333814533336192732fdb0153228d78d319e1f5f305b635a304a467e2ec17cb72e9eab3b2e7e0f592e23dc02
  | 8, 2 => 0x82acae5f821e90a481e855ba7ff4d7ec7f66e1277f4e319e7f460a747f167e787e1105d67d4f35ba7d3f3b3f7c6a26ef7b8b841f7b68e6a77b60aa307afdccfd79a7f0d5789730f4784460f377d3b634779f78f776a91bc1765cbcf275e6f359755e41367498e45f72b7e39e72804eb47215bdff712ee14f708ba8a47082cca76fcd3f616eb3a8b46d1fff4e6c578c9c6aaafcbe6a5034856a22e85569b98427689340aa6752edc86678bd6d664f7b396586b6a36469c172638ea1d6632cdfd46284c6266274577c6213b42e611de97560d091766086997c5f6893e25f3f58665d5770025c62630a5c5e82495b7ab6dc5b38b1d45b293b8a59aacdff597c434d
  | 8, 3 => 0xb7319576b6efa099b6d72508b6093c20b372a881b32158e6b2b31539b269517ab266b1ccb1b5c8f8b131e852b11938c9b0f5726ab0c3434eb0518e1dafd4c605af934f46adc4f3d1ad21c9d7ac9d2173ac93d171a98ac24ca957277fa8539c17a7cde648a6a4e726a3059841a263bca2a18c4428a17c10749fc3d8ea9f7d9ce59f679da79eb3c21b9cdca2629b48df1099bd18c597a1696a976d82089702ad6d96f2c95b9647ffb0963e4c9e95d3cb0f94ca586d93fa54f092acb0b39283b3be8f1fb07a8e0535d48dd2ce8e8cd7a6488ccedadb8ca421d58aefed258ac2e93d897b86a48878de668618eb2885deff3c855302088548973984920acf83690663
  | 8, 4 => 0xe70a1d47e627e009e4ce9ae2e4180e78e3f42963e0e013ade0918de7e07d88fddd97097fdcaa1be1dbd524a7da92ddb1d9fbae88d9f421b4d9e9427ed9bead33d8e93240d86e54d6d7c7d879d7257ca0d6e13a24d5d94cefd599f90ed5766fbcd5210a12d3fe2a0bd32eff1bd2b922f1d206525dd16b7d75d121be80d0c442d5d05f9618d011ac4dcfac81c3cf11871eca45e220c9ff203cc93f87d0c903c7c0c67fbfa3c62616c4c5683abfc49b8b14c449c9acc4359a00c379f6c7c28ceee7c18cddb7c0c81df8bee26431be074495bdd50fccbdcf4275bcdd73abbcc7e076bc8c56edbc0d505fbb1f1ce4baff3c3bb9c81901b9b7fb25b9102685b7c93b5a
  | 8, 5 => 0xffe13ef7ffb954bdff03a08efcd87ea0fa3c7ba9f94259b4f8f43224f8680b64f83de384f7d17324f79603f1f7554521f62eed25f5a0ab1cf539ae45f4505c16f3a9d662f323236ff2952b09f1bb4ad8f1586da5f0b6ef5df017acecef588117ef10fd04ee9c4b5aee54f5afee3a3cc0ee0eded3ee08b68ded255372ed03bc69ecfc567decdb0ef7ecb8c3ecec2a257eec19b6d4eaf38507eaad708eea75f0cee906f1d9e7504907
  | 9, 0 => 0xfa3c7ba9f7554521f0b6ef5decfc567de7504907e3f42963d9bead33d7c7d879d5d94cefd5766fbcd121be80d05f9618cf11871eca45e220c49b8b14c0c81df8be074495bc8c56edbaff3c3bb9b7fb25b6d72508ad21c9d7ac93d171a8539c17a305984195d3cb0f8ac2e93d7f66e1277b8b841f77d3b6346d1fff4e5c62630a5b7ab6dc597c434d4ec8fed546a2c83d44ee938d3f473da13e90b137380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa38350715c4320403650b
  | _, _ => 0
def CV0 : Nat → Nat → Nat
  | 6, 0 => 0x2106
  | 7, 0 => 0x7000000000000600000000000010000000012108000000480220900000000061060000000002106000000000a10000000600c520300000000000080000000002109000000000610600000600c5204000000000210a0000003806203000000000e100000000180220800000000021040000000000006000004150420800000038062040000000000006000004004020a0000000000001000000180220a000000000210600000000161000000003802203000000480620a000006010520900000038022040000000000006
  | 7, 1 => 0x6106000000480220800000000000000000000000006000000000610a00000000000010000000140100000000000e100000006510520900000000000010000000000001000000180220a0000000000001000000000610a000000000e1000000000000005000000190020a0000000002106000000000000600000000000010000004806209000000000210000000018022090000000000005000004150420900000000000010000000002106000006210520800000000000070000000000001000000000210a0000000006100
  | 7, 2 => 0x121080000000000001000000000000100000620c52040000000002100000000001210000000048022090000000000001000000000000600000601052080000000012109000000001210a00000640c52030000004806208000000000e10400000640c5204000000014d1000000000000001000000180220300000000000060000000000000000006010520900000314c4203000000180220400000000000060000062105209000000000610600000314c42040000000000005000000000000100000000021000000000000002
  | 7, 3 => 0x100000048062090000000000001000000000000600000000061080000001802209
  | 8, 0 => 0x1000000004010800000000061030000000006109000000000000100000000021080000000000000000000000e10000000000c01040000000000002000000001610300000000061080000000000008000000000210300000000000050000000000001000000000000500000000000000000000000007000000000210900000000000000000000006108000000000000200000000061090000000000000000000000610400000000021040000000006104000000000000500000000c0103000000000e1030000000000001
  | 8, 1 => 0x210900000000061040000000000002000000000a1030000000000006000000000e1030000000012109000000000000300000000000050000000006104000000000000500000000000050000000000009000000001210800000000000000000000000001000000000e104000000000e1030000000000005000000000000a00000000061040000000006103000000000e100000000000610800000000000010000000000004000000000000100000000000020000000006103000000000e10300000000021000000000002108
  | 8, 2 => 0x3000000000610800000000c81030000000000000000000000000000000000000010000000100109000000000610800000000c4104000000000000a000000000e10400000000c41030000000040104000000000e103000000010810300000000061030000000000000000000010010a00000000000040000000000001000000000000100000000021030000000000002000000000610900000001041090000000149103000000000000100000000121090000000000000000000000000500000000000000000000002103
  | 8, 3 => 0x9000000000000800000000061030000000006109000000000210400000000061090000000012108000000000e1000000000000006000000000610300000000000080000000040109000000000000400000000000030000000000000000000000e1030000000002104000000000210000000000021000000000006104000000001210800000000021040000000000000000000000a103000000000000000000000021030000000000005000000000000a0000000012108000000001610300000000000000000000000000
  | 8, 4 => 0x5000000010010900000000000000000000000005000000000210300000000000010000000012109000000000210000000001001090000000012109000000000610a00000000121080000000000000000000000e1040000000012109000000000000600000000021040000000000000000000000e10400000000000050000000002109000000000e104000000010510900000000000060000000006103000000014c103000000000e10300000000000000000000000003000000000210400000000000010000000000001
  | 8, 5 => 0x10000000000001000000000000500000000121030000000105108000000000e10400000000000000000000006104000000000e10300000001041080000000040108000000000000300000000000050000000012108000000001210800000000000080000000104109000000000210900000000000000000000006104000000000e1030000000000001000000000e1000000000002103000000000e10300000000000000000000006104000000000000400000000000030000000006103000000000e103
  | 8, 6 => 0x7000000000610800000000121080000000002108000000000610900000000000000000000002103000000000000100000000000010000000000005000000000e103000000010910300000000061030000000000000000000000e1000000000012109000000000000300000000401030000000000001000000000e1040000000000000000000000610400000000061090000000144103000000000e1040000000100108000000000e10300000000401040000000000009000000000610400000000061090000000000001
  | 8, 7 => 0x1210900000000000050000000000003000000000000000000000000010000000002100000000000000500000000121080000000000001000000000210400000000000070000000000001000000000000200000000000000000000000001000000000000000000000000050000000000001000000010d103000000000e1000000000000000000000000e1000000000000001000000000000200000000000080000000002109000000000000000000000061090000000000004000000000610300000000121080000000000001
  | 8, 8 => 0xe10300000000000010000000000003000000010c1030000000040109000000000e10000000000021080000000000005000000000000500000000061080000000000001000000010010900000000021030000000000001000000000000900000000061030000000151103000000000e104000000014410300000000021000000000006104000000000e103000000000610a00000000841030000000000005000000010510900000000000010000000000003000000014d1030000000104109000000000e103
  | 8, 9 => 0x401080000000002108000000000e10400000000121090000000000000000000000000500000000000020000000002109000000000e10400000000021080000000006104000000000000000000000021000000000006103000000000210900000000c9103000000000610800000000021040000000000002000000000e10400000000021040000000012103000000000210a00000000000010000000006103000000000000100000000000000000000002103000000000e104000000000000100000000000020000000006109
  | 8, 10 => 0x6000000015010300000000c41030000000002104000000000e104000000000e10300000000021030000000006108000000000210000000000021080000000002108000000000000200000000c510400000000000010000000000000000000000000100000000061030000000012109000000000000500000000c410400000000000000000000002103000000014d10300000000000000000000000005000000000e104000000000000500000000021030000000040109000000001210900000000061080000000148103
  | 8, 11 => 0x4000000000610a000000000e1030000000006103000000010410300000000c0104000000004010a000000000000100000000c51030000000000001
  | 9, 0 => 0x40000000000004000000000000a00000000000030000000000008000000000000000000000000030000000000008000000000000400000000000090000000000008000000000000300000000000000000000000000000000000000900000000000030000000000003000000000000300000000000040000000000009000000000000400000000000090000000000004000000000000400000000000040000000000003000000000000000000000000030000000000003000000000000900000000000000000000000000
  | 9, 1 => 0x80000000000008000000000000300000000000090000000000004000000000000400000000000040000000000003000000000000800000000000080000000000003000000000000000000000000030000000000008000000000000900000000000080000000000009
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_f0v1 roots_f0v1 8 s ws hint
  | 1 => checkCutEntry dom_f1v1 roots_f1v1 7 s ws hint
  | 2 => checkCutEntry dom_f2v0 roots_f2v0 7 s ws hint
  | 3 => checkCutEntry dom_f2v1 roots_f2v1 9 s ws hint
  | 4 => checkCutEntry dom_f3v0 roots_f3v0 9 s ws hint
  | 5 => checkCutEntry dom_f4v0 roots_f4v0 7 s ws hint
  | 6 => checkCutEntry dom_f4v1 roots_f4v1 7 s ws hint
  | 7 => checkCutEntry dom_f5v0 roots_f5v0 7 s ws hint
  | 8 => checkCutEntry dom_f5v1 roots_f5v1 9 s ws hint
  | 9 => checkCutEntry dom_f6v0 roots_f6v0 9 s ws hint
  | 10 => checkCutEntry dom_f6v1 roots_f6v1 9 s ws hint
  | _ => false
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f0v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f1v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f3v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f4v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f4v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f5v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f5v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f6v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f6v1 _ hc
  · contradiction
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && (checkCutByIdx s ws (fld (CV0 s (i / 32)) 52 (i % 32)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hc := h.2
  all_goals exact checkCutByIdx_sound hc
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 29 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 16 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 29 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9 : ∀ i, 0 ≤ i → i < 10 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 128, roots_63.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 128, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 128 := by decide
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_97369__k11

theorem PEqualNP.Outside.V_meta_97369__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97369__k11.upper, PEqualNP.Outside.V_meta_97369__k11.lower⟩
