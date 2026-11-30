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

namespace PEqualNP.Outside.V_meta_79194__k11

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
def goal_63 : Nat := 0xeaeaeac0eac8e880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_f0v1 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_f0v1 : Nat := 0xeaeaeac0eac8e880
def roots_f0v1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f0v1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (9, 11), (9, 13), (9, 25), (9, 41), (17, 19), (17, 25), (17, 49), (21, 23), (21, 29), (21, 53), (33, 41), (33, 49), (35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (37, 53)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 9, 9, 9, 9, 17, 17, 17, 21, 21, 21, 33, 33, 35, 35, 35, 37, 37, 37]
def r2sG : List Nat := [7, 11, 19, 7, 13, 11, 13, 25, 41, 19, 25, 49, 23, 29, 53, 41, 49, 39, 43, 51, 39, 45, 53]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [5510594890503, 18730403957529, 18730909247769, 9917130540813, 18704735210259, 9908574291723, 18704735210289]
def xsM : List Nat := roots_f0v1.map (· &&& dom_f0v1)
def goalM : Nat := goal_f0v1 &&& dom_f0v1
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5e605c4a
  | 5, 0, 0 => 0xcef65dff5e605c4a5b1a3bce4adacbd04341173642c74d75241b625f209a85a71c411839
  | 6, 0, 0 => 0x5e605c4a
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa88888888aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000aa88aa88aa88aa88aa00aa00aa00aa00a0a0a0a0a0a0a0a0888888888888888822222222222222220a0a0a0a0a0a0a0a00aa00aa00aa00aa0000aaaa0000aaaa00000000aaaaaaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f8007ff0001c1f86003f000e01e70003c1c1c06070003f1fff81f1fcffff87ffc0ff807fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fdb2fff9201edfb764bf423eb7ff494be5c9c164f0917e1edd01b1f4d6d6835b40bd8036ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb121c3055
  | 5, 0, 0 => 0xb0e182815002c4870c1545890c1c2886002c3851229400b12182825002c4870c1140090e1828c5002c4870a0d40090e182805
  | 6, 0, 0 => 0xb121c3055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 23 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 23 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 13 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f0v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f0v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f0v1 == dom_f0v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f0v1 goalM u ys) : RunD dom_f0v1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f0v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_f0v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f0v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f0v1 roots_f0v1 goal_f0v1 7 := by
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

theorem low_f0v1 : Lower dom_f0v1 roots_f0v1 goal_f0v1 7 := S_f0v1.noCircuit

def dom_f1v0 : Nat := 0x3333333333333333
def goal_f1v0 : Nat := 0xeaeaeac0eac8e880
def roots_f1v0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f1v0
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (9, 25), (9, 41), (12, 13), (17, 25), (17, 49), (21, 29), (21, 53), (24, 25), (28, 29), (33, 41), (33, 49), (37, 45), (37, 53), (40, 41), (44, 45), (48, 49), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [5, 9, 9, 9, 12, 17, 17, 21, 21, 24, 28, 33, 33, 37, 37, 40, 44, 48, 52, 56, 60]
def r2sG : List Nat := [13, 13, 25, 41, 13, 25, 49, 29, 53, 25, 29, 41, 49, 45, 53, 41, 45, 49, 53, 57, 61]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [18730909247769]
def xsM : List Nat := roots_f1v0.map (· &&& dom_f1v0)
def goalM : Nat := goal_f1v0 &&& dom_f1v0
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x653667d814accdfe
  | 5, 0, 0 => 0x653667d8
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333330000000033333030333330303333000033330000330033003300330030303030303030302222222222222222
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff001f67f1f03f066187aacb22079ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff291f77f7f2bf266bafeacb27fffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2830404028504001845
  | 5, 0, 0 => 0x506080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 21 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 21 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f1v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f1v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f1v0 == dom_f1v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f1v0 goalM u ys) : RunD dom_f1v0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f1v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f1v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f1v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f1v0 roots_f1v0 goal_f1v0 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f1v0 goal_f1v0 := by
    have h0 : isConstB dom_f1v0 goal_f1v0 = false := by decide +kernel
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
end S_f1v0

theorem low_f1v0 : Lower dom_f1v0 roots_f1v0 goal_f1v0 6 := S_f1v0.noCircuit

def dom_f1v1 : Nat := 0xcccccccccccccccc
def goal_f1v1 : Nat := 0xeaeaeac0eac8e880
def roots_f1v1 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f1v1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (6, 7), (6, 14), (6, 22), (6, 38), (10, 11), (10, 14), (18, 19), (18, 22), (26, 27), (26, 30), (34, 38), (35, 39), (35, 43), (35, 51), (42, 43), (42, 46), (50, 51), (50, 54), (58, 59), (58, 62)]
def r1sG : List Nat := [3, 3, 3, 6, 6, 6, 6, 10, 10, 18, 18, 26, 26, 34, 35, 35, 35, 42, 42, 50, 50, 58, 58]
def r2sG : List Nat := [7, 11, 19, 7, 14, 22, 38, 11, 14, 19, 22, 27, 30, 38, 39, 43, 51, 43, 46, 51, 54, 59, 62]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [11020937135886, 6610123361031]
def xsM : List Nat := roots_f1v1.map (· &&& dom_f1v1)
def goalM : Nat := goal_f1v1 &&& dom_f1v1
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd4898dc38a422c3a
  | 5, 0, 0 => 0xd4898dc3
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccc00cccccc00cccc0000cccc0000cc00cc00cc00cc00c0c0c0c0c0c0c0c08888888888888888
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0007e1f80f03c019866000003c01c007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0207f9fb6f23c499a664aa3abcabca8f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x283040402800a040044
  | 5, 0, 0 => 0x506080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 23 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 23 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f1v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f1v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f1v1 == dom_f1v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f1v1 goalM u ys) : RunD dom_f1v1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f1v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f1v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f1v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f1v1 roots_f1v1 goal_f1v1 6 := by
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

theorem low_f1v1 : Lower dom_f1v1 roots_f1v1 goal_f1v1 6 := S_f1v1.noCircuit

def dom_f2v0 : Nat := 0xf0f0f0f0f0f0f0f
def goal_f2v0 : Nat := 0xeaeaeac0eac8e880
def roots_f2v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f2v0
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (9, 41), (10, 11), (17, 19), (17, 25), (17, 49), (18, 19), (24, 25), (26, 27), (33, 41), (33, 49), (35, 43), (35, 51), (40, 41), (42, 43), (48, 49), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [3, 3, 9, 9, 9, 10, 17, 17, 17, 18, 24, 26, 33, 33, 35, 35, 40, 42, 48, 50, 56, 58]
def r2sG : List Nat := [11, 19, 11, 25, 41, 11, 19, 25, 49, 19, 25, 27, 41, 49, 43, 51, 41, 43, 49, 51, 57, 59]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [9908776407819, 18730403957529]
def xsM : List Nat := roots_f2v0.map (· &&& dom_f2v0)
def goalM : Nat := goal_f2v0 &&& dom_f2v0
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe440c9f20f0260ba
  | 5, 0, 0 => 0xf0260ba
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0c0c0c0c0f0f0f0f000000000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe88fff000f03f0330c3cab288c0f1df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeddfff110f2bf2b35cbdab299ffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x304002a0406080805
  | 5, 0, 0 => 0x406080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 22 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 22 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f2v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v0 == dom_f2v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v0 goalM u ys) : RunD dom_f2v0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f2v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f2v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v0 roots_f2v0 goal_f2v0 6 := by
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

theorem low_f2v0 : Lower dom_f2v0 roots_f2v0 goal_f2v0 6 := S_f2v0.noCircuit

def dom_f2v1 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_f2v1 : Nat := 0xeaeaeac0eac8e880
def roots_f2v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f2v1
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (6, 38), (12, 13), (12, 14), (20, 22), (21, 23), (21, 29), (21, 53), (28, 29), (28, 30), (36, 38), (37, 39), (37, 45), (37, 53), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62)]
def r1sG : List Nat := [5, 5, 6, 6, 6, 6, 12, 12, 20, 21, 21, 21, 28, 28, 36, 37, 37, 37, 44, 44, 52, 52, 60, 60]
def r2sG : List Nat := [7, 13, 7, 14, 22, 38, 13, 14, 22, 23, 29, 53, 29, 30, 38, 39, 45, 53, 45, 46, 53, 54, 61, 62]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [6618746850567, 13219994076942, 13215715952397, 13220263103758, 22016626599446, 57333620541237, 57264902113077, 40772227700277, 13220532587790, 30812448556814, 48404903036686, 13220262512422]
def xsM : List Nat := roots_f2v1.map (· &&& dom_f2v1)
def goalM : Nat := goal_f2v1 &&& dom_f2v1
def NN : Nat → Nat
  | 4 => 19
  | 5 => 87
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xf9e8d541d5b30864cd685e4fc49f5317b6cdddfcb5b3dce095d5bf076d3e42395ee66a24538d96cd45a1fc812c44df5b24f3cfc01e70901d177b13651449781d0b178057016b3e24015e52e7
  | 5, 0, 0 => 0xc92b78a1c86378ccc334c1a6c2ac0fd8bbe3b20bb9fa9ba9b970345ab0a18f54a338c3aca20762a29fcbfbfe9d9aceb59cdfa9449c14b02999a61b14993b7629985b206f90d8b78c865d7dc8861a6dd881ee50c77b8a4a0870b2afda6c3e1e6f659007b7635d339661bcddf560e355085fdaf0045c317dee5b0f73595ab86d8959d6ea7e54450f5f536f4e724ca3bf2b4c250c944b5cebed4b300dda44fa4f8d35b2a7663535cb89346ad26e33ec0cac2ce72ab82cc5a1522715f18524f3cfc01e70901d1e6dc93d1b597c201aa4f3d01a8e83051a302c290d1b2a980a2ad10a099b52b6097f0784095fd7ef071374dc055aeec2049440b4024a1c2c0069e0a8
  | 5, 0, 1 => 0xfde43486fc8a707cfc6caf3efa75712afa12c1ddf5e100e6f3a54f3ef365959ef2f1c974f1f6ed47ee1eac48e90ef71fe47b2ed9e10bc37fd9894635d702727ed3d0d736d2a8ed77d1ddf45cd1a94263cdb02a6acb0dd270ca9edf70
  | 6, 0, 0 => 0xf365959ef075592de47b2ed9cec4f5cbcca289b1bbe3b20bb080e670a138e22f993e22a596ce178c935c918991655375913b5c7c8f3eb4a28ca3e2b2861a6dd87aaa898c64c3bdfb5f535b175b9ee7b650ea7df43c0674b63535cb89346ad26e2f3b07872d9ab0821e70901d1b2139c113cc6e780f95ed050ae44b06099b52b6049440b4
  | 7, 0, 0 => 0x1e70901d
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000f00000000000f0000000f0000000e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0e0e0e000000000e0e0a0a0e0e0a0a0e0e00000e0e00000e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e000e000e000e000c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a000a0a0a000a0a00000a0a00000a000a000a000a00080808080808080805050505050505050303030303030303000f000f000f000f000f000f00000000000f0000000f000000000f0f00000f0f0000000f0000000f000000000f0f0f0f00000000000f000f0
  | 0, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f080808080f0f0f0f000000000f0f0f0c0f000f000f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f0c0f000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c0c000000000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a000f0f0a000f0f08080f0f08080f0f00000f0f00000f0f00000c0c00000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f000f0c0f000f0a0f0a0f0a0f0a0f080f080f080f080
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcff0ffcc3fffcc30c0cc0000c03000038e3f038e03038000038e03000e0000003c038e0300000000003c000000000000000000038e03038000000e00000e00000000000000fc71fcffffc333cf3f33c000300f000fc0ff03c03f003fff000f3f
  | 0, 1 => 0xffff00fff0c0fff000ffc03cffc000ffc000ffce03ffc000ffc000ffc000fc30c0ffbfc3fc3fc0fc3f00fc30c0fc30c0f03f3cf03f00f00000f03f00f3bf03f03f00f03f00f03f00f00000f00000cc30fccc30c0cc30c0cfbec3cc30c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcdf4efcd37dfcd34cacd0000c03400ffffffffde67ffc820f7bf57f23f10edf7ffdfbecfcd34caa8e3bda8c020a02310882088579e47578800571e42521e00451442008205a861b8571c4232cb3532c820320b100dc0ef00c0250037df000315
  | 0, 1 => 0xffff30fffceafffc20ffebbdffeb30ffe8a8ffde67ffdc62ffca25ffc820fffceaffbfdfff3fdaff3f10ff3fdaff3ccafaffbdfaff30fac820fa3f98f7bf57f73f52f2bf15f23f10f22b10f20800edf7ffedf4eaed37dadfbecfcdb6cf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x39a9260801aa7348100121cc9ba006a38ab24009c7157a80090e52f51a923a319a801c9c934400487327880090e64f51aa73a48728024398bd400487027a80090864f500121c0192006a9caa14
  | 4, 0, 1 => 0x70764f500354e51220024397be4
  | 5, 0, 0 => 0xd539d243940352474729500d4e92062140121cd53af500d53920c2140273a487185009c71248f540353a3818756a9ce921c6980273a48736500d538e0c1d40354e387a454e7490e346180354e74908500d4e921ca140351c7492b5
  | 5, 0, 1 => 0xd4ea7245d40272438e3d5009c735248d40272474737500487013ac940121c9d93d500d490e061940351c9c922500d471248c940353a48703500d53921c1940354e4852156a48e8e4ecd80354e74715500d4e8e20b94000243993d4
  | 5, 0, 2 => 0x9c90e3a0140271c1cebd500d539d126940273a48701500487323af540272438305500d490e0c1140273a480885009c90e3a15401d1cd492656a9ce89246980271c74939500d539d24515a923ac870c6009ce8e021d40352438e845
  | 5, 0, 3 => 0x9ceb5246540352438532500487273af140273a486b85009c90e3af540121cc9abd500d47073ac9401d1cd492d5007490e4af940272420ebd5009c90e14f5401d1c9c93a5007490e020d402724380865009ce8e22ed40272438e9e5
  | 5, 0, 4 => 0xd539d1c1d5a923ac87336007472724b15a9d24693aa66a7490e345980352438eb256a9c90e344d80354e74388500487353ac540352438e82500487033af54027243833d500d53921c8140353a485aa5249c72a3af580352420eb25
  | 5, 0, 5 => 0x353a4871654e7491a6ae180352438db2500d490e0cc940352438e9f500d53921c4d5a921ca8eb26
  | 6, 0, 0 => 0x4e749351c359aa7247470a66a7490e4e0d93921cd4ebd64e749351ce180353a48703500d53921c195aa73a4870866a749271ca980354e7490e54e7490e6a0593921cd4e9c66a749271c2d9a921c9ceb266a9ce921c6980354e749085
  | 6, 0, 1 => 0x3a487354e9580352438eb256a9ce8e241d9aa71c749246009c90e3af55a9d1c9c91066a9ce921c25939d1cd493b66a7472724b99a921c9ce9b66a9c90e3a199aa71c7490f64e7473524458e921cd53be6009ce921c055aa724747216
  | 6, 0, 2 => 0x354e747075
  | 7, 0, 0 => 0x354e7490e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 24 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 24 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 63 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 63 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f2v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v1 == dom_f2v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v1 goalM u ys) : RunD dom_f2v1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
theorem z5_80 : ∀ i, 80 ≤ i → i < 87 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 80 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 87 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_f2v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f2v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v1 roots_f2v1 goal_f2v1 8 := by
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

theorem low_f2v1 : Lower dom_f2v1 roots_f2v1 goal_f2v1 8 := S_f2v1.noCircuit

def dom_f3v0 : Nat := 0xff00ff00ff00ff
def goal_f3v0 : Nat := 0xeaeaeac0eac8e880
def roots_f3v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f3v0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (6, 7), (6, 22), (6, 38), (17, 19), (17, 49), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (33, 49), (34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [3, 3, 5, 6, 6, 6, 17, 17, 18, 18, 20, 21, 21, 33, 34, 35, 35, 36, 37, 37, 48, 50, 50, 52, 52]
def r2sG : List Nat := [7, 19, 7, 7, 22, 38, 19, 49, 19, 22, 22, 23, 53, 49, 38, 39, 51, 38, 39, 53, 49, 51, 54, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [6610258105095, 19817030682390, 6619420235271, 19865099376147, 19804196308755]
def xsM : List Nat := roots_f3v0.map (· &&& dom_f3v0)
def goalM : Nat := goal_f3v0 &&& dom_f3v0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa5e2e6eb
  | 5, 0, 0 => 0xfc6186b5b36517d0a5e2e6eb27b801ee236d2b7b2352f7d611927a610ed4e76f
  | 6, 0, 0 => 0xa5e2e6eb
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00c000c000c000c000aa00aa00aa00aa00aa000000aa000000550055005500550033003300330033000f000f000f000f000000ff000000ff0000000000ff00ff
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007c07f031c387861c33b00001c036e31c003181f24738cf1e621c78f0c1fc07e001fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8507e4ff4b9dbc7b67cf7fa3671eaf6e73d7273854246304c18400c487080d805a000f5f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb14244065
  | 5, 0, 0 => 0x2c5091011400b14184075002c5091019400a12203005002c5080c09400b12203015002c5090c0d458910283056
  | 6, 0, 0 => 0xb14244065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 25 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 25 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 12 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 12 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f3v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f3v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f3v0 == dom_f3v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f3v0 goalM u ys) : RunD dom_f3v0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f3v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_f3v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f3v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f3v0 roots_f3v0 goal_f3v0 7 := by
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

theorem low_f3v0 : Lower dom_f3v0 roots_f3v0 goal_f3v0 7 := S_f3v0.noCircuit

def dom_f3v1 : Nat := 0xff00ff00ff00ff00
def goal_f3v1 : Nat := 0xeaeaeac0eac8e880
def roots_f3v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f3v1
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [9, 9, 9, 9, 10, 10, 12, 12, 24, 26, 26, 28, 28, 40, 42, 42, 44, 44, 56, 58, 58, 60, 60]
def r2sG : List Nat := [11, 13, 25, 41, 11, 14, 13, 14, 25, 27, 30, 29, 30, 41, 43, 46, 45, 46, 57, 59, 62, 61, 62]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [11033973230859, 13232962931469]
def xsM : List Nat := roots_f3v1.map (· &&& dom_f3v1)
def goalM : Nat := goal_f3v1 &&& dom_f3v1
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd912967101da1bf3
  | 5, 0, 0 => 0xd9129671
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff000000ff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa00
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fff807fe000f83e018c6300c631800000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff867fe008f83e09ce738ad6b58ad6b5f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2030404028004040054
  | 5, 0, 0 => 0x406080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 23 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 23 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f3v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f3v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f3v1 == dom_f3v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f3v1 goalM u ys) : RunD dom_f3v1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f3v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f3v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f3v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f3v1 roots_f3v1 goal_f3v1 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f3v1 goal_f3v1 := by
    have h0 : isConstB dom_f3v1 goal_f3v1 = false := by decide +kernel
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
end S_f3v1

theorem low_f3v1 : Lower dom_f3v1 roots_f3v1 goal_f3v1 6 := S_f3v1.noCircuit

def dom_f4v0 : Nat := 0xffff0000ffff
def goal_f4v0 : Nat := 0xeaeaeac0eac8e880
def roots_f4v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

namespace S_f4v0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 34, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 38, 11, 13, 41, 11, 14, 13, 14, 41, 38, 39, 43, 38, 39, 45, 41, 43, 46, 45, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [5510594890503, 6610123361031, 6618746850567, 11033973230859, 9917130540813, 13233501572621, 13220532587790, 11034511871499, 11021475777294, 37409318833446, 11008102762251, 6619285294343, 6610661804807, 9909111162635]
def xsM : List Nat := roots_f4v0.map (· &&& dom_f4v0)
def goalM : Nat := goal_f4v0 &&& dom_f4v0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 43
  | 6 => 31
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3b576e79
  | 5, 0, 0 => 0xfdcc5a23e2a538cde14790c3ddfd62dfd975ad84d51358c8d4683e24cec1e1d5cc33711ecb17515ec5ac41f6c4efad0fa835d8cba3ae237098fa57c19185cfda7fec20777c1ba1ea7bde9db27b86ccb678fd1a207167d63b6ce020e06b6a5fa757be753e506e7f2e4617139e3b576e7937bfde28362a5f563029c4c72feb7fd12f9f757d1e84921819fcdcbd16b4c83a15d6ddb4137fdc2e0f49110e0af1ee9b0a53b1a8058fe465035bd33d
  | 6, 0, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd975ad84d37ae575d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058fe465058847cc05616d1d
  | 7, 0, 0 => 0x3b576e79
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff00000000000000fcfc0000fcfc0000fafa0000fafa0000fafa000000000000fa000000fa000000f0f00000f0f00000f0f0000000000000f0c00000f0c00000f0000000f0000000eeee0000eeee0000eeee000000000000ee000000ee000000e0e00000e0e00000cccc0000cccc0000cccc000000000000ccc00000ccc00000cc000000cc000000c8c80000c8c80000c0c00000c0c00000aaaa0000aaaa0000aaaa000000000000aaa00000aaa00000aa880000aa880000aa000000aa000000a0a00000a0a000008888000088880000555500005555000033330000333300000f0f00000f0f000000ff000000ff000000000000ffff
  | 0, 1 => 0xffff0000ff000000ffff0000f0f00000ffff0000f0000000ffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff0000a0a00000ffff000088880000ffff000000000000fff00000fff00000fff0000000000000ffcc0000ffcc0000ffcc000000000000ffaa0000ffaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe03e00000f7ef1ff1f73ffc7d0003003380c70c1f31c0000c00c1c300300036f3ffcdbc0003003e0018007c30e31ccc3800030031c0c00c0000c01cc00007006d0e3c1b40000600e300303830000e0018000c00c000fe4bc70cf1ce30e3cf8307f01fc003fff
  | 0, 1 => 0xffffe03fff07cfffc003ffcc73fff3003ffc38ffff0033ffc003fff0003fc3ffcff00003e3bff3f8e0003fb7f8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc9feabf24200f7ef7fffffffffff0903f27faae76e5f79d8040e76e5f7903928fffffffffc240fc9feab9db97db3eb3decf8040b3eb3dec22ca2b3eb3de8da8755ed5e7d7b42005ed5e7d7b579f5c95e2919111d12c125e84a8604c14c206246820360154003dbf
  | 0, 1 => 0xfffffabfffb7dfffeda3ffeef7fffbb8bffd7dffff4d77ffc6d7fff0903fffffffff0903fffffffff0903fb7fbf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x253e6488b5
  | 5, 0, 0 => 0x94f99222d4025227cc895006459f22854025327c88850094f99163540253e4431c50094c8b020d401f322c0035009459f225d4011167ccab5007c88b30b140253e2c1035007cc9116514011167cca350094f992211401f32445a65
  | 5, 0, 1 => 0x94c91164d402532440845007cc91001140253e441045007c899169d4025222cb245006488b000540253e6458350094f8b1875402532443a05009488b0209401f222c0025007cc8b20a9401f226459b50094f91164940253e641845
  | 5, 0, 2 => 0x25167cc8f54a4458732598019222cf2d50094c911605401f32445805006459f22a5401f324452850094f91160940253e6429550094c8b1c894025226459a5
  | 6, 0, 0 => 0x3e6488b4a0180253e6458353e648a516a19299227c5a064a6459f2239929f322c88363e645a522a99299167c8a260094f99222d4f911694c9863e648a51629929f324458564a7c88b320980253e6488454a4459f32598f911694cac6
  | 6, 0, 1 => 0x129f166488c632445a53eb59299227c58760094c911605529f22645866007cc9116014f99169489064a7cc91161180253e4458254a7c59922759291167cca464a6488b3e058c911694f9e64a7c8991671929f32445956
  | 7, 0, 0 => 0x253e6488b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 26 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 26 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 46 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 46 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f4v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f4v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f4v0 == dom_f4v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f4v0 goalM u ys) : RunD dom_f4v0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f4v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 43 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 43 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_f4v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f4v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f4v0 roots_f4v0 goal_f4v0 8 := by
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

theorem low_f4v0 : Lower dom_f4v0 roots_f4v0 goal_f4v0 8 := S_f4v0.noCircuit

def dom_f5v0 : Nat := 0xffffffff
def goal_f5v0 : Nat := 0xeaeaeac0eac8e880
def roots_f5v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_f5v0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 18, 18, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [7, 11, 19, 7, 13, 7, 14, 22, 11, 13, 25, 11, 14, 13, 14, 19, 25, 19, 22, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [5510594890503, 6610123361031, 6618746850567, 9917130540813, 9908574291723, 11008102762251, 13220263103758, 13233232088589, 19817030682390, 18730403957529, 11034242387467, 18704735210259, 19864695150099, 19804196308755, 6619015810311, 30812248017686, 28626427710731, 11020937135886, 9908776013067, 6610257907207, 6610391796487, 6618697239303, 6618848039687]
def xsM : List Nat := roots_f5v0.map (· &&& dom_f5v0)
def goalM : Nat := goal_f5v0 &&& dom_f5v0
def NN : Nat → Nat
  | 4 => 41
  | 5 => 357
  | 6 => 419
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xfedf6901fb7b197cfb4bc04afadf679ff2ce1a4be4251acae06bdfa5d88cf20bd53c3910c918927cc2b00334c1fc036fbb627323ae65bdf59b1e631d960e99f29511b840950713259161d1649005afeb7a09299375693e4772e3a25a65c6e9d263ec75bd5684f388567b1d0e407c6ca53164b9b01f16380d1e489d4d1d2275031c77b5a01ad58234156f6316135f48861241133f0964c278080a0a08063fd3120625166f
  | 5, 0, 0 => 0x2c2cabb82a7db65b28febe8f28cc8cd3288871c127d9e5d027b9bfe126b5479225500662251a9bf72515df97249b183d23f540642290e446214d428b1f16380d1e33f1491e14c3041d85073f1d0d7b201cf440ea1b49a3511b45cb371ae126f51ad256f21a2e259a19d4704318afffba1827239317f8b54a17ac2d6f16babfbc16ac27f016145c7415d708f514e17f6b144dd237137692ce12b8615112a81bdc11e737420ef46d2c0dc07dda0c3ac9150ad56f0d0ac1b00909d43ae409b3068008d8769f08beeedb087b1dd70871e9ba081afafc07c7887a072515d9069d026905b8196304f932e6033350e5025dc5c702440df000f573c300b739ce002a5a39
  | 5, 0, 1 => 0x52b9fb645193853b508ba2f15051f0284fc2540e4faf070a4fa2a9644f8e5b594f6731104eaaae714c8ec1674c35739b4c06f15e4b4887044ac2208649a10af349492b1148fdad43488542c2472e25f746743057466d415d451c49c743da194e43d8208c43a72c2a42c5e9364247382a41f0a53841d7ccde4182401c40f5e440406389c03ffcf3d43f5c07b13f47ba243df3d68c3d6c7c5d3cf96d553c3888bb3c1d744f3c04827f3b27f2453b12b7d23a8e0deb37be540737934907373ed04d364724a53610233435d93f853514719335130182346e918a33bf1dea33752c433333773132f3ca58311bdd292f1ece9a2e3ae20c2e29f9062da2906d2c838879
  | 5, 0, 2 => 0x801559427f95d5887f482aa17ebf556f7dbee1377d0bd08f7b2acea17afa3a727acf74257a38d9cf79ec51b079e457ac79cd6bc9797721737874fdbd76f70c6476e8c13776a966e375c9994275611ce67534290974dfdeb17477aaea7368a1d67321e0de720a3b4170e1439270c581d07058a8446f23e7886db928d66d86c0236ba18ece6a68187f68afaaab68753722684073cb6804c3ed669ec37465b0c45f6471a6b0633f9436623f7186612db6235f84236f5f80e6155e3eb30f5e2e0e305c3d6f005bf0452f5b0f668c5adce138599be9b258f770b158a5031658a222a75641e6f0554f6acd550d7fce5493a5435461d1ea53f9558e533586df53045208
  | 5, 0, 3 => 0xb5213178b49b635db41bdfa3b2e59a62b0b0bd70b068492cb00ac050ae8e567cad31ae37ac35d8d0ab6ecb52aa66aabba9e72701a7a7eaf9a6d1576fa69f33f1a690455ca63a8704a63a09b4a57d1fdca46ad70ea2a6acaca24f5adfa23928b7a1d3893fa1c7d9449ff28ba39f79acb89d7332579d11554f9cd919da9c5b8cba99b3e28598b3bfd5989ce8d7983e05cb980470159785e30f9777191e970c960a956fa9a6936d9e2392b4184b922dcfdc91787d2a8f9570a78f6e0b358ea5022f8c4efcb68c1936e08acfdfff8a008c0588c0f0ca887f5fa98616f7b385b1064884e23dbb83f7b9de836dfe32825e80c881b3d79c819b5f2380a2d5e28070fc6a
  | 5, 0, 4 => 0xe36f5627e2ad81f8e2572bc4e22d9c9ee115f701e0c3f1ace05b7550e05a3cc6dcbeda5cdb72e8f3db59c1c8da89d9f0da5c3dc9d9652b0ad8f0e129d85cdc1fd7cbe3bad6ba86dbd68f390ad4268c8ad33acc35d3229a7cd32203add3150e8dcf148d78ceae1260ce52c4face39eca0cdf71ee9cd411603cd39c9f0cc4ae8cdcaef5cd6c9061393c87f9411c831c481c562d5cac5316579c51bba08c455e448c41e0c58c40533fec3afb5d6c36bcc95c3493687c32fa09cc305114ec26a5805c1e36d3bc15454a7bf55ea1abdd23469bd3be33bba9d01ceba7ce3b7ba1b872dba0b219bb9cddc46b921b422b9147de5b8166ad9b60ad86ab5a4bdc2b57fec17
  | 5, 0, 5 => 0xff279f43fead6d16f9e8dfe5f9b4d14ff9541c03f8e9e7faf83a821df7dfc4a2f763577ef6f65b19f6250348f617c8c6f489cb05f333b5c6f22f501df00dcaedefe06fbaefb42743ef7ad23bef211502eea19148ee981ab0ed033c7beceef9a1ec1085feebf9cdd9ebebf0d0eb9264c1eb109447ea902df2e9a4b474e7bfa2fae7580b59e6fe30bee6992cd1e46cd8a6e3f68882
  | 6, 0, 0 => 0x2a7c12ed29d57b0529bbdef927bebc3027b9bfe12610100d25bdec56258c480e251e67732515df9724daf21d221681752200a8ef21c99be521c6893b21a8620b205f4d0c202fbf561fe940211f16380d1e69702e1e50a10f1e3bac671e2ba0b81e29e5df1e2551cb1ceeb5ef1c27b8bd1b578f6c1b2ce8521949af151773a969162a946a15fb06b4151f252714e17f6b1495c9761463a74f13f52d3d13195c25129dfe451288ee2a117fcf9b116b79041070a54c105d54730d59fc0a0ae759fb0a03e2b509e2bbbd0974d4bb090f6918090d6eb40752e6ef0728aace07080969055409fa042f0bce03732ac503254368019d2ee600dfd255002ac174001d64ce
  | 6, 0, 1 => 0x5193853b5171b7b950ce08e54fa971294f96a2a94f6aa5084f6731104e94281c4c6898454c67d2ee4c17dab44bb75dea4ad7f59e49a52f424975830c47e1d63d47dfadaf47bdfd5c472e25f7466d415d46261df444686d6243e3189343932059431deb01428d03544188c1e53fd137863f63e2d23f4a3df73f47ba243f1826db3e4f75373e49a4933c94afaa3b1e5a1b39a98732377f2b043623390134b1055a34b0cb8f34868e873414ebf1340a509433d80d653333773132d3405c3216e1eb315e8b5630b117c62fe39c9c2eb518e42e71161b2e29f9062e0794482d8b7e212d3da6d82d2c60c42cde55712c56ab272c4f21532c3561912b5c14482b00d0ed
  | 6, 0, 2 => 0x778f0ba9776eabe0770f4e3f764585d575ff193a75d4341275294717736c0bfb7308fdf9712a8d656f92c96d6f89a1c16f367d346ec079dc6e312aad6d5a53076caf61d76bf2120f6be43cfb6b17bd386add4a646ad94e7569478eab66bb133665d90366656abff2648bc13a6432baff63f4caac62f7203662c36fa262446dd561b03f6d6029e0ea6011f9b35f9423af5f84236f5e2e0e305cc09c6d5c56672d5c34cd135c2e13b05b4f406c5ab570fb5aa3dacd599be9b258e6f25c58c2679458af9784586544815809953c57f58c90579c512c57647bd9573d8064569c8b9056832b8c564c93565606e48855e50f08556b85ef53b9c92352b9fb64522a38b6
  | 6, 0, 3 => 0x9eb86ca49e13164a9dcd98c69d7cd1db9d5a4f729d4bf3ff99c05aac992ad461992a284c989ce8d797d8addb974979bd9546424994580ad793cd9f949398e0249348e194932c0ffa92b47f7092b4184b92967d7791c7c61d91223d3590b3b74b9069c14a8fd54a878f9570a78f5b40ab8d14c11b8ce78f538c461a4b8bf7695e894af979887f5fa987d829ee87cc21bc8765ed6c86b042d186981ddb863508a885a091e58508766b84691f64840e858a839f2b3c82dce69481788a9180f7dc4880abcf998033d1dc7f95d5887f5dffb97f482aa17f2d989a7f162ddf7d809bfb7d2e058d7cfbddfb7cab4ef27c8480f57b72526d7afa3a727a04c1c178a547bc
  | 6, 0, 4 => 0xc13b0927c079b776bfe4b3a3bf55ea1abeb7bba7bd299b96bce62531bc0693bebaa62ab4ba9d01ceba91efa4b9e3b15eb9ac9224b98e8086b982c026b7fd87f4b799c159b762f0afb74dab72b6ae09a1b58372c9b53566ecb49b635db41bdfa3b331484eb32f8d75b2b1ba1eb1ed5575b066581eaf59c7e4af58523baf19960bae08a91fade2fa2fac6dc52bac6d0390ab95585aaacb8ff0aac2f11eaabbcf99aa9dcc29aa3a14f7a9e72701a99b710ca8c42078a84eabcda7a7eaf9a78f0814a690455ca44cd631a2ce3168a25fa3a0a252f922a23928b7a18c6593a15198b3a1454acba0d53b08a096d74e9ff48b659fd341cf9f9ebb499f5f58909ee86353
  | 6, 0, 5 => 0xec4ef7f4ec16e3e1eba9b53beba23326eb523aecea902df2ea5995a1e9a3dbc4e73aa1c6e6a1530fe67ee6c5e5c07ab4e5514195e4063d6fe39fa026e269044ae214b9b9e20eb7c4e0ea08dee0c3f1ace05b7550e00db7c6de666465de17f42ade1698dfdc6c9a6ddc072e4ed96ae784d8f0e129d8d3f1efd8534a6bd850eaa1d8344ba8d6950074d5d7a2ced55cb1a2d4affca1d4876499d4201d1ed36f260fd33acc35d1cf2b62cf093724cf07b5a9ceef2316ce900a5ece52c4face39eca0cd39c9f0cce2aacdcba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9c2cb20c9b67325c5375be9c522e6d0c4ba6a74c459b9f3c3e14ac6c1ba8ce1
  | 6, 0, 6 => 0xffbd0d8effae031bfed8b612feb6f4a5fe96cb13fe66fc6bfd9f3052fc4bc64afb6ff64ffa9d9133f9e8dfe5f9b19b2bf9818a2df93d6d4cf85151b8f7c77553f7af5776f65e095df62828bdf609668af53d8cc4f51082ecf414f67ff414322bf2c3a399f1e8a254f16c2f4cf1063df3ef362d54eea19148ee9983a6ee3af611ee22fab7ed2257f0ecfb3426
  | 7, 0, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b8fd54a877f5dffb962f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0, 0 => 0x1f16380d
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050f0f000000000505050500000000030303030000000000ffffff0000000000ffff000000000000ff00ff0000000000ff00000000000000fa00fa0000000000f000f00000000000ee00ee0000000000cc00cc0000000000aa00aa0000000000550055000000000033ffff00000000003300ff000000000033003300000000000f000f000000000000ffff000000000000ffcc000000000000ff00000000000000fafa000000000000f0f0000000000000eeee000000000000cccc000000000000aaaa0000000000005f5f000000000000555500000000000033ff00000000000033330000000000000fff0000000000000f0f00000000000000ff
  | 0, 1 => 0x373737370000000033ff33ff0000000033ff00000000000033cc33cc000000003333ffff000000003333cccc00000000333333330000000033330000000000003300ff000000000033003300000000003232323200000000303030300000000022222222000000001f1f1f1f0000000011ff11ff000000001111ffff0000000011111111000000000fff0fff000000000fff0000000000000ff00ff0000000000f3f0f3f000000000f0fffff000000000f0ff0f0000000000f0f0f0f000000000f0f0000000000000f0c0f0c000000000f000f00000000000e0e0e0e000000000c0c0c0c000000000a0a0a0a0000000005ff05ff000000000505ffff
  | 0, 2 => 0xaa00aa0000000000aa00000000000000a8a8a8a800000000a5a5a5a500000000a0a0ffff00000000a0a0a0a000000000a0a0000000000000a000a0000000000099999999000000008888888800000000888800000000000088008800000000008080808000000000777777770000000066666666000000005f5f5f5f000000005f5f0000000000005a5a5a5a0000000055ff55ff0000000055aa55aa0000000055775577000000005555ffff000000005555aaaa0000000055555555000000005555000000000000554455440000000055005500000000005050f0f000000000505050500000000044444444000000003f3f3f3f000000003c3c3c3c
  | 0, 3 => 0xcc88cc8800000000cc33cc3300000000cc00ffff00000000cc00cc0000000000cc00000000000000c8c8c8c800000000c3c3c3c300000000c0c0f0f000000000c0c0c0c000000000c0c0000000000000c000c00000000000bbbbbbbb00000000afafafaf00000000afaf0f0f00000000aaffaaff00000000aaff000000000000aabbaabb00000000aaaaffff00000000aaaaaaaa00000000aaaaaaa000000000aaaaaa8800000000aaaaaa0000000000aaaaa8a800000000aaaaa0a000000000aaaa888800000000aaaa555500000000aaaa000000000000aaa8aaa800000000aaa0aaa000000000aa88aa8800000000aa55aa5500000000aa00ff00
  | 0, 4 => 0xeecceecc00000000eecccccc00000000eecc000000000000eeaaeeaa00000000ee00ee0000000000ecececec00000000eccceccc00000000eaeaeaea00000000eaeaaaaa00000000eaea000000000000eaaaeaaa00000000ea00ea0000000000e0e0e0e000000000e0c0e0c000000000dddddddd00000000cfcfcfcf00000000cfcf000000000000cdcdcdcd00000000ccffccff00000000ccff00ff00000000ccccffff00000000cccccccc00000000ccccccc000000000cccccc8800000000cccccc0000000000ccccc8c800000000ccccc0c000000000cccc888800000000cccc333300000000cccc000000000000ccc8ccc800000000ccc0ccc0
  | 0, 5 => 0xfaaafaaa00000000fa00fa0000000000f8f8f8f800000000f8f8f0f000000000f8f0f8f000000000f5f5f5f500000000f3f3f3f300000000f3f3f0f000000000f1f1f1f100000000f0fff0ff00000000f0f3f0f300000000f0f0ffff00000000f0f0f0f000000000f0f0f0c000000000f0f0f0a000000000f0f0f00000000000f0f0e0e000000000f0f0c0c000000000f0f0a0a000000000f0f00f0f00000000f0f0000000000000f0e0f0e000000000f0c0f0c000000000f0a0f0a000000000f00ff00f00000000f000ffff00000000f000f00000000000f000000000000000eeeeeeee00000000eeeecccc00000000eeeeaaaa00000000eeee0000
  | 0, 6 => 0xff55ff5500000000ff55ff0000000000ff33ff3300000000ff11ff1100000000ff0fff0f00000000ff05ff0500000000ff00ffff00000000ff00ff0000000000ff00fc0000000000ff00fa0000000000ff00f00000000000ff00ee0000000000ff00cc0000000000ff00aa0000000000ff0000ff00000000ff00000000000000fefefefe00000000fefe000000000000fe00fe0000000000fcfcfcfc00000000fcfcf0f000000000fcfccccc00000000fcfc000000000000fcf0fcf000000000fcccfccc00000000fc00fc0000000000fafafafa00000000fafaf0f000000000fafaaaaa00000000fafa000000000000faf0faf000000000faf0f0f0
  | 0, 7 => 0xffff333300000000ffff303000000000ffff111100000000ffff0f0f00000000ffff050500000000ffff00ff00000000ffff003300000000ffff000000000000fffcfffc00000000fffc000000000000fffafffa00000000fffa000000000000fff0fff000000000fff0ff0000000000fff0f0f000000000fff0000000000000ffeeffee00000000ffee000000000000ffccffcc00000000ffccff0000000000ffcccccc00000000ffcc000000000000ffc0ffc000000000ffc0ff0000000000ffaaffaa00000000ffaaff0000000000ffaaaaaa00000000ffaa000000000000ffa0ffa000000000ff88ff8800000000ff88ff0000000000ff80ff80
  | 0, 8 => 0xfffffff000000000ffffffcc00000000ffffffaa00000000ffffff0000000000fffffcfc00000000fffffc0000000000fffffafa00000000fffff0f000000000fffff0a000000000fffff00000000000ffffeeee00000000ffffcccc00000000ffffcc0000000000ffffc0c000000000ffffc00000000000ffffaaaa00000000ffffaa0000000000ffffa0a000000000ffffa00000000000ffff888800000000ffff880000000000ffff808000000000ffff555500000000ffff5500
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38c3e0e718600020c38003fffff07ffe000fe03fc1fc00003980ff07001f00de03fc030073831801f01c01c00e7fffc1cc07f839801800f000e001fffc003ff38007f00000cffe00183e0000fff80018e70000e3e001ff9c003c7000067ff000ce300007ffc000f8380000ff
  | 0, 1 => 0xffffe319ff9fff3fc00064667e7cf3ffff9e6639f3cf38c6798000c80fe019019c031cf38c63860180630e31f3ffc1f3ff07fe487fffc90c0007fe7ffcffc0001f81ff83ff3e3e71ffffce3f07c1c79f0738f00007187c1ce00f801879f0730c300e0061c1cffcc7f9c67fff
  | 0, 2 => 0xe00000000018000f9f61818060fffe0c000601800000000000c90c00e000001c00000000000000000001fffffe0dbcffc7cfffe7f9f00018279f9ffffc7fff1f81fffff1f1f39ffffe7038ffce78e0f9c0001f19e383e03c0060860f8c10c1c06186383ffff8ffbe781f
  | 0, 3 => 0x300300e6e66060c03fff98018003000000000039c20c3f000060f800001c00000000000000679e71f3ef3e3e7de7c1c1fc3ff83f80000730e3e0c7fffc18c38f83187180630e0e0c61c0018c00f8318018063000e0c7e38018c000030071f0600e300001c1c0703f00007f00
  | 0, 4 => 0x30c3fce618639cc300001b19f1f3003e006d863fcc30c7383187ff0630e3e0c6000018c38f800070006001f00000383e73c739c79fe738f0000718639cdfcc7f9bf80ff30cfffe618639cc30c70186180730c3000618039cc30070186000730cce306180000c00c7398018e0
  | 0, 5 => 0xc63ce3f8019c031c307fe3860f8c70c1f1ff9e3e33cf3fc679e0f8cf0c1f18ff83ff1cf07c6387fffc70c1f18e183831c300c6386000c7001f18e003831c000c6381f07c7000018c183e30030706306018c0fc00f801ffff003000600000036f3ffe6de639cdbc38f9b78000
  | 0, 6 => 0xf9cffc1f39fc03fcff8c7c87f00f8ffe0ff19fc03e03ffffc07f00f80f001f019c03e030007c01f00f803001f001c03e0007ffc00000f7fffffefe0003c03f807be78fff7cc1f1ef8639fdf00007b878f8f0cf1cfe01e0031cf3ffe39e0f8c730e3f8e600031c33fc63860f8
  | 0, 7 => 0xfffce31fff8063fff0007ff9f07fff3001ffe03ffffc00c7ff8000ffcffffff80003fcffffff98000ff0fff1fe1fc03fc307c7f80000feffffffde0003e33ff3fc67f00f8c31cff180003e03ff07c07f00fe3fe3ffc7fc03f8c38fff18000fe0fe31f01fc1fe03f807c07f00
  | 0, 8 => 0xffffff1fffff9fffff8ffffff00ffff1fffffe003fff3fffffe0f8fffc031fff8003ffcffffff98e7fff3001ffe0383ffc0007ff871ffff0e01ffe0063ffc0007ff8007fff0001ffe0003fffc707fff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1204000000020820001efbff03df7ac07a02b40f404201e80ad038015207a02b40f4056812802d0180100001edec00001480000000050008001edec003dbd8007b52000f6f6001c9e4003dbd800596b000567600165080028200002239000442000024ac0004810000029
  | 0, 1 => 0x4c24c209fe9af53fc24227fa6bd4c2fef698575ad30930826104004c2fea4984984130930822022104c24c2030e34180f40568007b7b000000037e36bc6fc2420dd0dab1871a0c30ffdfc61fb3e8c38d06187080830e34186086810c38d06105120c30e34180f40568007b7b
  | 0, 2 => 0x5c25e24b84100159559fa302239460f6f68c088e51800002202210125125e24a24bc49400208009020200053db5db43b6bb685cfddc6b9f090973f771a8f6876d12d06da18a181431efee8615ddd0c50c0a180101431430280282050c72f9a18a181431430171d78b2a2ab16
  | 0, 3 => 0xb25b2df601650ac03dbdd805942b00000167b67beaeaa74d1c72f9a38a1d347002028028202f3af3f5e75e7ebce34197fd7dfaff84845e75e7ebcffdfd79d79faf3af3f5e75e7ebcebc5979d79faf3a63d5e71a5ebcf511179c2022f3af3f5e25e76bcebcfd7697c92e17f52
  | 0, 4 => 0xffffffffff77bfffc2427f3ff7ffc2fea5efbefffdf7dffffffffffff5f7fffe1213f9ffbffe17f52e78e5f3cf1cbe6cf6cf7ddfddefbbf090967b67becf6cf7d9e80adb3df7ff67b67becf6cf7d9ed9efb3db38d67b67becf6876d9e89afb3d452967a0212cf6cf7d9c59eb
  | 0, 5 => 0xfe7fefff85fd4bdf7dfffbef2fdf78f7f7cf1cbe7bebb7cf7d76f9e78e5f3cfbcbf79e397cf3c7bfbe78e5f3cf1cbe79e397cf3c72d0e78e5f3cf143a79e115cf3c0982e780101cf1cbe79e397cf307279e45e4a9c81edef9039287200000ffffffffff77bfffd7dffff8484
  | 0, 6 => 0xfdaffa5fb5ff4bf0bfa97e17f52fc7feadf85fd4bf0bfbdfe17f52fc2fea5f85fd4bf0bb287e17f52fc2ba85f84bc4bf08214fe10400fffffffffe1213f0bfa97befbfff7de5fbefb67bfdf40427bc7bfbf7df7ffe81ed4bffffffffff6fdfff5f7fffe1213febffdffd76f9
  | 0, 7 => 0xfff4d29ffe9a53ffc2427ff8d86fff0909ffe12b7ffc2427ff8484fffffffffe1213fffffffff8484ffafff7ff5ff4bfebb7cffd0480fffffffffe1213fffffffffffd6fffbbdfffe1213febffdffd7fd2fe7fefffcffd5bf9d79fff38404fe2fef7fcffdfff9ffab7f17f7b
  | 0, 8 => 0xfffffffffffffffffffffffffd6ffffffffffff5bffffffffff6fdfffedfbfffdb53fffffffffddeffffbb8dfff53b7ffea627ffafbffff5f2dffe9af7ffd34a7ff8daffff1b0dffe12b7ffea627ffd4c4
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2cdf087312001f0b3369f9000d83d1b60c8006c22942c447c361668a36a801f08a368b1000f86c2289c80059a28da1b4001b514c4762001666d4f451000b3311f1d4800599b53f0b400361668a24a001b0b345199000f86c2cca2800599b544ec4
  | 4, 0, 1 => 0x2ccc48a85a001f0b345185000f859a28988006c2ccda3a4003e0c47c54a001f07a2d2f9000d84525e208007c360da79400361146d562001f0d8369010006d549f1d48007c24cac9b400361f0683d2001669b2b281000b3451b5a28007c36166574
  | 4, 0, 2 => 0x6c228da294003e1666d1e2001f0d845171000d8452620c8006c1e8b4c24003e1146d53a00114be2d309000d849959408006c2ccda834
  | 5, 0, 0 => 0x228da2868451400f859a28265f5002cd146d7c351400d8599b4108b5003e1146d49a6d4006d453b1671050036114b33693d400d85999514a15003e166ed311f1400d8452ccda205003e1b0392d315400d8451b414b45003e1b08a36add400b3451b536a05003e1b08a312a5400d859a28da305
  | 5, 0, 1 => 0x361668a36bf5400f8369ddb0c75003e1666d5f0e5400d859a2890f8500361660e2b28d400d8450a0cb085003e114c55f169400b336869050c5003e1146d498694006d59a29f0d75003e0da283e3b5400f8598e4bee7500360da8a41311400b3451b5401a5003e1b0b32928d4006d6c229f0b25
  | 5, 0, 2 => 0x3e0da1a3bb31400b336b610f0c500361660e1c921400f859a28c41a5002cdb06d7c279400f8451b5362850036072b336c19400f8450685048500361146559b0d4006d1cb61670e5003e166d84512d400f86c228a0c550036114c52d419400b3451b5f0e15003e114b336885400f86c2ccda3f5
  | 5, 0, 3 => 0x228dad859a99400b336be10eed5002cdb08a75121400b3453e0da60500361146d59c09400b336b611404500361666d070e5400d859a280a65500361666d1dc31400f86c314f45a5003e1146d0d0a1400d845038b4c55002cc90f8453b1400b336be114115002ccdaf8450dd400f86c2cd146d5
  | 5, 0, 4 => 0x361666d7c219400b336a29a0ec5003e0dad8450ad400f8599b4f89f500361668a50121400d8451b584285002cd14d824401400d859a2895085002ccda8a6c3a9400d8368e55710500360dab34523d400b336bb4f90b50036072f836b11400b336be114ec5002cd140e2fb9d4da8a3bc41b1146
  | 5, 0, 5 => 0x360da7a7c4414006d59a29b1125003e1669b45159400d8599b514a05002cd146d6c401400d8452ccda0b500361664841431400f86c2292648500360daf81cae1400f86c2ccda355003e1145f59afd400d859a28da09500229666d7c359400f8599b4f4be5002ccda8a75c514008a599b57c0e5
  | 5, 0, 6 => 0x228dab36ac51400f859a288adf5003e1b0483bb31400d8599b5050c5002ccda1a4542d400f86c1b514935001b5668a7c3a1400d8452ccda065002ccdaec45431400f859a28da16500360da8a3b441400b336a29d4ec5002ccda3968451400f836b615239500229666d6c3d1400f859a8d36565
  | 5, 0, 7 => 0x3e1b06d3bb31400f859a29b062500229b06d59c3d400f86c22886ba500360da8a3bc19400f86c2283c5a500361140e36b11400d859a29f0695003e1b08a141214006d451ddb10e500361663932c21400d8453e0da44500361146d13bf1400f86c228da245003e1661a2b28d400d8599b4f40e5
  | 5, 0, 8 => 0x3e1668a26b9d514b3369a1b1146003e1141a2d315400f86c24cda56500361146d143e1400f8451b44adb5002cd146d2f451400f8599b42a8d5002ccda8276431400f8451214af35003e1146d07a95400f86c2cc66745003e1666d4d8e5400f85986872485003e1146d59b81400d859a28da965
  | 5, 0, 9 => 0x360da8a1423d400d845315845a5001b450f8453b1400f86c1b468b95002ccda0e3e3b5400b336a29a714500361146d49a81400b36c228c4ea50036114b33696d4006d6c229520e500360da0e140e5400d8599b406825003e1146d52bcd400d8451b5f0bc5003e1b06d2e9dd400f8599b434395
  | 5, 0, 10 => 0x2cd146d0d1c1400f86c2cc84915002cd146d4d839400b34503834485003e1b08a368c9400f86c16914985003611465624214006d59a29b0f650022834b336c194008a36869670e500361146d59b39400b324361150b500360da8a59bf9400f8452ccdada5001b5b08a750a1400d8599b584395
  | 5, 0, 11 => 0x3e1666d3d069400b3451b41c1a5003e1b0b32b28d400d8453e0da7250036114b336bed4008a599b57cc25002cd146d6c40d400b336b61150b5002ccdaf8452314008a36b6161105002ccdad845035400f8451b566cd500361146d500a1400d8451b402ab500360da8a071e1400f8451b5b0aa5
  | 5, 0, 12 => 0x3e1668a0a1c5400f86c228c428500228da1a55c41400f86c1b4ee9a5002cd146d0cbe9400f86c2cc724850022834f836b11400d8451b585105003e1668a368c5400f859a28bee25003e1b05659a61400f836bb5527c500360da28414314008a6c1b5f0c05002ccdad8453e5400b3451b418d95
  | 5, 0, 13 => 0x3e0da8a54869400f83686850395003e1668a2fb9d400b36c1b5149d5003e114b35f121400d859a288f01500228dac46c451400f86c2cc5e56500361146d61311400f86c1b51492500361666d1cbe1400f8599b47ced5002ccdad8450f5400f86c228b4c5500361666d3d309400f8599b5b0815
  | 5, 0, 14 => 0x228dad859c394006d6c2cdf08950036114c436c21400f86c1b446905002cd141a32c21400b336a09b0eb5003e1146d6c2ed400f8451b566be5003e1668a3f97d400b3368e5f0ec5002ccdad845049400d859a8d4056500361144859c19400b336a29db0b500229666d6c4154008a24361670e5
  | 5, 0, 15 => 0x361144855c41400f86c1b5667a5002cd146d07361400d8599b54039500361668a039b9400d845121f0c4500361666d1c3fd400f8599b4207c536be1b087599dd800b33697d150b5002cd14d8369c1400f86c2ccf448500361668a07121400d8452ccdb065002ccdad8750e5400f86c28d26565
  | 5, 1, 0 => 0x3e1668a6c191400f836b6114b5500361146d55c41400b3451b41c6050036114f83687d400d8453e0dac45003e1b07a369694008a3683834285003e1b06d498e5400f86c0a0aca3500361668a7c25d400b3453e090de500361146d62c19400f836a294ae95451b4beb3884518006d14361150b5
  | 5, 1, 1 => 0x3e1666d1b375400f859920f8ed500360da8a7c2e1400d8452ccd108500229666d61069400f859b60c4395003e166d8451bd4008a6c2cdf06c5002cd144868451400f86c22952485002ccdad8451f5400d8451b455105002cd146d7c379400b33683914ec5003e1b0281c921400f8451b45cf35
  | 5, 1, 2 => 0x228da5f59c39400f86c1b482cc5003e1668a4d921400b36c229f06b5003e1666d3e3b5400f8450a0bee75003e0da3952bcd400d8451b55b10500361146d55b114dad84521d67106002cd146d68451400f836a29b0a9500361146d7c2bd400f8451b42eb65003e1b06d140e5400f8451b54ac15
  | 5, 1, 3 => 0x360daf8451e1400f859a28da945001b5b08a54ba9400d8450a0db06500228da286c439400f8599b5149b5003e1668a0d121400f859a29b0955003e1146d5f0a1400d8451b5260e5003e1b06d0e9dd400b336a29d5145003e0dad845099400b3451b43914500361668a32c21400d8451b587105
  | 5, 1, 4 => 0x2ccda396c42d400d8453e0d0c55001b5668a6c425400f86c22844735003e1668a36b71400f859989147c5003e1666d6c265400f85997d149c5002cd146d0d3e1400f8452ccda18500360da0e3bb31400b336bb5d47c500228daf352c39400b36c228c40e500361140e14121400d836acc72fe5
  | 5, 1, 5 => 0x2cd14627c451400f86c2ccda8e500228dad8598b5400b3451b5b0ee5002cd146d00341400d8599b504a25003e166d8451194008a368394af35002ccda0e0d0e5514f8599a1b05f6002ccda65453b14008a36b61660250036114b361121400f86c1b4eebd5003e1b06d3d0a1400d8451b41c285
  | 5, 1, 6 => 0x8a6c1b5f0b15002ccda8a75069400d8451b566c25002cdb06d7c221400f859959b09f5
  | 6, 0, 0 => 0x36166f8451b4cec007c2cd14d836b9d800f8451b5b01a143001f08a6c1b566a86003e1146d6c2cde6c006c2cd14f836815800d836acd14f864b001b08a599b58ac26002cd14f836b61a4c0059a29b06d7c455800d8598e5f06d32b001f0d85992114a36003e1666d450691ac007c2ccdad845041800f859a28346d2fb001b0b336a281c8b6
  | 6, 0, 1 => 0x3e1b08a5992086c007c361664845159800b3451b5f01a0cb00000f86c2cd14485002cd146d7c36018c006c2ccda0e450e5800d859921f08a413001f0b36c1b5147f6003e1666d6c2282ac00599b5f08a6c3b1800f86c2cd146d4c3001f0b3368e5b07c6003e1666d45361bac00451b450f86c341800f86c2cd146d51b001f0d8368e566cc6
  | 6, 0, 2 => 0x3e1b08a36acc86c007c361668a36959800f86c1b5668a0eb00000f86c2cd146d5002ccda397c36228c006c2cd146d0701d800f8599b5b0391b3001668a36be1b0d9600361666d7c22904c006c1b450f845431800d8451b450f855b001b06d7c2cd14856003e166486c229dac006c1b472f859c41800f86c1b514b35cb001f0d845121665a6
  | 6, 0, 3 => 0x3e1668a24360bec00599b5b08a7c42d800f86c1b51428483001f08a36acdb0db600001b0b33683872a00599b514826c3418008a36b6166f88bb001f0b336b6114ed6003e1b0b3451b45ec00003e1146d0d0a1400d859a281c6d32b001f08a3686966a56003e1b08a242cd8ac007c361665636a8d800f8451b434b3143001f0d8452ccda5a6
  | 6, 0, 4 => 0x3e1146d59b604ac00599b5b08a7c459800d8452ccdaf82cb001f0d859a28da746002cd146d7c03834c00002ccdaf8453b1400f8451b5b0b30bb001b0b3451b546a06002ccdaf845209d8c006c2cc72f836c21800d859a28da0e373001b0b336a29f038600360da0e59a2998c007c36114b336b15800d8453e0da65623001f0d8598e4da486
  | 6, 0, 5 => 0x361666d453e1fec007c361666d45109800d8451b41cb3883001f0b34517cdae76002ccdad8453b5d4c007c360da39599dd800f8599b5b08a46b001f0d8451b546936003e1668a6c1b4bec007c1b5668a6c1d5800f86c2cd1448213001f0d8451b566bd600361666d4122a18c00002ccdad8453a9400b336839b08a3e3001f0d845168dac56
  | 6, 0, 6 => 0x3e1b028451b546c007c361666d1c8cd800006c2ccda8286280000f86c228da935003e1b08a599b4e6c007c22850d836b9d800f8451b54ad879b001f08a368a1b0f36003e1b08a36acd26c007c2ccdad80d0e5800f8452ccdad87ab001668a36839b1146003e1b06d3ba2998c00451b5b0b37c3c1800006c2cd146d502801666d7c36114eb6
  | 6, 0, 7 => 0x1f0b36c228c4a006c228dab37c3f18008a36be166d86ab001b06d451ddf110636acd14777c36228e007c360da7759b31800007c3611428242801b0b345038db08600361668a071b490c007c22890d859a95800f86c2296628243001b0b3451b5f0556003e1666d0d22872c0059a28dad87c065800b3368e5f0d8683001f0d836acd14416
  | 6, 0, 8 => 0x360da287c22904c0059a29f06d6c399800f859b6114ed313001b0b336be114086003e1b06d452cc68c007c1b5b0b345201800d8599b472f8863001f08a36b6166a560036114b336be20cc007c361146d142cd800d8368e5f0b355b001f0b3451b5b0ef600228dad859be21cc006c2cd146d7c435800007c360da77662801f0b3451b434716
  | 6, 0, 9 => 0x361146d7c2cc02c0059a29b06d7c179800f8368a1b08a76b001f06d59a29b0e9600001f08a36a95e6a00003e1666d0d0e5400f8599b5b08a1f3001f0b36c228da9c6003e1146d52acde6c007c361142836969800b345069f06d32b001f0d814228da566003e0dad859a298ec00003e1b08a368a1400d836839668a3bb001b0b3453e01c486
  | 6, 0, 10 => 0x2cd146d32b6228c007c36166564528d800f8451b5b02812b001b0b336be1148b6002cd146d07361a0c007c228dab30d2d9800f8599b4348a3e3001f0d8450a0dac5600360dab3453e0ecc0059a29f0d8369a9800f859a29b04822b001f0d8452ccda226002cd146d0736034c006c2cd146d073e1800f836869668a663001f08a36b6050db6
  | 6, 0, 11 => 0x361668a36be202c006c228da0e59aad800f859a28da1a0a3001668a36869f1146003e1668a6c121bec007c229b06d59b05800f86c2cd1439243001b08a36acc1c0a600228da1a7c2ce20c007c1b5668a6c3dd800f86c228dab367b001666d7c229b0d36003e114286c1b4bec007c2cd146d6c115800d8451b556f8883001b0b3453e091016
  | 6, 0, 12 => 0x3e1b08a368a0e6c007c2cd146d6c37d8000059a28da0e0d2801f0d8599b4728a600001f0d85995946a007c1b5668a6c319800d8453e1666d343001f0b31cb60dae76002cd146d683e228c007c2cd145f6c39d800f8368e5b0b379b001f06d6c22966c8600361668a329b610c00002ccdad84542d400f859a29b06d09b001b0b336839150c6
  | 6, 0, 13 => 0x361668a7c1b40ec00003e1b0b31c921400f8451b4beb352b001b0b345195f1086003e166d836a293ec007c2cd14d8369c5800f8452ccdad85f3001b0b3453e09047600361668a243e0cac0059a2834f836c218008a36ace20d88a3001f0b336b6072dd600361146d5983968c007c2cd141a36921800d836be114b365b001f0d8598e4daa36
  | 6, 0, 14 => 0x3e1668a2b360bec006c228db0859c41800b345360daf883b00000f86c2ccda3950036166f836a2944c006c2ccda397c209800f8451b450d852b001f0d8451b56653600361668a36be08ec006c2cd14f836995800007c361145a62a801f06d0d2cd14776003e1b04859a2998c007c360dab31cae5800f86c228b4b362b001b08a36be050fc6
  | 6, 0, 15 => 0x3e1b08a368a044c00451b41cd859bcd800f8599b5b08a3e3001b08a36be01c2860036114487c2ce20c00451b5f0d859ac18008a36be1b0b378b001f08a599b5b0586003e1666d1cb61dac00003e1668a2fb9d400d859a29f06d373001f0d836acd14cc6003e1b039599b4b4c006c1b5f0b345329800f86c2cc726d2b3001f0b324361147c6
  | 6, 1, 0 => 0x1146d6c2ce1ca006c228da6559aad800f86c2cd146d2eb001b0b307228daa36003e1b0b3368e4e8c00003e114b336af9400b345360daf8723001668a36869f0d06003e1b0b336a28f4c006c1b5f08a59ab9800b345121f0d88a3001b0b336be072386003e1b039599b58ac00599b5b08a7c1ed800f8451b5b0b35b3001668a07360dae76
  | 6, 1, 1 => 0x361668a36be208c00451b434f859aad800f845361666d5fb001f08a599b5b0e36003e1668a6c1b428c0059a28daf86c451800f86c229666d283001f0d859a28da526003e1666d453606cc006c229666d2d419800006c2cd140e242801668a36b601c0c60036114b336be184c007c2cc72d83697d800006c229666d832801b08a36be167106
  | 6, 1, 2 => 0x3e1666d3e361dac007c361668a241b5800d8453e0dab3623001b08a072ccda5a6002cd14f86c1b5cac006c2cc1c8a36959800007c361666d3d280000d859a28da0e5002cd146d6c039b2c006c2ccda0e45209800b3451b5a0d88a3001b0b336be072ff600360dab3453e226c006c2cd14487c421800f8452ccdac55f3001666d0d3e1150c6
  | 6, 1, 3 => 0x361140e599b58ac00599b5150c6c451800f8599b4f88a76b00000d8451b557105003e1b06d59a2846c8a6c1b4bef859c41c00b3451b5f01a7d3001b08a36aad671060036114b336be222c000036114f836b11400b336839b08a76b001f0d8368a114396003e1b04859a28eec006c2cd14f836c21800f8451b5b0b3173001b08a36b15f1106
  | 6, 1, 4 => 0x1f0d8368a072a00599b514ed7c451800b345121f0d8683001f0d836acc72346003e0dad8452cd52c006c22850f836995800f8368e5b0b352b001f0d836acc50396003e1b06d2d228eec0059a281cd83697d800d8451b566f813b001f0b3451b5b09b6003e1668a6c06890c007c2cd146d6c151800f86c1b5668a3bb001f0d8599b58a7a6
  | 6, 1, 5 => 0x36114487c2cd56c006c2ccdaf8070e5800b3451b5f0d8683001f0b345068dae76003e0dad8453b552c007c228da1a59bcd800f86c2cd146d19b001668a36be1b000600001f0b3369f1daa007c360da2845331800f8599b4be8a3e3001f0b3451b5469b6003e1668a36869b0c007c361666d452698000059a28dad08a280000f836b6114a95
  | 6, 1, 6 => 0x361146d143e220c00599b5b08a7c3a9800b3451b5f0d80e300000f859a28da9b500001f0b34506890a006c2ccda6545209800d8451b5f0b3053001f0b336a283415600228dad859a961cc007c361668a24245800b3451b4bef88a3001b0b3243e1150c600001b0b34519610a007c2cc348a36a8d800f8368a1b08a3e3001f0d83695966776
  | 6, 1, 7 => 0x3e1b08a599b43cc00451b5f0b36c3c9800f859869146d2b3001146d0736166a5600361146d072cc50c00003e1668a36869400d859a29f06d253001666d0d3e1148260036166f8451b542c007c361666d45245800d8451b5f0b3153001f08a6c2ccda63600228da287c36228c007c36114b3242e9800d8599b5f08a863001b08a36be166ab6
  | 6, 1, 8 => 0x361666d413e218c007c2cd146d6c389800b336be1b08a43b001f0b36c228da6260036114287c1b610c00451b5b0b37c291800f86c228506d243001668a36b61f0fa6003e1666d0d229dac007c360dab345241800006c228da0e142801b08a36be166b46003e1b08a36acd74c006c2cd146d7c281800f845069666d2d3001b0b336a281c086
  | 6, 1, 9 => 0x3e0da8a3bb614ac007c228dad85983d800f86c1b4508a3bb001b0b336be11403600361666d7c22876c006c229f0b336b0d800d859be0da8a42300000d8452ccdac25002ccdad8451f216c007c228dab30d05d800f86c1b5142811b001f0b345360da4d600360da8a412ce20c007c22834b336b15800d836acd14f8853001b08a7c1b566ad6
  | 6, 1, 10 => 0x6c228daf81409d800f859a2890d873b001f08a2436166f36
  | 7, 0, 0 => 0x7c361666d450e59b0b3451b5f00e6003e1b08a368a15f08a36b6166a567c361146d598a19f0b345360da5f67c36114b336b159f0b336b6114ed67c36114b3369699f0d859a28da566003e1b0b3451b55b0b336be114826003e1b0b3451215f0d859a28daa367c2cd14d836b9d9f08a36b6166f36
  | 7, 0, 1 => 0xf859a28da1a56c2ccdaf8454319b08a36be166ab659a28daf86c3419f0b3451b5b01a67c360dab3451dd9b0b3453e0db0867c361668a36921800d859a28da0e559a28daf86c4519b08a36be1671067c2ccdad8451f19f0d836acd14cc6003e1b0b3368e55b0b3453e0da656
  | 8, 0, 0 => 0xf86c2cd146d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 27 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 27 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 280 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_256 : ∀ i, 256 ≤ i → i < 280 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 24 256 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 280 → wireDOK i = true := (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 (range_split wireD_ok_all_192 wireD_ok_all_256)))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 280 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 280 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_f5v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f5v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f5v0 == dom_f5v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_f5v0 goalM u ys) : RunD dom_f5v0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_f5v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 41 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 32 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 41 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_352 : ∀ i, 352 ≤ i → i < 357 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 352 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 357 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352)))))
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
theorem z6_416 : ∀ i, 416 ≤ i → i < 419 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 416 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 419 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_f5v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f5v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f5v0 roots_f5v0 goal_f5v0 9 := by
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

theorem low_f5v0 : Lower dom_f5v0 roots_f5v0 goal_f5v0 9 := S_f5v0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (6, 38), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 25), (17, 49), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (33, 49), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 21, 21, 21, 24, 26, 26, 28, 28, 33, 33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 13, 7, 14, 22, 38, 11, 13, 25, 41, 11, 14, 13, 14, 19, 25, 49, 19, 22, 22, 23, 29, 53, 25, 27, 30, 29, 30, 41, 49, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 45, 46, 49, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [5510594890503, 6610123361031, 6618746850567, 9917130540813, 9908574291723, 11008102762251, 11033973230859, 13232962931469, 11020937135886, 9908776407819, 6610258105095, 11034242387467, 6619420235271, 13233232088589, 13219994076942, 13237241056014, 13220262907150, 13220263103758, 11021475777294, 19817030682390, 13233501572621, 37409318833446, 18704735210259, 11034511871499, 19865099376147, 22016154995478, 38521664835113, 18730454486553, 39608342088486, 19817568801558, 19804196308755, 30876621473549, 52849675732785, 22016626337302, 18730403957529, 6619285294343, 18730909247769, 36322826852649, 36357001319985, 40708439149319, 38509382339335, 44019222972201, 40707853716262, 23115984669959, 39608542171942]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 12
  | 6 => 212
  | 7 => 578
  | 8 => 211
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf23fc8d4dc6bf23bda0d4f65a22682d782f416147e27189769a0563469904ec947c492f223c528b20c3dfa7302afe6fd
  | 6, 0, 0 => 0x4802432547e2f60f464ff95644b2fa0c43bb1fb44365bd374358d5ec41abbca8417ecd7640572d313d6089e83ccf8b983b7d18053ac8a7873a151ed13908055538d706c638a6759d377c4b013605cedd3491202333b9eedc3121c7792f7669fe2f4793a92d2f14ad2baba6b92b41ecbc2b11620d2b0cf9dc297de597295f47c128f54f492816ea2c24c87b532402d8e52335d07722508f1620ca0a4e1f0c8bcc1eec24cd1e4ef3781dc7dea31c39b7f71a97ec0a1a13386f195c3283192b27f1173c46f8170db36c16cab25b1615b4911414f103103c2c9f0d5b5e4d0ca9b94f0bd9accf0ba656c0084b7e3f07198c0705fcea2e039cb89c01b2060000727340
  | 6, 0, 1 => 0x9c2626279b4865e59a4daa319700bb91951eee9b8eed5e658ea184f68c810a2e8b53d3b78934036e87faf36c8759faf88653351c861f7753850b3ff28373aa1f833bb76a8323427682254ac38136322280519ef17ffb67bb7ff7f4307f447c717e9b70bf7d8f74e47c2cfebf7720ead275ca7fdc742a1143713103a3701232276ca8dad16a0e8e2c69904ec9682bbc98673b05a4659a2226657e37b6656c7857656b22076434df2962b766576253cadc60abd1495fa0bb2b5f3c4d2a5e7474e65e610f9c5e1fa4795d26267e5bf0e2135a551a4e566ce36555920f6554b8be01535d20315321809251cbb01451a56e8250873299504c73564c48455a4832caea
  | 6, 0, 2 => 0xe70bdf4fe6132f67e57c9e17e419ab2ae31a21c7e1fd7feee1239367dec82bf7dd1a5b1cda14dabcd9a3a818d89dbbeed89891fad673b572d5cd3068d4c88be7d18f0343d189d94fd16fb7c8cd813d45cc6fe971cab245f2ca60ff1dc97f0968c911d72fc8371c15c62ccc73c532989cc36aa266c3179d11c2a4d524c27050bdc0c7f137c0a48a73c021bcacbf47d025bf38a955bf1e13c8bd89da4bbbe327b0bbc1471cba7b4a45b91e58dbb839177ab49e51aeb3f16d26b2ecc8a5b219bac1b0e5b414ae90a44bae619304acb1c5abab464f89aac024eaa77bfab0a626eb7ca439c38ba39ce652a3015400a130b1cd9fcb7a389ea897bf9e557da39c2da746
  | 6, 0, 3 => 0xfe1444fcfa1d01d7f8efcafff8bf8dd3f8bda7d9f86fabf9f69881caf56b4b53f55cc843f551e780f524d58ef3b10402f38203e3f30e492cf2cb481bf1e11254f06aacb8ed613920ea28da72e95bf40d
  | 7, 0, 0 => 0x1ecad99b1ec054711ea6c9741e8931f11c8242da1c0feb111ba8fd461b5aa7ce1b2c75891a70570a19bab7be1998818419324a89189eabce18917f94182077a417bc20f0176707ad168d303e167b58e816697583161b607615ef008615e3d4b915c55c541515e261149a449b13fda5631383ce791187d0a21182c6e91165c30210baeea5109959ad0ee047db0ed51c0e0dde19270d2f75e70d0b05da0c76b2fc0c7515ce0c2ff16d0bb355150b99db6509a12a7f0620bd3c05d2cb95056af0ba0567fa510554505405406a4604ec2fca04da22f204b1bc0e0479dfb4043f64450331cac602e42d5302d9ded00220bdc801ace7900111e89a00d64fc3001528ba
  | 7, 0, 1 => 0x3d21d1683ca51e343c5fea2a3bbb8b303b7a7d2d3b6671ed3b1437703b0bddbf3a7a6f1039a6d15b3899aedb3887ec9c3807062b37f723b836f1a5a336e4a74e3664ee0d3622fc1e35d968a53582312934bde4113457b942342730a533be834033b5a960338b145733036e7132d4864e329818b0327951d1318ad8e12fa75c792e08640a2d8a2b0a2cfa0ee22cafca952b77caf02b343acd2ae3339f2ac5b9242a3e98622a20277c29d523c129a256b929676491289b69732889e91d27c003a92680428125c7bf3b24d5ba0324bff09523b0b507232fdfb723289f8521d6d25820b14afe20a99be12090380e2056771b1fd910571fb2e6a61f2f304f1eef5490
  | 7, 0, 2 => 0x58f2dead58c37ad7586d653b578a7e9756f51c365695158656803d4a55fd98a955f7ea8955f262bd557784d6550d954954bb755d549d984f548235c254617bf9539fb7ea530dd69552fe543752859c2a5250435052267abf51f858f950af841c500cce504ee29ddf4eac70544eabf50f4e7421054e022cb64d8edfa44d737d174d6517fc4c89535d4bfbeabe4bef9b8c4be6b0d44bc432324b6d7f204a6b23fb4a64fe6e4980f303495faea7494d9cf4494735504843e7c5484290cf46b17d4545d63c9845bd00e64516096f44b0b53e43a70ae543063dc342b870d0423d3c4e4222f01b41cae48541770975415ba6e84103ace240a1669c3ec683df3dccbcab
  | 7, 0, 3 => 0x70be6121700bae0e6ff14a9a6fef05cc6fa224ac6f9d17036ef970426e7696f56e73d1506e65169f6df384186da035b16cfd7fe56c42b8326bc738476b9ca6a469bc6b2669904ec9698ea82c69716f056936857069273a416904c44368b8a841689eda766814c4b1676ae4a96767de4a67068df566e4cb6d668c78806658320f6606f815657bce9e649434126456da706415575463de931563aef8ce62adb27b616dfee360fba71a608f820d605c2bfe602bde88601d50b95ff7d54a5f13a1b05ef83f6a5ecd5a0b5e6d15f35e3900465d186c365c8704475c4539315b7034a45b4c7f215b2fc81f5aef23a75a8e64465a85e4375a55be6c59d8d2e5595711a1
  | 7, 0, 4 => 0x8f2f8aec8e91d6ee8d7869e68d246b6d8bea21d78b1b39fd8b04dcb88ae435ad8adf0bb98a7a9db889ef8b8e895dfe5688899d1c8833f5518808037986f9555e86d5eff68602dca98467946f841cbaf983f73f8a83b6318782b6236a8032d8127fcae6e17fc7374b7f18940b7e62c7897e5eb0787e296a9b7e151cff7dec58af7dc84efb7da992dd7cf9986b7bc583277bbe9b417aa4be5f7976ef1679245e39790cff8978de9bf3787346327860e639776a5daa773d6e78771e382076fe8e6376c3411676a8ae267660a03175dd0ce373e5a4f8739605b47394312f738bcf2772eb043272ab5f4f71fe46de71f73c7071a437ce718e49e4717222b870d11067
  | 7, 0, 5 => 0xac637b96ac6240b7ac5d90a3ac207a85ac203c81abae6199ab3644beaab8de38a967bb29a76b4f4da7683111a6fcebcfa6762452a672bf8ba66aaf8fa6375980a5f87e3ba5d302cca57e47e7a57de989a56907d9a4626ff5a4484375a3bd8ff3a3b71eeaa351f16ca317fe4ba2f38e3ea2b12677a27497a3a214873fa11b5d71a03a73ba9fc81bf19f6861d19f0dd7639ed140a09e6f30de9c6f54319c0945a09b65def89b53791e9b52b2589b3cd8b89a9a44729a1c8ce897fc608297956ff49741a5ee95d6492b95c62ad9957a19a995259173948722919486a72a941fa722939c8143936a0d26934eaa999328fb6492acd3a99289a99a8f98755c8f7bf8f3
  | 7, 0, 6 => 0xc7db80e1c71fc81ac69e7be3c673f56fc5d82793c52a3a92c4f3c18dc4d7be61c4bc0901c3f04a81c2ef53cbc26e9b1ec232b877c1a1f633c14db770c11a504dc10c93d2beb104f9be36b069bde508e2bdad5056bd569d44bd189bfabcc3dd08bc7607b4bbe7a43ebb36bb18bac6ac71ba6ddb7aba522d4db7d57de9b7be5aaeb6e2d1dcb6df6e11b6c4937ab6b24b4fb6af85aab6a0caf9b59cf503b5902909b5784485b4340b91b403b48eb2b9f9edb177d426b146c193b0499080afedb434afb5dacfafae9a9dafa392a4af7c994caf2def3daf1ee4e9af0aef8caed822e5aeb1faadae97b0e4ae8e3c58ae7a07f8ae49084eadcd7a96acf4fbe3accfe86c
  | 7, 0, 7 => 0xe28a04cae2785dd5e1f74cd8e1e47322e1560784e1410c7ae02e78d6dd889314dd580b4fdced4dafdc8e32f7dc52b190dc468c75dc15be7adbda1018dba5c180db8a5ef3db79602cdae88803dabae9dada6c3fcbd9fde2d5d98f9349d95402cdd92ea3f0d8efac19d854e6dad825c4b2d7e5e446d7b7ad4dd75e8d0fd714f781d53d1000d532849fd52c7513d4af0c43d4aee5e5d4468e80d3d3e2c2d30a59ccd2e797ebd2b65212d28da698d227a095d1cce4d6d118c1f7d0f46623d06fa9abd008a737cf6ae6fbcdfbffc3cd43cfe1cd359d45cce6e03eccc52a17cb5b9707cabe2c2bca4c27f1ca3efb63c9e6e84dc92b194cc8de0601c861da35c82649ca
  | 7, 0, 8 => 0xfdb3f8dffcef1659fce97492fcae0856fbe92245fb995e04fad3ffe0fa0187f4f995223ff93a5051f8963dd8f7568747f713d73ff6b5bc52f6a26468f6a17f76f6019973f5e05daef59f4fabf57ec026f42435d0f4081177f3a8a818f3756ca3f3487b4df2d02965f22dc195f21bf636f15ce2fff1350785f1167821f0c49457efa703a7ef69b8c4ef3e65bdeee2b68feee0a72feea663e9eea09446ee35efacedafec3bed0f2146ecf958ccec99ef6dec83f7cfebe2db01ebdaeb21ebda579eeabefb5eea76f9e3e9d791d3e9060583e803d04be7b0b62fe7657ec5e721783ee59ac286e5752c6ce521b1c7e38f2d78e38d55f2e3247725e31c2994e2d32023
  | 7, 0, 9 => 0xfedcbe71fe69f639
  | 8, 0, 0 => 0x47c0936846cd9c5043cfd022417604ab40b9cff83d88f5423cc11777391c69b5386dc67538495668376a4f6934bca48e315f0dca30a941483092a0e2301873802ff00c9c2ceb381e2b53794828f2496d24f1d90e225227cd21f40ce0213fea0120bd10b42039fdd71d42c60e1c02e4e51ae554351a52295d19edd2a919e4b47719b15e6819728323194d07b4184d71d417c2485d1742223f1703b38d155b07071444561113b478a2134220d9128177ed116093e11106cdc70ecd7e060eccb7400e62c7b30db6ae630d359d660aeb16150801277907e6419707540f0806e4120e06c8af810626d8910544cdf6046cf47e02f5fddb0253480f020fff7e00f26ece
  | 8, 0, 1 => 0x9244de83909701198ed4acb68d4f66ca8cb80d3c8cac4f718c53b6888c0b847c8b9a7c8c8b3625d8895dd9a1878389bf86bb2776868acfaf861a5c8184fccbd184135e95824f20f68130b34b8124f5e77f82a65d7f2d59fd7f1e4fa97c1b05047b43678978e4f5a278ba6f2e773a3b4c770282c076abcfae7663a7c675910ad37584e273748bed8272675a3b71e3fb21708219686f321f156ee55b736d7b8cdc6cb455396bf2d3266a04d46d6999900369904ec9690b0d3968f8c50e686021f667e36ec2679e3ab86722ad00664a2e4d6131850560c081b76013f4555e6214035dfdbd4f5db7a25f58652e3d57c46348560409b2555e780a54bb116253fc1e26
  | 8, 0, 2 => 0xe604fcffe4386609e1f09bdde1edd638e1df1b87dc851221dbff73e2db2c04c2dae1e332da067d68d80e38fad5f72ec6d175aa0ed111535ad0bc3a17ceca0d03cdef7705cd52d7cdcb78c448cad7f953c9ad816cc8357a45c82a4e78c613a061c5ca4838c5af49adc1645d2cbfa320febf75efa6bebd2cbbbdf9dc12ba2b822db750509fb0b06ff8af359018aef48215adf473f8ada97aa9ad70b361ab7128a0aa70fe3daa6baa8ba99d0106a9536d8da8fc3611a837e8f9a64e8b36a5ef21d7a54e664ba1a94993a185d9499e2954c09d3b975e9ce2885c9bed4a379b4c7f429a8d182a98e639c89839f57d960bbbd995a70165956af0e49353153f92a93537
  | 8, 0, 3 => 0xff89d50dff123350fdf4a2a0fdb187fafbadfa39f8037aa5f4da989ff4c886ecf46969daf1dccc71ef2e9b0feecba126edacebacece046c1ec58a0dbec4ae460ebed4b1aeb500845e76e1fb8
  | 9, 0, 0 => 0xf61649e1eab44034d43a869fc68acfd0c0a94172ba47a138b749d50ab158ad0fb03b1c5fa42346309437159c8302b3d669904ec962a89ff744efaef6448b58423ef2c9303e51fe3b3ba45360242a74e0196926bf
  | 10, 0, 0 => 0x69904ec9
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333330033003300330030303030303030302a2a2a2a2a2a2a2a22222222222222221f1f1f1f1f1f1f1f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aa00aa00aa00330033003300330000ffff0000ffff0000eeee0000eeee00007f7f00007f7f000077770000777700005f5f00005f5f000055ff000055ff00003f3f00003f3f000033ff000033ff000033330000333300000fff00000fff000000ff000000ff000000007f7f7f7f00000000777777770000000033ff33ff0000000033773377000000003333777700000000333333ff000000000fff0fff
  | 0, 1 => 0xcc00cc00cc00cc00c0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbb0b0b0b0b0b0b0b0aaaaaaaaaaaaaaaaaaaaaaaaaa88aa88aaaaaaaaa000a000aaaaaaaa88008800aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa000aaaaa000aaaa8888aaaa8888aaaa8800aaaa8800aaaa8080aaaa8080aaaa2222aaaa2222aa88aa88aa88aa88aa80aa80aa80aa80aa22aa22aa22aa22aa00aa00aa00aa00a888a888a888a888a0a0a0a0a0a0a0a088888888888888888080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f55775577557755775555777755557777555555ff555555ff555555775555557755555555555555553f3f3f3f3f3f3f3f
  | 0, 2 => 0xf0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeee000e000eeeeee00eeeeee00eeeee000eeeee000eecceecceecceeccee00ee00ee00ee00ecececececececececa0eca0eca0eca0eaeaeaeaeaeaeaeaeac0eac0eac0eac0ea00ea00ea00ea00e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0dddddddddddddddddd55dd55dd55dd55d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0ccfcccfcccfcccfccceecceecceecceeccccccccccccccccccccccccc000c000cccccc00cccccc00ccccc000ccccc000cccc8888cccc8888cccc4444cccc4444cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33
  | 0, 3 => 0xffddffddffddffddffccffccffccffccffccaa88ffccaa88ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaacc88ffaacc88ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff80ff80ff80ff80ff55ff55ff55ff55ff33ff33ff33ff33ff30ff30ff30ff30ff22ff22ff22ff22ff00ff00ff00ff00ff00ff0088008800ff00cc00ff00cc00fcccfcccfcccfcccfaeafaeafaeafaeaf888f888f888f888f555f555f555f555f0f0f0f0f0f0f0f0f0f0f0f0c000c000f0f0f0f080808080f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f05050f0f05050f0f03030f0f03030f0d0f0d0f0d0f0d0f0c0f0c0f0c0f0c0
  | 0, 4 => 0xffffff55ffffff55ffffff00ffffff00ffffff00ffff8800fffffcccfffffcccfffffaaafffffaaafffff0c0fffff0c0fffff0a0fffff0a0fffff000fffff000ffffeeaaffffeeaaffffe0e0ffffe0e0ffffddddffffddddffffccccffffccccffffcc88ffffcc88ffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaa88ffffaa88ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff8080ffff8080ffff5555ffff5555ffff3333ffff3333ffff3300ffff3300ffff3030ffff3030ffff2222ffff2222ffff00f0ffff00f0ffff00ccffff00ccffff00aaffff00aaffff0033ffff0033ffff0000ffff0000ffe0ffe0ffe0ffe0
  | 0, 5 => 0xfffffffffffff000ffffffffffffcc00ffffffffffff8888ffffffffff88ff88ffffffffff00cc00fffffffffcccfcccfffffffffaaafaaafffffffff888f888fffffffff000f000ffffffffeeaaeeaaffffffffcccccc00ffffffffccccc000ffffffffcccc8888ffffffffcc88cc88ffffffffcc00cc00ffffffffa888a888ffffffff88888888ffffffff80808080ffffffff00000000ffffffccffffffcc
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce73e1e7cf9e18c8320064019e00c631e063c180180001dd838e1e1f0001c1838e1e18fffe3ffc7ffe073fcfff9ffe7e1f39ce1f9c3e7e0707c1ff83fe01ff0601e003c001f80181df83be01ff01801e003001e70001dd838e001f0641e183ce0018003fff8001ffff000ddf80007fff003fff8001ffff003fe38001fff8003e3f8001ffe7003fff8001e1ff003fff8001fe1f0033ff80019fff0033e180019e18000fff80007fff0001ff800001ff0000007fffffff0000007ffffff800000067ff9fff00000067ff9ff800000067cffff800000067cf9fff0000001ffe7fff
  | 0, 1 => 0x300c0018006000000000000001e0ce73fde7cf9e1fc631e063c180180001dd838e1e1f0001dd80001e070001dd800000000001dd8000000000001c038e1e07000000038e1e00000000038e000000001c038e0007000000038e0000000000038e00000001c1838e1e1800001c00001e0700000000001e000001c1838e1e1800000000001e0000001c000000070001c00380001800001c0000000700000000000000ffffe3fffffff8318dc39bbe7ff8fffe3ffc7fffe7ffffe3ffffe1f8ffffe3fc71fff8fffffffc71e1ffffffe3fc71e1f8fffe227c71e1e0fffffffffffe1f
  | 0, 2 => 0xc031c063818018c63020604181e0c631e063c18018c0300060018000318ddf9bbe7fff318ddf80000000318c001bbe7e003180001bbe0000318c1e18307fe7300c0018007e00318dde1bb061ff300dc01b8060180001dd838e1fff00000000001fe000000000001e000001c0038001f8000000000001e0fffe3e7c71e1e7fffe227c71e1e0fffe227c71e1e0c63020604181e0378dfe1bf061ff318ddf9bbe61ff318c1e183061e7318c1e00000000318c00183060003180001830000031801c18300007318c02183061e0300c1c18006007318c02183061e0364de19bce6018
  | 0, 3 => 0xfffe3e7c71ffe7f9be1e7c31ffe7f9801c7c301e07f83e007c01ffe0f83fddff8ffe1ff80c1c7f8e6007f83fc07f81fe18f83e1c7c01fe07f83e007c01fe00fffe227c71ffe0fe7fe1ffcffe18fe3fe07fc1fe18f83fc1ff8ffe18f83e007c01fe00f83e0000000000f80c007c006000f1bc1e7831e1e7c031dde38f9fffc0301c60018007fffe227c71e1e0c631e063c181f8c631e000000000c631e000000000c6300063c181e0c6300063c18000c6000063c001e0c6000063c00000c601c063c00018c6302063c181e0c631e063c18018c63020604181e0c03000600181e0
  | 0, 4 => 0xfffe227fffffe0fffe007ffffe00fffe007ffe0000fffc1e7fffe1e7fff1ddffff9e1ffff0007fff81e0fff1c07fff8018fff0007fff8000ffcdddfffe7e1fffc1c07ffe01f8fffe3e7fffe1e7ffcc1e7ffe61e7ffcc1c7ffe6007ffcc007ffe6000ffc0007ffe01e0ffc1ddfffe1e1fffc01c7ffe1e07ffc0007ffe1e00ffc1c07ffe0018ffc01c7ffe0007ffc0007ffe0000fffe227fffe1e0fff3e1ffff9e18fff2007fff9e00fff1e07fff8018ffc1c1fffe1e18ffc1e07ffe01f8ffc01e7ffe01e7ffc1ddfffe001fffc1e1fffe0018ffc0007ffe0000f83fc07f81fff8
  | 0, 5 => 0xffffffffff8000fffffffffe6000fffffffffe0007fffffffc01fe07fffffffc006000fffffff831e1e7ffffffe38f9e1fffffffe0018007ffffffe0018000ffffff9b8e7e1fffffff98306000ffffff98300000ffffff98300007ffffff98006007ffffff98006000ffffff80000007ffffff80000007ffffff80000000ffffff80000000fffe1e7fffffe7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4a5381a70c9c10481280a5049c10421180230084105ad799af1ebe164a5381a70c9c1018c6198c1e3a061ac7198e1e3a0618c6198c1e3a0607c17702fa01ad07016602e001a907c17702fa01ad05807600f201ad02c155029a002d02410102080000003eee8001f77b003eee8001f77b003eaa8001f752003aa28001d550002e2a80017342002866000141690016888000b6120012e6800095390012808000941000066e8000332b000066000001290000007d77eed60000007565ccd000000025f68cbd00000025648c900000002505cc5000000025048c390000000cf62aaf
  | 0, 1 => 0xb02c0858016242a5286650e141e95ad7ddaf9ebe3f4211c4238084395ad7ddaf9ebe3f5ad7ddaf9ebe3f5ad7dda30894105ad7dd8a0832025ad7ddaf9ebe3f5ad799af9ebe165ad1912f9e8c145ac55d2f9e2a2f5ac5192f9e2a065ac1552f9e082d5ad391af9e9c145896dcad96be3f5816ccad84be3b5a5789af0cbe12581688ad04be125094dc2992a63f4211c42380843910845c0892222f00004400800029ef7ba3f76dddd0ef7ba3f76dddd0bdee3bdc7f7bc6a76923526941c0a53aa2d061d5d0a52866506141e9a52822506141c0a52822506141c05ad799af1ebe16
  | 0, 2 => 0xe239c47381c479e538a27161c5d0e239807301c450e038807101c450fffffffffffffffffffff309d550ffff99fffffed6fff9917fffccd4fdbefefdf7fffff83e88fd05fe52f7bdfe7bf3e7fff23dcc7b81e67bfffffffffffffffd3eeefde5fffbf83e88fd05fe52e739e673e1c5f9e538e671e1c5f9b5ac7e58f363efb52c2a586163c2a5286650e141e9a5286650e141e9b7ad7e5af363efb7ed7f5afb63efb5ac7e58f363efb5ac7e50014140b5ac1858f362c6b5a81058f340c4b5845c58f222afb5a83258f341c4b0ac5c5893626fb52c2a586163c2b26d095a096242
  | 0, 3 => 0xfdbefefdf7fffffdbefefdf7fffffd96dcfdf6bebffd3eeefde5fffbfaffddff9ffe7ffaed5d7f9f6a6ffa3fccff85fe7bf8bedcfd97fe7ff83eccfd85fe7bfd3eaafd65ffd2fa7f89ff0dfe52fa3f88ff05fe52fa7f89ff0dfe52f83e88fd05fe52f83e8888003202f82c087d056a42f5bcfe79f3e7fffffffffffffffff0bcdc7993e67fe538a27161c5d0e739e673e1c5f9e739e652014140e739e602800129e739e673e1c5f9e7398073e1c4d0e7296673e141e9e7290073e140c0e711c473e084b9e7292273e141c0e7118073e08490e538e671e1c5f9e538e671e1c5f9
  | 0, 4 => 0xffffbbffffffd6ffff99fffffed6ffff99fffe3a86fffdff7fffefffffffddfffffefffff9f77fffcdfdfff9d57fffccfdfff9917fffccd4ffffddfffffefffff9f77fffcdfdffed7f7fff6befffed7f7fff6befffed5d7fff6aefffed197fff6ac6ffe9777fff49edffd7ddfffebebfffd7ddfffebebfffd799fffebe96ffd1d57ffe8cbdffc55d7ffe2aafffc1557ffe08adffe9337fff49c4ffd391fffe9c94ffd391fffe9c94ffd1917ffe8c94ffd391fffe9c94ffc1777ffe09adffc1777ffe09adffc1557ffe08adffc1117ffe0884ffc1117ffe0884ff3feeffe5fffb
  | 0, 5 => 0xffffffffffddd4ffffffffff7bc6fffffffffe3bafffffffff9fff7fffffffff0d7b42fffffffbfbf7ffffffffff9fff7ffffffffb9bf77ffffffff309d550ffffffff9fff7fffffffdafb73c6ffffffdafb51c4ffffffdafa33afffffffda9b736fffffffda097342ffffffab9ab73fffffff8a9a332fffffff82881129ffffff82081100ffffffffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x813b3e72ac50081724f3ba35006b483b9db0500a1813b184050081723b3ea4500a16b3b1140500a1816b27175a181726b483b600a181722718500a1726b2711500a1816b21405003b3e7298a35
  | 6, 0, 0 => 0x816b723b4803600a181483b15186008172185b2aa3600a1726b1b113d600816b724838aa600a181486017216008118217248a56008148726b39ad60081726b1d3ba36008172216b3ea3600a1813b4817196008172483b0518600a18117182a5b600a18148217261600a16b3b4876926006b3b48949eaf6
  | 6, 0, 1 => 0x816b483b0517600a16b463b2d94600a13b726b459c600a16b3b12113f600816b72480421600726b112148a3600a148726b359b6006b3b81724801600a16b72488122600a16b3b0a487e600813b7200483e600a1815b726b6d600a18118213f7e600a181724f3b2a600a1813b1e1875600a1813b3e726d6
  | 6, 0, 2 => 0xa181213e726f600816b175b2aa360000a1816b3b40500a17248813718600a13b72461894600481121726bab600a1723b484f11600a16b48342d9e600a18172213e55600a16b72480a21600813b726b47ae600a148726b0821600813b3e725ca360081483b726bac600a1483b726b5860081726b1f21a36
  | 6, 0, 3 => 0xa1813b12183f6006b483ba3729d6008172182148a3600a17248816821600a16b1f217292600a12a5b726b98600a13b7260111f60081726b2a055b600a1726b28115b600a13b2a3e7298600a17211181f21600a1483b6b178b600483b726b98a3600811f21726bab600a181721b183d6008172483b6b066
  | 6, 0, 4 => 0xa148726b35906003b81724818a9600a172483b111a600a1816b1b173d600816b723b57a3600a16b3b461794600a1726b483290600a16b72483390600a1486b217698600a16b111f2d7b600a13b18487e926006b81483b2da9600a18172481921600813b507248a5600817260483ba360072813b4818a76
  | 6, 0, 5 => 0xa1813b1f5c7c6006b813b4817a7600a181726b483b600816b172148a3600a13b7e60113f600a13b11485c7c600a1817228185b600a16b4834728e60072483b6b11a2600a181723b1a1f600a16b3b3048926006b3b111f72a5600a118217248926008121483e72ab600a16b11171f21600a13b1f3e72986
  | 6, 0, 6 => 0xa18117181f21600816b482176a5600a13b48601117600816b48a3723a600a1723b50111f6006b3b814817a96008148726b00216003b11187248a5600a1483b6b769860072113b6b3ea3600a14811171821600a181181f2d7b600813b3e72abae600a181486b217760081726b480521600a14811182d7b6
  | 6, 0, 7 => 0xa1813b303f60600726b111f3ba3600a1816b3b547e600a1726b3b101f6006b3b724804116006b723b4811a66a13b483e8d729e700a13b11183f7e600a13b8146187e600a1813b60171f600a16b7236488c600a1816b28175b600813b181f72a5600a1816b48527b600a172486b218b600a1816b1e21756
  | 6, 0, 8 => 0xa16b72483397600a16b81487a2d600816b3b4876a56003b111f726bab60081483b6b17a2600a13b113e726f60081483b726b5a600a16b3b720a1f600a13b726b081f600a13b50724892600a181483b171a600a172113b3e55600a14872366b8d600a16b72462194600a16b81463b57600816b3b72041f6
  | 6, 0, 9 => 0xa181723b2c3e600a11f21726b98600a17211182a5b6008172181f3ba3600a18172484f21600a1483b501117600812a5b726bab600a16b21487e9260081726b483ba4600813b2a3e72ab600813b72480418600721118483ba3600a16b3b56111f600a172483b101860081723b4818a6600a1816b12213f6
  | 6, 0, 10 => 0xa1483b5611186003b11483e72ab600a18172601f2160081486b2176ab60081723b056b3e600816b483b71b0600a17248601121600a1813b72191f600a13b7208483e6006b81724821a9600a1813b50171f6006b81723648a360081173b6b3ea3600a13b72480a18600a172483b6b0f600a13b724811196
  | 6, 0, 11 => 0xa181173b3e55600a1483b6b1177600a121483e7298600726b813b4802600726b483b0511600a16b11172a5b600816b171f3ba36003b726b9848a860000a181726b275006b1117483ba3600a13b181f7292600a1813b56181f600813b1f3e72ab600a16b48217692600a16b483b1017600816b3b4817a66
  | 6, 0, 12 => 0x81723b2b3ea3600a16b3b724609600a16b11213f7e600a16b8146217e600a16b3b1e1175600a1817e60213f600a13b1117181f600a18121485c7c6008172486b21a2600a16b483b1511600726b115b2aa3600483b726b0011600816b1f2172a5600a1813b7e193f60081726b3b051f6006b11217248a56
  | 6, 0, 13 => 0x811718483ba3600a1816b3b151f600813b726b001f60081483b6b76ab6
  | 7, 0, 0 => 0xa16b48112d7b600a181726b482128700a148813b6b6417700a16b48723b810c700a18172487e6021700a1726b2148818c700a16b3b729e4694700a16b483b8c729e700a1816b3b1f1b17700a172813b484418700a16b817236482a700a1816b3b30483f700a1816b21487278700a181173b2a6b3e700a1726b112a485b700a181182172483f7
  | 7, 0, 1 => 0xa13b483e7298600a1814817183b21700a172486b3b2611700a16b4811173b7b700a18121483e725c700a1816b1f21727e700a16b482172818e70000a1816b1f2d7b600a148723b6b5f11700a1813b721f6b5d700a1816b1748214e700816b3b7248a504700a1816b3b2d1f75700a16b112172487e700a1816b3b2b3f7e700a16b481721819e7
  | 7, 0, 2 => 0xa16b1117483b2a700a16b111f723b2d700a172483b6b818b70000a18172483b1a600a16b814834722d700a1813b18721f75700a181726b3b261f700a1816b171f3b7b700a16b48218a729e700a18172183b484e700006b3b117248a5600a1723b1118481f700a181723b6b5f1f700a1816b483e3b5170000a16b48111721600813b481f726bab7
  | 7, 0, 3 => 0xa1816b171f3b2a700008172483b6ba2600816b72483b5ba5700a1723b486b8187700a17248216b818d700a1486b3b8d729e70000816b3b1f72a5600a1481718813b90700a148726b983b9b700a181726b483b1c700a148726b983b35700a148723b6b8199700a16b3b171f8194700a1723b1848818970000a1816b171f21600a13b11176b483e7
  | 7, 0, 4 => 0xa1483b5081729e700a1726b813b341f700a18172182a485b700a16b813b484417700a16b3b8172071f700a1483b726b1611700a1483b726b818570000a16b3b113f7e600a16b481172217670000a16b3b81467e60000a1813b7e603f600816b48723b2da3700a181176b3b4855700816b7248a53b38700a1813b171f6b3e70000a1813b485c7c6
  | 7, 0, 5 => 0x6b3b81729e48a9700a1723b811f6b627a1486b2b3b2d819e800a13b116b48727c700a16b723b81487a700a1726b483b810e700a1726b113b1f3d700a14881726b6721700a1813b726b161f700a181182172487e700a1813b6b17484a700a13b7248926b6570000a18148182d7b600a172111f6b3b2b700726b11483b2aa3700a1816b1f7221767
  | 7, 0, 6 => 0xa181722a3b2b3e700a13b1718814894700a16b3b1117481f70000a18148171821600a1813b6b482017700a1481118723b2d700a16b4881073b2d700a1813b1f6b727c700a181483b507217700a16b3b72481211700a172483b6b2911700a1814817183b7b70000a172483b5011600a1816b482172757008172486b3b2ba3700a1723b816b661f7
  | 7, 0, 7 => 0xa1816b21724857700a1816b48721321700a181726b1f1d21700a1811718483b2a70000a1813b486017600a181181f723b2d700a16b483b171311700a1816b72483021700a16b3b1748818970000a181723b501f60000813b187248a5600816b483ba37271700a16b7248923b97700a1816b3b171f75700a1816b173b484e7000081723b6b3ea36
  | 7, 0, 8 => 0xa1813b183f7e600a16b3b1172171f700a16b3b72074894700a1814818722176700a1816b721f1e21700a1813b5072483f700a17281483b3418700a1726b81480921700a1816b3b17131f700a16b3b4809729e7006b483b81729ea37a13b2b483e81729e800a16b483b8a729e700a1483b81720718700a16b21487e819e700a181486b1716217
  | 7, 0, 9 => 0xa16b3b487e8192700817218483b2aa3700a1816b1721487e700a16b48113b7276700a16b3b2b724892700a18148216b7279700a181726b1f1b21700816b483ba372b0700a181723b6b4852700a181726b1d3b2a700a16b2a5b81729e700a18172212a6b3e70000a1726b483b10600813b726bab484770000816b723b48a6600a1816b172a485b7
  | 7, 0, 10 => 0xa16b7248813b7d700a181726b211f28700a1816b1f3b7276700a1488172366b2b700a181483b6b5f17700a13b1f726b8198700a181483b726b6d700a16b81723b361f700a16b1f3b2d819e700a18172183b1f3d700816b7217483ba3700a1726b111f3b5b70000816b3b724804600a1483b21726b9870000726b11483ba3600a172113b2b483e7
  | 7, 0, 11 => 0xa181723b1b6b3e700a148726b3b909870000a16b3b72480a600a1813b72481218700a13b18724881a0700a1816b72172a5b70000a1483b726b08600a1816b48723b2e700a172483b6b8196700a1816b7248142170000a1726b112a5b600a16b3b111f723f700a181486b3b26177000081726b1f3ba3600a181721f3b2b3e700a16b3b481714117
  | 7, 0, 12 => 0x483b11726bab600a1817248603b21700a13b72486b6011700a16b48723b8183700a1816b48723b2f700a13b181f81729e700a16b2172488192700a1816b3b17141f700a1816b213f487e7008148726bab3b39700a13b111f726b5c700816b7248a53baa70000a181723b3e55600a1724881216b63700a1813b1718481f700a16b482176819e7
  | 7, 0, 13 => 0x813b1f726bab600a1813b726b601f700a16b81483b3417700a16b8148463b2d70000a1813b3e726f60081483b726b5ca3700a13b726b98489c700a1483b11721718700a1726b1f218194700a16b3b1f94729e700a1723b486b1d11700a17211216b483e700a16b487221819f700a16b723b484211700a1726b1121482a700a181483b1713187
  | 7, 0, 14 => 0xa1813b7217181f70000a181726b483b600a1724860813b90700a1723b6b48810b700a172486b3b810d700a1813b6b1f727470081483b5b726bab700a1813b2a3e725c70000a1723b11181f600a18172216b4855700a181721f216b3e700a14811176b3b2b700a181726b1f212a70000a16b483b5611600a1816b48172176700a1723b18811f897
  | 7, 0, 15 => 0xa1816b173b1f3d700a1723b1f6b819170000a13b72488168600a18148183b7276700a16b3b48178184700a1726b483b1b1170000a16b3b1f7292600a181171f6b3b2b700a13b81486b6617700816b17483b2aa370000a1816b3b561f600a14881723b3618700a148183b2d819e700a1723b6b1f8187700a1812a5b726b5c700a1721118483b5b7
  | 7, 1, 0 => 0xa13b72487e6011700a1726b483b9091700a16b3b7248920a700a1816b483f2176700a16b3b72488182700a16b11483b7278700a1726b483b8186700a13b726b48949870000a14821726b98600a18172181f3b5b700a13b111872483f700a16b72483b5b92700a18121726b486f70000817218483ba3600a16b3b2d48949e700a13b81724846187
  | 7, 1, 1 => 0x816b3b217248a5700a1726b1f3b818c700a181726b48202170000a1813b724819600a181486b5c2176700a1816b1f3b727870000a18172182a5b600a1483b2a726b98700a1813b181f723f700a181483b6b291770000a181483b5017600a1813b4817141870081726b483b2a05700a1726b483b2811700a1726b48813b31700a13b483e7281987
  | 7, 1, 2 => 0xa1813b1f3e725c700a16b1f723b818e700483b726bab81b3700a181723b484218700a181721821482a70000a18172486021600a1726b48218189700a1816b21721f75700a1816b3b724854700a13b11483e725c700a16b3b111f727e700a16b3b171f819e700a1721821814894700a1816b7248214d700a1726b11481f21700a13b184894729e7
  | 7, 1, 3 => 0xa1726b1f81218a700a16b3b4894709e700a16b1117483b5b7006b3b7248a581b270000a13b18724892600a1816b483b2d78700a1816b3b213f7e70000a181483b561860000813b483e72ab60000a16b3b11171f600a1817260483b2a700a1813b7e6b603f7006b7248813b90a5700a16b3b17811f89700816b3b72487ea37008172483ba36b697
  | 7, 1, 4 => 0xa13b481f726b98700a1726b81214843700a16b3f7e813b90700a1721f6b3b818d700a1726b81483b24700a1816b171f3b5b700a16b723b488193700a16b2d7b814894700a18172483b1b1870000816b17483ba3600a181173b2b483e700a16b7248923b33700a16b3b8148461770081726b483ba305700a181723b1f6b3c700a16b48813b36177
  | 7, 1, 5 => 0xa16b1721814894700a16b3b1748949e70000a181483b6b77600a18148726b216c700a16b72483b818f700a16b481121722d7000081726b483b05600a13b111872487e700a172483b6b5011700a1483b1718819e70000a1816b172a5b600a18172483b2818700a17218483b818c700a1812d6b483e7b700a1816b2a723b57700a18118483b72787
  | 7, 1, 6 => 0xa1816b3b484217700a1816b1721482a700a13b726b984845700a1816b1f21722d700813b7248a56b6a700a16b3b11487275700a1813b486b6017700a13b81726b671f700a1816b721f3b2e7006b3b72814894a5700a1813b181f727e700a14818723b818e70000816b217248a5600a181723b6b501f700a1817218481f21700a1816b3b483f767
  | 7, 1, 7 => 0xa1816b483b156008148726bab3bad700a16b483b34729e7000081726b5b2aa3600a172481881218a700a18172483b30607000081483b726b00600a16b4881720721700a1816b3b72484d70000a1483b111718600a16b723b8e4894700a181483b6b5c76700a13b72486b819a700a16b7248813b37700a1813b486b1d17700a18117216b483e7
  | 7, 1, 8 => 0xa1483b6b171611700a1483b6b178185700a1724811216b2b700a181726b48214c700a181726b3e214e7a13b2a6b3e81729e800a16b11723b4857700a13b176b48819170000a1816b3b1e75600813b726bab48ae700a16b48723b131170000a1813b17181f600a1723b6b1f1d11700a1726b111f3b21700a16b72483b3011700a1726b814834217
  | 7, 1, 9 => 0xa1726b48218195700a1726b3b8d4894700a1813b6b17161f700a181721f216b2b700a17281486b662170081726b21482aa3700a1816b723b131f700a16b3b721f1e11700a1816b483b1b17700a148816b673b2d700a1816b723b301f70081483b726bab00700a1811718483b5b700a18148726b162170000a172483b6b8b60000a1816b213f7e6
  | 7, 1, 10 => 0xa16b21724881a0700a16b3b7248810a700a1816b3b174849700a16b3b1117487e700a148116b3b7279700a1726b3b1f1b11700a1816b483b2817700a1483b726b8108700a16b17483b818c700a1816b483b2d75700a172113b2a6b3e700a181216b48727c700a1726b1f3b818a700a1723b483e818d700a1816b481f2d7b700a16b3b1f7e819e7
  | 7, 1, 11 => 0xa16b3b72481411700a1816b3b1f1712700a16b1f2181729e700a172813b6b641f700a1726b1148214e700726b483ba381b1700a1816b3b171f7e700a1726b811f3b31700a1811f6b3b7279700a1816b17481f21700a181722a6b3b55700a181481821722d700a16b3b721f8188700a1816b72481221700a1726b3b1f8186700a18172486b29217
  | 7, 1, 12 => 0xa16b111f723b7b70000a181726b1b3d600a16b481781218a700726b483b818ca3700a16b3b113f487e700a181726b1f214e700a16b481172172170000a16b72488137600a1724811183b21700a181483b726b6c700816b483b7278a370000a16b3b724694600a1816b48171321700a1817248603b6e700a1813b1848727570081483b21726bab7
  | 7, 1, 13 => 0xa16b3b1f728192700a181486b3b2d79700a1726b5b812a8c700a13b18487e819e700a1816b72483b25700a148176b3b818d700a1816b72171f21700a18118723b485770048726b813b90ab70000a1726b111f21600a18148723b1318700a1816b5b722a78700a18172181f3b21700a16b3b21724892700a18172483b3018700a1726b21811f897
  | 7, 1, 14 => 0xa18172212b483e700a16b7248813b33700a16b8172484621700a181723b6b484c700a181723b6b3e4e700a172116b3b4855700a1813b721f1e18700a1723b111f6b3e700a14821726b8198700a1726b111f3b2a700a172483b815096700a1723b81480918700a1816b7e3b303f700a16b4881723621700a17248183b818a700a16b48212d819e7
  | 7, 1, 15 => 0xa1483b816b6717700a1816b48171421700a1481121726b5c700a1813b1718487e700a181723b1f1b18700a181483b6b5017700a1816b3b1f727370000726b813b48a760000a1816b3b123f600a1814872216b5e700a172181f813b90700a1726b48813b32700726b3b814894a3700a16b112172483f700a16b72483b90927000081726b2148a36
  | 7, 2, 0 => 0xa16b483b17818370000a181723b484f600a181721848214e700a1811f21726b5c700a16b214894729e700a16b3b4857819e7006b3b81489472af70000a16b3b487e92600a16b483b30819e700a16b4881723b23700a148726b813b35700a148182181729e700a13b11726b486f700a1816b1f21723f700a16b3b72488184700a1816b722148417
  | 7, 2, 1 => 0xa172481118216a14881723b366b67800a1817248216b4b700a1723b6b482011700a1483b5b726b98700a18172486b1d21700a1816b4821727f700a16b3b1f1e819e7003b726b814894ab70000814821726bab600a1481118723b7b700a16b4811173b21700a18172486b602170000a13b1f726b98600a1813b72481418700a13b724881609a7
  | 7, 2, 2 => 0xa16b21724892600a1721118483b2a70000a13b72486011600a1814817216b2b700a1813b6b1f1d17700a181181f723b7b700a1816b171f3b21700006b3b817248a960081483b2a726bab700a1816b483b3017700a13b1872488192700a16b3b11721f75700a1483b726b9808700a1813b183f487e700a1726b113b484e700a18148721718217
  | 7, 2, 3 => 0xa181726b481b21700a18172181f3b2a700a1813b72487e1970000a1813b72601f600a16b483b817259700a1813b566b483e70000a181726b285b600a16b3b81480917700a181726b483b2c700a16b48173b818a700816b3b2b7248a5700a1723b181f8194700a172216b48819170000a18172181f21600a16b3b48947292700a13b6b4891729e7
  | 7, 2, 4 => 0xa181483b725080700a16b171f813b907
  | 8, 0, 0 => 0xa1816b3b1f723f700a1816b3b481714700a1483b11726b5c7a1726b483b812a8c800a181726b1f3b5b7a1816b483b722a78800a16b3b1172483f7000081726b483ba3600a181723b2b483e700a16b3b81724846700a1816b483b7276700a1483b726b8198700a16b4881723b36700a16b483b2d819e7a1816b7217483b5b800a1726b11483b5b7
  | 8, 0, 1 => 0xa18172216b483e700a1816b723b4842700a181726b21482a7000081483b726bab600a1813b72486b607a181483b5b726b5c8a1816b483e723b7b8a1816b3b2b72487e800a1813b1f726b5c700a1726b21814894700a16b3b4894729e7a181726b481f3b218a1816b723f483b5b8a16b723b7b814894800a1483b1881729e70000a181726b2a5b6
  | 8, 0, 2 => 0xa1726b483b818c700a1816b483b7278700a1813b1872483f700a181726b483b1b700a1817218483b5b700a1723b6b48819170000a181723b181f60000a16b3b724892600a18148176b3b2b70000a1816b483b566a1726b481f813b90800a181483b72171870000a172483b11186a1723b6b3e8148948a1726b3b2a814894800a181723b486b1d7
  | 8, 0, 3 => 0xa172486b3b818d700a1816b17483b5b70000a1816b3b171f600a1726b4881218a7a16b3b81729e48468a16b4881729e3b3680000a16b483b1117600a1813b483e725c700a1816b3b1f727e700a16b48723b818e700a181726b481f217a1816b481f723b7b800a16b3b1172487e700a16b483b17819e700a181726b483b28700a1813b72487e607
  | 8, 0, 4 => 0xa1816b48723b13700a181723b6b1f1d700a181726b1f3b21700a1816b72483b307a1816b4872173b2180000a181483b1718600a1726b48113b217a181723b2d6b483e8a1816b482a723b2d800a1816b3b4872757a16b723b2d814894800a1816b4821722d700a1483b81726b67700a1813b1872487e700a18172483b6b507a16b483b2181729e8
  | 8, 0, 5 => 0xa16b3b8148947270800a181723b2a6b3e7a172486b3b812b8d800a1726b1f813b907a1816b3b2172483f8a18172482a6b3b2b800a1816b3b721f1e700a1726b3b814809700a1726b483b818a7a16b487217813b90800a16b3b487e819e7a1726b3b2b81489480000a181726b483b600a181483b6b1716700a1817248216b2b700a1816b723b48577
  | 8, 0, 6 => 0xa1817248183b21700a16b4811723b7b700a1816b3b7248147a148726b5c813b908a13b6b483e81729e800a181726b48214e7a16b483b2a81729e8a1816b481f723b2d8a16b72483f813b90800a16b482181729e700a17248813b6b64700a1816b3b17487e700a181486b3b7279700a181726b3b1f1b7a181483b21726b5c8a181726b483e3b538
  | 8, 0, 7 => 0xa181726b1f3b2a7a1483b81729e6b67800a1724818813b907a18172481f6b3b2b8a1813b72176b483e800a1726b3b1f81947a1816b7217483b2a80000a181726b1f21600a1723b116b483e700a1726b11483b2a700a1816b1f723b7b700a16b3b724881927a16b3b7217814894800a1816b3b3f487e700a1816b4872172170000a1726b4811216
  | 8, 0, 8 => 0xa16b72487e813b908a181486b3b722b798a181483b2a726b5c80000a1483b726b986a16b3b481f81729e800a1813b726b486f7a13b726b5c814894800a1814821726b5c7a1816b3b2172487e8a1813b72487e6b60800a1726b813b48447a16b3b723f8148948a181726b3e483b5b800a1816b2172483f700a181726b3b4855700a181723b1f6b3e7
  | 8, 0, 9 => 0xa1723b8148946b66800a16b4817813b90700a1817218483b2a70000a1813b724860600a1726b3b4881897a181486b2b723b2d8a1726b8148943b34800a1816b3b721f757a1816b3b7217481f800a181726b3b484e700a1723b18814894700a1726b3b11481f70000a18172481821600a181723b6b4820700a1814818723b7b700a1816b48173b217
  | 8, 0, 10 => 0x816b3b7248a5600a181723b18481f700a16b3b1781489470000a1816b481721600a16b4811723b2d700a18172486b3b26700a1816b48173b7b7a1813b6b3e72487e800a18148723b6b5f7a1816b3b2a72487e8a1813b6b48723e7c8a1813b481f726b5c800a1816b2172487e70000a1816b482d7b6a181726b3b482b55800a181726b2a485b7
  | 8, 0, 11 => 0xa1813b6b48727c700a181726b3b1f3d700a181721f6b3b2b700a1723b81486b6670081726b483b2aa3700a181483b726b167a1814872176b3b2b80000a1816b3b3f7e600a17248116b3b2b700a1816b48722176700a1726b81483b34700a16b483b817207700a1813b176b483e700a1816b17483b2a700a1816b1f723b2d7a1486b3b2b81729e8
  | 8, 0, 12 => 0xa1723b6b48813e91800a1726b3b811f89700a16b483b1172177a16b483b5b81729e8a181723b216b483e800a1816b483b1713700a16b3b1f81729e700a1816b3b17481f7a1726b3b21814894800a1814818723b2d700a1816b3b724812700a18172483b6b29700a16b3b724881a070000a18172483b506a1816b3b2b72483f8a1816b72487e3b308
  | 8, 0, 13 => 0xa1726b483e813b90800a1816b3b72171f70000a1726b3b111f6
  | 9, 0, 0 => 0xa181726b483b5b700a181726b3b1f6a1816b483b7217700a1726b483b116a16b483b81729e7a18172486b3b2b7a1816b48723b2d700a181726b483b6a181726b3b481f7a181723b6b483e7a181726b483b2a7a1726b3b814894700a181726b48216a1816b48723b7b7a1726b48813b907a181726b483b217
  | 9, 0, 1 => 0xa1816b483b176a1816b3b72487e700a18172483b186a181483b726b5c7a1816b3b72483f7
  | 10, 0, 0 => 0xa181726b483b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 56 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 56 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 180 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 180 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 52 128 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 180 → wireDOK i = true := (range_split wireD_ok_all_0 (range_split wireD_ok_all_64 wireD_ok_all_128))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 180 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 180 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | 6 => 571
  | 7 => 2414
  | 8 => 816
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbe1fa9a2bbfec185b96e8f13b434601d9f36a4057c63d24a70379b2f69750d31619cd1a02cf8c5551ffc655e0665113a019068ee
  | 6, 0 => 0x1fd528dc1e8569621e5d01b71e08e4c21dafaea91d0440411cf976941bbf33121b8989a61af3c8561ae55435196ca7cb194c9c2219151d48190f505f18b71c4c18a23f5818701cef184d71d41803333017ba9f93176506d117220d7e16ab8c8d15e07c9415a298ce158d7e83151b48d315116dbf144cdc7013a100fa1242351f1206649d106c985b10542fa50fb28dd10f66ac310efd143c0eccb7400e6880cd0d8928540d891f440d8687440d797dc50c2133e40bfbfdc20be80e590ab1918c0aa2b4000a1299a70966469d08770ba60838a80b079a420b0759c82206e8e2c806e4120e0682bf9403d201c102480164024022630183361300e128560047f9ab
  | 6, 1 => 0x3bbac8a03ba67adf3aaaf6cd3a203a3939a6d15b392bf46c3830802437bc3fd6377e5c10374712233708223c36d19d763628707535618e4435335fa934dafe7f34cc070434b0c9a334ab512834a551ac347d007934702ab83436e14133844a3e3374c5813334713132fc7e7c329818b032895f7e30e5f21a30209e242ff75b7e2f37218f2f364e4c2e7d76d62dfcd8ed2dd1ad8b2d9995f62c85ab8a2bedc5d12b444d022b4219552aaf4fd827dd32fb27936595275b9205263f8ca324af041b243360aa2431381523ead85523d9945d237601e322d5a26e22bc3e9b21f40ce021a84b1b21747f69216e2546213fea0120c2b35620a99be1208651112039fdd7
  | 6, 2 => 0x57e1921f57b9591c5738c896568d12d7564852af55f2918a5550317454e8f9e854d303ce547b0b27546f0da554319b52543154da5430ea8c53ed5d7f53cc062753885a87532cafce52eaba90519fe40d5172b5c750e44819508cbf0e506818b64fde0d8b4fa0aef64e875dd94e695ed14e09ec584d556cbf4d34f5a44ce86b4f4c1156c14bdbeece4b3f23254af1f24d4ada99e14a12dce0497e0663494d6eaf48e58c7a481b4fe5481b43d74617977445d9b2a4451a7cea43cfd02242b5338a42ad9c65421efd3341b7338b412ef2e441204cd8405999613feecaf53fb47cb03f5963d63f11b3133ef14cd93e51fe3b3dd9bdca3d317f4e3cc117773c23b23c
  | 6, 3 => 0x783dd44e7830bf1a782415f1770a4f9f76fcf4fb74297a2b74289a00740328a8732bdf7c72eb043272ca467a70655185701d61636ff14a9a6ef970676ef970426eeaf0846ebc28e76e63675c6d36bf876d257b046cf061446c79dab26c20a5576bd27a386ba3eec26b52937d6a53a82a6a10c1d969180e58680aa959679d4f6c6754697766e4cb6d66ad06a5667b89e26623e6df660dcf2d65de5ea665880cc263ee353562f3e2cb62ca299362ba0831626ae22c6234573c61e10efa61da81d361cdb89361a85c25616ac2cf60c081b75fa5e51f5e0db5e65d8901135d3edab75d3953415c86ba0f5c10f0005c0264a85a691a725a5c0a2458d7e68458cd5440
  | 6, 4 => 0x953d65299507a68793f432e29391693f932afea991aadd3191027ae390f929808f35e3838f346e288f013e468e953daa8df10bf98cf8c23d8cda8a7a8cc345198c79ffc08c6edaa78c0b847c8bea21d78bb4e0268ae435ad8a87ae768a784cb989ea70d5896a8c478888c9e78877563088272ad88825b57d8779fbe08635fa9485c9f87785c249c084fccbd184ef604a84a845fd84992613844b26e283b63187834f55ff82df518682ae82a28287948b81307eda81252b08803b48787fe0fb6b7f6febe07f5676647d30fc317cc86c177c72959b7bc583277b3cbbc67b3832d67a840ff77a21c62f79d8ff2579951c5e787fc807787346327868d6197843260f
  | 6, 5 => 0xb08fc139b0499080b03ee8f2b03b1c5fb02ed5acb016c9ccaf16d433aef48215ade9db15adc5e519adb915e7ad4fa0b0ad4646eaad2c0b55aca422e4ac778b73ac637b96ac269518ac251fbdab70c5ebaabd402daa8eb9bbaa3564d4a8fc3611a8cc5a0fa8c19ff7a82ef85ea80f84bea803f693a7b0e629a79c9d6da67292aea65948dca6428ec8a52c1265a512ae92a48a5091a46b4d85a41cad35a3932204a371cb14a1da4676a18edf24a1203fb39fcf06739f82b41a9f6861d19f0aeb979ec8a35e9e2954c09d40e9bd9d13f6189b2b5ef69afdcf6c9aaa6e259a2ce15199b1d7429956921498d2e51b9827c32596c9b0ba96053d6d95fc171095521fb2
  | 6, 6 => 0xce053d60cdef7705cdc9abd4cdac779bcd7c2847cd2f9a87cd297221cc621cc6cc22a61bcb87a5f9cb5b9707cad7f953ca8636ebca58b31cca3419c9c9e6e84dc9a27740c8457d66c7adf1c2c79e5043c75d9157c70d5cd1c67c5278c6497383c619dc44c5d5f009c51fa9f3c436f9f4c3d6813dc3821e5ac2c7ab7fc20f8903c19e02f3c12a7520c0aefa8cc05fca4bbffcf3b1bebd2cbbbe2947dfbdce1e3abdaad0dbbd284149bacc42f9ba9697f5ba04a7adb917c0dab821e9fab7e923a8b749d50ab71a8f34b69d671ab69c1830b57273e1b4b03f29b4458a1bb4081b57b3619098b30e766cb3096afcb2c1810db24c7633b24a4286b242d147b17daeee
  | 6, 7 => 0xebe2db01eb865a11eb7e3a82eb6741f1eb3d085aeb03451dea76f9e3ea1a23b6e989b504e94d7ecbe9153832e90f0d98e897cdd8e872ec00e85f79c5e80a176fe7e8f3aee7dd3e81e79f3af1e6163fdce4f36053e477a166e3671350e3063862e2baff88e2afebb8e24836b6df085abbde648a05dd953c08dcefdbbfdbcd1d99db2c04c2db02b3cedafa1c1ddaac65f1d9f9fb5ad87adef8d8593719d83fd346d831d2fad7e9990fd7d48127d70f62e6d709b0d6d708d53cd6381cf3d5ede292d524eb9fd4d9d53dd43a869fd41e9489d3315ec6d2c3793bd22b0b99d1f064f2d1ed39add11b0611d0b12febcef720e2cebcaa6dcead08eece08878ece05acd1
  | 6, 8 => 0xfff07ad1ff70ff4afeeb6be0fe0316c1fdf9659afdf4a2a0fdcdda79fda01cccfd85d7d0fcf5bcb6fcc34916fcae0856fc89b454fc813e75fc7745b2fc697111fc59569ffc1e9ecafc02cecffb7f6b5afb54698ffaeb22b7f9e348d9f86a8a06f8675426f82000b7f805289ff790e489f76d7ab6f71c22a4f6661b63f61649e1f6019973f5dedc51f59f4fabf56a6c6af50fe61ff4fbad49f473c11ef37be6c6f28cf32df275fa9cf261f162f10cb4d1f0f66ff4f09b526cf0986dafefe31034eebd1655ee839dc7ee828bceee5bb3bfee2745bcee12c54ded21e812ed2150faec89ff59ec384145ebed4b1a
  | 7, 0 => 0x6487f4b0630021d0626d8910614be9f060d74be05f6b71805eae67805e4af2405e09f5605c6c8a205b329cf05b2eac5058ca52a0573298d055fb0270544cdf6050cdc2204ede40504e70ca904ddb57304dab32c047e8d15046cf47e0436b1710402104d03b9fe3d03b92f8603afd08103a7a7ad039a82b703887dd8034547c703354fe40335143e02fbbdeb02f5fddb02db817802d338cd02975820028e484802828f6e027dd2a4027b432e0253480f023e56a5023de7c80229321f02210919020a349501dfe0b301bf50c301a61b81019f51af019b811a019520ef018f91e40181477c01766d81016d7b82015f40100129179e01271ba701189fc600252651
  | 7, 1 => 0xe68f5ce0e5684bd0e1170b10de050250db6ae630daeef0b0d8687440cfdf2310ce117920c9f1b370c6d08f20c3239c80c3025590c1b94cd0c10da480c0600430bef031c0bac83940b7770420b0d46330acc9fe20abbeaee0a9cd3050a43775b09f7460b099ff3b1099b8c9b0993718c098a34cd097f42550971ca1b09646595094b95710918ed40090422d808d38c9608c04d1d08bd92c00895d51908826e6c086df8bb082b9e3d0828fed708198c99080df7c008028ac807e60fd707e5086e07c8d1c207c6446507a1618d078cc032077bbb350749dc20070b6e270709636c06e0c14b06d1977a06c6272f0694c235068d4b130682030e0674bcee0661f081
  | 7, 2 => 0x167ebc1d15b7d54b15b01190159c89ed159b56a615653d6815554fd0154ef378151f94c714dd730214b7c4bd14b11a8914a46d62149a4ea1145be6f1142e49d61425a526141a49b2140984d713b4922613b13c8e13ab2e5f138eec7e1357233a131968a612e220cf1288b046128628ed127d3d8e125667471255565b1238304e1227f09d122391de1205328f11e861ff11dfb0c711c9fc591194d57e1158bc8d1149f222113c00b6112ec5f51117f3001100bba210f57630108dfb0010873aff10391595101cf3100fcf05c80fcc143d0fb89c5c0f7d0cdf0f7422410f5e8c8c0ef660410ed4fd100ed4b88e0eb73d540ea563de0e9b4d760e86711a0e7b5b73
  | 7, 3 => 0x1d69801d1d64beba1d2535041d1ff9bc1d134ea11d0839f91d04b3a81cf266f11cbc6c011ca711891ca1fc5c1c9476741c9385c61c8ea6f71c3444581c166f5f1c02e4e51bf4b44a1bdb1f341bd07d241ba9074c1b8f4bc21b8989a61b6db4001b67bfdb1af7262a1adb9ef91a939d131a8bc8ff1a7cb64b1a76b50e1a583b2f1a2448241a0fd8341a0a201f1a0397ba19f944a419ed676819e4b47719dee4d419880fa91972931919728323196926bf1957081119524f05194a9f6818da7e6718baa09918b26e2218a064fc1866712a182bf8cf181dbe2817d58bc317c2485d17bd685317a485a01769b9701747ce40172babbb1702826616c75507169411ed
  | 7, 4 => 0x2565128125613c15252f45e325111326250869ae25044d2724927c1124879a1a2457de7a242a74e024103ef623fa4a1723efb98523a8da942399309c2379a87f233e83e6232ccd7d23219c852305e8be2304dae022abcb44225227cd2230b3e322272e9b21f0ebfc219e81df218a645621701c682164fee02161cccc2145779a213fea01212bd5322125b1672118d8ca21125065210940e420fdc49f20fb4f1320d1d0a420814bc420583cea20512ac520448ff32039fdd7202d96911fd8901f1fcef5c61fc1b3651fa9b9161f95ceec1f4d462b1f25c4b81f09d1041ec8714f1eb906901e85d81f1e0058df1df400891dc7c5df1daf8ff81daa88951d9a8590
  | 7, 5 => 0x2ceadb072cdf28f32cd9d1a82cd48a3e2cc994be2cbfb75d2cba5f7d2cb128462ca863242c35d6762c1f78e42c1be5ab2be357312b93415e2b69304b2b56f6542ae9f80c2ad101ba2abf74ef2aaf4fd82a9ff2af2a88612a2a71985b2a14a16929f77cbb29c9cb49297cc0d4296883742935e746290c466228f2496d28d62a6228d4d79428d0b9a828c54331289dd9bf289b7f93289ae8a12898a3ce2880dc4028708577286f8452286eb3dd28508030283f1c4d2817f98f27d6774d27d27a5a27bf8f032773e486273c4f3c2726dd4726d06c1026b7a5be2688f48d26144d3626099ed525f197ff25c5d19325c57f8825c5372925836aef25720095256a2da7
  | 7, 6 => 0x3311e29232f5b1f632dfb21b32c69f3432ba0bc33276ea7c32447a0d31ceea5331c427d731bfd6e131b0b55131af17ac313eddd2311656bb3107d3ae30fab3023092a0e2308f3f3f308ead5a3074800e3044b910303247ff302a880b3018738030106e572ff39f242ff00c9c2fb4080e2fa0d4092f98a1c82f7e31ac2f7b6cba2f775b232f33f4072f15f2d72f14219e2eee210f2ee6a1a12e80ed852e79a6882e7449d82e4f101d2e43c3c12e2cb24b2e1f778a2e19d2062e11824d2dee4d682de7e42e2dd5e4112dca65fb2dc7666c2dc6d7902dbf2a542db8ca292d7eac952d4d2e3b2d48cd4d2d460c5f2d15dbf32cfda1512cf45da32ceec5e32ceb381e
  | 7, 7 => 0x3a7c283e3a1fbb533a12271c3a046aa139ae918a39ad638a39ac62e43995604539737e133944bdf9393fefff3924d04338f9f1d038de45a838c12eb938b5aab5389e3ae4389b164438879a073865c14c385be21d38495668382d8f7738168c59376a4f6937655348375e3c91374100aa3722316636f914db36f03f6536d40a5d36c497c636936f6836817d763664453f3661bf2536607174364f253836276dd135e7bfcb35d7765e358f846f3572de9c3545db6c3535d36d3532e67c350e8d4334d1c21a34d143a234aeaf2434ae4d7b346c53a434647388340e40b13403b3df33f8bf9833e9102333c0d8fd33b8069c33addc963376f899337098c0333020a9
  | 7, 8 => 0x41e2d434418491fc4184918f4183d824417c5d42417ae7e7417604ab41588a4440e6327b40bd4a3540ba3bb340811af04065899640557fc23fdd96333f8b2cfe3f5b35893f4ff09c3efbbcfe3ef2c9303eb97abd3eb68e013eadf8b13e9204e53e7a10813e51fe3b3e4888b93e3a6ae73e2424c43e19f81b3e098a5f3d927cff3d71fd593d6f2a1f3d68e4823d43831d3d35d18c3d084ce73ce410fd3cd54ec73cc125723cb7623b3ca49d893c887e7e3c7923253c6977bf3c2865463c1fe1e43bd23dc43ba453603b9f59253b5254473b22fa393b1fa0fa3aca73853ac7142a3ac456db3ab514003ab24f0e3aaffb383aa265f23a99cd023a8e31643a8b1d07
  | 7, 9 => 0x4965d1f7495a2b5d48fe15a548e7cc2148dd5c0848bcadee489cb01848711f7b486b9cc54860daab4858573a47c0936847b9f59247a9062e47989971478d5981477912bf473b00e6473a6d92472f49f74712418846f3f1d646da15bd46d9577146a5aa9346a31a044698bcb646588d09464f4da146373f9e463514bc462698db461df00c45d5b36a45b6924c45b5059c458c1b084561370c4559b20f454de4cd44efaef644e281d044af6d2d448b5842447f5f9c446609b644637b7c442d00d1442c5ec643fb4dfe43f8662a43ce667f43c11da543a00a7f43662798433fa33f42f438a742a5c7fd429bb6704287a39c42856e2f4266f78e4258c7cf423b0fde
  | 7, 10 => 0x4fe6377d4fcc83ec4fc4320d4fb750c94f85907a4f6074ce4f5a6fd74f1368704edb151c4ebdb7684e832a774e8225634e68e09d4e5aaf8b4e31041e4e2ff7f04e1ede624e162c9e4df6d1214df00e084deb64974dae62e54da171e74d7c1ea04d2885244d1a8c1c4ced57874ce69ba94cd3f7294cd1a6274cc3be474cba213e4cb7f0c94cacc4fc4ca0b7c64c9ed9d94c9ad3b34c980e0e4c3d8b974c3bfec74c2c70d04bd380b74bafb81c4b9c124d4b4480574b36c4a04b2460544b17c2144afc9a304ae809a44ae0c4aa4ac75fab4abb17904a6bdb904a4cbebc4a0a94454a09a24d49f1948249a68b8149a0cb71499b52454988577f497e8ab749731863
  | 7, 11 => 0x577f45725718f8f75710d06857106ce85702d8b156d3c25556c28bb9569e151f5694002356713ef956590b95564dfa165638135156337c84560409b255f8209255eaa36555af346c5593c9de5582580355784b9c555672e1553eb09b5539a68b55073dee54c74ec254bb116254a4efa7548e179a547d82545431b23f542bf39c541b76c253f6003c53e05ed253c3f8a45344c02b53272c7c52f219fd52e0693b52d5d4c552b8179652368d01521859bc520b52db520a8f8351e1ba9751d54e515148472e513f899f512fe88d51004d2d50fece0850fc017750ebe3bd50b5442c50af34d5508bf315506f73195047ce89503e3f225013ea855008758d4ffb3acc
  | 7, 12 => 0x5d8cf9d55d7c35235d470a605d4631575d45a2725d42352f5d08b8ec5d05a0265d03b9ec5d017f515cd503df5c90af7e5c7c04cf5c52e2da5c47f1045c46243c5c0aab315be2ef695bd2e1685bd1ec345b8b47325b799ad45b6d297d5b60eb4b5b5840ee5b3c93485b10def85accf53e5aca5d735aaac4ff5a9cf1fb5a79a54a5a757c235a75721d5a5fdbb45a5f46385a5957c45a4238f35a3cffa55a2b544f59d88ff459d2e092599470e7598f6cca59716586594545ac5943b16558fd7ae258fc5c9c58f9f4ac58e2186358d7e68458c7437a58c7185158c2ef5958a40ae1589122cd5874c9ef580aba2257d2034457b0cc4c579b647d578e7901578b36a3
  | 7, 13 => 0x652bc5bd64b7656c649f79ed64545b1d6438425e6412729763965c286354dce7633cbe4b632afeaa62ddcc1362c46bf962bc2e5c62a89ff7629cf65d6287a976628562b1627d29de62564a4f6245d479622d0e0962125aeb61f71a1261d9161e61c3c40361bfce04618f83aa61597ca7615159d7610981d0610788a560fd5a82609ba71060933622608f0109602ebcf16015d01a6013f4555ffb0ddd5ff0d10e5fe1aeb85fdec53c5fae7b465fa2262d5f83829a5f6459b65f4dc09b5f4c913f5f084a655ebb3b5d5eb20b5c5e88f3ec5e7bfcba5e6ca64b5e5e18185e214a9c5e1f89135dfd04b75dfc82eb5de69a595db7a25f5db46fad5dadfbca5d8fa1b4
  | 7, 14 => 0x6ac0491a6abc9c646a8773836a4b76f66a38ec4f6a2f9d676a288a666a10e98469fccf4469f45ddb69de091c69cae70769b7dbab69b46fdc699d81266991695b697e6e45696e78c469548d24693b145f693978f969183bbd690b0d396908484768ff83c268fcf56368e6746468e1164068bee2ec68badc8d688509b6686021f6684fbf5968025c1d67e36ec267d6a2c867d53e2767d1992867a5dec4679e3ab8679a9a756772202d673d759c672c09646722ad00670425a966f41fba66e46e6666c18c796684cbfb667d23046678e4496673126166704cbc664bccff664a2e4d65f1537665e5a9e965b9e4e5658410e76564da55655c4e5a65559138652e1b4b
  | 7, 15 => 0x70322b676fd9346f6fd553446fd3bb1e6fc727d96fa45a446f6d0f5f6f66647d6f658ee36f43ea976f172c546ef35a186ee594e96ee55b736e9fdaee6e9f61156e83e6036df0fec26db56fac6d71deff6d60d6bf6d5d4dc16d4cc7806d25116d6d22410c6d1f9e616d113c856cfba4ef6cee2f236ce2ddcd6cdf4af96cb455396c92c9926c6b07056c5e9d666c55ce416c453e1d6c30dafa6bee0e686be1a7606bcbcc066bc7b2ce6bb6e4266bb6c94b6bb337446bab9a0f6ba8875c6ba70ca76ba0ff156b78b4ba6b6f4ef26b659f456b504f2a6b408f3a6b3804a96b3017626b21f2666af75d956af0fd6a6ad97ffd6accd4e26ac987926ac5e7666ac4e77d
  | 7, 16 => 0x76d220ec76b692d376abcfae76a6eed2769ada32768fb0a3768d3e1e767d73b37669dadc765f42f575f7d78c75a2edc77547f2db7545b33a753993f674fb6bb774e4177e74e27ce574c6a80d748985367480d2477471bfb5746f8f6a741250437404923d73d2f70573ccaf6873b1119373a86ee773536d5d72f8e37072c7a5f272c6c33e72c1efef72ba3b11728af817727e079d727457f0724243a3722f62307216aeb771faf0d171f2bb8171d3a02871c5b78b71c45d7b71a152de7162bd45715adeae7155f40571541dde7152b6dd71155ac470f1504670e541f070db175f70d5313b70cf873f70cd5ae470ac39d1706fc19e703d5957703978877032d0ab
  | 7, 17 => 0x7c9f7e7c7c9266867c85f1297c7fc2207c7f02d67c3f68397c3b9ef67c2dd0197c1ebfe47c03addc7beb5b9d7bb243c27baf134d7bac4d1a7b8acdea7b725d687b5f89e47b28e4477b2108ee7b103aa87afac6a87af3b7bb7ae56f737adde4597ab727927aade3e47a9eb29b7a831aff7a6bf5b27a5ac6337a5716df7a32e6c479ef6f1079c3821679b4a839799d34767988b4ed79716f92796641d9795b686a7922799578ec302a78ebe05e78d0df7878ba6f2e789de8b6789be7d6786dfc597862d689785ddb12785978f07858dcaa77dfd53c77d80d1677cbd18277c666a777a285027786e69577732a2677540ede7752f08077323623770282c076e30130
  | 7, 18 => 0x83461925833c7e9483079e278302b3d682f7a9aa82f798d582f711c782ca0a15828ac9e3827719248272603e826c80338200dc4781db8c7a81c8c2f481a29664819c32b281975c238168cc8a8130b34b812ecf508128f3f38119fa0281116368810886ac8103242c80fcaa6180f4170380f382ad80b8c97c80b1852280a4e2c780739204806943d180576af380458e7c803070bd8019ed817fe457a97fd996ed7f89bf0c7f7cb5047f6febe07f6c93bd7f491f307f34c9357f2d59fd7f21f4997f1dbf9e7ef423fe7eee8de77eed37017eb870de7eb5102b7e6b005c7e4c27237e3a6b087dd1f9c17d4a419d7d347ede7d18f8ad7ce182a37cb3b30f7ca027e2
  | 7, 19 => 0x8a9d0fa98a962e7d8a5e23ca8a53e2428a201d6f8a1656d289c7447a89c21aea89ac642089837b278952d7948944bb8888ef6b0288b6d63c8869664f885bec338856635b8826a0348820d24188209b79881a721687bd1ad887886c4b878389bf8778745f873c288b8738119c8737a3098737715886d5be93866f30f68669f43a865fd91e864f2f8686453eb9861a5c818618a37a860c2be685fefde185f6bca685940efa8577d8858574e55285721f6a8562cae285437c80852cab0a8515b8cd84f3169584dd20f184a52c198495622f848eec4d845b963e84574fee8456fc7c843103188428a1a984135e9583bf71ac83b31a7d8394a9d48379d2b5834f6b1f
  | 7, 20 => 0x91b813ea919a854891950952916040ff9143acf2912e86b99129b391911fadd990f2ef969061903f90211671900bf66b8ff96af68ff6a4168ff0a8ab8fefbcc68fbfa2c28fb2a1848fab39728faa2cc78f8b65ae8f6eb9328f295bc48f088a868ec451bd8e902fad8e6b60fe8e46ca478e1d627c8e032ec18d9ceb668d9225708d81b37d8d76345a8d0967238cfc5fa38ce6acb38cbb13f68cb5433f8ca1c75b8c89107e8c839dfd8c76a0dc8c764e5c8c50b03d8c3d8abd8bd6858c8bd60d088bb1328c8ba1dbf28b9167418b90331e8b6d2c9d8b6a2f168b67488a8b4b26058b34a47b8b33bd8c8b2f2b7f8b226ac38af2be0a8ac1d3288aa94f158aa2abe8
  | 7, 21 => 0x97d1d21e97c4975d97b8aff497a7d927974c6b94974a5a399709d55196fce5c696ed6b4b96d72ef996a90ab6968194de967edfc8965c9589965176999635ae2396305e109603bfef960245c695dd264195c7433b95c31af8959ee858957c05e69553881e954d6df6952c1b2795225003951f691794f20c5594afe61394ad7817949410e39493f2d8947964ed946f5c0e9437159c940baf2d93da0a209395376a938b73e29353153f9350940a934ff48a934f2dc493384e8a9323bdfe92fb6e8992e53e3792db9ffa92baeec89296efa99274f2959274a5289270e1909263d170925aa1b39247711192427637923924e792352ad9922a94d291d7069f91cac90e
  | 7, 22 => 0x9e33d4ec9e2954c09e0214fd9dfc23f69dfb40999df4f9a79dcf7e389dccd3d09da56a379da25e409d8d66309d4f28a99d3f16bb9cf729b79cebfdea9ce2885c9cd5fbe69caed7489c9c72169c926e6c9c6d66999c64a3b89c44bee19c0635639bd8bd039bd4a9df9bc623109bb404629bab3d6d9b5bb1f19b2dce579ae8c2cb9abdc1009a8bf7aa9a759f419a67f3379a66c7f69a4707359a399e549a31aaa69a0181f199fe87bf99c9a77399c5d28899bb987e99b83634998e521e9971633f991a12f1990ffb6b98dbb86e98ccdef998c6cc95989a6e7d988b180e9874b75a9851bf229839f57d9836ef269811ba83981060a6980f33cf97fd6b5a97d861f8
  | 7, 23 => 0xa54714f0a53f8738a51841d6a50738fda4d36ceca4c294cea4bc745ba4b7b929a4456160a4234630a4151595a3d38329a3c6d6c3a3b74bbea3a86329a3a12717a39c9fa5a33be304a32d150fa32a47dca304b735a2dee76ea2d4e431a2822014a276b7d0a265b29da263db6ca25c45d6a22151bea2066a62a1e53f60a1c22db6a188a683a1677523a14856ffa10922f3a0f982e0a0e18795a0de5c31a0ca5129a0a58af5a09f4f5ea08f5b06a0855b69a07c696ba06bbb55a068cacba028cb9ca022680ca01eb416a010042ba0037b9c9f67cab99f2f2a839f1dec7a9f0c24059e99574a9e91afe89e7b41be9e6a3a109e672afb9e5912e49e4ff7719e469a26
  | 7, 24 => 0xac3bcc57ab91e6f0ab7128a0ab377bdcaafbbee0aaf860f8aaf7e2b6aa820f7faa7319c3aa6baa8baa6a444daa4f8b80aa4ba25eaa452991a9ffdafca9ce7a41a9cb87b4a9925c3da987160ea9744f92a9622045a9536d8da94ed732a927f774a917ebcda8ea807ea8d0e661a8bd2881a86f31f2a84a90f6a8255610a82101fba8126a7ca80cd343a7eaf4a4a7df1306a7de7870a7ca4bdba7b0e629a79c234da78974f5a77db8c7a778c454a7778458a76199bca75d1072a7352dc1a72b3a68a7070867a6f93ceba6d49e51a697cd48a6877131a6768364a65571c8a640a41ca63eab4ba63de32ea632cacda5f26df7a5ef21d7a5cc6a95a5c26085a596faba
  | 7, 25 => 0xb35e9826b34d471eb33dffa7b2a359d7b292ea5eb28f99edb274a0a9b26acb3eb26a3914b22e5d43b2069b61b1b90588b193fd03b1908a5bb16daea2b158ad0fb13fcd78b11cca9ab104e2a9b0ec7e09b0e236f3b0e0351cb0dd6cd1b0afa203b08e7f29b08e6291b0728791b0443e12b03b1c5faffef67fafe6968bafdef203afd780a7afd5efccafcbe12caf9efe90af78aea8af6907b9af2022c0aef48215aecc592faea402e0ae8c1e47ae651889ae45eeb5ae44786dae43e66cadf473f8addc392fadda0e1badd89541adc5e519adbb0c5badb1d04aada685f3ad74bff1ad642a73ad1aed5fad1760b6ad09eef0ad0806d3acb391a9aca5b365ac64d779
  | 7, 26 => 0xba4d6184ba47a138ba395bbeb9cec865b9b21282b9713336b95bf854b92f5c87b9238bb6b8fa157bb8e55231b8db78a7b8c7e9b5b8b4c543b8ad8c6db88ec8b7b8750d6ab8571a25b7ec80c0b7d97460b7c51bbdb7bed18eb79c1ddcb79bb9cdb791368db77ae203b76b5ca7b749d50ab73f38ddb72f4b60b6cf96beb6bcea04b68b64efb646b5eab63e8ff7b6270e3bb619a837b6187b80b5e1844eb5ca4c10b5c668b8b5ba85f3b5b461f1b58b1f69b554a760b540c9c0b52bb7ccb5151766b4fddd0cb4f848e5b4ddd1dfb4d28f2cb4c9c506b4ae3bd5b49eb14fb49aea04b4728320b457cd60b426fbacb4265a72b40748eeb3d27f62b3c24a54b35f22cf
  | 7, 27 => 0xc0ae4188c0aa5d7fc0a94172c0a7fd53c091d8acc08bbe84c0464f78c0324461c02871debfccba17bf8fc338bf6dea7dbf654938bf653cc4bf4006dbbeee72e6becd8a39becb0aa5bec8c63dbeaad687be9f0fa5be937088be766b2cbe620e8cbe54e56bbe4929dbbe390894be31cb13be1d0191be159bfbbe014fb1bdfcbc5bbdfad6fbbdd673c9bd9ee039bd8cffe8bd5c6ceabd3004cebd197d31bd1857eabcf80b4bbcf03cf9bce92dbfbce0ee17bcd904bbbccbccecbc9e6e98bc4e049dbc1d1430bbf2c071bbecc5edbbe6e79bbbcc96f0bbbb2494bb9554cdbb6bf353bb5f66ffbb49c479bb35131dbb02fa31bade97aebac6d6c8ba9c640eba506113
  | 7, 28 => 0xc7a5f884c77ded5fc75da8f3c74cab47c722d832c708d5a6c707c833c6fe3e7cc6e85493c690441dc68acfd0c677c7a3c661a8abc64bb21dc629c73fc61b1e54c61262ebc5f87b2fc5ca4838c5a264cdc576664ec53bdf28c53b428bc52e1fb3c524134fc4cf5180c4cf2a05c4b98e87c49270edc4775350c46975e9c44c184fc4417016c43bc065c4246ba5c406c3f6c3e97801c3e437a9c3e22da4c35cbd48c35a0575c353aa7fc33155b1c301791cc2d4379ac240546fc23da4f7c23b429cc22b236ac2172a5fc2023a04c1ce592cc17e3825c16eae9ec160a78dc158b17ac14fc581c1438dfbc11499b9c10fd85bc10adb92c10593c9c0b58cbbc0aefa8c
  | 7, 29 => 0xcf07a581ceea398ccee27a34ced1b316ce9d354ace924676ce6b659dce4ad0efce317d5ace2e5755cde66427cdc8ba32cdc18071cda55937cd66305ecd65b544cd52d7cdcd4803e3cd43454dcd3ae17acd286b2bcd197cd1cd168054cce31d9cccbc92c1cc6e980bcc5e9a47cc4309eccc414862cc2a050dcc0866cecbef02fbcb7d8f0bcb5012d4cb349801ca5f00a4ca54dc08ca537f57ca17292dca1620dbca011952c9f8ee7ac9f3d846c9cde932c98e47ffc93653c2c93615f1c92a98a1c8e2cba9c8d01b93c8c9026fc8c1c799c895a397c8833829c87d6749c866e722c85246a6c83a8abdc8144c74c7e9128dc7cee8a8c7c57366c7b9162ac7b58e37
  | 7, 30 => 0xd5fe0fffd5eb2864d5cf0959d5b41e40d5aa7164d5a576d8d59f3e98d57f7a4cd57a8d8cd55d9e42d54daf68d4f0f799d4ef98fad466f399d44455f0d43a869fd40a27d4d3ff0dd7d3f88ffed3f580b8d3eac63ed3b5450fd3ace227d3a2fce4d394c8cad3934a9dd388e184d36d52f2d36c2b26d3571d07d338bdb8d31e59f0d2e347b4d2ca2b1fd2a899a4d2a6e32cd2a25092d28c47b6d2824f4dd257e8b9d248728ed24558f5d23c8d64d22df939d21d77dcd1c7e360d1bac628d1ba769bd16ca0bed10eeb0ed106a349d0b2fbe9d0b1cce0d08e006fd062548ed012d5cdd00843b7d000bef7d000b71fcfe58539cfb83305cf73c5f6cf5420d8cf2e0516
  | 7, 31 => 0xdd29ad5edd2587bbdd244168dd193586dcc898cddcc2d6ebdc851221dc46d9ccdc2af9bedc0b8b92dc054a56dbebff0fdbea5838dbd29b3cdba270bddb9b881cdb96031edb7c6105db5796e8db3dab48daf1b18fdad423eedab5fe11da868036da5c102cda31b7beda2fd49dda067d68d9ff41f1d9e0ee8ed9d3059ed9c9b650d9c9159dd99b48e8d95b6233d93d87e6d923af16d9137c0cd8f816a5d8ed43cdd8d69c0bd8bf10e2d8bc4c27d8961c4ad873d567d8316a54d82c09d5d80e38fad80bf947d808765ed7f0ecd4d7d7b214d7d42785d7bd6d5dd7ad4458d74112a8d71460e3d6e2b88bd6d98d7ed6aecd92d687bc3ad6827ea1d65b92ccd61a90f7
  | 7, 32 => 0xe3c6fa69e3af3956e3a7505fe3a59ddde37cbfd9e364a704e3031480e2a3a791e29557f5e283c095e278fb6ee277a43ce2765726e27552aee26d9beee2664f93e246bba8e244b55ee243723be23a18e3e2314fc8e221226ae1fa81cde1edd638e1df1b87e1acba96e162ef24e1469ddee13a6838e10c9b80e107e125e0dc783ce0b0c46fe08a5211e07f22d5e074de69e057fc0ce04d6edde010dfbadfec8c63dfd0a4c9dfb96348df85cadedf705132df60b52adf5e7ba2df38302cdf362558df2a05d4df130c3cdf0fbfd0def54073deeb28eddee4c313de9849e3de97d81dde7f93e3de49630fde3eec65de25f21addea6151dd95649fdd8ac6c1dd82a33b
  | 7, 33 => 0xea159cccea074306e9c4d5cfe9a06d57e987797ce9840b59e964c3aee963f38ee946cd10e9430aa7e93b0ce9e935373ae8a202a5e8a04ee5e89fb0f7e8764198e8538ae5e818e661e7eb30e7e7d98cc0e7bc1e00e79d5b38e78ddb80e761dc12e73ba6c9e73402fbe7253829e71705cde6f8fa3fe6e489dbe6c3bcd6e6b6f618e6aaed47e6936f92e67043e3e645bae1e645392be6449e4fe6343ff9e6341ff9e626c786e604fcffe5f93c5de5f37bbee5f2c308e5f1b306e5de7765e5b38b9ee54da510e542f83be52648e8e50d18f3e50a5805e5059c48e4c6582be4aea01ae4a9c7bfe4a63fcce4a07e89e4966ad9e493496fe44a5e60e4386609e42f31a7
  | 7, 34 => 0xf0b61a27f0857a5ff0799319f04a4e94f047ce9cf0296f4df015cc17efbe885fefb5a3deefae69a2ef95be8def3f2384ef37a9a1ef335fc1ef2e9b0feeca28f2eeb6c0aeee9c6db8ee985603ee874af1ee459ecdee343295ee28865dee12c54dee05fc0dedf34286edecc577eddbee4ded8d83bded7b3b92ed557aeded3f1fa7ed36437bed105b43ece2987aece046c1ecaefd5dec72facaec65e546ec58a0dbec489e51ec39337dec309f4aec20b13cec15bfe8ec01a134ebed4b1aebc56ff2eba52384eb9e1ad9eb7e1f2aeb5c844eeb538ed2eb4c0913eb406b8feb222eefeb1d37caeae9f7ebeacca4d1eab44034ea9c0e9dea61766bea3d9d77ea2c176d
  | 7, 35 => 0xf644b462f642186cf635a2a4f61649e1f60e6587f5f16f3af5ed84a4f5dbf51af59c783ef582842ff542c7dcf5424769f5373f08f4fbad49f4fa1d32f4eb8451f4e61d0ef4c177d5f4b7e81ff4b303e2f4b2c32cf4a423e9f49f418ef476af49f46969daf4589332f42bd9dcf4211c37f3ea8deaf3de0afdf3cb0b4ef3b1fbf5f3acd201f3a77070f39af2c3f396896af39639ddf3733036f367d1f7f353ee98f32a4c71f303c3f4f3031826f2abe031f2a7cb66f280ddebf25261f5f22de2fdf1fe0360f1e406f9f1ca0bb0f1bc7ddcf1b84c83f195bf85f1784439f165d328f1582cd2f153a027f1411580f136cbbdf11de759f101fc6ef0d31038f0be3d76
  | 7, 36 => 0xfb84f944fb77b89bfb71c623fb6b568bfb350750fb2e4632fb23d5c7fb16a3affaf397f8fa8eaa6ffa56b6befa554296fa4eb4bdfa2bdd19fa28cdd3fa11d0d1f9f779d9f9f2d9eef9ca1920f9b38880f98630cef97c8121f96b7c3af9611aa0f9554771f943fd5ff92dd199f9208f7cf91f3fb8f90e6406f9091736f8ffd0fff8e8ddedf8dbc959f8d4c65cf8c2cb72f895c760f848f742f8456696f82e5cddf82ca004f82530ccf824c529f81aa65df8037aa5f7f54a0af7ce2a05f7813a1af7717167f7712f20f768559bf760f6a9f75cf226f75b3d8ef72ec109f721c153f71805b9f6f0fbb0f6e37eaff6bce05bf6bb19edf68e4a3df67ab570f66671a5
  | 7, 37 => 0xfffc633cffda8dd9ffabd484ff9ff7b5ff86098aff57afedff4da10aff3d1588ff2ee50eff123350ff0402b5fee73185febb539efe971ab2fe88f2a9fe770e46fe6faf54fe5269ebfe236c5afdfd4d15fdf0164bfdeaed64fd9d02e8fd8afa16fd83067ffd6ada13fd676c26fd536d0dfd3ce5b2fd1ace05fcd69e68fca2ea8cfc9f4a2efc8bca0cfc59569ffc510e04fc3af37afc02cecffbc1bc8dfbbcb1d0fbb45d77fbafb367fbadfa39fba57992fba1db9dfb88fb78
  | 8, 0 => 0x14f312d414c25be7147387c81439cce4141f8fdd133606d912fd05a512c7ac7e12a036a6126f593f126ac74e12374acd11f546a611c9fc59111d5c611101c9f510eee49c10dfc44d10bcd6ce10af5719109989db108a8de8108a262d106602d20f970d4b0f88aeee0f1c517e0ed133ec0e532e160de1f81f0db3a33c0d4c5b2b0cda57470cd4669f0c9500f20c041eab0b8daa5b0b8bbf6b0b203b970af1fed60a5133e109d69a7109703723092808eb08cb2a3508719fb807f0d02407a3890607852a5a076d9aca05c078cc04be9b5d0499b2c10451cc9a0426a54103e572760346c6ec0327c54502fbbdeb01c0cf2f019bcd0d01737d88011dc737002f4827
  | 8, 1 => 0x2547379b250869ae24c639ab24c4815c24bad1af248349f2244d7067242a74e0241a19e7240356ad23fc0e4423d4986c23937e852358f6eb22f2b39022b3913a226d9e5f2238b79e220a9a9b2205790021d460ea214b27412136416c212bd5322085ba6f204508b51feab86f1ed943511eb180c41e21c84f1dbf2e791da3c2791d22f2e51d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c1160c61b9b06e31b54b30e1a4426601983ef5b196926bf195708111917953718ed5c0818b98c20189246be1867ad1418097fbf1803566017c0281517a485a0179ba5681773f915174164871723715416ff67ae169f5cd9169ad4dc167ebc1d1658ec56159b56a6
  | 8, 2 => 0x3b76d13c3b6b92a33aa5adab3a9cdd1a39c95bf039559c2f392a12193860df7e380b1a5e37fc88ca375c328c36aa157736209e1535db239335a83339358f846f352b3a5934bd92e333e83ed833c0c90033ac494933740dd13357dd273354954532db8bcc32c96d1e32ba0bc3327c9e7a3265f7993263f9b831c32ec331b30d7c313507a63116eaad30b17a1b300d39e92ff1212a2f21b87a2f1583e82ee5f83b2ea7d59d2dbb214e2d7c3bfb2d6782ad2d2b64b72cfda1512c9d909e2c33b3742aa950482a9cb8fe2a339e2929ac83962990644b293de185292e66d9292c0d9728a5bcb427d93e0027a4a978276f815f26dddbc726c74c0626b6092925956519
  | 8, 3 => 0x4ed13bb34e31041e4d2f3c8a4d2e4be94cae6cf64c8d80f44c50a0f34c1021324b0d46544a93910d4a258bc54a1cb69d4a0c99e049e5240849dfd61948a30f48482cc71147e5621747aec13b477294e64749554c470ecdb246e757da46d9577146ce9687465f78f845d1eda1455fb1d04541e848452bb7f644efaef6448b58424488eff6440fed9243fdcee442ed440f42de074342a809fe424b4c7341cd32dd414c6349412582f0411da5b740f62fdf408d44063ff1a89f3fd89f2f3fd242ec3f643da43ef2c9303eca17bc3e51fe3b3e0800243da3a9703da141243d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73ca49d893c5cd0913bcc4b8e3ba45360
  | 8, 4 => 0x611f665760965ffb608a602b604bbc7e60364b425ff63ef25fecffb25faaa4325f6ce3e65eec2d245ebd6c475e471a635d3edab75d017f515bcd8fcd5b919bb95b7badac5b1760205ab5abb15a910ab55a5fb9955a4482815a24f22f59bf3e1358bcfd2358871ddb58845ced56cff38d567ab1f4564fc878564cc3ef562852a05619d07f55fdc57d55e7a0d655da718055b00d5b5516b86d53ebb6ee53e9ff78538ed0be533d435d532b31af5310cae852d41b9452c6dafb52b23514526f455b52652dd552377d0751bbbb755164663951529dc45111b38450c1bb7d50ba5f8b509f8ca3506e3a1a5046c44250429db54f85907a4f4e6d214f1c75a54f01e97c
  | 8, 5 => 0x75a337077547f2db752fd48174e1c74f749f06a77414985b739f2b3973793d2472f58c2c7278be2071801e44711403f870f1504670e422b0706ffaba70227bd6700149d46f9675c96f36b6b86f1f7e7a6ebd78496ea16f056e04382c6d97aec66d6ed5cb6c96dad26c8cdfa26bf88c416bf5ec266bd02c766bbf6b7e6b58cb236afb3f026af4746f6aeac5db6ad542766a866f276a20792e6a0e5a806874221a685bd80f67af13ba67a3692b679b211f67360e8c6716b47367108e5267103ec5664b1a336608c413655e0be1655be55d64ede01564d6e24c64bb1a68644d15206438425e63ff7f4763e020e462a89ff762125aeb620d6f8d619f6a4561677585
  | 8, 6 => 0x8c5ba5cf8b1d15ca8ac1d3288969c3558911bc2488c8f86088c3fb8588a3b6dc87a846248646d6de861b4d8585db428985cf5b4385b3ccb1859d96c6857f3777855c728484d2c17584d0ab2d841693fa84013fe783b31a7d83974926836cb1a683490ab08302b3d6824ebd7681d2870381a2fbbd816c4ed88128f3f3810644fc8077f719801c3ae37fbb0c1d7ed5e67c7dcefbd27d57e2b57c40e7c27c3a52057bdc910e7b84bff87b7c8fb07ae964887ac3e1087ac297f57a98c0657a7938dc7a5ac6337a51c30479ff8fe979fc07f67985c09778d7caf17858dcaa77cbd182779b444e76e1ad9c76b73a477673e45e76518918764d3db5764401fc76374ac7
  | 8, 7 => 0x9bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b237b579a7af97c9a31aaa69a02cdee99f9d8c399d4553f999e3acc991cda3d98fd6fd798c8770b989ed467988b180e97de4ccf97a2ad88979476b897941ecf9790a9e0977c745d97181da996f519d9967edfc8966e67f096608734964fc4fc95f9626495cb9afe958aec459542aab194ea215094dbd1b494acc9529492ddb29477c9879437159c94213f9092bd4609928a057692427637923c767591ffdd07917f8e97913e368f90dec3a290761323906c6bd98ff96af68faa1b9f8f9730f68f8b65ae8f66a91b8f0950aa8f0252678ea1b5b78e3118c78dbf9f568d8425078d452c7b8d0214918ca87718
  | 8, 8 => 0xb1838f47b158ad0fb14a7c74b141b29ab0bd8805b0b62913b03b1c5fb0316723aff87daeafe37ca7afabcd08af99e6ccae6ff2a8ae08364cadf62d26adb8d1c0ad1f9a1cac584a90aba7945fab8e1314ab2b8525aabb0592aa7319c3a96bd003a92e1f67a906a98fa8fdcabba8aceb64a888922ba7de7870a77db8c7a70cc526a6ea9da8a5dd0329a57263d1a558841ea549f6c7a4c9dd97a42a80b8a4234630a3dc3944a3d3d878a3bebdf8a3ac4ce7a304b735a2729855a26835d3a203df1fa1f4e361a1ea2ffda156df12a0e18795a08ce91fa04f7c21a039bc45a022680c9f9b20929f36c9de9ee8568d9df24a1a9deb9d439ddb52d89c6b500d9c08a19f
  | 8, 9 => 0xc58557c3c5742e9cc4cca2acc43bc065c3e57ed0c3827a75c3753fb4c2d474bfc2157f87c1ad5ec7c1522335c11b76cfc0edcc81c0a94172c060a091c02871dec026c9e4c02126d4c016ba9bbfd6d0e9bf942fc8be769f18be620e8cbe2c3e52bd95ab3dbd541193bd4e9e51bd15572dbcc844cbbc1d1430bbe6ae2bbb67486ebb5f66ffbb553d6fbab4727abaa031c9ba53eca2ba47a138ba322c81b9fc0058b9c192a0b9a45e1db981579cb940c30cb93140c9b8db3bf4b806c79fb7f96484b7ba7b55b749d50ab6e02c80b6b375dab5e0fc76b5bdd37bb535655eb51da5ecb41a71fab40748eeb3ef6d88b3c7f7b0b35ff266b275c1e6b25ec8e9b19e29ac
  | 8, 10 => 0xda5e734eda1ba67fd9f67adfd99ad6ebd992242bd982c8fbd916e5cfd7c1c93cd7a6873cd753c3f4d7000549d6363344d58f793dd519e096d4c65289d4b4a79ed48d31c6d45050ead43a869fd428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d23eabb7d1c37e0ed118e234d0ab1f49cff609b7cf54f589cee4c42bcedaf033ceb7c1d8ce904c00ce16f6e3ce0e84ffcdef810bcd9702facd79adfbcb884e68cb694c08cb41d630cacb121ccab0ad57ca8c625dca1e5d15c98e47ffc972257ac92fe007c90dcec6c8f91191c88323f1c7fd48dcc7b80108c7abb727c77d5d96c753aa54c708d5a6c68acfd0c66c1ee5c6579413
  | 8, 11 => 0xf029aa86efb5a3deeee28738eeb98278ee9b0dd6ee9a4055ee18b783ee12c54ded6973f8ed070007ecf3ebfdece124ddec85e6b5ec663512ebf3dd49ebeba476ebe13684ebc5bbfbeb8687baeb7d2b56eb6b0ca8eb406b8feacf38b1eace13c6eab44034eaac3b0bea5d0618e9e3dfc4e9b88a37e9877a69e8a9e5dbe892c0b4e78c552be72b167be7125d9fe6c3db03e6a45857e5f2c308e5685c65e50d18f3e4ee680be3cc9162e3412cc1e0b0bd65e07b3ab3e042b81de010dfbadffd34dddf5c7d15df1b03fddf0b1436deae0fc1de9c7c68de7c5035de2570bcddb2f137ddae2572dd44ebefdccedae9dc5b1b28db7c6105db747efcdab6ff36da8a437a
  | 8, 12 => 0xff652815ff33d146ff257e59ff0a3806fee73185fee14d72feceb7ccfe971ab2fe09dc14fddc089cfbcfa734fba0a51cfb3c38d9fb23d5c7fabb6945fab21684f9dd0963f98cef47f9554771f92dd199f8efc2edf8ec2452f8350b36f7fa7a3ef7af6be0f7a272fef78cfa2ef6b22f67f6b00b97f63e7977f61649e1f4b6683ef4643038f452118af303e5cdf303c3f4f2dc4118f29f8f19f29bf981f28c5bebf2894adcf26d989ff24622c7f1de1c4af1af9c79f198da04f179c596f13196a3
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54de5f2c308c708d5a6c43bc065c02871debc1d1430b40748eea0e187958ff96af68f8b65ae77cbd1825d017f514e31041e46d957713d084ce7358f846f1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc91027541a314c440800000000c910200000000000000000000000001000855048430400000000c910200000000c9102760161044040800000000c9102760161044040800149104403040014520480304
  | 6, 0 => 0x500c52070000a544c430800000000c910400000000061050000a530413080001203806308000000000000000000000021000000000000001000000380a2080000000000001000000000a100000000000e10000000544c820700000544402070000003806204000000000610500000000000030000000012105000000000a10500002520c53080000000000003000000000e10000000000061050000000101100000000000000200000000021000000000000005000000000e100000000000210700000000021050001a520c5308
  | 6, 1 => 0xe1044030800000000000080000003802207000000000e100000000000a10000000001011000000000000001000000180220800000000000000000000000003000000000e104000000380620700000214842040000000000002000000000a105000000000a10000000000c4108000000000a10500000000000030000054484204000000380620700000000841050000000000001000000000e100000000590920400000028062070000020480204000000000000000000314c42070000000002105000000010110000000304c0207
  | 6, 2 => 0x21050000000000000000000010110000000534842040000000002100000000000210500000000c9102000120380a30800000018c9204000000000000100000028c92040000000000003000000000a105000000380620400000000061000000054440204000005444020700000000000000018d52040308000000000a105000000000000100000000000060000000000002000000000610400000028022040000000000001000000000000300000000000010000000006100000000000000100000000000030000000000000
  | 6, 3 => 0x32480204000000000e100000000000610000000544c4207000000000210000000000851040000000000002000000001210500000038062070000003802207000005444020400000028022040000000000000000000000e100000000000000300000000000010019152040308000000000e104000000380a207000000000000100000000c510000002314c4308000000000a10400000544c420700000000000000014d530063080000e02806308000000000e1000000000000002001940384130800000000061000000000000006
  | 6, 4 => 0x30000000109104000000000210500000544c820800000534842040000000006105000000380a20400000000000020000000000002000000000a10000000000000030000000006100000000000e104000000380620400000028062040000000002100000000000e1000000000000000000000000610500000000000010000000002105000000000000000000000121080000000000003000000000000100000000061070000000002107000000000000000000000021040000000000001000000380a2040000052440204
  | 6, 5 => 0x60000000909204000120180230800000018c920400000028062070000010440204000000000e1040000000002108000000000000500000000c9104000000380a2070000000002105000000000e105000000000000200141500063080000000000001000000000000300000018022070000000084105000000000a100000000000610700000000000000000002806204000000000000200180544c530800000001011000000000002100001844350530800000544402040000000000005000000000a1000000000006104
  | 6, 6 => 0x314c4207000000000e1000000000006100000000000000000000000000050000000000006000000000000000000544c4207000000000a108000000000e105000000010110000000000000020000000000003000000000e10000000504842040001a314c4308000000000000200000018022070000002806204000000000a104000000000610000000018c9204000000000000200000000000000000000000007000000000a1000000000101100000000000a1070000000000001000000380a20400000000000020019132084308
  | 6, 7 => 0x5000000000a105000000380620700000000000020000000084105000120280230800000000c51000000000000003000000000000100000008c9204000000000e10500006544c83080000002802207000000000000200188514c0308000000000000100000000841050000000000005000000000a1070000002806204000000000610000000500c52070000000000001000000000a10800000544c820700151314c43080000000000001000000380620400000028c9204000000000000200000544c82070000000002105
  | 6, 8 => 0xe1080000000000001000000000e100000000008410500000000021070000000000005000000000000200002520c5308000000008410500000520c52070000000000001000000000210500006520c5308000000000a100000000000000500000520c5208000000000000500016104403080000000002100000000000000000000000021040000000000003000000000a1000000a0180230800002544c430800012520c5308000000000610500000000021050000000000001000000000a10000000000061050000000000001
  | 6, 9 => 0x1913208430800000000061050000000000001000000380a20400000000000040000000002105000005444020400006304c030800000000061050000000002100000000000a1000000000006105000000000210500000520412040000000000003000000000000300000000c9102000000000000100000000021000000053484204000000000a10400000000061000000000000001000000010910400012304c03080000000000003000000000a1000000053041207000000000e105000000000e1000000000000001000000000e105
  | 6, 10 => 0x12314c4308000000000000200184434c530800188314c430800000000000030000000006100000000000000100000544402040014d3208430800000544c42070000054440204000000000e1050000000101100000000000e1050000000000001000005348420400000000c8107000000000000300000000841050000e01802308000000000a1040001a52041308000000000000300000000000010000000000005000000010110000000000000060000000000001000000000a105000120380230800000000000010000000002100
  | 6, 11 => 0x10000003806207000000000e1000000002806204000000000000500000314c420700000000000020000a304c03080000000000005000000000000300000000000030000000000001000000000000400000000121050000053041207000000000a100000000000a105000000000610000000000c910200000048062080000000000001000000000a1050000000006100000000000000000000000c91040000000006105000000000a1000000000000005000000000000400000000021000000000101100
  | 6, 12 => 0x544c420700000058c9204000000000000000000018022070000e520c53080000000000000000065204130800000000000030000000000002000000000e105000000000000200000544c42070000e02802308000000000000300000500c5207000000000000100000000021000001252041308000000000e10500000520c52070000001802204000000000e105000000380a207000000000e10000000520c52070000052041207000000000e105000000008510400000008c9204000000010110000000000061000000000002100
  | 6, 13 => 0x544402070000000000001001940484130800000000000030000000000003000000380a20700000000061050000000000002000000380220400000000000010000000000002000000000a10000000000000010000a314c43080000000000002000000000000100000039092040000002806204000000480a208000000000e100000000000000300000000000020000000000001000000000000200000000021070000051480204000000000a10500000000061050000000000002000000000a10500000000021040000000000001
  | 6, 14 => 0x10001a544c830800000000121050000054484204000121044030800000000021070000000000001000000008410500000019092040000000000005000000000e10000000000000070000000002105000000000a10500000000021080000010440207000000000000500000524c42040000000006100000000000a100000000180220400000000000040000000000001000000010110000000000000030000000002105000000190920400000000000050000002806208000000000210000000544c42080000000002108
  | 6, 15 => 0x18c92040000000006105000000000e10500012530413080000000006100000000000e1050000000000002000000000a105000000480e20800000000c9102000000280620700000000841050018532084308000000280220400000000c41070000000002100000002148420400000544c420700000000000070000000000001000000000e105000000000e1050000000002104000000000e1050000000000006000000000000600000000021050014521080308000000000000200000008c92040001a544c43080000003802204
  | 6, 16 => 0x280620700002544c830800000000000060000000000006000000000a1000000000002105000000280620700000520c52070000000006104000000000e105000000000000000188544c530800006544c430800000000061050000653041308000000000000500000000000030000003802204000000008410500000038062080000000000000000000000e105000000000e1000000000002100000000000e1040000000000003000000001210000000000000010001202806308000000000000400000544c82070000000000000
  | 6, 17 => 0x2100000000000210500000500c520700000000000010000a10440308000000380620400000000000030000000006107000000000a1050000e52041308000000000e10000000000000020000000000005000000280220700000000000060000000000004000003248020400000000061050000000000000000000000610500000000000050000000000003000000000a1000000001802204000000000000400000000c91020000001802204
  | 7, 0 => 0xa1070000000000000000000000000000000000c01070000000000000000000000a104000000000610800000000000040000000000006000000000a10400000000000000000000000005000000000a108000000000000200000038022080000000000002000000000e105000000000610700000000000000000000000003000000000a107000000000210700000314c4207000000004010700000520c520800000000000080000000041104000000380220400000000061000000021484204000000000a105000000000e107
  | 7, 1 => 0x2148420400000000000050000000000001000000000000400000000841050000000002104000005100e208000000000000200000544c42080000000000000000005100e20800000000061040000000085104000000000210700000000000000000000000000000000000e10000000000c51000000010440208000000000e1070000000000000000000000610000000000c9104000000000000200000000000040000000000005000000000000700000514022080000002802207000000000610400000000000060000000000004
  | 7, 2 => 0x40000000000002000000000000400000000c9104000000480e20800000000000020000002802208000000000000500000018022040000000000003000000000a104000000090d2080000000000001000000000e107000000000000300000000000010000000000000000000000e104000000000210400000000851040000000002104000000000a104000000000e10400000000c9104000000000a10000000048c1208000000000000100000028062080000000000002000000000e10500000028022080000000000004
  | 7, 3 => 0xa107000000480a208000000000000100000018c12080000000000005000000380a20700000000000050000003905208000000000e10500000028c02080000000084105000000000000100000038062040000000002100000000008410700000544c420800000000000030000000040107000000000e10400000314c4208000000000a1050000000000001000000380220800000544c8208000000000000500000520c5207000000000000500000000021070000000000002000000480220800000000000010000000002100
  | 7, 4 => 0x6100000000000e107000000000a100000000000000000000000000010000000002104000000000a107000000000a10400000304c0208000000000610700000019052080000000000002000000000000600000000000000000001802208000000380a207000000380a2040000004884208000000380620800000000000060000004840208000000000a1000000000000002000000090d20800000000000080000000006104000000000a105000004348420800000000000040000054484208000000000a1050000000000008
  | 7, 5 => 0xe104000000000000500000000000020000000000007000000000000000000028062080000020480204000000380220800000544402040000000000001000000000000200000544c420800000520412080000003802204000000000000000000000000010000000002100000000000000500000000000050000000000007000000000a104000000000000200000000000000000002901208000000000000300000000000030000002806207000000000610400000000000010000000000003000000000a1000000000000008
  | 7, 6 => 0x200000000c8107000000480e2080000004802208000000000000000000008c420800000000000020000000000002000000388420800000048c520800000000000000000000000000000000010c1040000000000002000000000210400000000841070000000000003000000000610000000000061000000000000005000000000000200000000c910400000514802080000000000003000000000000500000000c8104000000000210400000028062040000001884208000000000a10800000018402080000000000000
  | 7, 7 => 0x53484204000000380220800000000c81070000002806208000000000000100000104402040000000000003000000390d20800000511012080000000002105000000000e1070000000006104000000000a100000000000000000000000021040000000000000000000000a104000000000a105000000000000100000018022070000001802204000000000a1000000000000000000000000000600000000061000000000000000000000000a107000000000210400000000c91040000000000003000000000e1000000000000001
  | 7, 8 => 0x50000000000002000000000000100000038062080000001802208000000001210800000028c9204000000000e100000000088420800000000000020000000000003000000000000500000534402040000000000000000000000e10000000520c120800000008c8208000000000e105000000000a100000000000000600000000000050000000000002000000000000200000028062040000000040107000000380a204000000000000300000314c4208000000000e105000000000000200000000000050000000000000
  | 7, 9 => 0x5210d208000000000e1070000000000001000000088020800000544c020800000544842040000000040107000000000000000000000000010000000000000000000380620400000000061040000000000001000000000e105000005204120800000000000050000000000005000000000e105000000000a10000000544c820800000000c51040000000000001000000000e10500000000021050000000000000000000000a108000000280220400000514c8208000000480e20800000434c0208
  | 7, 10 => 0x85104000000000000100000544c42080000053480204000000000000100000544c42070000000084107000000000000800000038062080000000006108000000000000300000000021050000000000000000000000000100000544402080000000002105000000000a1070000000000000000000000210000000000021040000000006105000000000a10000000001091040000002802204000000000a1050000000000000000000000e10400000000000020000000000002000000380220700000000000060000000000000
  | 7, 11 => 0x10000000101100000000000210700000000061040000052006208000000380a208000000588420800000000c010700000000000050000000006105000000000000500000000000010000000000002000000004010700000000000060000000085104000000000000500000028c120800000000021070000000000005000000000000200000000061050000003802208000000000000100000000000030000000006107000000000000000000000000050000000006105000000000610000000000000020000000000001
  | 7, 12 => 0x21070000000000008000000000000200000000000080000051402208000000000210700000000021080000000000000000000000000700000000000030000000000005000000000a10700000029052080000000000000000000000000100000000c8107000000000000200000048062080000000006105000005200e20800000000c9104000005440220800000314c4208000000280220800000544402070000000002107000000000210400000000000070000000000000000000000000100000000000050000000000006
  | 7, 13 => 0x100000000c5107000000000000300000038062070000000000004000005440620800000000000020000000000001000002148420400000000000050000000000002000000000000200000000021000000000006100000000000e100000000000610800000000000010000000002108000000000e1000000000000003000000000e107000000480e20800000000c4107000000000000200000520c52070000053406208000000004010700000000000020000000000002000000000000100000000000030000053484204
  | 7, 14 => 0x10000000006107000005340220800000520412080000000000001000000000e10500000511012080000000000001000000000000000000314c420700000000000000000000084107000000480620800000104402070000003901208000000000a1040000000000007000000000000100000000021040000000000002000000084020800000038062070000000002108000000000a1000000000000002000000000000200000000000010000002840208000000000210500000520c5208000000000e1070000000000003
  | 7, 15 => 0xa100000000180220700000000000010000000000002000000000e10500000000061050000000000000000000000000300000000000000000000000000000000000000400000000000050000001802207000000000e10800000028022070000000000004000000008410700000000c91040000000006107000000000610700000000000030000000000005000000000a1040000000002100000000180220800000000000030000000000004000000380620800000000000060000000000005000005000e2080000000002105
  | 7, 16 => 0x28c520800000000000010000000000002000000000a100000000000210700000000000030000000000006000000008510400000520c5208000000000e107000000000000000000000000000000000000002000000000e1080000000080107000000000a1040000001802207000000000000000000000c9104000000000000500000000061070000020480204000000000a1000000000000003000000000000100000000000050000000000005000000000000500000000000020000000000002000000000a1000000000000005
  | 7, 17 => 0x1000000000000200000000000010000000000006000000000000500000000000000000000000000000000000210500000000000050000000000001000000000210400000000021040000000000005000000000000100000000c51070000000000005000000000000400000000000020000003806208000000000000200000520c52070000000000003000001044020800000000000020000052041208000000000000000000001091040000000000001000000000a1040000000000006000000380a2080000000000000
  | 7, 18 => 0x100000008c82080000000000003000000000e100000000000e104000000380a2080000000000003000000000a1000000000000001000000000000500000000000030000000000000000000000a1040000000000000000000000000200000000061000000000000007000000000000300000008c520800000000c9104000000000a1050000000002105000000000e10800000304c020800000000000030000000000004000000000610000000000000020000000041104000000000a10400000000061070000000000002
  | 7, 19 => 0x52041208000000000000100000000c01070000000000003000000000610500000000000010000000000005000000000e10500000048062080000000002107000000000000000000000c1104000000000000300000000c410700000000000000000000000006000000000000300000534842040000002802204000000000000300000000000010000000000002000000480620800000000121040000000002100000005304120700000000000000000000000003000000000210000000000000060000000000000000000000a105
  | 7, 20 => 0x588020800000038c120800000000061050000000000002000000000610400000000000030000000000005000005110d2080000000080104000000000000100000000c5104000000000000200000048062080000000000001000000000000100000000c8107000000380a204000000000a10000000000000000000000000003000000000a10500000000c810700000520c120800000000061070000000002105000000000e105000000000e10000000000c0107000000000e107000000000210800000000061040000000000001
  | 7, 21 => 0x610000000000000080000000000000000000380a207000000000000000000000000030000003802208000000000000500000210802080000000002107000000000000700000304c020700000000061040000020480204000000000000000000048c020800000000000010000000000002000000000000100000000c8107000000000a1080000000000002000000000a1040000000000000000000000000200000000021050000000000001000000000a104000000000000000000000c410700000000021000000000000000
  | 7, 22 => 0x61040000053006208000000000000100000304c020800000000000030000000000002000000000a100000000000000500000000000010000000000001000000480a208000000000000600000028062040000000000008000000000610700000028062080000000000000000000000a104000000000000000000000000010000000006104000000000e100000000010d1080000000002100000000008510400000000000030000000000006000000000610400000000021070000000080107000000000e1070000003905208
  | 7, 23 => 0x1000000000e105000000000e1000000002802207000000000000300000000000040000000002108000000000a10500000000000010000000000004000000000610000000434c52080000000000006000000000e105000000000000300000038842080000002802207000000000000500000038402080000000002100000000000a107000000000a10700000018c020800000009052080000000006100000004350520800000000000000000000000005000000000610000000000c1104000000380a208000000000e107
  | 7, 24 => 0x28022040000000000005000000000a1050000000002107000003248520400000000000010000000000008000000000a104000000000210000000000000020000000006100000000000000700000000000010000002806208000001044020800000544022080000000000002000000000000600000048c02080000000000005000000000000600000000000020000002802207000000000000800000000000010000003802204000000000210000000000000050000000006105000000010110000000214842040000053041208
  | 7, 25 => 0x5448420400000544402040000000000006000000000a107000000000e10400000000061050000000084105000000000a1000000000012108000000000000200000000000070000050105208000000000a104000000000000300000314c4207000000000e100000000000000000000520c52070000000000005000000000000300000000c9104000000000a1040000004806208000000000a1040000000080107000000000000600000000000000000000000005000000000e10000000000000060000003802207000000590d208
  | 7, 26 => 0x610400000000000010000000002104000000000e1040000000000005000000000e100000000008410700000018c02080000000000003000000380220800000314c420800000000000060000001802204000000488020800000000000060000000000008000000000000600000520c520700000000000080000053402208000000000000200000000c51070000000000005000000000e108000000000210000000000000010000000000004000000000000200000000000010000000000001000000000a1050000000000005
  | 7, 27 => 0x6000000000e1050000000000001000000000610400000000061070000000006108000000000610000000000021000000000012108000000000610000000000000030000000109104000000380a204000000000000100000000000050000000000006000000000e1070000000000006000000004010400000048022080000000006107000000000000500000000000020000000002100000000088420800000000000060000054440207000001044020800000000000010000000006107000005200e2080000000084107
  | 7, 28 => 0x4110400000000000050000000000005000000000e1050000000000005000000000000000000000000060000000000002000000000000200000544c020800000000061040000000000001000000000210000000018022040000000000000000000000e108000000380220400000000c11040000054484204000000000e10000000018802080000052105208000000000210000000500c5208000000000000000000000000010000000000004000000000e1050000010440204000000480a2080000000000006000000090d208
  | 7, 29 => 0x30000000000003000005348420800000000000010000003806207000000000000700000544c8208000000000000300000000000070000000006105000000000a105000000280620400000544c820700000000061000000004802208000000000a105000000000000300000000021040000001802208000005340220800000008c92040000000000002000000000a1040000000000005000000000e1040000000084107000000000000200000000000050000000000000000005040620800000000000070000000000002
  | 7, 30 => 0x610500000028062080000000000005000000000210800000104402080000000000006000000000000600000501052080000043484208000002048020400000000000050000000002107000000000e10500000304c020700000000000000000000000002000000000a1040000000006107000000000e105000000000e10500000000c11040000000000000000000008110400000000021050000000000002000000000210700000000000010000002806208000000000000100000000000020000000002100000000480e208
  | 7, 31 => 0x6100000000000e104000005444020400000500c5208000000000e1080000000000000000000000000300000000000050000000006104000000280620800000000c91040000000000000000000010910400000000000020000000000004000000000000000000304c0207000000000a105000000000000300000000c410800000048c420800000000000000000000002107000005000620800000000000000000000000002000000000000200000000000000000000002107000000000000200000000000020000000000000
  | 7, 32 => 0x5304120800000000000010000000000005000000000000600000000061050000000006105000000000000200000028c0208000000000000300000000000000000000000003000000380620800000000000040000000000002000000000000300000058c520800000000000000000000000002000000000e100000000000000100000000000010000000000000000000000000100000520402080000000000000000000000000100000544c5208000000180220800000520412080000000000005000000000210400000314c4208
  | 7, 33 => 0x5204120400000008c0208000000000000200000000021040000000040107000000000000100000000000060000000000005000000000a100000000190d20800000000000040000000000002000000000000300000000000010000000000006000000000610000000000021050000000000001000000000000800000000000010000002806208000000000000500000018c4208000000480e2080000000000004000000000000300000544c42080000003806208000000000e10000000000c810800000544c82070000000000000
  | 7, 34 => 0xe107000000000000300000000000000000000000004000000000000300000000000010000000000006000000000000600000000c51040000000002105000005000e208000000000000600000000000000000000002105000000000000000000048022080000000002100000000480a20800000000000020000000000001000000000e104000005348420400000000000040000003802207000000000000000000520402080000000000004000000000e1070000000000005000000000e1070000000081104000000000a100
  | 7, 35 => 0x28062070000000000006000000480e2080000000000006000000000a1040000000000000000000000000500000000061070000054402208000000000000500000000c4107000005204120700000000000040000000002107000000000000200000544c8208000000000000000000000000040000003806208000000000610000000000c110400000520c5208000000000000000000544c42070000000002100000000000000100000038022070000052006208000000000e10500000000000000000003806204000000000a105
  | 7, 36 => 0x610400000000021040000000000000000000000610000000544062080000000000005000005244020400000000000000000000000005000000180220800000000000050000002806208000000000000300000000021050000000000000000000000e107000000000a10700000000c0107000000000610400000000000060000000000005000000000a100000000000610700000000000010000000000005000000000000200000000021040000000000005000005204120400000028c020800000000000030000001802207
  | 7, 37 => 0x600000000061000000004802208000000000000000000001091040000000000000000000000000000000544c8208000000000000100000048062080000000000005000000000000300000000000080000000000001000000000a104000000000000200000000000040000000006100000000004110700000000000010000032084208000000000e1040000000002108000000190d2080000000000006000000000a108000000000a10000000000000030000000000000000000000000000000000000040000000000005
  | 7, 38 => 0x210400000000000000000002802208000000000210500000000c5104000000000210500000000000010000000000007000000000000300000000021040000004841208000000000a1000000000006100000000000e10700000000000030000000006107000000000e10000000000000060000000002108000000000000600000000000030000000002104000000000000000000000000020000000000002000000000000200000000061000000000081104000000000e10400000038062080000000000000000000000e100
  | 7, 39 => 0x300000521052080000000002100000000000000300000000000010000001802208000005340220800000000401070000000000001000000000a105000000000e104000000000000500000544c82080000000000002000000000a1070000000000002000000190d208000000000e1070000000002107000000004010400000314c4207000000000000300000000000010000000000005000005010d208000000000a108000000480e2080000000101100000000180220800000434c020800000000061040000000000008
  | 7, 40 => 0x5010d2080000000000005000000000000100000000c510400000000061070000000002104000000380620800000000000000000000000000000000184120800000000000030000000000001000000000000600000520c520800000048c4208000000000a105000000004010400000000021080000000000005000000000a10000000000000050000000000006000000000a10400000210802080000000006107000000000e1040000010440204000000000000200000314c42070000000006104000005110d2080000000002104
  | 7, 41 => 0x48c820800000544c8208000000000000100000028c42080000000080107000000000000000000000000000000003806208000000000000500000000061040000000002105000000000000100000000000030000000000003000000000000200000000000010000000000000000000000a105000002104020800000000000010000000000000000000000a10500000000c11070000000000006000000380a208000000000e10500000000801070000003806208000000000e104000000000a10700000028022080000003806204
  | 7, 42 => 0xc410700000000000060000000000006000000000000300000000000000000000000006000000000e10500000520c5208000000000610400000000000020000000000002000000290d208000001044020800000038022040000000000000000000480620800000018c420800000000000050000004884208000000000000200000000000060000000081104000005100e2080000000000002000000000000100000520412080000000000001000005100e2080000020480204000005010d20800000000021070000000000006
  | 7, 43 => 0x7000004350520800000544c420700000000061000000000084105000000000e100000000000000500000000000020000004880208000000000a1000000000000001000005444020400000000000000000003806208000000000210000000000021070000003802204000000000000200000000061040000000002104000000000e10000000000000020000000006105000000000000100000000061000000000002104000000000610400000000021040000000000003000000000000100000001091040000000000002
  | 7, 44 => 0x5000000000000000000000c8107000000280620400000000000010000001802204000000000e10500000000000000000052041207000000000e10000000018842080000000000003000000000e1050000000000000000000000210400000000000050000000012108000000000e104000005204120700000434c020800000018c8208000000000610500000000000070000000000001000000000000500000000000000000000905208000000380a2080000000000001000000000e100000000380a2040000000000001
  | 7, 45 => 0x88420800000000c9104000000290d2080000001880208000000000000300000510c120800000008402080000000000005000000000000100000534842040000000000001000000000000200000018022040000000002104000000000a1000000000000002000000000210000000000c81070000052041204000000000e1000000002802208000000000000300000520c520800000304c020800000000000060000000000007000000000000000000520412070000000000001000000000a10700000000000000000000006105
  | 7, 46 => 0x10000054484204000000000610500000510c1208000000000e107000000000000100000000000080000000006105000000000a10000000000000050000000000001000000380a20800000000000050000000002100000000000000500000000061080000000000005000000000610400000000411040000000000005000000480a208000000000e1040000000002100000000280620400000000000050000000000001000000380620700000000000020000052006208000000000210000000028022040000000000007
  | 7, 47 => 0x290d2080000003880208000000000a100000000000e107000000000000500000000000060000053041208000000000210400000000c910400000000c910400000000000050000010440208000000000000300000000061070000000000003000000000210000000000021040000000000002000000000210400000000c9104000000000e107000000000e108000005210120800000000000010000043505208000000000000200000000000050000000006107000000000a100000000000a1070000000000002000000000e100
  | 7, 48 => 0x544c8207000000000000200000001091040000000000000000000000000200000000000010000000000004000000000000000000008c520800000000000000000000006108000000000000200000000000000000054402208000000000e10000000314c4208000000280220800000000000010000054484208000000000e10400000000000000000002806208000000484020800000000061070000000000005000000000610400000000000010000000000005000000000a100000000000000000000544c4208000000000e105
  | 7, 49 => 0x600000001091040000000000001000000380a20800000500c52080000000006107000000000e100000000000210000000000000030000000000000000005000e20800000000000020000000002104000000000e107000005444020700000000061040000000000001000000000a10000000000061080000002841208000000000000800000000061070000000000001000000000e107000000000e10800000000000010000000002100000000000e10500000000061070000000002100000000000a1070000003802208
  | 7, 50 => 0x200000028c42080000000006105000000000000300000038022080000000000006000000000210800000520c5208000000000000500000214842040000000000002000000000000500000048022080000000000000000000000210000000000000010000000000000000000000000000000000021050000000000005000000000e10000000000000050000000006104000005000620800000018402080000000000002000000000000600000000000020000054480208000000000e105000000000610500000000c9104
  | 7, 51 => 0x3000000380a2080000000002105000000000e1040000000006108000000000a105000000180220700000000c1104000000000e10400000304c020800000000021000000002806207000000000000300000000021050000053440208000000000a10400000000401080000000002105000000000000100000000c5107000000000000000000000c9104000005348420400000000c51070000000000002000000000610000000000000020000000000000000000000e10400000530412070000000000007000000000e107
  | 7, 52 => 0x100000544c4208000000000610700000000000010000000000002000000000000000000048c5208000000001210800000000000000000000000001000000000a104000000000210000000018022080000053041208000000390d2080000005840208000000000000100000544402070000000000008000000000210500000000021000000000002107000000000000300000520c5208000005444020800000000c4107000000000000500000000061070000000109104000005444020700000000061050000000002107
  | 7, 53 => 0x5200e208000000000000000000000c810700000038022070000000006104000000000000600000000000000000000000005000000380a204000000000210000000000000010000000000002000000000000000000000021000000000000000000000000610700000314c420800000000841070000000000000000000000a105000000000000400000048c8208000000000e100000000000000500000000401070000000000003000005200620800000000061040000000000005000000000a10000000000000080000000101100
  | 7, 54 => 0x700000000000010000032084208000000000000500000000061000000000085104000000000a1080000000000002000000000e10400000018c520800000000000050000010440207000000000610800000544c020800000000000060000004802208000000010d104000000000e10500000018022080000000002107000000000610400000104402070000000000000000000380a20700000000000020000000006100000000000000200000544c82080000050006208000000000610500000000000020000000006105
  | 7, 55 => 0x3000000000e1050000000000001000000000a1070000000006100000000000000400000000000010000002806204000000000000400000314c42080000000002107000000000210700000000000030000000080107000000000a104000000000000100000018c820800000000000000000000000008000000000210000000000c510700000104402070000000000003000000000000000000000000060000003802208000000000a10500000000000060000000080104000000000a10400000000000000000000002105
  | 7, 56 => 0x6000000000000000000000c910400000000061040000000000006000000000a104000000000e107000000180220800000000021050000000000003000000000a10700000000061050000021080208000000590d2080000000040107000000000000200000000021070000000002104000000000000100000000000010000000101100000000000e10400000000c410800000000061070000000000002000000480e208000000000000100000000000030000000000000000000000e10000000000021050000000000000
  | 7, 57 => 0x700000544c0208000000000210700000000000030000000000006000000010810400000000000010000000000002000000000000000000000000080000000000003000000000a108000000000000500000058c9204000000000000100000000000000000000000001000005440220800000000000000000000084105000000000000000000544c82070000000006100000000000000100000000000020000000000005000000000a107000000000000400000000000030000000002105000000000a1080000000000004
  | 7, 58 => 0xe10400000038412080000000006100000000000e1070000002840208000000000000400000000c01070000000000001000000000e107000000000210000000048062080000000000000000000000a10400000520412080000000006107000000000a10000000038022080000000000003000000000e10700000000000010000000000003000000000000100000000061040000000084105000000380620800000000000010000000002100000000000a1070000000084108000000000210500000000061050000000006107
  | 7, 59 => 0x10000000000001000000280620700000058c52080000000000002000000000000700000000000040000000002100000000000000200000000c4107000000000000100000000000060000000000000000000000000400000000841040000000000002000000000610400000000c4107000000000610500000000000020000053041207000000590d20800000000000080000000000003000000000a105000000000e105000000380a20400000544802080000000000003000000000e10000000000000010000000000002
  | 7, 60 => 0x101100000000000000400000000000080000000000004000000000000300000000061040000000000006000000000a10400000000061040000002802208000000000000600000000000070000000000003000000480e208000000280620700000000061000000003806204000000000a10400000000c4107000000000a1050000000000003000000000000000000000021070000000000000000000280620700000000000000000053041207000000000210500000000c510400000048022080000000000005000000000a104
  | 7, 61 => 0x400000000021000000000000001000000000e10000000544c820800000000061000000000000001000000000a10700000544c820800000000000030000000000005000000180220800000000851040000005905208000000000000100000000000040000000000003000000000a104000000000a10400000000021050000000000000000000000a104000000488420800000000021040000003806207000000000000500000000021000000002806204000000000000100000000061070000000002100000000000a107
  | 7, 62 => 0x100000000000030000001802208000005204120800000000c91020000002802204000000010110000000038062040000003806208000000000000300000000c910400000038842080000000000004000000000e105000000000e10500000000401070000000000002000000000210500000000000010000000000006000000000000100000000000000000000002100000000000a105000000000000200000514022080000000000001000000000000300000000c0107000000180220800000000000050000000000003
  | 7, 63 => 0xe100000000000a1000000000000000000000000e10500000038802080000000002100000000000000300000008c02080000054484204000000280220400000000c1107000000000000600000000000020000000084105000000000a100000000000610000000544842080000000000000000000000e1040000004806208000000000210500000000000000000000000008000005210d2080000054440204000000008410500000000000010000000000000000000000000300000028c52080000000080104000000000a108
  | 7, 64 => 0x61040000000002107000000000e10000000544c42080000000000001000000280220800000000000050000000000007000000000000300000038062040000000000002000000000000700000000000050000000000002000000000a1000000000040104000000000000300000000000020000000000002000000000e108000000000a1040000000040107000000180220800000000000070000000000001000000000a1070000000012108000000190d208000000000a100000000000000700000000c91040000000000006
  | 7, 65 => 0x200000000000000000000000000000003208420800000000000050000000000003000000000a10500000018022040000004806208000000000e10700000000c0107000000000000300000000000010000004802208000000000a1000000000006104000000000000200000104402040000000000001000005340620800000018c92040000000000002000000000000200000000000030000000000001000000008110400000000000050000000000003000000004010400000000000020000000000005000000000e100
  | 7, 66 => 0xe1070000000000000000000000000300000520c5208000000000e10800000000061070000000000002000000000e105000000000a1070000000085104000000000000400000000000010000000000004000000000000500000500c520700000000000050000000006108000000380a20800000304c02070000000000005000000000a104000000000000200000544402040000000006107000000000a105000000000a107000000000000100000048022080000000000003000000000210500000000021000000000000002
  | 7, 67 => 0x50000000000001000000000e1070000000000001000000000000600000018022080000000000001000000000000000000000000020000000000006000000000000500000000021070000000000002000000000000500000048c02080000000002107000000000e1080000000000007000000000210000000000000030000000080107000000000a10000000000021000000000000005000000000e10700000000000060000000000007000000000a10000000008c0208000000480a20800000544c42080000001802207
  | 7, 68 => 0x2000000000a10000000514c020800000000000020000010440204000000000a104000005000e20800000000000010000000002107000000000000000000038402080000052006208000001044020800000000000040000000000000000000000000300000018022080000000006107000000000e104000000000210400000000000060000000000003000000000210700000029052080000000000006000000000000100000500c520800000000000020000000000002000000000000500000000000060000000000001
  | 7, 69 => 0x544c8208000000380a20700000000061000000005884208000000000a107000000000610000000000061070000000000001000000000000100000018c02080000000000000000005010d2080000000000006000000000e10400000038062080000000000004000000000000000000434c0208000000000000500000434c520800000000021040000000000000000000000e10000000000121040000000000004000000280620800000000000020000000006105000005200e2080000000880208000000000000400000544c4208
  | 7, 70 => 0x300000000c410700000000021050000003806207000000000a100000000280220800000530062080000000000005000000000610700000000000010000000012108000000000000200000324802040000000002107000000000e104000000000000600000059052080000000006105000000000000300000520c520800000000841080000000006105000000000610700000048062080000000000007000000000210800000038022070000054402208000000000e1050000000041104000000000a1000000003806207
  | 7, 71 => 0xe10400000000000020000000041107000000000a10400000304c0208000000000000100000000021050000000000000000000000000200000000c51040000000000003000000000000500000000021000000000000000000000000e1070000000000005000000000000500000000c91040000053484204000000000e1000000000000001000000000610700000000061070000000000000000000000000500000544c4207000000000000600000038022080000054484204000005010d20800000000000010000052041204
  | 7, 72 => 0x1000000380220800000000c810700000000000030000000000000000000000e104000000000a104000000480a2080000000006105000000000000200000000000010000000002107000000000e105000000000e1050000000000001000000000a10000000000000000000000085104000000000e100000000000e10400000520c5208000000000e10700000000000000000000000005000000000000600000000000020000000000004000000008410500000000c0107000000001210800000000000010000001901208
  | 7, 73 => 0x5348020800000008c420800000000c91040000000006105000000000000000000500062080000000000003000000290d20800000000c910400000000c41070000000000003000000004010800000000000030000000000000000000004110400000000061080000000000000000000000000600000000021050000000006100000000000210500000000021050000000000006000000000610400000000000010000000000008000000000000200000048062080000000000005000002104020800000000000050000000000000
  | 7, 74 => 0x544c420800000000021000000000006104000000000000500000000000020000000041104000000000210400000000061070000000006108000000001210800000530412080000000000001000000090d20800000000061040000052101208000000000a100000000000000600000000000030000000000001000000000e1040000000000005000000000000700000000000010000000000000000000000210000000038c5208000000000000700000000021000000000000001000000000e10800000000000050000002802208
  | 7, 75 => 0x1000000000000200000000000020000000000005000000480a2080000000006104000000000a1000000002806208000000000000400000000061050000000006105000000000000000000000000040000000000003
  | 8, 0 => 0x21080000000041108000000000a104000000000e1070000000000001000000000a10800000000000050000000105108000000000000000000000061080000000000000000000000000500000000000000000000000005000000000a104000000000000000000000c01080000000000003000000000000000000000411080000000006108000000000a1040000000000005000000000e10800000000000050000000000005000000000000000000000061080000000000005000000010110800000000000050000000006108
  | 8, 1 => 0x610800000000000070000000000000000000000000000000000c4108000000000000200000000c01070000000080104000000000610700000000c510400000000c01080000000006107000000000210400000000c510700000000000050000000084108000000004110400000000061070000000085104000000000000400000000000000000000000006000000000000000000000061070000000000005000000008110400000000000050000000000005000000000610400000000121080000000000000
  | 8, 2 => 0x4000000000000000000000000080000000000000000000000e1070000000105108000000000a104000000000210800000000c4107000000000000200000000000040000000000000000000000000700000000c810800000000c110800000000801080000000000000000000000000300000000c01080000000040104000000004110800000000000050000000101108000000000000000000000841040000000000000000000000000300000000000000000000000004000000000000700000000000080000000000000
  | 8, 3 => 0x60000000000005000000000000000000000000050000000000005000000000000000000000000050000000000000000000000e108000000000000500000000801070000000000004000000010510800000000000070000000002108000000000000000000000401040000000084108000000000000200000000c51080000000040108000000000000500000000c8107000000000000500000000c9104000000000000000000000000010000000000005000000000a108000000000000500000000000070000000000005
  | 8, 4 => 0x400000000000050000000000007000000008010400000000c0107000000010510800000000c1108000000000a1070000000006108000000000a10400000000c5108000000000e10800000000000000000000000000000000000e104000000000000000000000000000000000000000000000000000000000000000020000000084108000000000000300000000000040000000040108000000010d1080000000000005000000000210400000000841080000000000006000000000a10800000000c41080000000000000
  | 8, 5 => 0x300000000000020000000040108000000010d10800000000000030000000000003000000010d108000000008410800000000000020000000040108000000000000700000000411040000000006104000000000e1080000000000000000000000000000000000000060000000012108000000000000700000000c910400000000061040000000000001000000010d1080000000000000000000000000000000000c01070000000000004000000000000500000000c110400000000000020000000002108000000000a108
  | 8, 6 => 0x4000000000000000000000801070000000000004000000000000200000000000040000000080107000000000000500000000851040000000080107000000000e107000000000a104000000000e1080000000006108000000000e104000000000210700000000000000000000000007000000004110800000000021080000000000001000000000000100000000000010000000000000000000000000700000000c5108000000008410400000000000040000000000000000000000210800000000061080000000000000
  | 8, 7 => 0x8000000000000500000000c5104000000000a10400000000021040000000006108000000008410800000000c8108000000000000700000000000000000000000001000000004110700000000000020000000081104000000000e108000000000000500000000000050000000000005000000000000400000000061080000000006107000000000610400000000000080000000000001000000000e108000000000000400000000c5107000000001210800000000c410800000000000040000000040108
  | 8, 8 => 0x200000000000070000000000000000000000000200000000c4108000000000000000000000000020000000000007000000000000500000000000020000000000004000000000000500000000000000000000040104000000000000000000000000080000000000004000000000000500000000000050000000000000000000000a1040000000000007000000000e107000000000210800000000000000000000000001000000008410400000000801080000000002104000000004110800000000000000000000000000
  | 8, 9 => 0xe1070000000000000000000000000000000000c01080000000000000000000000000500000000000040000000040108000000000000500000000000050000000000007000000000e107000000000000700000000000080000000000008000000000000300000001011080000000000000000000000000700000000000000000000000001000000000000000000000000070000000000008000000000a108000000000000700000000000040000000000001000000008010400000000c810700000000000010000000000004
  | 8, 10 => 0x401070000000000004000000000000700000000000000000000000000000000004110700000000000070000000041107000000000000300000000c010800000000021080000000041107000000008510400000000061070000000000000000000000000000000000000050000000006107000000000000700000000c51040000000000000000000000210700000000000000000000006107000000000a10700000000021080000000006108000000000000500000000c110700000000000000000000000005
  | 8, 11 => 0x210800000000000050000000000006000000000000000000000000050000000000000000000000000700000000c810700000000c1108000000000a104000000008010800000000c81080000000000000000000000610400000000c4107000000010d1080000000002104000000000000300000000c5108000000000000800000000000050000000101108000000000000200000000c41070000000000002000000000000500000000000050000000000004000000000210800000000c510700000000000040000000000003
  | 8, 12 => 0x105108000000000000000000000c510800000000000000000000000005000000000e108000000000000100000000121080000000000001000000000000500000000000070000000080108000000000000400000000c1104000000000e10800000000c51070000000000000000000000000200000000000050000000000007000000000000700000000801080000000000005000000000000400000000c91040000000002108000000000000700000000c010800000000c8107000000000000400000001051080000000000006
  | 8, 13 => 0xe1080000000006104000000010510800000000061070000000002108000000010d1080000000006104000000008010800000000000000000000000006000000000e1070000000000000000000000a1040000000000007000000000000000000000000030000000000004000000000a1040000000000005000000000a107000000000e1040000000000001000000000000500000000061080000000000005000000000a10700000000000050000000101108000000010d108000000000a1070000000000000
  | 8, 14 => 0x210400000000121080000000000004000000000610800000000c910400000000000040000000084104000000000000500000000c810800000000061040000000081104000000000e1040000000000007000000008010400000000021080000000000000000000010d1080000000000004000000000000200000000000010000000000000000000008410800000000000000000000040108000000000e10800000000c1108000000004110400000000121080000000000006000000008410800000000c4108
  | 8, 15 => 0x61080000000000002000000000210800000000000010000000000004000000004010400000000c51070000000000000000000000000300000000000010000000000000000000000000700000000000050000000002107000000000000500000000000050000000000007000000000000000000000c5107000000010d1080000000000008000000004110800000000841080000000040108000000000000700000000000000000000000005000000010d1080000000000000000000000e108000000000210400000000c5104
  | 8, 16 => 0x7000000000e1070000000000000000000000000200000000c4108000000000e10800000000000050000000000007000000000000500000000c810800000000000070000000012108000000000e10700000000000040000000084108000000004010800000000c010800000000000030000000000000000000000000800000000c11040000000000005000000000a108000000000000500000000841070000000040107000000000000000000000c41080000000002108000000000000000000001051080000000000001
  | 8, 17 => 0xa108000000000000500000000000050000000000000000000000000000000000000040000000000007000000000000700000000000020000000000008000000000000500000000000040000000002108000000000000000000000000000000000000002000000000610800000000000080000000000004000000000000100000000c81080000000006108000000000000500000000c010700000000021070000000002104000000000000000000001011080000000000004000000000610700000000000000000000000001
  | 8, 18 => 0x500000000c51040000000002104000000000000300000000c01080000000000000000000000000000000000c810800000000000010000000000000000000000000000000000061040000000101108000000000a1080000000081104000000000000400000000000010000000006108000000000000800000000c5108000000000000400000000000010000000006108000000000000000000000c41080000000000008000000000000700000000c11040000000000002000000000610800000000c91040000000000004
  | 8, 19 => 0x61040000000000000000000000000400000000000070000000000005000000000000700000001051080000000002108000000000e108000000000000200000000000040000000000004000000004010400000000000050000000000004000000000000400000000c1108000000000610800000000000020000000000000000000000a104000000000e1040000000000000000000008510400000000000050000000006107000000000000500000000000070000000000006000000000000700000000000030000000000005
  | 8, 20 => 0xc5108000000008410400000000000040000000000007000000000000200000000021070000000000005000000000210400000000000010000000000005000000008010800000000c1107000000008110400000000000050000000000001000000000000700000000c9104000000000a1040000000084108000000000210700000000401080000000000005000000004110400000000c51080000000000001000000000a108000000000210700000000000010000000000005000000000000400000000000000000000002107
  | 8, 21 => 0x8000000000000500000000000030000000080104000000004010800000000000000000000000005000000000e1070000000000000000000000a1040000000000001000000000e10400000000c010800000000000030000000000004000000000000100000000000040000000000001000000000000400000000401040000000000000000000010510800000000000070000000000000000000000e108000000000210800000000c510800000000000070000000000002000000000000700000000c11080000000000004
  | 8, 22 => 0x12108000000000610800000000c41070000000080108000000008410400000000000040000000000000000000000e107000000000000000000000000020000000000008000000004110700000000000050000000000000000000000000500000000000050000000000005000000000000400000000061040000000080108000000000000500000000000050000000000002000000000610700000000c01070000000006104000000000000500000000000050000000000005000000010d108000000000e1080000000000003
  | 8, 23 => 0x500000000801070000000000007000000000610800000000000060000000002107000000000000800000000000070000000000007000000000000300000000021040000000000004000000000210700000000000050000000000005000000000000700000000841040000000000000000000000000000000000c110700000000021070000000000004000000000000700000000c51080000000000007000000000000000000000000000000000000005000000000e108000000000e10800000000c1107
  | 8, 24 => 0x50000000000007000000000000700000000000040000000085104000000000000000000000000000000000000001000000000610800000000c11040000000000001000000000210800000000000070000000000000000000000e1080000000084107000000000000000000000401070000000084107000000000000500000000000030000000040107000000000000700000000c910400000000000050000000000001000000000000200000000841070000000080108000000004110800000000401070000000000003
  | 8, 25 => 0x801040000000000005000000000000000000000000000000000000005000000000000400000000000070000000000004000000000000000000000c8108000000000000500000000000070000000000005000000000000500000000c91040000000012108
  | 9, 0 => 0x8000000000000700000000000040000000000008000000000000400000000000080000000000007000000000000400000000000080000000000008000000000000800000000000070000000000004000000000000400000000000080000000000008000000000000800000000000040000000000008000000000000700000000000070000000000007
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_f0v1 roots_f0v1 7 s ws hint
  | 1 => checkCutEntry dom_f1v0 roots_f1v0 6 s ws hint
  | 2 => checkCutEntry dom_f1v1 roots_f1v1 6 s ws hint
  | 3 => checkCutEntry dom_f2v0 roots_f2v0 6 s ws hint
  | 4 => checkCutEntry dom_f2v1 roots_f2v1 8 s ws hint
  | 5 => checkCutEntry dom_f3v0 roots_f3v0 7 s ws hint
  | 6 => checkCutEntry dom_f3v1 roots_f3v1 6 s ws hint
  | 7 => checkCutEntry dom_f4v0 roots_f4v0 8 s ws hint
  | 8 => checkCutEntry dom_f5v0 roots_f5v0 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f0v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f1v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f1v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f3v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f3v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f4v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f5v0 _ hc
  · contradiction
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
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
theorem z6_208 : ∀ i, 208 ≤ i → i < 212 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 208 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 212 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
theorem z7_576 : ∀ i, 576 ≤ i → i < 578 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 576 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 578 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_208 : ∀ i, 208 ≤ i → i < 211 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 208 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 211 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_79194__k11

theorem PEqualNP.Outside.V_meta_79194__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263719086208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79194__k11.upper, PEqualNP.Outside.V_meta_79194__k11.lower⟩
