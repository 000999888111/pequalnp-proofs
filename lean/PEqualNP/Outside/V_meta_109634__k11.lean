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

namespace PEqualNP.Outside.V_meta_109634__k11.Helpers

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
  let x := (((w % 170141183460469231731687303715884105727) ^^^ seed) * 0x9e3779b97f4a7c15f39cc0605cedc835) &&& 0xffffffffffffffffffffffffffffffff
  let y := ((x ^^^ (x >>> 61)) * 0xc2b2ae3d27d4eb4f165667b19e3779f9) &&& 0xffffffffffffffffffffffffffffffff
  y >>> 96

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

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

theorem lower_of_full {d goal L : Nat} {roots : List Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (h0 : isConstB d goal = false)
    (hnd : (roots.map (· &&& d)).Nodup)
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(goal &&& d).testBit p.1 && (goal &&& d).testBit p.2) = true)
    (hprop : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) → unorientedCov pairs zs = false)
    (hfull : ∀ s, s < L → RunD d (goal &&& d) s (roots.map (· &&& d)) → False) :
    Lower d roots goal L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hprop zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem noRunFull_gen {dm T : Nat} {pairs : List (Nat × Nat)} {r1s r2s : List Nat} {mp : Nat}
    {SD : Nat → Nat → List (Nat × Nat × Nat)} {S : Nat → Nat → List Nat} {N : Nat → Nat}
    {htAt idxH : Nat → Nat → Nat} {ori : List Nat → List Nat} {seed : Nat} {pool : List Nat}
    {cutHitH : Nat → Nat → List Nat → Bool} {cap lo k : Nat} {xs : List Nat}
    {idx : Nat → List Nat → Nat} {R : Nat → Bool}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hR : ∀ s, R s = (scr dm (T &&& dm) s pool xs || cutHitH s (hk seed (ori xs)) (ori xs) || found S N idx s (ori xs)))
    (hroot : span R k lo = true) (hlen : xs.length = lo + 1) (hk' : cap + 1 ≤ lo + k) :
    ∀ s, s ≤ cap → RunD dm (T &&& dm) s xs → False := by
  intro s hs h
  have hmin : lo ≤ s := by have hl := run_len h; omega
  have hrr := span_ok hroot s hmin (by omega)
  rw [hR, scr_no pool h, Bool.false_or, Bool.or_eq_true] at hrr
  rcases hrr with hcut' | hf
  · exact hcut hcut' (hr h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all hd hr1_eq hr2_eq hmp_eq hSD hpairs hr hcut hc s hs _ hf.1 (Run.perm hf.2 (hr h))

def goal_all : Nat := 0xffffff00e0c0c000a000000000000000ffffff00e0c0c000a000000000000000

def dom_x01_10_L8 : Nat := 0x22222222222222222222222222222222
def goal_x01_10_L8 : Nat := goal_all
def roots_x01_10_L8 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_10_L8
def pairsG : List (Nat × Nat) := [(29, 61), (29, 93), (41, 105), (45, 61), (45, 109), (49, 113), (53, 61), (53, 117), (57, 61), (57, 121), (73, 105), (77, 93), (77, 109), (81, 113), (85, 93), (85, 117), (89, 93), (89, 121), (97, 105), (97, 113), (101, 109), (101, 117)]
def r1sG : List Nat := [29, 29, 41, 45, 45, 49, 53, 53, 57, 57, 73, 77, 77, 81, 85, 85, 89, 89, 97, 97, 101, 101]
def r2sG : List Nat := [61, 93, 105, 61, 109, 113, 61, 117, 61, 121, 105, 93, 109, 113, 93, 117, 93, 121, 105, 113, 109, 117]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_10_L8.map (· &&& dom_x01_10_L8)
def goalM : Nat := goal_x01_10_L8 &&& dom_x01_10_L8
def NN : Nat → Nat
  | 2 => 19
  | 3 => 211
  | 4 => 489
  | 5 => 370
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf0676edee618752dc52b1baebd6f8a289be550f495f0365179cecb557182c708669710dc435b896c2da40e5b232e28951f0f7aa71c7aced8173637af1722b5021614c63c0e93dc030adee7ce
  | 3, 0 => 0x5238974f4f23cb5d4efd2e324d9d6dd64b8344604b409c1c4a440270472abfa1469f8dd142cad8d4410f9de93f5019263f16a7d63d5a66b83d2ccc2539f3b9e438e2f47f389cd48d3875fb2a3700341c369c322c34c58ae43276ed9d319bd35730b854a530313c2d29fa69f8286003c1278de55f26a6321c26922cea256f3b4a2418df561f0f7aa71effbd6c1af53f0618cb3c7a183cd0e51679c4a015c9268115738bac152ac40813e0dc2d1389d7491322e23112e5099a11b034261056a72d0fd1e6790f3dcb010f1b88570e25e7090e01e7d60cc732760cc193e60b7e17950a9df5c209312d5006b8304d03e00b1501a908d1008bd3390077ce07005d0666
  | 3, 1 => 0x95165be693f81ee393f1332d93abc9b6938dd4668eed5d468ebfc65d8deb81328d9609468b6b8e818b4afa618a4b08c08a1e96bd8779cfd0876bcea58739a89f864869ce862cf72284b303fc83f6c9b1816582ca8154a4a58008827c7e3ed41f7e02f5bd7d3d4f767c716eaa7ac26fbd79cecb5574c11dd273618a1472fc219372eb436e719da3437186f04b6ff01dff6f6325226efbfd036e709ac86d61a8186af94f54693901d668e537b7663d6843662c8a1e641cfd666397de4f6374c59b6372747962398eff611f49bc5e5347265e3fc4795d8977005d5e74525d31d5b35cf479735bb466c35b4b23e75b042f49598e0b0a57e896da57034a6b524c16c6
  | 3, 2 => 0xe98266a0e8a75436e80b8826e6a73503e67e4a93e62adf2fe576dc57e2dec536e1a392b8e14fba1ce032452ee01ec281df10d3bbdeba6f5edc40a84adc3546c7dc13f553db0dfcb9da8abcc1d7b79cefd662ffa8d4e03371d4d7ae5ad1604d7bcdaa941ccda0b313cb0c0744ca02775cc83a2200c80c876dc7de3a6bc684ab0bc5c7701bc5b3ed6ec4a5fea8c3c2afc7c0ebdaccc0734c38bbd45323bb222273ba74e9f2b9c52ac1b8a4bed6b620ee71b5939e02b4705ddeb45c37a9b44d5bb8b405e015b34e0b0bb314a144b1f473a3b06567a3ab36384ba94c4fefa8d3187ea88fec86a622e15fa550cada9e92caee993552e598e1a31e97b3017b957db10a
  | 3, 3 => 0xfb1ff2abfa41999afa37de6cf9dbb84bf9d348b4f7a7852cf7664ff3f6c2b0aef6c0b4bbf6a01bdaf658e0d2f2f382aef269d283f2439939f14c9261eeea38c9ee68b501ec052fc6ebff0504
  | 4, 0 => 0x20c498f82077ed9f204b72b3203fbca41ef927461ed4ac661c876d9f1ba4342d1b8fc74c1b6ce1cd1aad1afe19c76c0419b1069719813390196e87811946eb9b17634c7e1709958e16ff22b416720dad164eadb515e74eed157d2ac015685634151f8e6214e9ff8614cea0af14a07d4d135cfe59130ac7bf1253240311b034261181c1dc115d06c110d3c3110e38dd380cd8c7870bd4d6d00bacef2d0b85b1df0b5127d80add8a640aa734ec0a9df5c20a47915209dc5c53099567b50864053b077e98fe061b12f205b0e99705777402054abd95046cdbe8042b66a803e00b1503c2524d03c0a65903030d4b0237a858019043ab0164694600c6a088008bc4b7
  | 4, 1 => 0x3d3e4e3e3ccfb1b93bba66493b6767f73a9339c93a38c65439bc61d239a4360a39982f7c391cb42138e969e038d214b037f1e14e379c20bf375bd8d93641313635c2f946358ae14e355f3c62350f6dfe348014e93426b947338ccbd5337a3e923319602832aea43632a12c463288021d31458b3630de8b47303a10fb2f9e84a02f4dc3c42f3975c22f35973f2eb444172d98f7e12c1af5322bf2a05d2b58ae332b54f0842a526a3329fbd4ad29c903a6286003c12852073b27a41f4b277ec829275c9c6a2738c8d5269ae68b265749c725f086f225db80f124fb7fc8243a8c7724003cc8229be9a521e9149d2189a453217a365a2152cc382133a56720e2dba9
  | 4, 2 => 0x630d68ac62ed701562e9da9562cb707f62c513a662b1875b62316064613c3f5d611f49bc6036c4b05ff93d2d5fbfae815e8879de5dc095895da7e74c5cbb4dea5a9c28415a9a73cc58cd439d588cec3658691aa25838e6d9572124f2563897ce56073a9155d3cfe455b8e38355b3526d556822a7550756d75476e3d6542d47e2535a08d05250a35d517004865102ef7d50ce460c5013f26b4ede00aa4de4eba24cf2d7304c6bbc664c2ec4894beea6a94ba314294b8344604a1d6c5247c68b5147a8e2b04692aa6445db4060448786cd43918d81433e8d2542f32b0842cad8d442972c7d42838f9241f6423240d764543fd81f173e835f6a3df9a3d53d5a66b8
  | 4, 3 => 0x863459ca8631bfba85f901cc85f407c983daf46c82760de4814cca04814a2799805523b17e0c48007df7f42e7db941a37d5845287c39a3b87c28a8e37c07d2db7ba1c3cd7b65d4d67b5f6dfc7a95161e7a5a1e207a08c7a17993fd14794f1b5a7909031c78d0f815781ad6d177d0242477cd794b77912e8d76b9a5ae73f55e247372d2ea725bc46c718bfa057122cfd070da65036f5491786efbfd036eeec8e26eaf50466e3bc04a6ddc11346db421706d61a8186d1880266c8e99b96c1b87e96bf752dd6ba508e56a6175d36932384d68f8c6fd67e9cec2674b4ead6723b6c0671a5917670eeb4c670a0c1a66c5ea06662c8a1e65f27dfa658bfced65337229
  | 4, 4 => 0xa600fe4ca5f7885fa4767813a41188eaa3d488cfa3c1fefca2d169e0a28984d2a268335ea2213ec0a0b3aa6e9f676ee09f428ba49f1a6c869f0cbba39ee8fe7d9dbd1e349dab8d709d13fe5e9ce19bfd9c627c689c617d249c590d8d9c22c949995ad12f985e27ba970ff694970168d696ba4a5e9410877f93f4f11e937eb5c89370cc3593543cd292a8f89c920e9f8c920a18e3916ffda29160454f91543b518fe06aed8e3b3e5e8e0034fc8deb81328d8855b98d5493a08d246afd8d1763a08cc7210f8cb290dd8c8f83b18c44248e8c1bae268c082b798bf956348b43d7ef8afa3cb38a4b08c08a20829789db1f47896178c38902943088b2f3f18777f902
  | 4, 5 => 0xc9e035d4c8fda8e1c874883ec7faa325c713d030c6e0677bc69ea42fc572f511c3f8ddf2c346180ac2daef8bc234b3b7c17430b6c0ebdaccc0625d72c0416c92bf753012bf67e89dbf5fd031bf02940ebdacc0c3bcb5c446bcaca263bc882d5dbc142b5ebb86f1bfbafb8518ba2d7f0cba0f5001b90c29f1b8ad78b3b828fe6fb7f71742b7a0d06cb65c8c03b5a99f66b5a8a70ab5978fb4b5939e02b53e76d4b4705ddeb1f473a3b197373bb18d0f92b13f0af5b087acafafb63513af1d0ba5add8e8d8adb592b2ad657d2bac0e66acabdad2b5ab36384bab06b445aaf0b1a5aa5fc260aa59a064aa2fb2b6a9757dd9a9565cbaa7f7d0c3a6dd3979a665cfee
  | 4, 6 => 0xed8d33d9ed8616d4ed16152becf068dceb9bb510eb4aec3eeb23246de9100c93e8a050d1e8300dd2e80b8826e7ff4453e7fab521e72aecede71d25c8e6f6a99fe6a73503e67e4a93e60eac1de56c1d23e52d6a98e3769e26e34bba60e3317f0fe32f51a9e29b4464e115e3fbe0b594d4e052625ce024a52adfe4c385de527d05de117625dc9c02addc797ebddc137e2cdb85ac15daac41a5da3e1018d9f7597cd921f705d83d0d4dd81795d6d6a3ef49d571c759d4e03371d48b2d26d47b08c5d47a2514d3a8be96d34d8a68d315d1f1d2ece781d1000836d04a1199cf0b0d29cda48ba2cda0b313cd592b91cc802ed1cb13d928cacbb434ca58566ec9eee7b2
  | 4, 7 => 0xff983fabff9071ceff5015bbfeb9cd81fe933056fe3f4c7afe1ed114fdb2e936fd662d5ffd59f935fb794720fb72fb1cfb426ca2fb194684fae64dd0fa8bb941fa17b297f9c31d79f963318ff76e5501f72cff07f70c92b0f6c0c1c5f6c0b4bbf66d0ebcf5756869f416a433f3738a74f32c8cb8f1fa145ff1eea694f1e9c762f148ed9bf0651280f04ea803efeaa286efacfbfdeeb441ccede92845eda4ceeeed91ffd2
  | 5, 0 => 0x21a8e870217a365a20f0664c20eeb1d7208ede5f20706727204f2de3203f067c1f39370f1e50b85d1dd555b61db309861d7562fd1c4b9baa1bf5173c1bdc33861bb18a0d1b08e7081aa78c9818de0d2817f8b1d017634c7e17572d88170739e016a00e3e16720dad165bec2a161baa4b15c7ab5315b7cad01536280614e9ff8613d7131d126233981247897f1181c1dc117565e5111421601090a2bc0f0cd2850e6b8ac50e38dd380e1ac95c0dc9f1970d58bd4d0d1b55b30d139e360a242d180a1668fc091d313a08eb6a880864053b0806771806c26898062a0a9b05849e3e0430c4260349760002f68eec02cb308e0237a85801646946008bc4b700109fdd
  | 5, 1 => 0x56303ca5555e59e053faf2b3539dca045378a908514a905d508f737150850dae502f5d524f307a024f1b33384e158d814df2df8f4d76767e4cc1b43b4ad1e37b48b242ef483f01b647796d9746e360a646698cc645f826004447c911444164ad433e8d25423d355b421b3e7b41b081334028684c3e9c2a113e4a0e7e3dec7d153d3f1d803cba6d213ca298573c36092e3b50d7143a499c2f396d7b7f3805f54536e5983a362c6c3b35a8cf83358ae14e348014e93261c35e325aba8b324b90e831cf6cfb30f8c9892f4dc3c42eeaa6412e5bc8422e3e0ccd2be73d9c2941ae202910edcf2762a58e2536bc0124fbd2bd24bae5b72419856622f6cc9721bdfdb2
  | 5, 2 => 0x82cf40b0826a885e80ba73a180aa59f47f26977b7f21c7867e3d75f27d73e2a97d54b8c07c28a8e3795108de78d0f81577eb754676d4f65776b1a03176a9d254769f6c9175d0c5d075b893837555ff2174b27e5871e0b218706d4d8b6fdef06a6fb796f06f7cb1966f08b51c6ee9897d6e7cb8a96e091b8e6db421706d93cc7a6c8e99b96c4bc66a6b4278666aeae6d86a163d07687c748e67f8b9ea67a9fafc678d1966672f2d16670a0c1a66b1d0e0665271f4656eaa916560f9ae644ff9c0638655316353484e62cb707f61c48453605f96be5dc095895da501755cfff71d5cfb7f4f5c46cb1e5a86aa255a4d50a758cd439d57e9cbde57c43bad575983c6
  | 5, 3 => 0xaf153104ae1be2e3acb00980abc05b2eab81a8a3ab2ee92baa477620aa2fb2b6a9a8d612a99a3f7fa665cfeea457d4d5a3d488cfa3c1fefca2fec0bca254cfe9a21e0484a1de87dda1bdc524a17fc986a1018150a0fb65939f6b67c19e05d42999b54a2b995ad12f98d4b5259713e84696c92d2896b327ec969e4fa495f94f4d955f4b3493f4f11e935463ed93138fcd92d46cdc92792695910545bb90fc783e90309bea9017c4ab8ec8c6498e3b3e5e8dd64a348da778498d680e3b8c9a0bc48c6cd0d78c50e0de8b82f5518a6a58a3896da731896c84898695aa9d86014dd985f407c985c96e1d853e578e8521a24b84d6e191842d173d8400fece83bf6058
  | 5, 4 => 0xe2081d49e1e40557e02bc396df557692df044d3ade75cfa1de527d05dd921fb2dd605400dd18fea2dd0bde80db6f2eb9db630be7daeeb057dabe553ddaac41a5d8f3312ad8282960d81714b1d3a8be96d295aa00d1d9efead14c614bcfe9a5c0cf818703cf0b0d29cf098c6bcd842b30cd592b91ccb1657dcb46a868c9845da7c8f36846c8730231c7837b5bc71ade93c66ad515c5e4afd9c455e380c40b00f7c1c55382c10c2783c06a3863c0416c92bff22833bfd27fe3bf1ca251bdf2a6a6bcaf2843bc03a55ebb79aa17bafb8518ba0c8b8eb9da77c2b6f17f9db6760442b5978fb4b548ad04b4b27be2b3c168ccb36a5336b197373bb0ddc8ecb08765bb
  | 5, 5 => 0xfc88d954fc1a4cc2fbb2a1ecfb194684fabeabb2f9f72649f8fb13eef8dfa510f8dc4028f8a7f464f8182d81f7ee663ff7df6f2ff7dd2587f6f039baf66d0ebcf6665818f6276265f5dab859f5caa220f5756869f4f5f84ff4ee8825f43b7620f39e8a13f1694152f148ed9bf1322d3cefb535caef2fb508eeb441cceea64546ee330396ed8d33d9ed29ae09ecf068dcec8533f8ea7643d9e9e05dcde9bca649e94f58bfe89c3497e700f6d0e6f6a99fe5c8b0cce409ce35e246b370e2427ad4e2393f0ee21e0441
  | 6, 0 => 0xf8dfa510f5dab859f148ed9bea7643d9e700f6d0e409ce35c66ad515bc03a55eb548ad04955f4b348695aa9d842d173d7e3d75f27c28a8e3795108de77eb75466fdef06a6aeae6d86a163d07665271f4644ff9c06353484e5da50175575983c6508f737136e5983a362c6c3b31cf6cfb204f2de317634c7e16a00e3e161baa4b05849e3e
  | 7, 0 => 0xf148ed9b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000000000000000000002222000022220000000000000000000088008800880088000000000000000002020202020202020000000000000000008080808080808080000000000000000022002200220022000000000000000000008888000088880000000000000000000000022222222
  | 0, 1 => 0x8888000000000000888800000000000220022000000000022002200000000008080808080808080808080800000000202020200000000020202020000000000808080800000000080808080000000002200220000000000220022000000000000888800000000000088880000000000000002222222222222222
  | 0, 2 => 0x88880000000000008888000000000002200000022000000220000002200000080800000808000008080000080800000202000002020000020200000202000000880000008800000088000000880000000222222222222222222222222000000008888888800000000888888880000000222222220000000000000000
  | 0, 3 => 0x8800880000000000880088000000000220000002200000022000000220000008000800080008000800080008000800020002000200020002000200020002000088888888888800008888888888880002222000022222222222222222222000088880000888800008888000088880002222000022220000000000000000
  | 0, 4 => 0x80808080000000008080808000000002020000020200000202000002020000080008000800080008000800080008000222222002222220022222200222222008800888888888800880088888888880220022002200222222222222222222008800880088008800880088008800880220022002200220000000000000000
  | 0, 5 => 0x800080000000000080008000000000020000000200000002000000020000000088808880888088808880888088808882022222020222220202222202022222080808088888888808080808888888882020202020202022222222222222222080808080808080808080808080808082020202020202020000000000000000
  | 0, 6 => 0x800080808000808080008080800080820002000202020202000200020202020800080008000800080808080808080820002000200020002000200020002000800080008000800080008000000000020002000200020002000000020000000800080008000800000000000000000020002000200000002000200020000000
  | 0, 7 => 0x8080000080800000800000008000000202000002020000000000000000000008080000080000000808000008000000202000000000000020200000000000008000888880008888800088888000888a0002200200022002000220020002200800088008000880080008000800080020002200200020002000220020002000
  | 0, 8 => 0x808080008080800080008000800080020202000202000002020200020200000808080008000800080808000800080020200020202000202020002020200020808000008080808080800000808080820200000202000002020202020202020808000008080000080800000808000020200000202000002020000000000000
  | 0, 9 => 0x808080808000800080808080800080020202020200020002020202000000000808080808000800080008000800080020202020200000002020202020000000808080800000000080808080000000020202020000000000000000000000000808080008080800080808000808080020202000202020002020000020200000
  | 0, 10 => 0x808080808080808080008000800080020202020202020202000200000000000808080808080808080000000800000020202020202020200000000000000000808080808080800080808080808080020202020202000002020202020200000808080808080000080808080000000020202020202000002020000020200000
  | 0, 11 => 0x8080808080808080808080808888888a0202020202020202020202020202020808080808080808080808080808000020202020202020202020202020002000808080808080808080808080000000020202020202020202020200020202000808080808080808080800000808000020202020202020202020000000000000
  | 0, 12 => 0x8080888080808880808088808080888202020222020202220202022202020228080808088888888808080808888888a02020202022202220202020202220228080808080808888808080808080888a02020202020202022222222222222228080808080808080808880888088808a0202020202020202020222220202222
  | 0, 13 => 0x808880808088808080888080808880820220022202200222022002220220022808800008088000080880000808800020220000202200002020000020200000808800008080000080880000808000020202222202022222020222220202222808088888080888880808080808080820202222202020202020222220202020
  | 0, 14 => 0x8800800088008000880080008800800220000002200000022000000220000008800000088000000000000000000000220000000000000022000000000000008088888880888888808888888088888a0222022202220222022202220222022808880888088808880808080808080820222022202020202022202220202020
  | 0, 15 => 0x880088008000800088008800800080022002200200020002200220000000000880088008000800080008000800080022002200200020002000200000000000880088008000000088008800800000022002200200000002000000020000000880088000000000088008800000000022002200000000000000000000000000
  | 1, 0 => 0x880088008800880080008000800080022002200220022002000200000000000880088008800880080000000800000022002200220022000000000000000000880088008800800088008800880080022002200220000002200220022000000880088008800000088008800000000022002200220000002200000022000000
  | 1, 1 => 0x8800880088008800880088008888888a2002200220022002200220022002200880088008800880088008800880000022002200220022002200220020002000880088008800880088008800000000022002200220022002200200022002000880088008800880088000000880000022002200220022002200000000000000
  | 1, 2 => 0x8808880088088800880888008808880220022222200222222002222220022228800880088888888880088008888888a20022002202220222002200220222028800880088008888880088008800888a20022002200220022222222222222228800880088008800880888088808880a2002200220022002200222222002222
  | 1, 3 => 0x888088808800880088808880880088022202220202020202220222020202020888088808080808080808080808080822202220000000002220222000000000888088008880880088808800888088022202020222020202220202022202020888000008880000088800000888000022022202220222022202220222022202
  | 1, 4 => 0x888800008000000088880000800000022220000200000002000000020000000888800000000000088880000000000022220000000000000000000000000000888088808880888088808880888088822202220222022202200220022002200888088808880888080808080808080822202220222022200000000000000000
  | 1, 5 => 0x888800008880000088880000888000022220000220000002222000022000000888800008800000088880000000000022220000220000002200000022000000888800008080000088880000808000022220000202000002222000000000000888800008080000080800000808000022220000202000002020000000000000
  | 1, 6 => 0x888800008888000088880000000000022220000222200002220000022200000888800008888000088000000880000022220000222200002200000000000000888800008888000080800000808000022220000222200002020000000000000888800008888000080000000800000022220000222200000000000000000000
  | 1, 7 => 0x8888000088880088888800008888008a22200002222000022222222222222228888000088880000888808088888080a22200002222000022220022222200228888000088880000888800008888888a2220000222200002222000022220000888800008888000088880000880000022220000222200002222000020200000
  | 1, 8 => 0x8888808080808080808080808080808222220200000000022222020000000008888800088888000888880008888800222202022222020222220202222202028888080088880800888808008888080222200222222002222220022222200228888000088888888888800008888888a2220000222202022222000022220202
  | 1, 9 => 0x888888000000000088880000000000022222200000000002200220000000000888880808888808088888080888880822222020222220202222000022220000888880808888808080808080808080822222020222220200000000000000000888880808888000088888080888800022222020202020202222202020202020
  | 1, 10 => 0x888888008888880000000000000000022222200222200002222220022220000888888008888000088880000888800022222200222200000000000000000000888888008800880088888800880088022222200220022002200220022002200888888008800880000000000000000022222200000000002222220000000000
  | 1, 11 => 0x888888880000000080008000000000022222222000000000000000000000000888888808888888088888880888888822222220222222200000000000000000888888800000000088888880000000022222200222222002222220022222200888888008888880088880000888800022222200222222002200220022002200
  | 1, 12 => 0x888888880000000088888800000000022222222000000002222202000000000888888880000000088880000000000022222222000000002220222000000000888888880000000088008800000000022222222000000002200000000000000888888880000000080808080000000022222222000000002020000000000000
  | 1, 13 => 0x8888888800880088888888880088008a22222220000222222222222000022228888888800000088888888880000008a22222220000000022222222222222228888888800000000888888880808080a22222220000000022222222002200228888888800000000888888880000888a2222222000000002222222200000000
  | 1, 14 => 0x888888888080808000000000000000022222222202000002222222220200000888888888080000080800000808000022222222202000000000000000000000888888888000800088888888800080022222222200020002000200020002000888888888000800000000000000000022222222020202022222222202020202
  | 1, 15 => 0x888888888800880088008800880088022222222220022000000000000000000888888888800000088888888880000022222222220000000000000000000000888888888080808088888888808080822222222202020202222222200000000888888888080808080808080808080822222222202020202020202000000000
  | 2, 0 => 0x888888888888000088888888888800022222222222200002222222200000000888888888888000088880000888800022222222222200000000000000000000888888888880888088888888888088822222222222022200000000000000000888888888800880088888888880088022222222220022002222222200000000
  | 2, 1 => 0x8888888888888888000000000808080a22222222222222200000000002200228888888888888888000000000000888a2222222222222220000000000000000888888888888880088888888888888022222222222222000000000000000000888888888888808088888888888880822222222222220200000000000000000
  | 2, 2 => 0x8888888888888888808080800000000222222222222222220200000202000008888888888888888800080008000800222222222222222202020202020202028888888888888888008800880088008a22222222222222200002222000022228888888888888888000000880000008a2222222222222220000000022222222
  | 2, 3 => 0x888888888888888888888080888880822222222222222222222000022220000888888888888888888880000000000022222222222222222220222022202220888888888888888888008800880088022222222222222222200220000000000888888888888888888000000880000022222222222222222020202020202020
  | 2, 4 => 0x22222222222222222222222222220000888888888888888888888888880088022222222222222222222222220202020888888888888888888888888000000022222222222222222222220022222200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x6f2e8f86cf580d0e18a53d1c31a02e36f2a5166de5b9f4e18a63c9c319c2e36a294686e86b8b8daed0171c319e2e3743505c6e8688b8dd0b03d1ba14c843
  | 2, 0, 1 => 0xde54238da279209b3908413
  | 3, 0, 0 => 0x742d5085746f2dd1c40486369a02e47435cec34486294f65e4862acfe4b47f2e8f23447435d1c2e4742c1125e46f2dd165e47bba17487486295045e471ae9085747435cbc2e478ae8f25e47bb85748e4
  | 3, 0, 1 => 0x82295045e4003a1ae2e37a2e91c4b48629cf25e46f2e9164147435cec2e46f2e8fc5e48636d1c4146f2e9165b4862b8f241468ae8f25e46f2d11c5e486295045247bba1528e4863a1b42e4742c1005e4
  | 3, 0, 2 => 0x742c10a5e47f2e8f24f4863a1747a46fae91c54486294f22e47bba1747d486341742e47a2e91c3c4742c1123447bba1668e486295043448634174344742c1125947435c682e478ae8f23446f2b51c5e4
  | 3, 0, 3 => 0x6f2e9025e4712e9085e4742b1085e4863a1a4414742d5085e4863a12e4146f2e90c5e471ad5085e47baad1c4b486340ec5e48629cf234472ac11c414742c1105e471ae9085e4702c11c5e48629504304
  | 3, 0, 4 => 0x742c11232467ac11c5e46f2dd1c5e48633d1c414743511c4146f2e9105e4863a156874743451c414863a1b22e46f2e91c56486340bc2e4863a1ae2e47435cec494742c5085e486385568e4702e91c3e4
  | 3, 0, 5 => 0x7435cec414742d5083447f2e8f24146f2e916334742d1085e4822951c5e4702e91c5446f2e91c5b478ae91c2f48634cf241486340ec344863411c2e47435d1c41470ae90e5446bb411c41471ae908344
  | 3, 0, 6 => 0x7cb796e8e4742d5083f47a2951c414742c1082e486340682e47435c823446fae9085e4822951c524742c5083448636d743447c379748e46f2e91c51400431a02e3863391c414863d54a8e486340ec2e4
  | 3, 0, 7 => 0x822951c3446f2e91c404742cd0e544743711c414862b8f23d4743610841486295044146f2e9165e470acd1c5447435c822e46f2e91c4e4862b8f25e4863a174384862b0f25e486385528e46f2dd1c344
  | 3, 0, 8 => 0x6f2e9163447e2951c5e47cb79748b47bae91c4b4862b8f234470ae91c54486385747d4793a174844863a1a02e46fae908344863a18634490b79528e4863a1a62e486294f641486295005e4742c112414
  | 3, 0, 9 => 0x8633d7434474351743447434574344742c10a414863411c41490b79747d4863a1527d486295025e4863a14c8e4862b4f25e4863a11c6b47bae8fe4b4863a11c6d472ac11c5e474369ae2e486340ec494
  | 3, 0, 10 => 0x8634082344863a11c6c472ac11c3447435d742e4742d508414863a1528e4712c11c5e472ac11c59486340ec4147435d743446bb41743446f2c91c5e471ae908414702c11c4146f2e91c33486385747f4
  | 3, 0, 11 => 0x6a2951c5e46f2dd1c5b47435cec5e47f2e8f25e4863a1743a486340822e46bb40ec5e4863a1ac2e47436560344863c9747948633cec5e474350ec5e474344ec5e47e2e8f25e4862b8f24f48633974344
  | 3, 0, 12 => 0x822951c4147a2951c5e472ac1125e4863a1b02e47f2b8f25e4863a1747d486338ec5e4863a1667f4672e9085e4863a1743946f2e91c584863a1aa344863594a3446fae91c3147aba1608e46f2dd1c414
  | 3, 0, 13 => 0x74371743446f2a91c5e478ae91c4b4
  | 4, 0, 0 => 0x863a1628e2f2c45d0ba47179618e855238bcae86bae91c495863a1748e2eac31caba470d15d0ba5aa10bca0086295045e4863a18eba472c31d0ba46179618e45d238bcb0c80ae8f25e5863a174832f2c31d0ae47179618e86d1d868b0c742e91c525
  | 4, 0, 1 => 0x823a1748e2f2c31d0ba471a1618e855a3882b0c742e91c595863a1748e06ac31ccba47179618e85d238c8b0c7436574345863f574792f2c31d0da3b0b9618e8572387aa00742c1125e4863a1748e39ac31a0ba2f0d1618e86bae868b0c742951c415
  | 4, 0, 2 => 0x863a1748e1a2c31d0bd47179618e859a38a8b0c7cba1748e56f2e908792f2c31eae85d239604e85d238bcafe742e8f25e580379748e2f2c31d0ba471a9618d05d23868b0c742dd165e58f3a1608e2cac31c6ba470d161901571e4bca00863a1b42e4
  | 4, 0, 3 => 0x823a1748e292c19bcba47179618e858238b2b1870ae91c545863a1688e2f2ba1aeba4710563ce85823868b0c74238da215863a1747f1a2c320aa547179618e85ba3880ade5d2dd1c5e5863a18a8e20ac6218e855a39614e85d238bcb0c74368682e5
  | 4, 0, 4 => 0x863a1748e182bd1d0ba47105630e85d21ca8b15742e91c315863a1b2762f2c31d0ba471815f6f75d23896b0c742e916415863a1ae762f2c31fcba3c979618e85d1f8bcb0c72ae9125e5863a1748e172c31d0c947105618e85aa3868b0c742e9165b5
  | 4, 0, 5 => 0x7bba1748e2f2c31a08e3b1794010c741b44290c70ae91c415863a1628e1a2c31d0ba1d065618e85d2387eb1b742e908575863a1708e2f2c31d2ba47179618e86b23882ae35d239085e500431a0ba1a243202ba3c8d1608ba52a38bcb0c742b91c345
  | 4, 0, 6 => 0x863a16a8e1fac31d0cd47105618fb70ae91cb0c742e90e415863a174892f2c31d0de54a39618e8582385caf7742e8fe5e58cba1608e2f2c31d0ba48979618e852a08bcae85d2c108345863a1748220ac31d0ad47179618e85ca38bcb0c6fae91c5e5
  | 4, 0, 7 => 0x863a15e8e2f2b7960a547179618fb742e90eb0c742e8f6415863d94a8e2f2c31d0ba40179618e85d28468b1e742c1125e5863cd748e25ac31f4ba4712d618de52a3882b176f2e91c5e5742d51c842f2c11d0ba470d1618e855a3896b216f2dd1c5e5
  | 4, 0, 8 => 0x7435d1c5e20ac31d0b044979642de5d23882b0c752e91c5e58636d748e2f2c31d0ba4713d618ba571e4bca0086340ec5e4863a174a21a2c85bcba4716d618e85d210aeb0c742e91c505863cd74792f2c31d0d847105618e85d238c6a0071ae9085e4
  | 4, 0, 9 => 0x863a15c8e27ac31d0ba48179618e85d224b2b0c742e93e345863a1748e2e2c61d0b3471515bcba47178b6b0c742e91c365742c108762f2c31d0ba47115618e86d1d892b1d742c11c5e58bba1748e2a2801d0b542179218e85d23864b0c7434d74345
  | 4, 0, 10 => 0x863a174781a2c31d0ba448d1618e86d23882b0c742e91c665863c9d0ba472c320ea547105618e8682e868b0c6d3411c415863a1bcba3eabf1d0ba47179618df5d23868b0c742e90c5e57bba1748e1a2c31d0ba4711d5f2f7742e91cb0c80ae8f24f5
  | 4, 0, 11 => 0x90b79748b2f2ba1b4d75d0d1618e75d238bcb0c742e91c495863a174852f2c6dc6ba42179618e8699d8bcb0c742e91c485003796e8e2f2431a0ba47125618e85d23898b0c7b2e91c4b5863a1668e20abf9d0ba47179618e85d204bcb0c70ae90e5e5
  | 4, 0, 12 => 0x863a174340b2c31d0c34717963ade5d238bcb0c72ae91c415863a174882f2c31d0ba1a095618e860238bcb0c742e91c5658b3a1608e2f2c31c0ba47179636e85d210bcaff742e9085e5003a1ae8e20a431e6ba3c8d1618e86d1d882b0c7dba1668e5
  | 4, 0, 13 => 0x431d03a0ca431ecba470f1618e8681d8bcb0c742e91c3758dba16a842f2c31d0ba4f0d14010452a38bc915742e91c54580bf974792f2c31d0ba471b55fce857238bcb18742e91c54500379748e2da39574b047179618e85ba38bcae871ae9085e5
  | 4, 0, 14 => 0x863ed568e25ac31d0d25d179618e85d22c66b0c7cae91c4b56f2e91c8b2f2c31d0b647179618d05d23882b0c71ae9085e5863a174972f2c31d0ba4716d618e85d238deb0c71ae91c415863ad748e2f2bc5d0ba47179618ae471e4bcb0c7436882345
  | 4, 0, 15 => 0x86385668e2f2c31d0ba47145618e85aa3882b0c742ad1c5e57f3a1748e1a2c320ea54117963ce85823882b0c742e91c5f5863a1747f20ac31d0da208b9618e86ea3882b0c52a38f241574369ae762f2c59d0ba470f9618e85d23882b0c742e9285e5
  | 4, 1, 0 => 0x863a14a8e292b85748e2f151618e859a1cbcb0c742b91c4158633d748e2f2ba1a8ba47179618e85d238aab1a6f2e91c5e574345748e2f280218ae3c979218e8559fcbcb0c742e938345864194a8e2f2c6218e85d1fd61ee85d238bcb0c742d5085e5
  | 4, 1, 1 => 0x7bae91c5e25ac31d08e391b5618e85ba3868b0c7429d1c5e5863a1828e20ac31d0d65d0d15aed05d238bcb0c742911c415743796e8e2f2c31d0b047105618e85d238dca006f2e9165e4863a174a9472c31d0ba448c9636e85d21068b0c80ae8f2415
  | 4, 1, 2 => 0x823a14a8e2f2bc5d0ba470d1618de5ba38bcb0c742e91c695863a1748e1dac11d0ba471055e8e85d238bcae86f2e91c5b5863a1748b2f2c59d0ba47151618e8471b4bcb0c69ae8f25e5863a1748e272c15d0b0471795d0d75d238bcb0c742e91c715
  | 4, 1, 3 => 0x863a1748e30ac31d0d85d0d1610e85d238bcb0c743651c41586385748e2f2c31d0ba420d1618e85da38bcb0c672e91c5e5863411c5e20ac31d0d7471055d0d75d1d8bcb0c742e91c405863fd74792f2c31d0ba4a8d1618e85d28068b0c7432d1c415
  | 4, 1, 4 => 0x863a17484172c31d0a5470b9632e85d210bcb0c742ad1c345863a1ac762f2801c2ba471511f4de5d238bcb0c822951c5e5863a1948e20ac31e6ba470bd618e85d21cbcb0c802e8f25e586379748e2daba1b2b047179618e85d1fc96b0c742e9045e5
  | 4, 1, 5 => 0x8aba174842f2c31d0d547179618e854a38bcb0d742e91c5e5863a17482292c31d0ba4715d4010c74238da90c6b2951c5e500395608e2f2001eeba4712d218e85d28c68ae86f2c11c4158638d748e2bac31d0ba3d9795fce85d2389eae86bae8bc345
  | 4, 1, 6 => 0x863a1748b1a2c31d0b54715d618e85d22482b0c743151c2e586369a0ba1a2ba1b0ba421795d0de5d22cbcb0c5d295045e56f2e91c5425ac31d0cc47105642de5d238bcaf7742e91c4157435d748e1a2c31d0ae3c979618e85d23886b0c7429d1c345
  | 4, 1, 7 => 0x86379748b2f2c31f2e15d239618e85d24868b0c742e8bc3a57437974841a2c31d0ba471c1608e85d208bcb0c7b2951c4157bba1568e2f2ba174b044979630f7742e91cb0c742f11c5e574371748e2f280218d047105218e86c1d8bcb0c7436974345
  | 4, 1, 8 => 0x7435d1c762f2c31d0b347179618e85d23866afe5d238f25e5863a1748e1d2c31d0ba47169618e85d21c68b0c742e8f2345863a17e8e2f2801d0d75d0d12190752a38bcb0c742e904345742c11c8420ac31d0ba470d5618e86d2e85cb0c70ae91c345
  | 4, 1, 9 => 0x8aba174841a2c320ea547149618e85d20860b0c742e93a8e5863e5d0a9472c31d0da3b179618e85f23882ae870ae91c545863a17479172c31d0ba3e979618da681d8bcb0c742e9145e5863a1648e2f280218e854a39218e85d2388cb0c742e91e5e5
  | 4, 1, 10 => 0x3f974792f200218e85d0e9218e8471044cb0c7437574345862e94a791a2c79cab047179618e86323882ae872ac11c5e5863a1748e3eac31d0ba49979642de5d23868af7742e91c4b5863a1a68e20ac85f2de5d239618fd52a38bcb0c72ae91c5e5
  | 4, 1, 11 => 0x863a1748e392c31d0ba43951618e85d26c68b0c71ae91c5e5863a1746a1d2c31d0ba47109618fb5d1fc96b0c742e91a5e57f3a1748e20ac31d0ba4719d400e86b9d8bc90c743211c415873a1748e2f2c31c2ba47151634e85d210bcb0c7dae91c4b5
  | 4, 1, 12 => 0x863a1747f2f2c31d0b74716d6190752a3868b0c74368bc2e58b3a1608e20ac31c0ba47105636e85d21082b0c742e91c5e586395608e2f2c314a8e41179618e8471043cb0c743411c41586341748e2f2c31eeba4712d618e85d21482b07822951c5e5
  | 4, 1, 13 => 0x863a1748e26aba1b4d747105618d05d1d8bcb0c72ae91c595863a16a8e2f2c31d0ba3c93d618e85d2387ab0c742e91c445863a1668e1a2c31daba47179618e85ba3882b0c742e9362e5742c11c892f2c31c6b5471794010c742e8fa91e742c11c5e5
  | 4, 1, 14 => 0x10c529e4ec5e58637974791a2be5d0ba47151618e25d238bcb0c742b11c5e5863a1748e29ac31d0da470b9618e85d238b0b0c7cba1747d5
  | 5, 0, 0 => 0x3a1748e148214010c7423882195863a174a2471798010c742951c415863a17cba47179a290c742e91c5e6863a1748e311798010c742e91c29586405d0ba47105a18e85d238bc016863a1748e2f0b9a18e85d28d1c4160043202ba3c9794010c742b91c5e500431d0ba47149618e85d2851c5e6
  | 5, 0, 1 => 0x863a1748e2f099a18e85d2611c5e68dc31c6ba4717980104742e91c5e5863a1b4ba47105a18e8632e91c5e6863a1748e3b0d1a18e85d23896416863a17499471798010c742e91c595863a1a6ba47179a18e85d238bc2068f431caba47179a18e85d23868296863a1caba47179a18e85d23868116
  | 5, 0, 2 => 0x863a1c6ba47179a18e85d238682f6863a1748e3b0b9a310c70ae91c5e68640dd0ba471798010c742e91c345863a1749f47179a18e866a38bc4168dc31d0ba471798010c7cba1748e5863fdd0ba47179a18e85d238bc546863a190ba47179a18fb742e91c4b6863a1748e2f0618010c742e91c6a5
  | 5, 0, 3 => 0x863a1748e208f18010c742e91c2e5863a1748e3c179a18e85d239125e686401d0ba47179a370c742d51c5e68f431d0ba47179a18e85d238f24168c431d0ba43979a250c742e91c5e6863a1748e2f019a18e85d238bc1e6863a1a0ba47179a270c742e91c5e6003a1748e1a02162d0c742e91c416
  | 5, 0, 4 => 0x863a1748e2f021a1901742e8f25e6003ddd0ba471794010c5d17842115863a1748e2f001a18e85d238bc25686419d0ba471799d0da6bae91c5e6863a1748e1a0b9a18e85d238bc036863a174b747179a1907742e9045e6863a1748e2f13da410c742e91c5e6863a1748e2f0ada18e85d210f25e6
  | 5, 0, 5 => 0x8f431d0ba47165a370c742e91c3468e431d0ba47179a18e85d238a8346863a1748e2f08da18e86d238bc41674379748e2f151a18e85d238bc056863a1748e2f065a18e85d2951c5e6863a1749e471798010c743351c41500431d0ba4497963d0c742c11c5e600431d0ba47099618e85d238bc166
  | 5, 0, 6 => 0x8c431d0b347179a18e8582951c5e6863a18aba47179a18e85d2c11c4168f431d0ba470d1a18e85d238bc126863a1748e2f125a2f0c742e91c5e600431d0ba4713d4010c4717832115863a1748e2f055a430c742dd1c5e600431748e20845618e85d2ad1c5e6863a1749b47105a18e85d238bc246
  | 5, 0, 7 => 0x863a1748e3a979a18f0742e91c5e6863b1d0ba47179a18e85d238e42168dba1748e42179a430c742e91c416863a1bcba47179a18e85d238bc2d6863a1749c47179a30e85d238bc546863a192ba47179a18e85d238bc0f690c31d0ba4716da1904742e91c5e600431d0ba47095618e85d238822c6
  | 5, 0, 8 => 0x8f431d0ba44979a18e866ae91c5e600431d0ba47125618e85d238bc286863a1748e2f011800fe742e91c5e5863a1748e2f105a18e85d238681968cc31d0ba47179a18e85d2951c346863a1748e35065a18e85d238bc5b600431d0da47105618e85d23868086863a1acba47179a18e85d238bc216
  | 5, 0, 9 => 0x431d0b747179618e86c2e91c5e6863ddd0ba471798010c742e8bc215863a1748e42179a18fb742e8fe5e6863d9d0ba47105a18e8622e91c5e68ac31d0ba471798010c742e8e42150046dd0ba42179618de5d2951c5e68c431d0ba47179a18e85d2551c5e6863a174a047179a18fb742e91c5e6
  | 5, 0, 10 => 0x863a1748e1a0b5a3b0c742e91c5e6863e5d0de5d239a18e85d238ec416863a1749a47179a18e85d23882296863a1748e2f009a1907742e91c5e6863a1608e2f105800e85d1784208500431d0ba470b5618e85d2388211690c31d0ba45979a18e85d238bc17600461d0ba47151618e862ae91c346
  | 5, 0, 11 => 0x3a11c5e0c821618fd742e91c5e6003a1748e20821618e85d238bc10600431d0ba1488561907742e91c52600431d08e2f065618e85d23868216863a1748e2f0298010c742e91c41586405d0ba471798010c742e91c5b5863a174a347179a18e85d210ec5e6863a14a8e3b179a18e86f2e91c346
  | 5, 0, 12 => 0x8c431d0ba470d1a18e85d2cd1c5e6863a1748e2f07da18fb742e91c346863a19aba470d1a1901742b91c5e6863a1b4ba47179a19075d2951c5e600431d0ab47179618e85d239165e6863a174842f0d1a190b742e91c5e6863a1748e208f9a18e85d238bc4b686369a0ba47179a18e85d23882346
  | 5, 0, 13 => 0x863a1748e3c979800e86bae91c5e5863a1b4ba3b179a18e85d28cbc346863a1748e411798010c742385219500431d0ba1a08562d0c742e91c5e6863a1748e420d1a0f04742e91c5e6863a17492471798010c742c11c415863a1748e208b9a2b0c742e91c34674379748e42179a210c742e91c5e6
  | 5, 0, 14 => 0x863a174793b1798010c74238d4195863a1b4ba2f0d1a370c742e91c41686425d0ba47179a18e85d238a841686405d0ba470d1a18e85d28d1c346863f9d0ba471798010c742e9165e5863a1748e3b979a18e85d238bc576863a1748e2f0f1a350c742e91c5e6863a1748e43979a1907742e91c346
  | 5, 0, 15 => 0x8f3a174b047179a18e85d238bc4a6863a1b4ba470d1a18e86eae91c5e6862e94a8e3c979a3d0c742e91c416863a1748e258d18010c742e90e5e58c431d0ba47151a18e85d238bc22600431d0ba411794010c742386819500431c2ba471794010c742e9083458dc31d0ba421799f6f7742e91c5e6
  | 5, 1, 0 => 0x863a1748e20821a18e85d2c11c5e6863a1748e3c8d1801216f2e91c5e5863a174ae47179800ba4717822085863cdd0ba47179a18fa742e91c5e600431d0ba4715d4010c5d238bc11586379748e2f12da18e85d2d51c5e6863a1749b471798010c742e946345863a1749647179a18e85d1e4bc346
  | 5, 1, 1 => 0x863a184ba47179a18fb5d238bc4b6863a1748e2a12da18e86d238ec5e690c31d0ba47179a18de5d238f25e6863a1748e2f071a3f0c742e91c5e6863a1748e20865a18e85d2951c41692431d0ba471798010c7436974345863a1748e2f0b1a18e860ae91c5e6863a174a447179a1905742e91c5e6
  | 5, 1, 2 => 0x863a1748e2f051a18e8652e91c5e6863a1748e2f0318010c742cd1c5e5863a1c2ba47179a18e86cae91c5e6863b9d0ba47179a18e86bae91c5e6863a1748e2f0a98010c742e8f2345863a1748e39179a18e85d238bc316004320ea547179618e865ae91c5e686405d0ba4713d8010c5d23852115
  | 5, 1, 3 => 0x863a1748e2f149a18e85d238fe5e6863bdd0ba471799d0de5d2c11c5e6863a1748e2f0698010c742e91c2c500431caba471796450c742e91c5e6863a1748e32979a18f6742e91c5e6863cdd0ba470d1a18e86f2e91c41600431748e1a0456370c742e91c57691c31d0ba471798010c74368ec5e5
  | 5, 1, 4 => 0x863a1748e2f0258010c71ae91c5e590c31d0ba470d1a18e85d238ec5e6863a14a8e2f105a42e86f2e91c5e6863a198ba47179a18e85d238bc276863a1748e2f0a58010c7dae91c4b580bf9d0ba47179a18e85d238bc116863a1748e2f075a18e85d238bc0e6863a1748e20885a18e85d2c11c346
  | 5, 1, 5 => 0x3a1748e2f0214010c742e88221500431d0ba3f979618e85d23908416863a1748e2f0bda18e85d238e85e6863a1748e1a0c5a18e85d238bc13600431d0ba471796310c742e91c416863a1748e2f165a18fb742e91c41600431a0ba47179619015d238f25e6863a19aba471058010c742e91c725
  | 5, 1, 6 => 0x863a1748e2f02d8010c742d51c5e58641dd0ba47105a18e85d238bc3e6863edd0ab47179a18e85d238bc346742e9608e42179a18e85d238bc1b6863a1b4ba47125a18f9742e91c5e600431d05e108656310c7dba1748e690c31bcba471798011e742c11c5e5863a1748e35179a18e85d238bc076
  | 5, 1, 7 => 0x863a1608e3b179a1907742951c5e6
  | 6, 0, 0 => 0x431d0ba2f085618e85d239085e68c431d0ba47179a18fb742e91c5e6863a19aba47179a18e85d238bc416863a1748e2f085a18e86f2e91c5e6863a1748e2f065a18e85d2951c5e6863a1748e2f021a3d0c742e91c5e600431d0ba470d16370c742e91c5e6863a1748e2f1518010c742e91c295
  | 6, 0, 1 => 0x3a1748e2f0214010c742e91c5e5863a1748e3b179a18e85d238bc296863a1748e2f045a430c742e91c5e6863a174b0471798010c5d238bc115863a1748e3c979a18e86d2e91c5e6863a1748e2f12d8010c74238bc19500431d0ba4710561901742e91c5e6863a174a347179a1907742e91c5e6
  | 6, 0, 2 => 0x218e85d238bc346
  | 7, 0, 0 => 0x10c742e91c5e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0003e3000c7c000db000c90000e000007000003
  | 0, 1 => 0xf800c31c0303636c0d8030c90000e000007000003ff
  | 0, 2 => 0xf0007001c1cc06060c0404f000003ffff0ff00c3fc00
  | 0, 3 => 0xf003800e0e0c30300c2020fff07fc1ffff07073c1c00
  | 0, 4 => 0x300c90323200c1c13cfcfcfff38fce3fff38383ce000
  | 0, 5 => 0x6000003ff9f93f3f3c3ffc9cf27ff3c9c90f2400
  | 0, 6 => 0xc0606c0d81b00636c0181b006060018030060000001b
  | 0, 7 => 0x3000c0c00000030c000c0f0707c01c1f00706c0181f
  | 0, 8 => 0x3606c0c0db00636f0c0c303630c0c0db03030c0c0c0
  | 0, 9 => 0xc0636f018d8c0606f000dbc003630000003636c0d8c3
  | 0, 10 => 0xc3606f0d818c3600f0d800c3636f0c0dbc303630c0c3
  | 0, 11 => 0xc3636f0d8dbc3636f0d8dbc363630d8dbc3630f0d8c0
  | 0, 12 => 0xc3737fcd8dbcff36f0f8dbc3736f0dbffc363ef0d8df
  | 0, 13 => 0xc3e3efce0e303838c0e0c303038fcdcdff3736fcd8df
  | 0, 14 => 0xc6c6c303030c000000300f3f3ffcf8fbf3e36fcd8fb
  | 0, 15 => 0x6c7c01b1c00606c01818000c7c00003000c7000000
  | 1, 0 => 0xc706c31c180c700c31c000c6c7c3031f0c0c7030303
  | 1, 1 => 0xc7c7c31f1f0c7c7c31f1f0c7c7031f1b0c7c0c31f00
  | 1, 2 => 0xcfcfff1f1f0ffc7c33f1f0c7c7c31fff0c7cfc31f1f
  | 1, 3 => 0xcc7f7f0dbdfc3636f003dc0f7f7f3dbdb0f0f0cf3f3f
  | 1, 4 => 0xf8c00003000f8000000cf7f7f3df1fcf736f3dc00
  | 1, 5 => 0xf0f8c303e30c0f8030303030f8c0c3e003030c0c0c0
  | 1, 6 => 0xf8f803e3c30f8c0c3e3000f830c3e0c00f800c3e000
  | 1, 7 => 0xf8f8c3e3ff0f8f9c3e3e30f8f8c3e3e30f8f8c3e3e3
  | 1, 8 => 0xc3636f003f80fefecfe7e70f9f9ffe3e30fff8c3e7e3
  | 1, 9 => 0xf800031ccfefef3fbe3cfe36f3f800cf8fef0dbfb
  | 1, 10 => 0xff0003e3ff0f8f8c3e0000c7ffc31f1f0c7000003fc
  | 1, 11 => 0xf00063c0000cfffff3fc00c00ff03ffff0fff8c3ff1f
  | 1, 12 => 0xf00ff3c03f8f00f83c03dcf00c73c0300f00363c00c0
  | 1, 13 => 0xf38ff3c1ffcf00ff3c03fff00ff3c03fcf00ff3c03fc
  | 1, 14 => 0xf36003cc3fff3030fcc000f06fffc181bf06003f27fc
  | 1, 15 => 0xfc7c7ff1c00fc0ffff0000f36fffcdbfcf3636fcd8d8
  | 2, 0 => 0xff8ffffe3fcff8f8ffe000ff7ffffdc00fc7ffff1ffc
  | 2, 1 => 0xfff003ffc00fff003ffc00ffffffffc00ffefffff800
  | 2, 2 => 0xfff363ffcc3fff06ffff24fff383ffc1cfff003ffc03
  | 2, 3 => 0xffffeffffe3ffff83fffdffffc7ffff1cfffc0fffcdb
  | 2, 4 => 0x3fffffffffffffffffffff3fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x52400149000524001490000000000000000000000
  | 0, 1 => 0x520081480205252c148020000000000000000000149
  | 0, 2 => 0x50505141414404040404040000001494b05200814802
  | 0, 3 => 0xa282828a0a0820200820205570594155d50505141414
  | 0, 4 => 0x389890a2220181813cb4b4a7a28a8a1e9a282828a0a0
  | 0, 5 => 0x4045641494bba9a91e36343db898e276d389890e2624
  | 0, 6 => 0x45656d1595b45656d1595b45656d1595b4560491595b
  | 0, 7 => 0x87272e1c88287272e081c955757d55d5f55757d55d5f
  | 0, 8 => 0xc7676f1d9dbc7676e1c9cb87272e1c9cb87272e1c9cb
  | 0, 9 => 0xc7676f1d9dbc7676f1d9dbc2476709090c7676f1d9db
  | 0, 10 => 0xc7676f1d9dbc7676f1d892c7676f1d9dbc7676f1d9db
  | 0, 11 => 0xc7676f1d9dbc7676f1d9dbc7676f1d9dbc7676f1d9db
  | 0, 12 => 0xd7777f1d9dbc7676f1d9dbc7676f1d9dbc7676f1d9db
  | 0, 13 => 0xe7e7ee9e9eba7a7ae9e9eba7a7af5dddfd7777f5dddf
  | 0, 14 => 0x4d6d6c34b4b0d280820349f7f7ff9f9fbe7e7ef9f9fb
  | 0, 15 => 0x5d7d7d75f5f5d7d7d75f5f5d7d7d75f5f585d7561614
  | 1, 0 => 0x5d7d7d75f5f5d7d7d75e165d7d7d75f5f5d7d7d75f5f
  | 1, 1 => 0x5d7d7d75f5f5d7d7d75f5f5d7d7d75f5f5d7d7d75f5f
  | 1, 2 => 0x7dfdfd75f5f5d7d7d75f5f5d7d7d75f5f5d7d7d75f5f
  | 1, 3 => 0xdf7f7f7dfdfdf7f7f697dddf7f7f3dbdb8f2f2df7f7f
  | 1, 4 => 0xafafaebebebaa8fa6aa2a0df7f7f7dfdfdf7f7f7de96
  | 1, 5 => 0xafafaebebebafafaebebebafafaebebebafafaebebeb
  | 1, 6 => 0xafafaebebebafafaebebebafafaebebebafafaebeaa2
  | 1, 7 => 0xafafaebebebafafaebebebafafaebebebafafaebebeb
  | 1, 8 => 0xefefefab3f9efefeefefefbfbfbebebebafafaebebeb
  | 1, 9 => 0xfadff7eb7fdefefefbfbfbefefefbfab2efefefbfbfb
  | 1, 10 => 0xfffadbfffffffffffffeb6ffffffffffffffadbeb7fd
  | 1, 11 => 0xfadff7eb6b4ffffffffeb6fadff7ffffffffffffffff
  | 1, 12 => 0xfadff7eb7fdfadff7eb7fdfadff7eb7fdfadff7eb7fd
  | 1, 13 => 0xfadff7eb7fdfadff7eb7fdfadff7eb7fdfadff7eb7fd
  | 1, 14 => 0xfffadbfffffffffffffeb6ffffffffffffffadbeb7fd
  | 1, 15 => 0xffffffffeb6ffffffffeb6ffffffffffffffffffffff
  | 2, 0 => 0xfffffffffffffffffffeb6ffffffffeb6fffffffffff
  | 2, 1 => 0xfffadbffeb6fffadbffeb6ffffffffeb6ffffffffeb6
  | 2, 2 => 0xfffffffffffffffffffeb6fffadbffeb6fffadbffeb6
  | 2, 3 => 0xffffffffffffffffffffffffffffffffffffffffffff
  | 2, 4 => 0x3fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 293 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 293 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 293 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 293 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_10_L8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_10_L8 goalM u ys) : RunD dom_x01_10_L8 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_10_L8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 19 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 19 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 19 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_64 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_96 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_128 : ∀ i, 128 ≤ i → i < 160 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_160 : ∀ i, 160 ≤ i → i < 192 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_192 : ∀ i, 192 ≤ i → i < 211 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 19 192 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 211 → Z 3 i = true := (range_split (range_split z3_0 (range_split z3_32 z3_64)) (range_split (range_split z3_96 z3_128) (range_split z3_160 z3_192)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_96 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_128 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_160 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_192 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_224 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_256 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_288 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_320 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_352 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_384 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_416 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_448 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_480 : ∀ i, 480 ≤ i → i < 489 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 480 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 489 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_32) (range_split z4_64 z4_96)) (range_split (range_split z4_128 z4_160) (range_split z4_192 z4_224))) (range_split (range_split (range_split z4_256 z4_288) (range_split z4_320 z4_352)) (range_split (range_split z4_384 z4_416) (range_split z4_448 z4_480))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_320 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_352 : ∀ i, 352 ≤ i → i < 370 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 352 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 370 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_32 z5_64)) (range_split z5_96 (range_split z5_128 z5_160))) (range_split (range_split z5_192 (range_split z5_224 z5_256)) (range_split z5_288 (range_split z5_320 z5_352))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_x01_10_L8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 7 → RunD dom_x01_10_L8 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_10_L8 roots_x01_10_L8 goal_x01_10_L8 8 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_10_L8

theorem low_x01_10_L8 : Lower dom_x01_10_L8 roots_x01_10_L8 goal_x01_10_L8 8 := S_x01_10_L8.noCircuit

def dom_x01_11_L8 : Nat := 0x88888888888888888888888888888888
def goal_x01_11_L8 : Nat := goal_all
def roots_x01_11_L8 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_11_L8
def pairsG : List (Nat × Nat) := [(15, 79), (23, 87), (31, 63), (31, 95), (43, 107), (47, 63), (47, 111), (51, 115), (55, 63), (55, 119), (59, 63), (59, 123), (71, 79), (71, 87), (75, 79), (75, 107), (83, 87), (83, 115), (91, 95), (91, 123), (99, 107), (99, 115), (103, 111), (103, 119)]
def r1sG : List Nat := [15, 23, 31, 31, 43, 47, 47, 51, 55, 55, 59, 59, 71, 71, 75, 75, 83, 83, 91, 91, 99, 99, 103, 103]
def r2sG : List Nat := [79, 87, 63, 95, 107, 63, 111, 115, 63, 119, 63, 123, 79, 87, 79, 107, 87, 115, 95, 123, 107, 115, 111, 119]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_11_L8.map (· &&& dom_x01_11_L8)
def goalM : Nat := goal_x01_11_L8 &&& dom_x01_11_L8
def NN : Nat → Nat
  | 2 => 8
  | 3 => 90
  | 4 => 303
  | 5 => 285
  | 6 => 31
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdca16fb0c2d82ac3b1c564bc6271e2db5f0cbbfc4dc0e781219fade8075d890d
  | 3, 0 => 0x9ab97e5b9ab6db659ab34a228b13ab8a8851e6c085bcd3f5852e7c36840c7507815cc2ae8123434281171dec7ec6fd827c0f2c7d788f60967401675073419f6172d1bd8d6f9929466e9c4cdd6d16faf56b74acbd6b722426693610756908df36661217435344189c52d2f3764d6d78044c4c0ff04ae49797448a95323e7dfcfe3e3a17b33d1051153b3949e938e9370c368fa11f334bb4d932cb3a6d2ec6f4532e8d934c28bfdeb228909f1f27eba546259580f122f03a872278ccfa2017e20a1ee8907d1b7158c618222e011702320011c5d50d1132e02e1091c39f0bd7b3ff0bc7629a0a9b971309366b0e032438c602810dee022cdf0d00f4b2450047e5b2
  | 3, 1 => 0xf48bd3bbf385cf9af3641f81f2888a2cf2012cd7f05903abed51ed39eb272c47e5e7b1e7e23ea6addc43e1b3daf385a9da67c82bd63eff80cf5b96bcc994e04cc4685305c3e97ccdc19797c2b93f5640b3dbde11aff4ccdbafa505d0af5d76f7ad94cb08a1e09af4
  | 4, 0 => 0x32bb4497310fc15930b503cc2df30d622dda82bb2c9f4cf82c0fd6e82a839bb4298394022907d6f528989f3128319e33282ddeb32762e5412742af5826c4654f2689f48624721d34244c5b172336489b21c4991c2127a66720f94552206e74081f5796041e5a26991e5342131ddb59581c7749201b9f7bf51aec924f1a4a688d18312a5c172aa153161143c1149b6898148790b7147800dd144505d013c575b61327afeb11d8ac80101a0ed60fb0322b0ef944ca0d80abaa0d805a340d8027b00d4ffa960cd46d700bc7629a0a9c4ffb09c7890508fe892908b48cab083ae2af080574d4077b87ff058311aa0469a24603b11bae0324819f02d1c65900f4b245
  | 4, 1 => 0x657bd3a363dbad58619a732e60ece7de60a27952603b71375fc102e95f376e9a5f16b1955ead8e4b5c3456895c0b87325a7887015a23d3dd5a076f7d5898d7a457d6635f55f59728539fd72c526a5bb2521f03c051ed309b51dbdd4c51b1db9d4f1e6b774e6486bb4d76b3654d413dd94cd0e8684c380ec94bc2042a4b276f7b49ef61784871e5314670a0b6456b9f85453c5fad45290d6343e6fcc243e2ec3e43073d5d42ea7aa240a9f1b4405e6e6e4041ba003ff280d83f41141d3ec5f5413e2ee7ed3dd88a7a3d1e99ef3d1051153cf7744e3c66263539c187983983ae943968b20838336c5f36842bec35a7a0a935a44fa33531ff65340255a232d569f0
  | 4, 2 => 0xa2a34be4a076172d9e45440e9e3fb8189dd836639a841e019a08855199bcdebb995d4b969812782097c7e4e196bedc869638c561953e9e5a945fd2cf9322e0da92e41a609295c2229285c30e91f47b819137145d8f4cdd018e4a89ad8d2df48b8c99b9338c981df38bc70ffe8a93b44f88f1f1ee88c20ce687dda2fa87927c198629186485ca254585b6a70184d007b3849a2c0482415cf08128adbb80d5b3cc7f5111097e11f19e7c1fe2487b9fa7bb7a9a99da7a3f4f1d78654d4b78305faa77af726876e9a5f176c5d26675d038d573395dae721f84ae6f1e3aa26f0a1c8f6e74787f6ca3a6fc6ca2f03c6af6bbbc6a2a18fe69ab9dab67f6b90966121743
  | 4, 3 => 0xdcd3c550dacd1e85da52237cd8dba4cad8cd80b9d83afd6bd7f50969d7d78fd6d633fee7d632acded5e68ff7d484dc14d4829bd0d4539d60d3fc054cd341d3fad32aa864d2da5520d26a603fd1fafea1d1485e3ed01055d5cd9f44a6cc4afa58cc0da96dca7b296cc99024d7c8649e33c7f1e22bc727ac3ec6843642c662aec5c103247cc003864cbe812df2bd52ec9abd4adf74bccc5cc7bcbf9a06bc223147bbe7f253babc1173b8e05554b836f8a9b7e1265ab749a74eb71d914eb60edae3b5fba8e8b55b2046b4c9df19b2bbc053b0f06d38b0b72d3dab077267aa74fcf7aa6ec11eaa1a2f88a8d9ccf6a8aee265a7de21d0a78c5c91a2f99d58a2d96a1c
  | 4, 4 => 0xffbcbad4ff8103b1ff387985fe6437a3fd8f89f6fd620f5dfc326b5bfb2739bcfa19cf21f91fee0ef792a7d2f737b832f713fd97f68ae022f6227edaf5a12e17f1f7b0bcf1ed5a20f1d8ff7bf0e57de9efd5368eef4eeb10ef0d6985ece520b8e9c80e74e891ec16e81acc14e71aa9cbe6e9b8cbe5e7b1e7e58be73be5579e73e4b43969e48c8212e39ca840e2ecef1ee2796750e23ea6ade1dfa5c1e1d3077fe1cb0275e196dcf6e090981de0582f42e050334ddec7e193de8552b6
  | 5, 0 => 0x3b9e6d4b3b1c3374377c35403661158d35da7fb035d7be4935210b3b335cb482311ac3252de0896d2dc5e80b2c9f4cf82c7edc6f28fc483628ad0326283a2ac825ad91de25a2e6522454df7323a510b723553b3722e29f65222d029920e9378e1ff76bb41fb2713e1d5bab481c7749201b245bfa1b243bed1a4312ea1951007717c396661478c99114744af2144dd3e013ea6ddd1327afeb11518827109fbfe1106ca15a104bc80a0fada40b0f932cb90f23072d0dbec1400d6e8b9e0d19f2de0a9c4ffb09f77de108203e7f07580ebf07154cb306ef832c05ea65200585228404272b0102ae783f0151084500fef42b00e2cfeb00a6153c00a5b4740059774e
  | 5, 1 => 0x80d5b3cc8076b2e07ef2101d7e80d7187e11f19e7d5eeeb27cbe66107c4162f57a9a99da7a5963167a41686677df88e177648dd875d038d574cb0c0674a04ecd73395dae71530e07703d12c07019e3fb6d22ed616bccb9e36bb5b19f6a1ba3746943b40b672eb5e865fe72e8657bd3a3631d4cf4624dc2b361935a6a603b7137603a923c5fa0976b5f464a2b5e4a29cb5d2d90295b5d66a85a718d98588b06b9578a862c577762735716a7e3571329d356c83fc35235b4ae522a47a84f877a574def6f204cd0e8684c685a884bfcba3c4a45e05a47b591a54671a989462b2b8a45c9a85543ed3ff3432ddf9f42d74bf640bb835f3f9261293e72e7b03e2ee7ed
  | 5, 2 => 0xb7556eb1b71d914eb3c53c2cb3aefa87b3069cf9b2f7792fb1f85c35b195b5abb0c1b501b03a1a47b002d05faee235a4ac8fad8cab12e988ab08c31caa74fcf7aa3d9a31a9f7abaea9dcad1aa918c12ea7cf35c3a63a3659a5ff656aa52e3a79a24f3e52a14150799fad09799e5e5ac89e0f4dc59ddcaefa9dca2c009d4388d49c47db039ba4906d9acc16449aa519c49a841e0199c49f159791587a96a68e7b965069139647248e94b62f579318d35b9295c22291f47b818e79763b8d6c63e48d1e98908cb0d19e8b7c2dd788fc39d2888842cb879a22b0870e2b958703a00886d5f48a8589b5058557a615850b562a834b381d828bda0681f87f658110746f
  | 5, 3 => 0xe3e3c3fde25b00abe1dfa5c1e1588062e07479cce050334ddde4a0a7dda41041dd631407dc7adcdfdbdb46a7dacd1e85da52237cda1f27c1d8dba4cad81abbb3d7d78fd6d72f3119d6f32c28d5bfc24ed4dbeeeed4c7a953d460d512d4458b87d443fd8fd32aa864d0714e57d04c75f4cef8f38acd9f44a6cbcce810c9dcd8d9c9d2539bc9b59f2dc9b1b754c883408fc839da6ec8059d47c6d1dc90c6c8ab52c6843642c6615bb4c61d23c4c572d812c567ebbfc3f7303ec3bc12bbc3b13911c2247f22c164bd65bf59c73fbf019c50bedaf3bcbdd5a4e8bd52ec9abd527b91bccc5cc7bc78e499bc223147bb0a8cbfb8bcd244b88572f4b7e1265ab75ebd58
  | 5, 4 => 0xff6fd641ff0982cbfd4ddb93fd256132fac492b4f9b8302bf91fee0ef87d3649f6227edaf4b59f40f46aa0e9f2650985f0f61adef0c24781f0768175f0605571eeb7c860ed154648ed0a2d72ecaee35bea869ab5e8ab53c7e734f38be725735fe6ea7347e63fcc7de5e25cede5a84137e52bd2d5
  | 6, 0 => 0xf2650985f0605571ecaee35be3e3c3fdc9dcd8d9bd527b91b195b5abb002d05fa918c12ea63a36599dca2c009c47db039acc16449318d35b888842cb870e2b958589b5058076b2e07e80d71875d038d56bb5b19f631d4cf4624dc2b35a718d98588b06b9571329d35235b4ae462b2b8a377c3540335cb48217c39666
  | 7, 0 => 0x75d038d5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888880000000000000000000000008888000088880000000000000000000088008800880088000000000000000000808080808080808000000000000000000808080808080808000000000000000000880088008800880000000000000000000088880000888800000000000000000000000088888888
  | 0, 1 => 0x88880000000000008888000000000000880088000000000088008800000000008080808080808080808080800000000080808080000000008080808000000000080808080000000008080808000000000088008800000000008800880000000000008888000000000000888800000000000000008888888888888888
  | 0, 2 => 0x880000008800880088008800880000008800000088000000880000008800000080800000808000008080000080800000080800000808000008080000080800000088000000880000008800000088000000008888888888888888888888880000000088888888000000008888888800000000888888880000000000000000
  | 0, 3 => 0x88000000880000008800000088000000800080008000800080008000800080000800080008000800080008000800080000888888888888000088888888888800008888000088888888888888888888000088880000888800008888000088880000888800008888000000000000000000008888000000000000888800000000
  | 0, 4 => 0x800080008000800080008000800080000888888008888880088888800888888008800888888888800880088888888880088008800880088888888888888888800880088008800880088008800880088008800880088008800000000000000000088008800000000008800880000000000880000008800008888000088880000
  | 0, 5 => 0x808888808088888080888880808888808080808888888880808080888888888080808080808080888888888888888880808080808080808080808080808080808080808080808080000000000000000080808080000000088888888000000000808080800000000080808080000000008080000080800000808000008080000
  | 0, 6 => 0x8080000000000000808000000000000080008800800088008000880080008800800080008080808080008000808080808000800080008000800080008000800080008000800080000000000000000000800080000000000080008000000000008000000080000000800000008000000008880888088808880888088808880888
  | 0, 7 => 0x8080808000000000000000000000000080808000808080008080800080808000808080008080800080800000808000008080800080808000800080008000800080808000808080008000000080000000808000008080808080800000808080808080000080800000808000008080000080800000808000000000000000000000
  | 0, 8 => 0x8080808080808080800080008000800080808080808080808000800000000000808080808080808080000000800000008080808080808080000000000000000080808080808080008080808080808000808080808080000080808080808000008080808080008000808080808000800080808080000000008080808000000000
  | 0, 9 => 0x8080808080808080808080808888888880808080808080808080808080808080808080808080808080808080808000008080808080808080808080808000800080808080808080808080808000000000808080808080808080808000808080008080808080808080808000008080000080808080808080808080000000000000
  | 0, 10 => 0x8088000080880000808800008088000080808888808088888080888880808888808088888080808080808888808080808080808880808088808080888080808880808080888888888080808088888888808080808080808088888888888888888080808080808080808880888088808880808080808080808080888880808888
  | 0, 11 => 0x8800880000000000880088000000000088008800000000000000000000000000880080008800800088008000880080008800000088000000880000008800000088000000880000000000000000000000880000000000000088000000000000008088808880888088808880888088808880888088808080808088808880808080
  | 0, 12 => 0x8800880088008800000000000000000088008800880080008800880088008000880088008800000088008800880000008800880080008000880088008000800088008800800080008800880000000000880088008000800080008000800080008800880080008000800080000000000088008800000088008800880000008800
  | 0, 13 => 0x8800880088008800880088008000800088008800880088008800880000000000880088008800880088008000880080008800880088008800880000008800000088008800880088008800000000000000880088008800880080008000800080008800880088008800800080000000000088008800880088008000000080000000
  | 0, 14 => 0x8800880088888800880088008888880088008800880888088800880088088808880088008800880088888888888888888800880088008800880888088808880888008800880088008800888888008888880088008800880088008800888888888800880088008800880088008800880088008800880088008800880088000000
  | 0, 15 => 0x8880880088808800880088008800880088808080888080808880808088808080888000008880000088800000888000008808880888088808880888088808880888088808000000008808880800000000880888008808880088088800880888008800888888008888880088888800888888008800888888888800880088888888
  | 1, 0 => 0x8880888088808880880088008800880088808880888088808080808080808080888088808880888000000000000000008880888088008800888088808800880088808880808080808880888080808080888088808080808080808080808080808880888000000000888088800000000088808800888088008880880088808800
  | 1, 1 => 0x8888000080800000888800008080000088880000808000008888000000000000888800008080000080800000808000008888000080800000808000000000000088880000008800008888000000880000888800000000000088880000000000008888000000000000000000000000000088808880888088808880888088808880
  | 1, 2 => 0x8888000088880000880000008800000088880000888800008800000000000000888800008888000080800000808000008888000088880000808000000000000088880000888800008000000080000000888800008888000000000000000000008888000088800000888800008880000088880000880000008888000088000000
  | 1, 3 => 0x8888000088880000888808088888080888880000888800008888008888880088888800008888000088880000888888888888000088880000888800008888000088880000888800008888000088000000888800008888000088880000808000008888000088880000888800000000000088880000888800008880000088800000
  | 1, 4 => 0x8888080888880808888808088888080888880808000000008888080800000000888808008888080088880800888808008888008888880088888800888888008888880000888888888888000088888888888800008888880088880000888888008888000088880808888800008888080888880000888800008888888888888888
  | 1, 5 => 0x8888808088888080808080808080808088888080888880800000000000000000888880808888000088888080888800008888808080808080888880808080808088888080808080808080808080808080888880800000000088888080000000008888800088888000888880008888800088888000888880008888000088880000
  | 1, 6 => 0x8888880088008800888888008800880088888800880088008800880088008800888888000000000088888800000000008888880000000000888800000000000088888800000000008800880000000000888888000000000088000000000000008888808088888080888880808888808088888080888880808888000088880000
  | 1, 7 => 0x8888888000000000888888800000000088888800888888008888880088888800888888008888880088880000888800008888880088888800880088008800880088888800888888008800000088000000888888008888880000000000000000008888880088880000888888008888000088888800888800008888000088880000
  | 1, 8 => 0x8888888800000000880088000000000088888888000000008800000000000000888888880000000080808080000000008888888800000000808000000000000088888888000000008000800000000000888888880000000000000000000000008888888088888880888888808888888088888880888888800000000000000000
  | 1, 9 => 0x8888888800000000888888880808080888888888000000008888888800880088888888880000000088888888000088888888888800000000888888880000000088888888000000008888880000000000888888880000000088888080000000008888888800000000888800000000000088888888000000008880888000000000
  | 1, 10 => 0x8888888880008000888888880000000088888888080808088888888808080808888888880088008888888888008800888888888800800080888888880080008088888888000088888888888800008888888888880000808088888888000080808888888800000088888888880000008888888888000000008888888888888888
  | 1, 11 => 0x8888888880808080888888888080808088888888808080808888888800000000888888888080808080808080808080808888888880808080808080800000000088888888808080800000000000000000888888888080000088888888808000008888888880800000888888880000000088888888800080008888888880008000
  | 1, 12 => 0x8888888888880000000000000000000088888888888088808888888888808880888888888880888000000000000000008888888888008800888888888800880088888888880088008888888800000000888888888800880088008800880088008888888888008800000000000000000088888888880000008888888888000000
  | 1, 13 => 0x8888888888888888000000000000000088888888888888008888888888888800888888888888880000000000000000008888888888888080888888888888808088888888888880800000000000000000888888888888000088888888888800008888888888880000888888880000000088888888888800008888000088880000
  | 1, 14 => 0x8888888888888888808000008080000088888888888888888000800080008000888888888888888808080808080808088888888888888888008800880088008888888888888888880000888800008888888888888888888800000088000000888888888888888888000000008888888888888888888888880000000008080808
  | 1, 15 => 0x8888888888888888888800008888000088888888888888888888000000000000888888888888888888808880888088808888888888888888880088008800880088888888888888888800880000000000888888888888888888000000880000008888888888888888808080808080808088888888888888888080808000000000
  | 2, 0 => 0x888888888888888888888888888800008888888888888888888888888800880088888888888888888888888880808080888888888888888888888888000000008888888888888888888888008888880088888888888888888888808088888080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x6da70c26db4a1c4db69c349b19744e36da30e26cc5d0ecd98ba229ae9644e3
  | 3, 0, 0 => 0x662e8b44e4662e8e249462270e24446da70e232477b1d7a4e45d228be4e466248d849466258ce4e466248d84e461264e24b462a70d44446db153871477b25784e466248d64e462a70e244477ad0e23d4
  | 3, 0, 1 => 0x77b311a6246da70e240477b7d386945d2d0e24e46da70e24b46da70be34464ae8e24e477b317c4546da38e24e477b75327146625cce47464a48d84e477ad47234477b79386a477a3cbe344662ed244e4
  | 3, 0, 2 => 0x662e8e23d477b197c4e477acd383c46da70e237462a54e244466248d04e46db313862477b75386e4662e8b84e461a70e244461264dc4e477ad4b83e477b7d2871461270dc4b463ae9384e46da64e24e4
  | 3, 0, 3 => 0x77b71387145d2d4b84e45d2cd384e46db31386a4662ed744e4662e87234477b792a7146da3ce240477a38c64e47d331744e477b317a4746da70dc4e46da28e2394662e92e4e4662e8d84e46624cce4e4
  | 3, 0, 4 => 0x61270e2484662e89c3146da70c8404662e9383c464a48e249477a3cc84046da70c64e477a28be3e477a28c839463a5cce4e4662e9384747c36d387146db311a71461270e2464662e8b83e46e30938714
  | 3, 0, 5 => 0x63a70ce47477b31764e466254d44446e36d38714662ecce4e46e270e24446db312a71477b317849461270e24b46625cce4e4
  | 4, 0, 0 => 0x77b113871272bbd98bc45139400cc491b09c8cc5d270e24e577b313874272bbd989c418d15e4cc4e1c49caef6fa70dc4e5662f9745c272bbd78b34e1395dedf451c472acc5ea48e24e577b31386723ab3174712e1395decc4e1fc9ca0062a70e2444
  | 4, 0, 1 => 0x77b213871272bbd98bd270d15decc4e1cc9cadb6623ce24e577b7d989c352bfd9892361395dec24e1b89cb0277b753871577b313864272bbd9893389395dede4e18c9cadd6db313871577b313877272b75989c389115dedf479c480aef66270e24f5
  | 4, 0, 2 => 0x77b313671272bbd989c301395decc4e1c4a8aef6da70e240577b313871282bbd9891389395decc571c472aef66270c64e57fb317471272bbd7c8a2f9395bedb4e1c480aef66270e245577ba91471272bfd98bc49139604dd61270e2aef66270da4e5
  | 4, 0, 3 => 0x77b314271272bbd6a71270e55849c3893896aef479c4be4e57cb793871222bbdc89c2f9395decc5f1689caef6ea71147158136d3871272bbdba9c3897d5decc5f1c492afc66270ce47561270e244202bbd989c3d1395decc5e9709caef66270e2355
  | 4, 0, 4 => 0x7cb313871222c09849c37139598ba451c49ca006da70e240477b315071272bbd989c3890d598c04e1c49caf666270ce4e57c3bdbe9c38abbdbac54e1c55ded74e1c49caef70a70be4e577b31569c38abbd98bd361395decc5e9c47aaef66270d04e5
  | 4, 0, 5 => 0x662e9384e1a2bbd869c389395f2cc4e1a888afc77b317a4e577b31385f1f2bbdb29c389395f8cc5e99c9caef65270e24e577b31789c1e2bbd989c320e55eecc4e1c488af96db31387156da711471272bbd92be38939574b54e1c49cadb4e1c4be4e5
  | 4, 0, 6 => 0x77b1d2e71272bbd989c381395decc4f9c49caef66278e24e5662e938711f2bbd989a389395decc5b2709caef63af9384e577ba51471272bbd988f388d15decc4e1c89caef6622ce24e577b1d3871272bbd98ba2e13958a9c3893888aef662709c365
  | 4, 0, 7 => 0x77b793871272bbdbe9c321015f0cc4e1c488aef662f09c39577b152a71272bbd989c440d15decc5e97c9cadb66270e2345783313871272bbd8c9c389395decc4e1889caef66270e246577b31387126abbd988f32139598ba4e1709caef66270d24e5
  | 4, 0, 8 => 0x77b313871262bbd98b0388e55dedf66254e2aef66270e24e577b317c5c272bbdba9c38901598bc5d2709caef66270d44457bb312471272b317aba389395bcc24e1c49cadb66270c84e577afd3871272bbd9894389395decc4e1c4a2a00662e8b84e4
  | 4, 0, 9 => 0x77b30e24e102bbd388a321395decc5f25c9caef4e1ece24e577b31387106abbdbc9c3892d5decc5f1b09caef6625ce24e56625ce267272bbd989c351395decc4e21868aef66260e24e577b31387124abbdbc8e389395deb9451c49cafc662e9384e5
  | 4, 0, 10 => 0x77b317c391a2bbd989c3892d598ba4e17c9caef64a70e24e5662e8e24e1cabbdce8a389395f4ef662f89caef66270de4e577b89385f272bbdbec54e1c55dee8451c49caef66238e24e577b313871242bbdbc9c389015b69c3893880aef6a270e24e5
  | 4, 0, 11 => 0x77b311a71272bbdbe9c388c95dedd66270c4aef662709c17577b3138711d2bbd9899389395decc4e1989cacc61270e24b577b31247124abbd689c389395ded24e1c49caef64a70e249577b8d385f272bbdbc9c388e55dec74e19c9caef63a70e2475
  | 4, 0, 12 => 0x7d3312471272bf9989238939598c54e1c488aef68a70e24e57db313867272bbd9292389395ded84e17c9caef5aa70e24e577b312c71272be1849c3893959892389b09caf966254e244577af96a5c272bbd989c438d15deb34e1c49cafb61270e24e5
  | 4, 0, 13 => 0x77b317c9c23abbdbe9c3892d5f2c54e1c488aef66270e23e56f36d3871272bbd988f389395dedf4e17c68aef66270e24757fb31247124abbd98be2e0f95f8c74e19c9caef662710a34577b75989c38abbd98993892d5fecc491c49caef662b0e2395
  | 4, 0, 14 => 0x77b31386c272bbd98bc2e1395decc4e20068aef66270e23d577b312a71222bf9849c389395b6cc4e1c49caef53270e24e577b09387125abbd989d389395decc4e1ac9caef6625cce4e577b7d3271272bbd98973891d5dedf4e1c480aef6d228e24e5
  | 4, 0, 15 => 0x72b313871272bbd989c371395decc5e2709cb0261270e24e5662f13867272be5dede4e1c55decc4e1b092aef662f4e24e5662712e67272bbd989c389615decc511c49caef662e0e24e577b313876272bbd3871270a95dec24c9c49caff64a48e24e5
  | 4, 1, 0 => 0x77b317897272bbdbacc469c55decc3895c9caef662a4e23957b3313871222b3124672e139400cc4b99c9c8fc66270ce4e577add385f272bbd9a9c389395decc4e208e2aed66270e24e577b3138712aabbd9895389395f4cc4e19c9caef66270e23c5
  | 4, 1, 1 => 0x81309387125abbd6a9c388f95decc491b09caef67a70e24e56db313871202bbd988a388f95dec94e1b09caff77b31784e57e3312e67272bbd6a9c270d15decc4a9a89caef662f89c31577b153871222bbd9c9c38939400c24e1c4968ef66294e24e5
  | 4, 1, 2 => 0x3313892361395decc4c9b89caef66270e24a577b15386a272c098499389395b6cc4e1c472aeb66270e24e577b315e711cabbd7ab4389395decc589c472aef66270dc4b577b2d3871272bbdbc9c388d15dedf4e1c46eaef62a70e24e5
  | 5, 0, 0 => 0x331749c38939400ef661c4581a577b313871270f99decc4e1c4ac4e677b3138712f1399decc4e1c49c47677b313871270059decc4e1c49c196823bd989c389399dedd66270e24e677b99989c389399ded666270e24e677b313871270e19decc63a70e24e677b313871270499decc51a70e24e6
  | 5, 0, 1 => 0x77b317c9c389399decc4e20ce24e677b313871270599decc53a70e24e677b313871270dd800ef66270c84e577b7d3871271019dee766270e24e677ba9388a389399decc5f1c4b84e6003bce24e0d0455decc4e1c4b64e677b312471270e59decc5ba70e24e677a7114712f9399dee866270e24e6
  | 5, 0, 2 => 0x3bd384e118455dee066270e24e67cbbd989c389119deee66270e24e677b313871270959decc451c49c39677b55989c389399decc4e1c49c036003bd989c1608d5e6ef66270e24e677b09387127101800ef75228e24e577b313871351399decc4e1c4b44e682bbd989c389399dede66270e24e6
  | 5, 0, 3 => 0x7cbbd989c351399decc58270e24e677b313871270b1a02ef66270e24e677b313871270bd9eeef66270e24e677b313871270899f2ef66270e24e677b3138712703d9decc4e1c4ca4e677b31387e38939800ef72270be4e57fbbd98be389399ded366270e24e677b313871299399decc4e1f4e24e6
  | 5, 0, 4 => 0x77b31387127041800ef63a70e24e577af96a9c389399decc4e1c49c07677b317c8a389399deda66270e24e600270e24e088215decc4e1c49c23677b31929c389399decc589c49c39677b313871220d19decc4e1f0e24e6003313871160215decc4e1c49c1f677b31387938939800f966270e2445
  | 5, 0, 5 => 0x77b313871270a19decc56a70e24e677b317c9c388f99decc5aa70e24e677b313871270099eaef66270e24e677b313871339399dee466270e24e677b31549c389399f8ef63a70e24e677b317c9c270d19dedf66270e24e67c3bd989c389399decc4e1c49c34677b3138712702d9f6ef66270e24e6
  | 5, 0, 6 => 0x3bd98be2e1395decc4e1c4a44e677b313871361399decc4e1c49c066803bd989c389399decc4e1c49c15677b313888389399decc4e1c49c006003bd3871160455decc5f270b84e677b31387127071800ef6f270e24e577b31849c389399decc4e1c4b84e677b85989c38939800ef6627110345
  | 5, 0, 7 => 0x3bd9897389395f8ef66270e24e67e3313871339399feef66270e24e6003bd989c351395f4ef66270e24e67f3bd989c389399decc4e240e24e6003bd989c389255dedf66270e240677b31589c389399decc4e1c4dc4e677b31789c38939800ef66270e24e577b313897389399decc4e1c49c2e6
  | 5, 0, 8 => 0x77b31387838939a04cc61270e24e67e3bd9897389399f2cc4e1c49c44677b313892389399decc4e218e24e677b313871270699989c491c4ce4e677b7d989c388e5a04ef66270e24e67e3bd98be4e1399decc4e1c49c2b67fbbd989c389259decc50270e24e677b3138711c8d19decc491c4b84e6
  | 5, 0, 9 => 0x77b31388a38939a06ef66270e24e677b3138712f9399feef64a70e24e6003bd9899389395decc4e19c9c34677b313871270119decc4e1c4b24e677b3138712704d9faef66270e24e677b31387127075800ef661c49c1a5003bd989c3892d400ef64a70e24e577b313899389399decc4e1c49c096
  | 5, 0, 10 => 0x813bd9899389399decc62a70e24e677b3138672e139800ef662709c23577b31529c389399decc4e1c49c11677b313871270299dedd6630938716813bd989c3892d9dede4e1c49c44677b317c9c2f9399decc5f1c49c39677b7d988f389399f2ef66254e24e677ba9989c389399feef66248e24e6
  | 5, 0, 11 => 0x77b313871270cd800ff66248e24e577b6d989c389399f2ef62a70e24e677b31388738939a04ef6fa70e24e677b313871270519decc4e1c49c44677b31388f389399decc4e1c4c84e677b313871270219bedb66270e24e6662f9749c389399fecc4e248e24e677b313888270d1800ef5aa70e24e5
  | 5, 0, 12 => 0x77b8d989c389399decc4e1c49c2d677b315e9c38939a04ef61270e24e677b31829c389399decc4e1c49c326003bd989c388f95decc58a70e24e6003bd988f389395decc5e9c4ce4e6003bd989c3891d5decc49228e24e6663093871271119dee266270e24e6003bdbacc4e1c55decc4e1c49c3f6
  | 5, 0, 13 => 0x7cbbdbecc4e1c59dedf4e228e24e677b9138712f9399decc4e1c49c29677b7d38712f9399f8ef66270ce4e677b313881389399f8ef66270e2476003bdbe9c38901400ef66138461a577b313871270619decc4e1c49c30677b313871271259decc52270e24e677b313871270319decc4e214e24e6
  | 5, 0, 14 => 0x3bd98bd389395decc4e1c49c31677b61989c389399dec24e228e24e677b313871221019deec66270e24e677b313871270799decc4e254e24e677b0938712f939800ef66270d84e577ba5989c389399deea66228e24e677b31388938939800db66270e24e577b317a9c38939800cc4e1c49c085
  | 5, 0, 15 => 0x77b313871271019decc4e19cbe4e6003f1989c339395decc4e1c48839677b91989c2f939800ef66254e24e577b313880389399decc4e1c49c41677b3138712712d9decc4e1c49c2467fbbd989c36139800ef66270dc4e5003bd98bc4e1395decc4e17c9c34600409849c389395ecef66270e24e6
  | 5, 1, 0 => 0x77b31749c389399decc4e1c49c26677b313871270e59decc4e1c49c21677b31629c388e59decc5e271244e6003bd989c388b1604ef66270dc4e677b7d989c388d19decc4e1c49c0e600330e24e0d0215decc4e1c4ba4e677b41989c389399decc4e1d4e24e677b313871271099decc57270e24e6
  | 5, 1, 1 => 0x1decc4e1c49c1b677b3138712709d9decc4e220e234600331384e118215decc4e210e24e677b31729c38939800ef662c4e23957a3bd989c38939800ef62a70e24e578bbd989c389399dedf66270c84e6003bd3871270455decc4e1c49c056
  | 6, 0, 0 => 0x77b31387127069a04ef66270e24e67e3bd989c389399feef66270e24e6003bd989c389395decc4e220e24e677b31849c389399decc4e1c4b84e677b313871339399dee466270e24e677b7d989c389399decc4e1c49c34677b3138712708d9decc4e1c49c2c67cbbd989c389399decc5f270e24e6
  | 6, 0, 1 => 0xef4e1c49c11577b313871270e5800ef66270e22c577b31387127101800cc4e1c49c08577b31629c389399decc4e1c49c44677b31387127021800ef662709c23577b313871270459deea66270e24e677b31388a389399decc4e1c4be4e6003bd9871270695decc4e248e24e6
  | 7, 0, 0 => 0xef66270e24e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000f8e000c7d00036f000c9000038200007100000f
  | 0, 1 => 0xf000e0cc00d00336f00300f0fc00003300200f001000fff
  | 0, 2 => 0xcc7d00c071c0306130c010f030000fffff0ff00f0ff000
  | 0, 3 => 0x30382c03302330080fff07ff0fffff0f071f0f000f00070
  | 0, 4 => 0xccc10f3f3f3fff38ff33ffff33382f33000f00380030f8e
  | 0, 5 => 0xfffcf13ffc9f3fcfff3fcc903fc000300ff0300c900f0c80
  | 0, 6 => 0x30000c07d00306f00006d00000000006000000cffff92
  | 0, 7 => 0xc0000000036f00030e00006d00000c00330f00030e000000
  | 0, 8 => 0xc0306dc03060c0300cc03000c0036fc0036ec0036dc00360
  | 0, 9 => 0xc0336fc0336fc0336ec0336dc03360c0336fc0330ec03300
  | 0, 10 => 0x3038ef0f37ff0337ff0336fcff36fc03fffc033efc0337f
  | 0, 11 => 0xc700000000c0c6d0c0c0c0c0000000c00f333eff033ef
  | 0, 12 => 0xcc0000c0c7d0c0c7c000c7d000c7000006d00006000cc71
  | 0, 13 => 0xccc7d0ccc700ccc6d0ccc0c0ccc000cc06d0cc0600cc00c
  | 0, 14 => 0xfcc7f0fcc7d0ccfff0cccfd0ccc7d0ccc7f0ccc7d0ccc7c
  | 0, 15 => 0xccc7dcc3f6f0c0f0e3fccfd300cf00fccfdfcfc7d0ffc7f
  | 1, 0 => 0xccfc7dccf36fccf000cccf7dc03f7fc0336fc00f700ccf7f
  | 1, 1 => 0xf8e000f8000030e000300030f82000f80000000ccff7f
  | 1, 2 => 0xf0c0c0f0c000f030e0f03000f000c0f00000c0f8e0c0f8c
  | 1, 3 => 0xf0f9e0f0f8e0f0f8f0f0f8e0f0f8c0f0f8e0f0f800f0f0e
  | 1, 4 => 0x3fcf9e300f900fcf9eff3f8e0fff8f0fcf8f0fcf8e0f0fff
  | 1, 5 => 0xcf336fcf3000cf0feec03fefc0336fc00fe00f0fef0f0f8e
  | 1, 6 => 0xccffd0ccc7d000ff0000f80000c70000c00cf3fefcf3f8e
  | 1, 7 => 0xc00ff00fcfff0fcf8e0fcc7d0fcc0c0fc0000f0ffe0f0f8e
  | 1, 8 => 0xf00c70f00c00f00360f00300f00060f00000cfffffcff000
  | 1, 9 => 0xf00ff0f00ff2f00ff1f00ff0f00ff0f00fe0f00f80f00f70
  | 1, 10 => 0xf00ff0ffcff0f33ff2f03ff2f0fff1f03ff1f03ff0f00fff
  | 1, 11 => 0xf03ffff03ff0f0336ff03360f03000f00ffef00ff0f00ffd
  | 1, 12 => 0xff0000fcfffffcf000fccffdfccff0fccc7dfcc000fc0ffc
  | 1, 13 => 0xfff000ffcfffffc000ff3fffff3000ff0ffeff0ff0ff0f8e
  | 1, 14 => 0xfff30efff06dfffc90fff382fff071fff000fff00ffff000
  | 1, 15 => 0xffff8effff80ffff7ffffc7dfffc70fffc0cfff36ffff360
  | 2, 0 => 0xfffffefffffdfffffffffff0ffffffffffef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x524000524000524000524000000000000000000000000
  | 0, 1 => 0x5200a04500905752f05700b000000012002005001000524
  | 0, 2 => 0x50d57550d05140504110801000000005752f05700b05700b
  | 0, 3 => 0xa3228281220222008055f05b50d57550d05150d051508050
  | 0, 4 => 0x188810f3f2d3a7728ba327a6a32282a32282a20280a327a6
  | 0, 5 => 0x7ad8d13ff89b3a8db43a88903a88903a8db43a88902a0880
  | 0, 6 => 0x80072454d57d45756f44556d44504940056404052cbbaa92
  | 0, 7 => 0xc00240c5776fc5776fc5776fc5776f85772f85272e85220a
  | 0, 8 => 0xc5776fc5776fc5776fc5724bc5776fc5276ec4576dc00764
  | 0, 9 => 0xc5776fc5776fc5776fc5776fc5776fc5776fc5776fc5776f
  | 0, 10 => 0xa727aed5f77fd5f77fc5776fc5776fc5776fc5776fc5776f
  | 0, 11 => 0x588d745888504c5d6d0c0d2c0c0808080d24e777efe777ef
  | 0, 12 => 0x5cd8595cdd7d5c8d7c5cdd7d5cdd7d5cdd7d5cdd7d58dd75
  | 0, 13 => 0x5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d
  | 0, 14 => 0x5dfd7f5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d5cdd7d
  | 0, 15 => 0xddff7fcd7f6f8d2f2e7eddfd7a8df47eddfd5cdd7d5dfd7f
  | 1, 0 => 0xddff7fddff7fddfa5bdcdf7dddff7fddff7fd88f74ddff7f
  | 1, 1 => 0xaf2faeaf2faeaf2faeaf2faeab2fa6aa0fa4aa0a80ddff7f
  | 1, 2 => 0xaf2faeaf2faeaf2faeaf2faeaf2faeaf2a8aaf2faeae0fac
  | 1, 3 => 0xaf2faeaf2faeaf2faeaf2faeaf2faeaf2faeaf2faeaf2fae
  | 1, 4 => 0xbfafbeba8fb4bfafbeaf2faeaf7fafaf7fafaf2faeaf2fae
  | 1, 5 => 0xef7fefef7acbef2feeef7fefef7fefea0fe4ef7fefef7fef
  | 1, 6 => 0xfedffdfedffdfa8ff4fa8ff4fa8ff4fa8ff4ef7fefef7fef
  | 1, 7 => 0xfa8ff4fffffffffffffffffffffffffffadbffaffeffaffe
  | 1, 8 => 0xfa8ff4fa8ff4fa8ff4fa8ff4fa8ff4fa8ad0fffffffffadb
  | 1, 9 => 0xfa8ff4fa8ff4fa8ff4fa8ff4fa8ff4fa8ff4fa8ff4fa8ff4
  | 1, 10 => 0xfedffdfa8ff4fbaff6fbaff6fadff5fadff5fa8ff4fa8ff4
  | 1, 11 => 0xfffffffffffffffffffffffffffadbffaffeffaffefedffd
  | 1, 12 => 0xffaadafffffffffadbfedffdfedffdfedffdfedad9fe8ffc
  | 1, 13 => 0xfffadbfffffffffadbfffffffffadbffaffeffaffeffaffe
  | 1, 14 => 0xfffffffffffffffadbfffadbfffadbfffadbfffadbfffadb
  | 1, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 0 => 0xffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 262 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 262 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 262 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 262 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_11_L8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_11_L8 goalM u ys) : RunD dom_x01_11_L8 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_11_L8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_64 : ∀ i, 64 ≤ i → i < 90 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 26 64 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 90 → Z 3 i = true := (range_split z3_0 (range_split z3_32 z3_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_96 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_128 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_160 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_192 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_224 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_256 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_288 : ∀ i, 288 ≤ i → i < 303 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 288 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 303 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_32) (range_split z4_64 (range_split z4_96 z4_128))) (range_split (range_split z4_160 z4_192) (range_split z4_224 (range_split z4_256 z4_288))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 285 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 29 256 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 285 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_32) (range_split z5_64 z5_96)) (range_split (range_split z5_128 z5_160) (range_split z5_192 (range_split z5_224 z5_256))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 31 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_x01_11_L8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 7 → RunD dom_x01_11_L8 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_11_L8 roots_x01_11_L8 goal_x01_11_L8 8 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_11_L8

theorem low_x01_11_L8 : Lower dom_x01_11_L8 roots_x01_11_L8 goal_x01_11_L8 8 := S_x01_11_L8.noCircuit

def dom_x01_21_L8 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_x01_21_L8 : Nat := goal_all
def roots_x01_21_L8 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_21_L8
def pairsG : List (Nat × Nat) := [(15, 79), (23, 87), (29, 61), (29, 93), (31, 63), (31, 95), (45, 61), (45, 109), (47, 63), (47, 111), (53, 61), (53, 117), (55, 63), (55, 119), (71, 79), (71, 87), (77, 79), (77, 93), (77, 109), (85, 87), (85, 93), (85, 117), (101, 109), (101, 117), (103, 111), (103, 119)]
def r1sG : List Nat := [15, 23, 29, 29, 31, 31, 45, 45, 47, 47, 53, 53, 55, 55, 71, 71, 77, 77, 77, 85, 85, 85, 101, 101, 103, 103]
def r2sG : List Nat := [79, 87, 61, 93, 63, 95, 61, 109, 63, 111, 61, 117, 63, 119, 79, 87, 79, 93, 109, 87, 93, 117, 109, 117, 111, 119]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_21_L8.map (· &&& dom_x01_21_L8)
def goalM : Nat := goal_x01_21_L8 &&& dom_x01_21_L8
def NN : Nat → Nat
  | 2 => 20
  | 3 => 104
  | 4 => 341
  | 5 => 344
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdd406d51c3460794b8c47cfc9a7953789a25b4d297ed7eee7c27602b776965016e128a746d8efd886a58f9846a2e343b51c475a9501169404c1095002e2060161fe7cb4e1979bebb05559ba4010c5340
  | 3, 0 => 0x9d770e769c701dd89b7c42f69a84a6569a79537890e429d38f7f8c838f7168a78e28c1718c68168f87fb58b478edb1fb729db886707e24e16faee49a6f0378586e918ed86c4d5aa76c466ede677d7814635e3e4962e78af35fbe94d35f68c1585a1f6766584e97755010ef114991a59847bdd3e245341177451835f941d85a4941b5a8d4411670493f066db63c4ba5893b5910d03859cf4a3802329c35752b92327e0da62f3e98402e2bb2f42e2060162d86aebe262fc17025c6ff582322c01d1e1e71d416fe263516d9d582160a33e515f17c01159ee8f214647f9813889fd50ff03db20c4461cc0b8f1f8f09d001d807dca64a07d5365801512f890127440a
  | 3, 1 => 0xfc19ad40fb36490ffae012ecf8c109f1f87d1114f03d528ce7bbe47be6dee2d1e546a55de1197e14dd18a9d4dc07d7fcdba0bf98db64e080d8b40f6cd8a64e09d82ce13dd5607364d2697a85d0adb281cf001d6ecd9f1980c99e4540c77f1554c22b8e7fc1ac6081be974471bc69e273bc1643cdba967031b9da901bb8b7a040b6329578b102cd32aeede034a8b5b027a6085a07a55529db9e43a96a9e152299
  | 4, 0 => 0x27133f5225cad44d253d5c982466dd7623e3e6da23486a0a231c6c8522e2da1b22a45fa722a30467209bbaaf206d33de1f9677011f47abb61f2fcb6b1ebd95421eb290bf1bd159aa1ba2d2d91a0549f619036d88180b6a431776a15e168e4d0316184c691560bf8b12a7e34e122de187116c233e10cd02c010b97f3010a25e2f0fa207f10e0747380cc9849b0c9afdca0c77b3940c2b10e70bf84fd80bd53d6c0ae0cc520a199f7109cb0f9109a9e61e090032ce0886396c0862797707de497407373458071ef51106ef596006a4db5006a09434062b90ef05b38735058908f405299c7f04fa574f0485652c046c2a090458c9500391ac0c0313e86f009a32e2
  | 4, 1 => 0x55cf57155595a3e95564be0254f26df9546e9ca153aa3bde53876bb25220b9715010ef114f2afd634e71be034d49ecaf4d0bbcb94aa7e16e4a0d26c4499cf8764991a5984974ca424914e13d472c293a467f70fa45cfaf6b45c17a374526994a4318f7c440dedb163ffbde1d3f5c1a4f3f3a10c13ef52ee63cf5c7e03ac8747339e217d638f4f3a038b6026337440f44365d3eaf35792ed0352716e034a35dee3340894132843bfa327fd672327c03c13235526d31ac34b630323bb22f4bbe3e2f1d376d2d7fae8a2d65452c2ccc5f7d2c0df6962bad7c002b0280712ada42c72a8575412949a8592920b44128f7154a2896d4f9286d6754286418ad27f365c7
  | 4, 2 => 0x815c57f881321c5e80d55cfe7fbe70e67fad906e7f82eba07f7a3af77f17c4507adcf8fc7a177b2d78c98d8978c91bd37878efd677ec8bdf77e6f7a5778e4c2a760ac15475d417ab758d6b40744122587411dd28733686407316c12b72f9879672ce5b9f71f179e770b69bd76f2f28cc6e6e89a66e3ac6926d2c67c96d2790c26b8234936b724a136b4852b669dd3bf869ae62dd6965ee1d6936f41668bcac43678b1b126724a0726702ec45664bcca465372333647f891c646c931164310dcb62b0bc9b616eff6d5d499fcb5d4865555d09173d5c09ac435a665b6b5a18ca02595ac17e5887fb9257f1fcf7571292db568b64ac5633fe495601bb8855e05fa3
  | 4, 3 => 0xb4e03cf5b4dde4d5b4b2e132b24cfec5b2307d9db161f7a2b13f17e3b0e34f82ada263bfac8adfe8abef46d6aabe8b83a9d8d6f1a7e1ea56a7d95c11a6ee8959a6a45813a5ab0c23a54f4c1ba4ed9705a4908562a42582c7a2670792a23e815aa192cc8ba12a346e9bac22149ade40f69a27ff2b9855c05d95e745c7956427fa9540fb03948e4781946785c2945ef77d9423633b93aed4cb9338d57a929228e4928cb8af90821dd38fbc0bf68f1929718ddce2b18ca44d058c74909f8bef6a638bbd27a28bbb37b68ba45be18b6b94628b202a1c898525e888d8348d87bea0298780c4e5857e313f84acd2f9846b55008387902c836ff58b8314673981e9c366
  | 4, 4 => 0xee949fdbee0d6809eddbca1cedd4d3c1ec7f0c30ec4762c3eb850d95eb3152fdeb277c3aeae3b461e9db0ae7e910bf59e7bbe47be6f16673e6dee2d1e390b76de2c44346e25e02e5e007c23add895389dcf67198dba2761fdb294194dae08c1fdad335d8d7ad17a6d4747eeed3079972d2b1abadd1986af5d0056befcdee9c89cdb010eccd9f1980cd21acf2ca9846acc9c60430c99f431fc99e4540c8a54297c85b3b63c82d45c6c7e0199bc7ab760fc54d170ac3f0eb2ec376b968c3445eaac1d2b57ac09758ddbff9dd46bdcf3821bc954831bc7193ccbc69e273bc5cb9c6bb299025bb054ad7ba78af08ba4a2837ba354f87b8fc541fb8e853f8b6ed8878
  | 4, 5 => 0xfd914e93fd566867fd556f7bfd285a1ffc3594f7fbc4f6b0fa8ce2a4f8723f6cf753f2a3f751025ff7319082f6d62602f68133e5f40c1360f3f1c208f28029e4f0f0ac69f070d62cf01e45c6efc2ec11eef8ebf0
  | 5, 0 => 0x3cae10923b5ce86139ffe50638b60263386803223827b3ca36e116943465e73932f9370632a5198831ca39db31ac34b62fdaaf052e5863572d02f1502c5513522c3d065b2b233ee22a4c39a9295dd5312394cd8322a45fa72211d9b6210b52cb20d2d9f61f833d3f1ecac4661c73a9361bd159aa1ba2d2d91945354818c6b4fd1821c3e817dd9184176ca65516ec336d15e3709d15331bf010cd02c0101a68ef0fa207f10d2ba1c40a0214c8097ead8b08f944a208f4a0b308bdbf5c087c68610804e2680778991406ff9e8006db9b8e058908f4054c50690502a16c04a75f540458c95003c9a6040313e86f031308f30286c81901eccc330179b85f006d6842
  | 5, 1 => 0x694a3a3e6936f41668bac0b4687164a1678b1b1266d77fd766cebb8e65bc94a864ce6fb0647f16b3646c931164310dcb62779d3961f7619c610d80c360b9f91e5eb51ebb5e080f255be7d6f85b9a54a55acd3df45a69141f59698f925963503759444b5658de0de3578a812756b879965633fe495601bb88557741a4556a58e65564be02550b120354cf66ad5470656d544c737e5197edbf4f261b354ed74cf54e5f6b8d4d931c2f4ce242584c978f804c2a18774b3aba274b2c13784a8daa914a78bfe5480b18ce47e93dc2476c7f954703c60645e8eba345c08a404355139940f600d940d20eea407028e03ffbde1d3f8f45833e8b47203e71fddc3cfcefe4
  | 5, 2 => 0x9450af7e9423633b93610711935513e992d2674f9258fc98911b1e3590cd67028b28080a8ac930028abac83f8ab25b528a398b4a8962edac893f4fc1869b002b866b6519862db2b685fc7c8f85b4b69c85585af384f9d6dc84f029c0848a145e842a586383d244188383544882dadb2f82b74cbf82962e9b8288078f81321c5e8106e500807fbd1a7fbe70e67f8509a37d5e05417d4f77977c5241fd7c281ebb7bebc9357a5b189d784931a377e6f7a577ae34af760ac15473dd0bb573af77b0738e598c7380328071df32b7717f72487094d9a16f6b6e226f2f28cc6ecca8036e9f74086d71b18c6ce59c7e6c034a866bbcb7b96b82349369d5130369583b43
  | 5, 3 => 0xc35d5fabc2fd2f4ec2b4498ac0a6a804c04fde2abfc1a4babf07786ebe6d5a00bce9ca8fbce6885bbbf01d4ebb8d8a15baa590d2ba354f87b9fc7ab1b911c78cb8fc541fb6d2e921b64f8678b53ee3f1b4b2e132b4558a9cb40445fbb3ac747bb2586cf7b19ed2f5b05868d9b011ec3aaefe5fb0ade1f580ac71ff24abf7fd5dabef46d6aaf2f56caae21758aabe8b83aa6c7a05a9936da0a8132581a7d1630ea5fb1794a5f1c8eda4ed9705a37401f4a358848da192cc8ba10a172ba0cf0d6da0320fe79cdd52409beb205d9a27ff2b990b5072975b6a69974ca8ac96f3428596e9f3de96dfbc849658219c9631b1539610932f96026c239504519e94adbaf5
  | 5, 4 => 0xf2a67b25f2771441efbae8eaef7f2a27eebb34d0ee38b877ecdad486ec601e70eb921f4deaba1809eab3475fe9ebabdae9db0ae7e9ab2e15e90b519ae8d602f6e7c4718ce77c0e12e6dee2d1e6726710e5fa82cde573213fe5616fb4e44222dce2eb241ee0775518dfd4b6f1defcafaddef0b520ddbfc54fdcf67198dbb242fad9ce2de7d7ad17a6d6d7c43fd57fad37d4449b73d4210c98d3833c34d381ea98d2801e39d2161eacd2147947d1fc8c14d1befa67d18f683ad0c8a6ebd08ba68ad0642f23cff4da9ecfe8e011cfb4e61ecf434aa6cd7df450cc406a7dcbff6e43c7a5fb6ac677d828c60f3356c5cb8b55c54d170ac4ddf469c38c50cec378492a
  | 5, 5 => 0xff206b4efe347c9dfdb27aecfd8633dafc85b62efc50678afba1e811fb1b99befa8ce2a4f9f38bdef9f16f93f9850e46f864e21df757360cf750bcb3f713bba1f6bdf395f6bc98bbf6a0cc3bf6447b5af6122219f5d3c819f58bdd68f57a3c1f
  | 6, 0 => 0xfb1b99bef57a3c1feaba1809e8d602f6defcafadd2801e39c35d5fabc2b4498ac0a6a804bce9ca8fb011ec3aaaf2f56ca8132581a358848da0320fe78962edac82b74cbf82962e9b8288078f77e6f7a5717f724869d51303687164a1646c93115564be024d931c2f45e8eba340d20eea3b5ce8612fdaaf0515e3709d08f944a2054c5069
  | 7, 0 => 0x646c9311
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000000000000000000000a0a00000a0a000000000000000000000a000a000a000a0000000000000000000808080808080808000000000000000002020202020202020000000000000000000a000a000a000a000000000000000000000a0a00000a0a0000000000000000000000000a0a0a0a0
  | 0, 1 => 0x8080808080808080808080800000000080808080000000008080808000000000808080800000000000000000000000002020202000000000a0a0a0a0000000002020202000000000202020200000000000a000a00000000000a000a0000000000000a0a0000000000000a0a00000000000000000a0a0a0a0a0a0a0a0
  | 0, 2 => 0x808000008080000080800000808000002020000020200000202000002020000000a0000000a0000000a0000000a000000000a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a0000000000000000000000000a0a0000000000000a0a0000000000000a000a00000000000a000a000
  | 0, 3 => 0x2000200020002000200020002000200000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a0a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a000000000000000000000a0a0000000000000a0a0000000000000a0000000a0000000a0000000a00000008080808080800000808080808080
  | 0, 4 => 0xa000a000a000a0a0a0a0a0a0a0a0a000a000a000a000a000a000a000a000a000a000a000a000a0000000000000000000a000a00000000000a000a00000000000a0000000a0000000a0000000a00000008080800080808000808080008080800080008080808080008000808080808000800080008000800080008000800080
  | 0, 5 => 0x20202020202020202020202020202020202020202020202000000000000000002020202000000000a0a0a0a00000000020202020000000002020202000000000202000002020000020200000202000002000200020002000200020002000200000a0a0a000a0a0a000a0a0a000a0a0a000a000a0a0a0a0a000a000a0a0a0a0a0
  | 0, 6 => 0x8000800080008000800080008000800080008000800080000000000000000000800080000000000080008000000000008000000080000000800000008000000020a020a020a020a020a020a020a020a02020a0a02020a0a02020a0a02020a0a020202020a0a0a0a020202020a0a0a0a02020202020202020a0a0a0a0a0a0a0a0
  | 0, 7 => 0x8080800080808000808000008080000080808000808080008000800080008000808080008080800000000000000000008080000080808080808000008080808080800000808000008080000080800000808000008080000000000000000000008080000000000000808000000000000080008000808080808000800080808080
  | 0, 8 => 0x8080808080808080000000008080808080808080808080800000000000000000808080808080800080808080808080008080808080800000808080808080000080808080800080008080808080008000808080800000000080808080000000008080808000000000000000000000000080808000808080008080800080808000
  | 0, 9 => 0x8080808080808080808080008080800080808080808080808080000080800000808080808080808080800000000000008080808080808080800080008000800080808080808080808000800000000000808080808080808080000000800000008080808080808080008000800080008080808080808080800000808000008080
  | 0, 10 => 0x8080808080808080a080a080a080a080808080808080808080a080a080a080a080808080808080808080a0a08080a0a0808080808080808080808080a0a0a0a080808080808080808080808080808080808080808080808080808080808000008080808080808080808080808000800080808080808080808080808000000000
  | 0, 11 => 0x80a080a08080808080a080a0808080808080a0a08080a0a08080a0a08080a0a08080a0a0808080808080a0a080808080808080a0808080a0808080a0808080a080808080a0a0a0a080808080a0a0a0a08080808080808080a0a0a0a0a0a0a0a08080808080808080a0a0a0a0808080808080808080808080a0a08080a0a08080
  | 0, 12 => 0xa000a00080008000a000a00000000000a000a00000000000a000a00000000000a000a000000000000000000000000000a0008000a0008000a0008000a0008000a0000000a0000000a0000000a0000000a0000000a00000000000000000000000a000000000000000a00000000000000080a080a080a080a080a080a080a080a0
  | 0, 13 => 0xa000a000a000a000a0000000a0000000a000a000a000a000a000000000000000a000a000a000a0008000800080008000a000a000a000a0000000000000000000a000a000a0008000a000a000a0008000a000a000a0008000a000a000a0000000a000a000a0000000a000a000a0000000a000a00080008000a000a00080008000
  | 0, 14 => 0xa000a000a000a000a0a0a0a0a0a0a0a0a000a000a000a000a000a0a0a000a0a0a000a000a000a000a000a000a0a0a0a0a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0000000a000a000a000a000a000a00080008000a000a000a000a000a000a00000000000a000a000a000a000a0008000a0008000
  | 0, 15 => 0xa0808080a08080800000000000000000a080808080808080a080808080808080a0808000a0808000a0000000a0000000a0800000a0800000a0800000a0800000a020a020a020a020a020a020a020a020a020a02000000000a020a02000000000a000a0a0a000a0a0a000a0a0a000a0a0a000a000a0a0a0a0a000a000a0a0a0a0
  | 1, 0 => 0xa080a080808080808080808080808080a080a080808080800000000000000000a080a08000000000a080a08000000000a080a000a080a000a080a000a080a000a080a000a080a000a000a000a000a000a0808080a0808080a0808080a0808080a0808080a0808080a0000000a0000000a0808080a08080808080808080808080
  | 1, 1 => 0xa080a080a080a080a080a080a080a080a080a080a080a080a000a000a000a000a080a080a080a0808080808080808080a080a080a080a0800000000000000000a080a080a0808080a080a080a0808080a080a080a000a000a080a080a000a000a080a08080808080a080a08080808080a080a08080808080a000a00000000000
  | 1, 2 => 0xa0a00000a0a000000000000000000000a0a00000a0800000a0a00000a0800000a0a00000a0800000a0a00000a0000000a0a00000a0000000a0a00000a0000000a0a0000080800000a0a0000080800000a0a0000080800000a0a0000000000000a0a0000000000000a0a0000000000000a0a00000000000000000000000000000
  | 1, 3 => 0xa0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0000000a0a00000a0a00000a0a0000080800000a0a00000a0a00000a0a0000000000000a0a00000a0a00000a0800000a0800000a0a00000a0a00000a0000000a0000000a0a00000a0a00000a000000000000000a0a00000a0a000008080000080800000
  | 1, 4 => 0xa0a08000a0a08000a0a00000a0a00000a0a02020a0a02020a0a02020a0a02020a0a0202000000000a0a0202000000000a0a000a0a0a000a0a0a000a0a0a000a0a0a00000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a0a0a00000a0a00000a0a000a0a0a000a0a0a00000a0a00000a0a00000a0a0a0a0
  | 1, 5 => 0xa0a08080a0a00000a0a08080a0a00000a0a08080a0808080a0a08080a0808080a0a0808080808080a0a0808080808080a0a0808080808080a0a0000000000000a0a08080808080808080808080808080a0a08080808080800000000000000000a0a0808000000000a0a0808000000000a0a08000a0a08000a0a08000a0a08000
  | 1, 6 => 0xa0a0a00080808000a0a0a00000000000a0a0a00000000000a0a0a00000000000a0a0a00000000000a0a0000000000000a0a0a00000000000a000a00000000000a0a08080a0a08080a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a08080a0a080808080808080808080a0a08080a0a080800000000000000000
  | 1, 7 => 0xa0a0a000a0a0a000a0a00000a0a00000a0a0a000a0a0a000a000a000a000a000a0a0a000a0a0a0000000000000000000a0a0a000a0a00000a0a0a000a0a00000a0a0a000a0a00000a0a00000a0a00000a0a0a000a000a000a0a0a000a000a000a0a0a000a000a000a000a000a000a000a0a0a00080808000a0a0a00080808000
  | 1, 8 => 0xa0a0a0a0000000008080808000000000a0a0a0a0000000000000000000000000a0a0a080a0a0a080a0a0a080a0a0a080a0a0a080a0a0a0800000000000000000a0a0a08080808080a0a0a08080808080a0a0a08080808080a0a0a00000000000a0a0a08000000000a0a0a08000000000a0a0a000a0a0a000a0a0a000a0a0a000
  | 1, 9 => 0xa0a0a0a000000000a0a0a0a00000a0a0a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a0a0a00000000000a0a0a0a000000000a0a0808000000000a0a0a0a000000000a0a0000000000000a0a0a0a000000000a080a08000000000a0a0a0a000000000a000a00000000000a0a0a0a000000000a000000000000000
  | 1, 10 => 0xa0a0a0a000a000a0a0a0a0a000a000a0a0a0a0a000808080a0a0a0a000808080a0a0a0a000800080a0a0a0a000800080a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0a0a000008080a0a0a0a000008080a0a0a0a0000000a0a0a0a0a0000000a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a000a000a0
  | 1, 11 => 0xa0a0a0a0808080800000000000000000a0a0a0a080808000a0a0a0a080808000a0a0a0a080808000a0a0a0a000000000a0a0a0a080800000a0a0a0a080800000a0a0a0a080800000a0a0a0a000000000a0a0a0a080008000a0a0a0a080008000a0a0a0a080008000a0a0a0a000000000a0a0a0a020202020a0a0a0a020202020
  | 1, 12 => 0xa0a0a0a080808080a0a0a0a000000000a0a0a0a080808080a0a0808080808080a0a0a0a080808080a0a0000080800000a0a0a0a080808080a0a0000000000000a0a0a0a080808080a080a08080808080a0a0a0a080808080a000a00080008000a0a0a0a080808080a000a00000000000a0a0a0a0808080808080808080808080
  | 1, 13 => 0xa0a0a0a0a0000000a0a0a0a0a0000000a0a0a0a0a0000000a0a0a0a000000000a0a0a0a080808080a0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a080808080a0a0a0a080808080a0a0a0a080800000a0a0a0a080808080a0a0a0a080008000a0a0a0a080808080a0a0a0a000800080a0a0a0a080808080a0a0a0a000008080
  | 1, 14 => 0xa0a0a0a0a080a0800000000000000000a0a0a0a0a0808080a0a0a0a0a0808080a0a0a0a0a0808080a0a0a0a000000000a0a0a0a0a08080800000000000000000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a000000000a0a0a0a0a000a000a000a000a000a000a0a0a0a0a000a0000000000000000000
  | 1, 15 => 0xa0a0a0a0a0a08080a0a0a0a0a0a00000a0a0a0a0a0a080800000000000000000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a000000000a0a0a0a0a0a00000a0a00000a0a00000a0a0a0a0a0a000000000000000000000a0a0a0a0a080a080a0a0a0a0a080a080a0a0a0a0a080a080a0a0a0a0a000a000
  | 2, 0 => 0xa0a0a0a0a0a0a0a000a000a000a000a0a0a0a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a0a0a0000000a0000000a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a0a000a0a0a0a0a0a0a000a0a0a0a0a0a0a0000000000000000000a0a0a0a0a0a08080a0a0a0a0a0a08080
  | 2, 1 => 0xa0a0a0a0a0a0a0a0a000a00000000000a0a0a0a0a0a0a0a0a0000000a0000000a0a0a0a0a0a0a0a0a000000000000000a0a0a0a0a0a0a0a08080808080808080a0a0a0a0a0a0a0a08080808000000000a0a0a0a0a0a0a0a08080000080800000a0a0a0a0a0a0a0a08000800080008000a0a0a0a0a0a0a0a02020202020202020
  | 2, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0a0a000a0a0a000a0a0a0a0a0a0a0a0a0a08080a0a08080a0a0a0a0a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a0a0a0000000000000a0a0a0a0a0a0a0a0a080a080a080a080a0a0a0a0a0a0a0a0a000a000a000a000
  | 2, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a0a0a0a0a0a0a0a0a0a000a000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x6fa7cdc6f74f99cdd899361c0d246a37625cdc6df4c9d0d9cbd3e9b9d7a63381adcc66e74b9bcdce9a361b7d3e7136fa70e26e44b9d0d9cbd409b853e6c3
  | 2, 0, 1 => 0x7f248e87034a99cdbabd319b7d38743
  | 3, 0, 0 => 0x81b9d3e834672f4c63d47f39d3e74481b396483467264d8534713393e6c481b853e7447e37d3e74467268d84c481ad8c64046fb393e72481b7d387446725cdc53463270e850481bd53e74472b392e744
  | 3, 0, 1 => 0x81add3e74487bb13e6c47a3393e744672f5046348b37d3874481be13e6745ead8c653481b753e74487b7d3e744672f4c640481b813e7140037d3e71364a7cd84c486bb13e7447d244e846481b3980814
  | 3, 0, 2 => 0x6fa5d2274481b9d3e71465a5cde53481b913e744893b12e74481b394e8e464a68d853481b9d3474473af53e74481b392c68481bb13e7148b37d3e7446fb39387446fb393a7447827ccc46481bb138714
  | 3, 0, 3 => 0x81b7d3e71481b39266b46327ce250481b81387440037d3874381b397063481bb1327448937d3e74481b593e7447637d3e71481b9d806346fa7ce25347937d3e74463270e25346327ce24647839d3e744
  | 3, 0, 4 => 0x81bfd2474481b9d4e7446725cde46481bb13874481bb13e6e467268d846465a5ce84e481ba53e74481ba13e74481b9d3e6a47f339267446eaf53e74465a5ce84647bb9d3e74489b9d2e74481b9d3e6f4
  | 3, 0, 5 => 0x6fa70e8534763392e6f476339346c463270e84646fa7cd86646fb393e714672f4c646481b9d3874464a7cd84646fa7d387446725cde4e481b9d2a7448b37d3e7146725cde53467268d853481b093e744
  | 3, 0, 6 => 0x7bb393e684763397a6347d39d3e7447637d387448839d3e6c46fa7ce8714672f4c653481b9d3e744
  | 4, 0, 0 => 0x81bb1387429ac0ddc9f3a14d59cbd4f9d07ab0360a7ce853581b393e71282c299c9f3a119606ce5627ce8b0367300c65358640dce9f3a2c0dce9f3a1b159c9f4d1b0a6b037da44e8535863393e74232c0e00ce499d1606cb4f9d0a6b0379a7ccc465
  | 4, 0, 1 => 0x81bcd3e6629ac0dd8c94f9d1626ce4b9d08cb036727cde46581b393e74252c41929f3614d606f66727ce8b1081b9d3e7456727ce846172c0dcccb4f9d1606ce4f9d4a6b03763513e74581b293e7429ab393e973794d606ce509d0a6b0365a7ce84e5
  | 4, 0, 2 => 0x81b393e742e2c4d9c973a14d606ce4f9bca6b036727ce453581bb19cc031ac0db69f3a119606e74fa38e8b037632d3e74581b9d3e7433ac0d9c9f3a0e1606ec4f9d06ab037627ce871581af1227429ac0d9c9f3a169606ce4f9fce8b0b81bb13e745
  | 4, 0, 3 => 0x81b6d3e7429ac0dce9f3a071606ec4f9d0c2b0365a5ce853581b39767429ac0d9c9a3a131606f37627cccaf76727ce853581b9d3e74232b397a9f3194d626ce4b9d09cb036727cde4e58b3193e7129ac0dd8d74f9d159cbd4f9d080b0371b393e745
  | 4, 0, 4 => 0x81bb19c9f37ac0dd8ce4f9c9606e74f9d04cb036727ce857585b393e74232c0d9cb33e1d1606ce4f9d08ab034f9d08c2d581bcdce9f3a2c0d9c993a14d606ce4f9d0beb03713393e74581b313e7429ac0dce9f3a105606e74f9d06cabd5b27ce8535
  | 4, 0, 5 => 0x81a7ce85316ac0d9c9a3614d606ec4f9d084b034fa45127457bbb19c9f3a2c0df8ec4f9d1606ce5527ce8b0367280e853581b393e742cac0dceb34f9d162edf6727ce8b0e6725ce853581bb13e74282c0dce9f3a14d606ce539d08cb13763392e745
  | 4, 0, 6 => 0x459be9f3a240d9c9f3b14d606ce4f9d0a4b0367270e846584b393e74232c0dfae74f9d1606f873a7ce8b037639d3e74581b9d3e973a2c0d929f3a131606ce4fa24e8b0373a7ce808581b394e7429ac0d9c9f459d1606ce4b9bca6b036727d0c745
  | 4, 0, 7 => 0x81b016c6329ac0d9ca83a0ed606ce4f9d08cb0373a7ce842587c0dd89f3a2c0d9c9d3a14d606ce55a7ce8b036730d3e7450040dd89f38a40dcace4f9d1606e74f9d0a0b037027d2274581b398063202c0d9c9f3a12d606de6727ce8b1681b813e745
  | 4, 0, 8 => 0x81b9d3e923a2c0dce9f3a0ed62d0376270e8b0373a7ce80c581be59c9f342c0dd8c74f9d1606c64e1d0a6b03673010463581b3964741dac0dd4ce4f9d1606e74f9d060b03672f4c653581b253e6c29ac0d9c9c3a14d606e06727ce8b036727cdc535
  | 4, 0, 9 => 0x8b40dd89f3a2c0dccce4f9d14010373a7c4c903672c8e83a581bb19c9c3a2be99c9f3a119606ce4f9d09cb037627ce839581b393e74072c0dd8ce4e9d1620ce4f9b08cb036727ce851581bb59c9f3a2c0d9c9f470dd606ce4f9d0a6b03672b53e745
  | 4, 0, 10 => 0x883393e6c29ac0da49f3a14d606a54f9d0a6b0c6fb393e7456fb393e74362c0d9c9f3a03d606c94d1d0a6b0367270e850581b395c9f3a2c0dce9f3a0e9606fd489d08cb037627d2274581b393e740c2c0dd89f429d1606e74fa3ce8b0e6727cd8535
  | 4, 0, 11 => 0x81ad53e7429ac0d9c9f3a141606ce5c27ce8b037ea44e853581b813e74332c0dfaad489d159c973618ca6b0367258e853581b393e8f322c0da09f3a14d59cc05e98ca6b036727ce856581b653e74232c0dcec04f9d1606ec6727ce8b036727ce84d5
  | 4, 0, 12 => 0x8b3818c9f3a2b3934743614d606fc489d0a6b0373a7d227458b3193e74232c41d8ce4f9b1606ce4f9f8e8b1681b9d3e74581b653e7429ab397e973a14d606ce4f9d092b036727ce80d5672f93e6c29ac0d9c9f3a08561ec64f9d0a6b036727cd6535
  | 4, 0, 13 => 0x81bad9c9f3a2c0de4ec4f9d15fcce4f9d0a6b166fa7ce853581b9d9c9f3a2c0d9c9f3a0f5606fd76244e8b03763392c74581b9dbe9f3a2c0dd897489d159c973a1bca6b036727d0274581ab53e74332c0d9c9f41919606ce4f9d078b1663270e8535
  | 4, 0, 14 => 0x81b393e873a2c0d6c9f3a119606ce4fa20e8b03672cce83b581b39367429ac0df4913a14d606c35b27ce8b036727ce653581bb13e74332c0daa9f3a14d606ce4fa0ca6b037627ce25358b3193e7429ac0dcec64f9d1606f24f998a6b03763393e6b5
  | 4, 0, 15 => 0x81ad13e7429ac0dc6c94f9d1606b64f9d0a6b0373a7ce81356fb393e973a2c4a06ec4f9d1606ce4f9d0a8b03672e53e5358b3b18c9f3a2c0d9c9f3a175606ce4f9d080b036727ce84c5672f4e86329abf9d8ce4f9d162cec6fa7ce8b03672f8c6535
  | 4, 1, 0 => 0x81b393e7423ac0d9c9f3a0fd61ace4f9d0a6b0373a7ce866581b7d3e913a2c0d9c9f3814d4010376270e89106727cd84c5673113e7429ac0dd8d84f9d1626cb4b9d0a6b0365a7cde53581b393e8f1bac0d9c9f411d162d036fa7ce8b166327ce8505
  | 4, 1, 1 => 0x81b4d3e7429a8019c973794d206ce4f9d07cb03672cd2674581b353e7429ac0d9c9f470d9400ce4d1b0a68ce5ea7ce846581b9d3e7417ac0dd8b64f9d1606ce4fa106eb0367a7ce853581b7d9c9f3a2c0d9c9f479a1606f04f998a6b0373a7ce8375
  | 4, 1, 2 => 0x40d3e7406240dd89f3a01d624c64f9d0a6af06727ce846581b39347429ac0d9c9c3894d606ce4fa00e8b0f6727cd853581b393e71232b397a9f3a14d606ba4f998a6b136725cde53581b393e74242c31ce9f3a119400e74f9d01090367268e8465
  | 4, 1, 3 => 0x88339346c29ac0d8c9f3894d606ce4f9d0b0b036727ce84f581bc53e6629ac4e06e74f9d1606c94f9d08cb0379a7d12665763397a9f3a280206e73a071206ce4f9c4a6b03762a53e745003397a6329a40dceb24f9d14010373a7ce8903672fcc6535
  | 4, 1, 4 => 0x81bfdce9f3a2c0d929f3a14d606ce4f9d0aab036427ce853581bb13e9c3a2c0d9c9f3a08962cdf6727ce8b0367300c646581b2d3e74232c0dce9f3a18d606ce4f1d0a6b1681bb13e71581bb19c9a3a2c159c9f3a14d6069f3d1d0a6b036fa7ce8665
  | 4, 1, 5 => 0x1037627cd866580b393e7429ac0dd8ce4f9c5624ce4b9d0a6b035b27ce8405
  | 5, 0, 0 => 0x81b393e853a14da06e0673193e7460040d3e531304d606ce6327ce84660040d9cc03194d62d036727ce853681b393e8f298dda06ce4fa4ce8536004319c9f3a119606ce4fa08e85360040d969f3a14d607026727ce853681b393e74298e5a210367268e853681b393e743214d801036727ce80b5
  | 5, 0, 1 => 0x81bb19c9f499d1a06ce4fa68e853681b393e793a14da06ce4fa24e866681b398c9f3a14da06ce5227ce85360040d9c9f3a169606df6727ce85360040de69f3314d606c64fa44e85360040db0ce4f9d162d036327ce853681b393e913a14da06ec673013e74681b395a9f489d1a270365a7ce8536
  | 5, 0, 2 => 0x81b699c9f3a14da06ce4f9d0a633681b392e913a14da06ec673193e74681bb1bece4f9d18010373a7ce84658b40d9c9f3a141a27036727cde53681b393e742304da210364a7ce853681b393e943a14da06ec6727d227460044d9c973a14d401036727cde5350040d3e741784d62d03763393e746
  | 5, 0, 3 => 0x8cc0d9c9f3a14da06ce4f9d0cc53681b393e8c3a14d801037627ce842588c0d9c9f3a14da20ce4f9d0d853681b393e74230bda06ce4f9dce853681b393e7409839a069f489d0cc53681b393e74230dd8010373a7ce853581b393e742984da06f26727ce853681bf59c913a14da06ce4f9d0cc466
  | 5, 0, 4 => 0x81b393e983a14da06fb6727ce85368440d9c9f3a14da2cce6327ce853681b397a9f3a14da06ce4f9d0a62f681b016c9f3a14da06ec6727ce81368bc0d9c9f3a14da06ce4f9d0a637681b39809f3194d801036727d1274581b193e743314d800ce4f9d08c0850040d9c9f3a0b9606ce6027ce8406
  | 5, 0, 5 => 0x40d9c9f3a119606ce5e27ce853681b619c9f3a14da2f03763393e74681bb19c9f3a0dd800ce3a14c38085863393e7429919a06ec6727ce866681b393e742d94d800ce4f9d0a608581b393e7429895a06ce4fa28e853681b393e742f14da06ce4f9d0a60b68940d9c9f3a14da06ce4f9d0d0536
  | 5, 0, 6 => 0x81bb19c9f3a02da06ec6727ce868681bc19c9f3a14da06ce4f9d0b453689c0d9c9f3a119a06ce4f9d0a61760040d9c7423071606ec6727ce82f681b393e7429819a06ce4f9d0a615681b393e74298a1a26ce4fa5ce85360040d9c9c3a14d40103703393e74581b39649f3a119a06ce4f9d0a61f6
  | 5, 0, 7 => 0x81b393e742d021801036727ce84e5673017a9f3a14d80103671d0a61c50040d9c9f3a039606ce5127ce853681b395e9f3a14da06ce4f9f0e853681b393e743694da06ce5927ce85360040d9c9f3a14d40103672b53e74581b393e7431919a06ce5b27ce8536003b19c9f3a021606ce5427ce8536
  | 5, 0, 8 => 0x40d3e742304d606ce4f9d0d846681b393e7429841a06ce4f9d0c653681b393e741d8dd99c9f4b9d0d85360040dd89f489d1629036727ce853689c0d9c9f3a139a06e74f9d0a646681b39749f3a14da06ce4f9d0a62a60027ce853098214011681bb13e74589c0d9c9f3a14da06ce4f9d0ca536
  | 5, 0, 9 => 0x83c0d9c9f3a14da1d036727ce85360040dfa913a14d401036727c5e26581b39469f3a14da2703763393e74681b393e8f3a0dda06ce4f9d0a60760040dd8ce3a071621036727ce84668340d9c9f3a14d80103763393e74581b393e74298a5801106727cd853581b459c9f3a14da19036727ce8466
  | 5, 0, 10 => 0x8240d9c9f3a14da06ce4f9d0a604681b393e8e3a119801034f9d0260e581b719c9f3a14da06ec6727ce863681bc59c9f3a14da15036727ce853681b39629f3a14da06f96727ce853681bb13e7429909a06ce54a7ce85368640d9c9f3a14d801034f9d0a613581b393e743614d801036727ce8505
  | 5, 0, 11 => 0x81b393e74230718010373b393e74581b393e7429875a31036727ce853681b392e743194da06ce4f9d0a61e681b393e9c3a14da06ce5827ce853689c0d9c973a14da06ce4fa24e85368b40d9c9f3894d801036727ce830581bbd9c9f3a14da21036727ce853681b393e74298b9801033a14c38135
  | 5, 0, 12 => 0x81b393e7429919a2103763393e74681b393e7423099801166327ce853581bcd9c9f3a119a06ce4f9b0cc53681be5d8ce4f9d1a06ce4f9d08c41681b393e74230d9a06ce5f27ce853681b393e7429891a1903763393e7460040dd89f3a04d606ec6727ce86c681b393e8e3a14da06ce4f9d0a6316
  | 5, 0, 13 => 0x40d9c9f3a101606ce4f9d0a626681b393e7429801801036727ce84c585c0d9c9f3a14da06ce4f9d0a60a681bcd9c9f3a14da06ce64a7ce853681b393e7429905a06ce4f9d0a63660040d9cb33a0ed606d46727ce853681b393e7429871801037627ce866581b39669f3a119a06e06727ce8536
  | 5, 0, 14 => 0x40d9c9f411d1606ec6727ce81c68b40dd89f3a14da06ce4f9d0a61660040d6c9f3a14d606fd6727ce846681b393e7429939a06ec6727ce846681b393e7429839a06ce4fa5ce846681b39969f3a14da06ce59a7ce853681b395a9f3a14da06ce4f9d08c08681b393e74298d5a06ce4f9d0e2536
  | 5, 0, 15 => 0x81bf59c9f3a14da06ce4f9d0a620681bb19c9f3a14da06ce4fa5ce853681b393e7429851a06ce62a7ce853681b393e743094da06ec6727ce826681b393e7429821a06f36727ccc53681b393e742986da06f3763393e74681bf53e913a14d801036727d1e37581bb13e913a14da06d76727ce8536
  | 5, 1, 0 => 0x81bb19c9f3a021a06ce4f9d08c3b681b9d9c9f3a119a21036727ce84c681bf19c9f3a14da06ce4f9b0c653681b393e742990da06ce4f9d0a650681b3980743194da06ce4f9d08c30681b393e823a18da06ce4f9d0a63460040dbece4f9d1613036727ce853681bb19cb34f9d1a06ce4f9d08c426
  | 5, 1, 1 => 0x40d9c9f23099400ce5ea7ce853581bf5d8ce4f9d1a06ce4f9d0a630681b393e7429911a06ec6727d2e74681b393e742980da06ce5fa7ce853681b393e7429909a06ce4f9e0e853681b393e7429869800ce4f94c4c08581bcd3e743314da06ce4f9d0c453681b393e74298ada06ce4fa40e8536
  | 5, 1, 2 => 0x81be99c9f3a14da06ce4f9d0a62760000206e74f9d1206ce6027ce846681bb19c9f3a109a06ce4f9d0a60968840d9c9f3614d800ce4f9d05e0858ac0d9c9f3a14da06ce4f9d08c3a681b39669f3a0eda06ce4f9d0a63b681b9d9c9f3a14da06ce4f9d0de5360040d9c9a3a14d606ce4fa3ce8466
  | 5, 1, 3 => 0x81b393e8d3a14da06ec6727ce83b681b396674298eda06ce4f9d0a63a681b393e742988da1f036727ce85360040d9c5313071606ec4f9d0cc53681b39669f479d1a06ce4fa3ce853681b393e74298c9a06ce4f9d0a61260040d9c9f3894d606ce4f9ece853681c019c9f3a14d801036727ca6265
  | 5, 1, 4 => 0x40d929f3a14d400ce4f9d0b408581b393e913a119a06ce5327ce853681b393e843a14da06ce4f9d0c053681b393e74298b1a2d0367270e853681b393e7429805a06ce4f9d0a640681b393e7429865a2d036727ce846681b393e743494da06ce63a7ce853681b393e7429931a06ce6027ce8536
  | 5, 1, 5 => 0x40d9c7417871606ec6727d1e74681b393e7429845a06ce4f9d0a602681c01d8ce4f9d180103763393e26581b393e7429815801036727ce82f5
  | 6, 0, 0 => 0x40d3e742984d606ce4f9d0d85360040dd8ce4f9d1606ce4f9d0c653689c0d9c9f3a14d80103671d0a61c50040d9c9f3a14d401036727ce8465003393e7429821606ce4f9d0a62f681b393e74298dda06ce4f9d0cc53681b393e742984da06ce6327ce853681b393e913a14da2d036727ce8536
  | 6, 0, 1 => 0x81b39809f3a14da06ce4fa3ce85360040d9c9f29899606ce4f9d0a63b681b393e7429909a06fd6727ce853681bb19c9f3a14da06ce4fa5ce853681b393e7429821a06ce59a7ce853681b393e7429899a06f36727ce853681b393e7429871a06ce4f9d0a64668840d9c9f3a14da19036727ce8536
  | 6, 0, 2 => 0x1036727ce82f5
  | 7, 0, 0 => 0x1036727ce8535
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00003c3e0000ff40033330003330003c020000f0400003f
  | 0, 1 => 0x3cccc00c03300300003f003f0fc003038c00201f0004003fff
  | 0, 2 => 0xc030c04c700c0f0300003fffff0ff00fc3fc0000e000f807003d
  | 0, 3 => 0x3e03003ffc3fff1fffffc7c3c1f1f0003c003c001c0f0700c333
  | 0, 4 => 0xfe3fffff8fc02fe30003c03c000e0f00b00f303c03c0cf00f002
  | 0, 5 => 0x3fc3330ff0000300ff00c00cc00e030300700ccfffff0ffffc3f
  | 0, 6 => 0xcc40000000000c00000030ffff33bffcfcd3ff33fcff3fff
  | 0, 7 => 0xc0c8000331000000000f033000c0c8000000000c00000c333
  | 0, 8 => 0xc0300cf00c000c00cccf003332c00ccc7003300c000000003333
  | 0, 9 => 0xc03cccf00f032c03c00300c331c030c0300c030c03c00b00c301
  | 0, 10 => 0xc03cfff00ff33c03cfcf00f33fc03cccf00f332c03ccc700f300
  | 0, 11 => 0xf03fccfc7f3f3f03cfcfc0f333cffccff00ffffc03ffcf00ff3f
  | 0, 12 => 0xf000003c0000000000033d00000f00000000000003f8ff33
  | 0, 13 => 0x1c00f007000001c0cc40700000000ff40003fc0000ff00003f1
  | 0, 14 => 0x1cfffc0703fd01c0ffc0703fd01c0ff00703f101c0f0007033d
  | 0, 15 => 0xc03000300f33300000f000303e3fc3ff4c00fc0f1f0ff43fc3ff
  | 1, 0 => 0xc03cccf00c000c00cf000733ff01c0ff700f33fc0300f300f333
  | 1, 1 => 0xc1fcfff07c3fdc1fcccf07c000c03cfff0733fdc03cfcf00c3c0
  | 1, 2 => 0xe00000003c3e000f0f0003c3c000f0c8003c00000f000000000
  | 1, 3 => 0xe0f0f8383c3c0e0f0c8383c000e0c0f838003c0e00000383032
  | 1, 4 => 0xe0f0f8ff3cfe300f303f8fc3e0fff0fc383fff0e0f0f8383c3f
  | 1, 5 => 0xce0fcfb00ff3fc03fccf00fc00c03cccf00c000c00fc00383f3f
  | 1, 6 => 0xff00003fc0000f0000003c0ce3fcff38fc3ece3cccf38c000
  | 1, 7 => 0xfcf0f83f03fd0fc0000383ffe0e0f0f8073ffd01c0ff4003ff3
  | 1, 8 => 0xf00cc03c00000cffffff3fc000c03ffcf00ffc0c00ff003f3fff
  | 1, 9 => 0xf00ff07c03fc0f00ff03c03f00f00f003c033c0f000f03c00000
  | 1, 10 => 0xfe3ff0bc0ffc3f03ff0bc7ffc1f03ff07c0ffc0f00ffffc03fc2
  | 1, 11 => 0xf030003c03ff3f00ff03c03ff2f00ff03c03ff1f00ff03ff3fcc
  | 1, 12 => 0xf03ff03c0ff33f03f0cbc0fc00f03cfcfc0c3f1f030f03c0f333
  | 1, 13 => 0xf00fff3c03fc0f03ffffc0fff3f03ffcbc0fff1f03ff0bc0ffc1
  | 1, 14 => 0xf1f0003c0fffff03ff03c0c000f1cfff7c73fc0f1c0ff7c70000
  | 1, 15 => 0xfe3fffbf8c000fe0fffbf83fc0fe0f0fbf80000f1fffffc7fffd
  | 2, 0 => 0xffff00bffc3c1fff0003ffc03ffff0003ff3fffffc0003f8ffff
  | 2, 1 => 0xfff0f03ffc03cfff0003fff333fffcc03fff032fff0cc7ffcccc
  | 2, 2 => 0xfffffcfffffc0fffffffffff3fffff0fbfffc00fffcfffffc3fd
  | 2, 3 => 0xffffffbfffffd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5550001554000555000111000011100000000000000000000
  | 0, 1 => 0x2744cc09c023027008c12000804800200880020050004001554
  | 0, 2 => 0x405080444008000000001bd57f06f00ac1bc02b06a00a8134029
  | 0, 3 => 0x28020015fc2ab5155f554542815150a054402805150a0509c223
  | 0, 4 => 0xaa2f55aa8a802aa2a00aa02800aa2a00b09e203827808e08a002
  | 0, 5 => 0x3d83330f608883907750e40cc42c831305604ccfb7aa0ebbe82b
  | 0, 6 => 0x4054cc50142214004c40001130bfab339f74ecd3ff33bcf61ddc
  | 0, 7 => 0xc27cccf09f333c27888e09f133822c4ca08a022800c44109d333
  | 0, 8 => 0xc27888f09e223c27cccf08b332c05ccc7003310c00880309f333
  | 0, 9 => 0xc27cccf09f333c27cccf09f333c27cccf09f333c27888f09e223
  | 0, 10 => 0xc27dddf09f333c27cccf09f333c27cccf09f333c27cccf09f333
  | 0, 11 => 0xea7eccf4df3b3d37cecf09f333c6fccef09f777c27dddf09f777
  | 0, 12 => 0x5155fd54417d45100a0113577d04855f01200280005553a9fb33
  | 0, 13 => 0x55d5ff55757fd55d4ee55742a955d5ff55757fd5585ff14557f5
  | 0, 14 => 0x55d5ff55757fd55d5ff55757fd55d5ff55757fd55d5ff55757fd
  | 0, 15 => 0xc6f88af09f777c6fddfe1ab57e7dd7ff5e41fd455d5ff55fd7ff
  | 1, 0 => 0xd37cecf4de2a3d10df535ff7ffd7fdfff1bf77fc6fddff1bf33b
  | 1, 1 => 0xd7fdfff5ff7ffd7fceef5fe2abd7fdfff5777fdd37dfdf4df7f7
  | 1, 2 => 0xaeaa0aababd7eaeaf5fab23d7caa2f5daa8bd76a80f552a02800
  | 1, 3 => 0xaeaf5fababd7eaeaf5fababd7eaeaf5fababd7eaeaf5fabab93a
  | 1, 4 => 0xeeffdfefebdfeb90f752babd7eaeff5febabd7eaeaf5fababd7e
  | 1, 5 => 0xeeafdfbbbff7fea7fddfa9ff77ea7eccfa9ea23e80fd53bbff7f
  | 1, 6 => 0xfb7ffdfe43fd4f90ff53e43fd4eeffdffbbff7feefecefbbea2b
  | 1, 7 => 0xffffffffffffffffaaaffebffeffafffbf77ffdfddfff7edfff7
  | 1, 8 => 0xf90ee43e42a80fffffffffeaabfb7ffdfedfff7f90ff53ffffff
  | 1, 9 => 0xf90ff53e43fd4f90ff53e43fd4f90ff53e43fd4f90ff53e43fd4
  | 1, 10 => 0xfb2ff5bedffd7fb2ff5be57fd5f95ff57e43fd4f90ff53e43fd4
  | 1, 11 => 0xfb7aa8fedfff7fb7ffdfecbff6fb2ffdbe57ff5f95ffd7f63fdc
  | 1, 12 => 0xfb7ffdfedfff7fb7ffdfedfff7fb7ffdfedfff7fb7ffdfedfbb3
  | 1, 13 => 0xfd8fff3f63ffcfb7ffdfedfff7fb7ffdfedfff7fb7ffdfedfff7
  | 1, 14 => 0xfffaaaffffffffffffffffeaabfddfff7f77ffdfddfff7f76aa9
  | 1, 15 => 0xfffffffffeaabffafffbfebffeffafffbfeaaaafffffffffffff
  | 2, 0 => 0xfffaaafffeaabfffaaafffeaabfffaaaffffffffffaaafffffff
  | 2, 1 => 0xfffffffffffffffffffffffbbbfffeeeffffbbbfffeeefffeeef
  | 2, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 3 => 0xfffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 282 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 282 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 282 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 282 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_21_L8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_21_L8 goalM u ys) : RunD dom_x01_21_L8 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_21_L8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 20 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 20 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 20 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_64 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_96 : ∀ i, 96 ≤ i → i < 104 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 96 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 104 → Z 3 i = true := (range_split (range_split z3_0 z3_32) (range_split z3_64 z3_96))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_96 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_128 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_160 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_192 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_224 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_256 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_288 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_320 : ∀ i, 320 ≤ i → i < 341 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 320 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 341 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_32) (range_split z4_64 (range_split z4_96 z4_128))) (range_split (range_split z4_160 (range_split z4_192 z4_224)) (range_split z4_256 (range_split z4_288 z4_320))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_320 : ∀ i, 320 ≤ i → i < 344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 320 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 344 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_32) (range_split z5_64 (range_split z5_96 z5_128))) (range_split (range_split z5_160 (range_split z5_192 z5_224)) (range_split z5_256 (range_split z5_288 z5_320))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_x01_21_L8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 7 → RunD dom_x01_21_L8 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_21_L8 roots_x01_21_L8 goal_x01_21_L8 8 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_21_L8

theorem low_x01_21_L8 : Lower dom_x01_21_L8 roots_x01_21_L8 goal_x01_21_L8 8 := S_x01_21_L8.noCircuit

def dom_x01_31_L7 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal_x01_31_L7 : Nat := goal_all
def roots_x01_31_L7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_31_L7
def pairsG : List (Nat × Nat) := [(15, 79), (29, 61), (29, 93), (31, 63), (31, 95), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (57, 61), (57, 121), (59, 63), (59, 123), (73, 105), (75, 79), (75, 107), (77, 79), (77, 93), (77, 109), (89, 93), (89, 121), (91, 95), (91, 123)]
def r1sG : List Nat := [15, 29, 29, 31, 31, 41, 43, 45, 45, 47, 47, 57, 57, 59, 59, 73, 75, 75, 77, 77, 77, 89, 89, 91, 91]
def r2sG : List Nat := [79, 61, 93, 63, 95, 105, 107, 61, 109, 63, 111, 61, 121, 63, 123, 105, 79, 107, 79, 93, 109, 93, 121, 95, 123]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_31_L7.map (· &&& dom_x01_31_L7)
def goalM : Nat := goal_x01_31_L7 &&& dom_x01_31_L7
def NN : Nat → Nat
  | 2 => 6
  | 3 => 34
  | 4 => 70
  | 5 => 36
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfcc1b958e3b4258ebe32fde3b53fb01c9dde94836a97021c
  | 3, 0 => 0xfdcfe3a0f2724e1df0966fbede6381e6d0107f65c994c70cc2dd4987beec4369bbc1f51dba5722db9fb6c3b8996ae75d8ab5e40e7b36bae2729b56ce6a97021c67792b2b5fadacdb5dbd8f845bb4e6095834ba7c4f3856df4b9801f544fd3b2c44068baf3cf9c68b2cb3f49224cb4af01e6538f9146ff26c129ca1b4126317eb07a96c7802703daf
  | 4, 0 => 0xf0966fbee743b7fee45e5216e1b453abe087707dd75f8170d537c481d36b1d0ed33e923cd27a9305ccd42dfcc6241cf4c4927533c48d3025c28caf33bb6a8626ba97e998b591ac14b001d4c99f82a80b98e4c58d989a4549906b54998da8da1a84f55afd8433e8648040b6097bc8b4fb722b3460690540b3644bbabf61e9ec496172ea515dbd8f845c938f625705578f52abe8eb4edb73714a00ed093f92de893c85f2853440215530dddb3a306a1d902f671c24298f5ae328165ae424d344f1235e2f0e21ece4c21fda81fa1c1835121a0b5a91184b260b13aacbfc0e58092a0da122570c215f9a084d482907dbbebe05b6570603e586b002703daf01ca0abc
  | 4, 1 => 0xfacff9e0f7c4437af7163129f646b9e9f56537c7f33b58e3
  | 5, 0 => 0xfed81d66e98e52a2e2ade9b1e087707dd9cf3888d3abcb5fd1a5546ac4927533c2402c3ebb6a8626b55d9067b10fff11b1011221aa61ce7da933c9f6a38aab39a0f7f10c9b82ca837f19e1c47966896865a79daf587cf0825785d0b152f6df2948a3b49e465b0346431932943656e1b12bd083291dcb2d18184b260b16a396d813eea7c50ed1313a0c215f9a03e586b0
  | 6, 0 => 0xc4927533
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000800080000000000000000000220022002200220022002200220022000a000a000a000a000a000a000a000a000000aa000000aa000000aa000000aa000000880000008800000088000000880000000000aa00aa0000000000aa00aa00000000008800880000000000880088000000000000000000aa00aa00aa00aa00
  | 0, 1 => 0x8800880088008800880000008800000088008800880088008000800080008000880088008800880000000000000000008800880080008000880088008000800088008800000000008800880000000000880080008800800088008000880080008800000088000000880000008800000080008000800080008000800080008000
  | 0, 2 => 0xa0008000a0008000a0008000a0008000a0008000a0008000a0000000a0000000a0000000a0008000a0000000a0008000a0000000a0000000a0000000a00000008a008a008a008a008a008a008a008a008800880088008800aa00aa00aa00aa008800880088008800880088008800880088008800880088008800880000000000
  | 0, 3 => 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a00000000000a000a000a000a000a0000000a0000000a000a000a000a0000000000000000000a000a000a0008000a000a000a0008000a000a000a0008000a0000000a0000000a000a00080008000a000a00080008000a000a00000000000a000a00000000000
  | 0, 4 => 0xaa000000aa0000000000000000000000aa000000a0000000aa000000a0000000aa00000000000000aa00000000000000a800a800a800a800a800a800a800a800a800a80088008800a800a80088008800a8008800a8008800a8008800a8008800a8008800a8008800a0000000a0000000a8000000a8000000a8000000a8000000
  | 0, 5 => 0xaa00880088008800aa00880088008800aa008000aa008000aa008000aa008000aa008000aa008000aa000000aa000000aa000a00aa000a00aa000a00aa000a00aa000000aa008800aa000000aa008800aa000000aa000000aa000000aa000000aa000000aa000000aa00000000000000aa000000aa000000a0000000a0000000
  | 0, 6 => 0xaa00aa0000000000aa00000000000000aa00aa0000000000a000a00000000000aa00aa00000000000000000000000000aa00a000aa00a000aa00a000aa00a000aa008800aa008800aa008800aa008800aa008800aa008800aa000000aa000000aa008800aa0088008800880088008800aa008800aa0088000000000000000000
  | 0, 7 => 0xaa00aa00a000a0000000000000000000aa00aa0088008800aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa00880088008800880088008800aa00aa00880088000000000000000000aa00aa0080008000aa00aa0080008000aa00aa0080008000aa00aa0000000000aa00aa0000000000aa00aa0000000000
  | 0, 8 => 0xaa00aa00aa00aa000000000000000000aa00aa00aa008800aa00aa00aa008800aa00aa00aa008800aa000000aa000000aa00aa00aa0088000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa00aa000000aa000000aa000000aa00aa00a000a000aa00aa00a000a000aa00aa00a000a000a000a000a000a000
  | 0, 9 => 0xaa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa00a000a000a000a000aa00aa00aa00aa008800880088008800
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x23b72e71dc1538ee0d1b7607ce3b92871dc163
  | 3, 0, 0 => 0x8ee0a0848ee1516494e181f48ee0b0d48ee129748ee151b48ee551f46aa8f1148ee0f9648ee191648ee0b9447ee0a1148edd99f47ea8c1148ee0b1148ee15174
  | 3, 0, 1 => 0x8ee191f48ee199d48ee169f46ca8e1148ee0a0748f15c1f48ee0a0c488e151f4951dc1748ee171448ee9c1448ee159f48ee10084011dc1638ee0c9448ee109f4
  | 3, 0, 2 => 0x8ee0b8948ee0a0a4
  | 4, 0, 0 => 0x8ef951f16b1dc2a3e3d63b83e5042c782e0a1158f0551822b1dc33547d63b8667c4ac784e0f9158ee151f32b1dc2a3e3563b8548cfac77098f9158ef1c2a3eb1dc2a3e21404770a8ba4b6aa8f915
  | 4, 0, 1 => 0x8ee19a53ea023b8282123c070a88ac770a920858ee151f24b1dc2a282163b854788ac770b951f58ee0e1422b1dc333e5163ba70a8fac770a0f9158eedc2a3eb1dc2a3e4163b83e506ac76ca8f915
  | 4, 0, 2 => 0x7ee151f22b2a3b8667d63b7547c8ac770a8b9158ee151f02b1dc2a3e2965384e7c8ac770c8f9158ee18aa3eb1e338547d63b8447ca2c770a8e9158ee182a3eb1dc2a3e1d63b85488fac770a8f8c5
  | 4, 0, 3 => 0x11dc323e91dc293e4563b8547c9ac770c951f58ee0f9422b1df383e5163b8647c6ac870a8f8d58ee1a1422b1e1a53e4563b8547c72c770a8f8358ee151f22b1dc2a3e5d64b854708ac77ce151f5
  | 4, 0, 4 => 0x23b8284442c77ae151f58ee161f22b1dc2f547d63b8407c8ac770cd5175
  | 5, 0, 0 => 0x8ee151f2215a3be70a8f916011dc1f2211654770a8f9168ee151f2211a3c370a8f916911dc2a3e45a3b8547c88068ee1aaa3e45a4c770a8f916011dc33547d4047547c8825011dc2a3e1965c770a8f916011dc2a3e35404770a8f885
  | 5, 0, 1 => 0x8ee15243e45a3b8547c88268ee151f2845804770a8f9158f05c2a3e4580477ce151f58ee19aa3e45a3b8547c88968ee151f2219a3b8549cf9168ee151f2235804770a888558ee151f2221a3b8547cc11600e151f220163b868a8f916
  | 5, 0, 2 => 0x8ee15253e45a3b8547c88b68ee151f38458047707ca115
  | 6, 0, 0 => 0x4770a8f915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f2669bc7f0c01f87e1018320ffe007f060032007fff
  | 0, 1 => 0xc1b00c60c1867060000006659003320601986700c030000619
  | 0, 2 => 0x30f800007800003e00001ef1ff3ce0dffff06ccb3836640
  | 0, 3 => 0xe03cf8701e0038003c1c00000003cf8000078000f32000780
  | 0, 4 => 0xf00000001e07800f0019f67dfc1b3ece0d997f06003d80601e
  | 0, 5 => 0xc1bf2cf81f87fc0f03de3f87ef1bc0ff81e07bc0f001e0001e
  | 0, 6 => 0x3c000001e00000001fc7f9ff1bf2ff8de07bc6ccb3e30000
  | 0, 7 => 0xe000060dffe706ffc1836659c18000001ffe400ffc0007fe0
  | 0, 8 => 0xffc00078dffffc6f03de30000f03fff781e07838fffe1c079f
  | 0, 9 => 0xfffff07ffe07bff0f3fffe659
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4282089e2669a85a0c0178561038220ab400550a0022002a8a
  | 0, 1 => 0xc3b32ce1d99670e88a3876659813324615986700c430852619
  | 0, 2 => 0x56974fab4ba7d5a553ea82a9ee3fb3ce1dbb6f0eccb3876659
  | 0, 3 => 0x5e97cfaf4be7d7a5f3ebd05155e97cfaf4be7d2a5f36102f8a
  | 0, 4 => 0xf4280a7a1ea7a80f515bf6fdfcbb7edebdbb7f5eddbfa86a9e
  | 0, 5 => 0xe3bf6dfb5fa7fdafd3feafafef6bd4ffa1ea7bd0f53de87a9e
  | 0, 6 => 0xa97ff554bffaaa5aac1fd7f9ff7bf6ffbdfb7fdeecbbef5455
  | 0, 7 => 0xffeabaf5fffefaffff7d7f779ebeab8f5fffefaffff752ffea
  | 0, 8 => 0xffeabafffffffffffffffd575fd7fff7ebfffbffffffffffff
  | 0, 9 => 0xffffffffffffffffffffff77d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_31_L7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_31_L7 goalM u ys) : RunD dom_x01_31_L7 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_31_L7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 34 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 32 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 34 → Z 3 i = true := (range_split z3_0 z3_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split z4_0 (range_split z4_32 z4_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_x01_31_L7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 6 → RunD dom_x01_31_L7 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_31_L7 roots_x01_31_L7 goal_x01_31_L7 7 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_31_L7

theorem low_x01_31_L7 : Lower dom_x01_31_L7 roots_x01_31_L7 goal_x01_31_L7 7 := S_x01_31_L7.noCircuit

def dom_x01_41_L7 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_x01_41_L7 : Nat := goal_all
def roots_x01_41_L7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_x01_41_L7
def pairsG : List (Nat × Nat) := [(23, 87), (29, 61), (29, 93), (31, 63), (31, 95), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (81, 113), (83, 87), (83, 115), (85, 87), (85, 93), (85, 117), (89, 93), (89, 121), (91, 95), (91, 123)]
def r1sG : List Nat := [23, 29, 29, 31, 31, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 81, 83, 83, 85, 85, 85, 89, 89, 91, 91]
def r2sG : List Nat := [87, 61, 93, 63, 95, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 113, 87, 115, 87, 93, 117, 93, 121, 95, 123]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_41_L7.map (· &&& dom_x01_41_L7)
def goalM : Nat := goal_x01_41_L7 &&& dom_x01_41_L7
def NN : Nat → Nat
  | 2 => 6
  | 3 => 34
  | 4 => 70
  | 5 => 36
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcdac6e11bf8f79ac8ba489e4713041285071e4fb21acf358
  | 3, 0 => 0xec9e92b3e98d2824e82c1034d75e0274d2c910edcfff5c52c6911a17c68ba9d0c235cd47b45a19beb1b352cda5e898a0a2ce71d49e5c93da8ed7039f8ba489e48b71ec2880377a7f7f99e21e7cc26dd17c215ed67214b25d70c08c1265a600c4568a426254bf4353538fcbc3387337c834e68a992aba9894297515a11c7e3c7e17dde26f11161e11
  | 4, 0 => 0xe63d01c1e338f393e2fb27dce2b5ee53e127f1e9dfd2dca9df4a5215de39d428d9fdd8cbd0a5776fce353abac4dabd42c3532bc4c2949194b6661e01b5e25b6ab48aad85b3a3f059b246d679b1b352cda5a8ab07a2d136ba9cc30ba79106d6ff8ed968cc8d53fc988752a35e857644db84c260137c215ed67add75a17615e36a757c6704720d80f47016b7106ebe98396d3f42c36cbbf5d86b06e51568cd64c965ffae5764f121aa63aefcb160d7b30557655c6a55102e044a0ab30d48fc266048e31a6e48673a433bd21e453b3503862fb5f11d2d250b4c2cee1f24284dc5151fd783271c7e3c7e12cc850a115fe523107394b8087f4cc6083cfdbb05a4f717
  | 4, 1 => 0xfef02326f69db7bbf6741d79f6502716f35700cfec9a72b9
  | 5, 0 => 0xfae461fff1736b69ef98626eee97649ee2fb27dcd6f08016d0a5776fcc629a25c49acfa9be11af9ebbb53049b8806641b73720edb40bdcceb3bcd464a644c8008b4108ff84505b407082553b6f3e941f68cd64c965ffae575cc2bd03571d92445059e9134a0ab30d36883ceb2fda0c572cee1f2424971bb920e3775e19b0036715240e8f0ebd7d1b0acde75402b2d555
  | 6, 0 => 0x4a0ab30d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800000808000000000000000000000222200002222000022220000222200000a0a00000a0a00000a0a00000a0a000000aa000000aa000000aa000000aa00000088000000880000008800000088000000000000aaaa000000000000aaaa0000000000008888000000000000888800000000000000000000aaaa0000aaaa0000
  | 0, 1 => 0x8888000088880000880000008800000088880000888800008080000080800000888800008888000000000000000000008888000080800000888800008080000088880000000000008888000000000000888000008880000088800000888000008800000088000000880000008800000080800000808000008080000080800000
  | 0, 2 => 0xa0800000a0800000a0800000a0800000a0800000a0800000a0000000a0000000a0000000a0800000a0000000a0800000a0000000a0000000a0000000a00000008a8a00008a8a00008a8a00008a8a00008888000088880000aaaa0000aaaa00008888000088880000888800008888000088880000888800008888000000000000
  | 0, 3 => 0xa0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a0000000000000a0a00000a0a00000a0000000a0000000a0a00000a0a000000000000000000000a0a00000a0800000a0a00000a0800000a0a00000a0800000a0000000a0000000a0a0000080800000a0a0000080800000a0a0000000000000a0a0000000000000
  | 0, 4 => 0xaa000000aa0000000000000000000000aa000000a0000000aa000000a0000000aa00000000000000aa00000000000000a8a80000a8a80000a8a80000a8a80000a8a8000088880000a8a8000088880000a8880000a8880000a8880000a8880000a8880000a8880000a0000000a0000000a8000000a8000000a8000000a8000000
  | 0, 5 => 0xaa88000088880000aa88000088880000aa800000aa800000aa800000aa800000aa800000aa800000aa000000aa000000aa0a0000aa0a0000aa0a0000aa0a0000aa000000aa880000aa000000aa880000aa000000aa000000aa000000aa000000aa000000aa000000aa00000000000000aa000000aa000000a0000000a0000000
  | 0, 6 => 0xaaaa000000000000aa00000000000000aaaa000000000000a0a0000000000000aaaa0000000000000000000000000000aaa00000aaa00000aaa00000aaa00000aa880000aa880000aa880000aa880000aa880000aa880000aa000000aa000000aa880000aa8800008888000088880000aa880000aa8800000000000000000000
  | 0, 7 => 0xaaaa0000a0a000000000000000000000aaaa000088880000aaaa000088880000aaaa000088880000aaaa000000000000aaaa0000888800008888000088880000aaaa0000888800000000000000000000aaaa000080800000aaaa000080800000aaaa000080800000aaaa000000000000aaaa000000000000aaaa000000000000
  | 0, 8 => 0xaaaa0000aaaa00000000000000000000aaaa0000aa880000aaaa0000aa880000aaaa0000aa880000aa000000aa000000aaaa0000aa8800000000000000000000aaaa0000aa000000aaaa0000aa000000aaaa0000aa000000aa000000aa000000aaaa0000a0a00000aaaa0000a0a00000aaaa0000a0a00000a0a00000a0a00000
  | 0, 9 => 0xaaaa0000aaaa0000aaaa000000000000aaaa0000aaaa0000aa000000aa000000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa00008888000088880000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x23b92871db9738ee0b1c77068e3b82a6dd81f3
  | 3, 0, 0 => 0x8ee0b1148ee151648ee191f48ee0a0c48ee151b48ee129748ee9c14488e151f48ee169f48ee0b94494e181f48ee159f47ee0a1148ee151748ee0b8946ca8e114
  | 3, 0, 1 => 0x8f15c1f48ee0c944951dc1748edd99f48ee100848ee0f9648ee0a0748ee199d48ee0a0848ee171448ee191648ee0b0d47ea8c114011dc1638ee109f46aa8f114
  | 3, 0, 2 => 0x8ee551f48ee0a0a4
  | 4, 0, 0 => 0x8ee199f28afdc2a3e4563b854788ac770a8f9358f09c1f22b1dc2a467d63b866a8fac770ccf8958ee151f06a023b8545d2438547c6ac770a8f8158ee151722b1dc2a3e2963c070a88ac782e0a115
  | 4, 0, 1 => 0x8ee9c2a3eb1ddb8547d63b8647c8ac770a8f9058ee192a3eb1dc293e4563c154608ac770a8f8d58ee0f9422b1dc223e5163bc70a8fac770a920858ee151f2eb1dc2a3e3d63b8547c8ac770a911f5
  | 4, 0, 2 => 0x8ee151f1cb2daaa3e4563b862a8fa808ee0a0848ee0a1110b1dc2a282163b868508ac770a8f8c58ee191f1ab1dc263e4563b838508ac770c151f58ee0f941aa023b8647d23b8407c8ac770cd29f5
  | 4, 0, 3 => 0x8ef951f16b2a3b8667d63be70a8fac770a8f9258ee151f0eb1dc2c3e4565384e7c8ac76ea8f9158f0d29f22b1dc2a3e2164b854708ac770b951f58ef5c2a3eb1dc2a3a4563b85ea8fac770a0f915
  | 4, 0, 4 => 0x23be707ca2c76ca8f9158f19c2a3eb1dc2a3e6563b866a8bac7707ca085
  | 5, 0, 0 => 0x11dc2a3e354047707ca1158ee151f2235a3b8547ca116011dc2a2215404770a8f9158ee151f2225a3b8549cf916011dc33547d63c170a8f9168ee19aa3e458047707c88458ee15243e45804770a8f8658ee151f2211a3b8547c8866
  | 5, 0, 1 => 0x11df38547d63be70a8f916011dc2a3e214047547c88258ee151f2221a3b8547c88068ee1a2a3e45a3b86aa8f91600e151f220163c370a8f916931dc2a3e45a3b8547ce1168ee151f2215a3b85494f9168ee151f222da5c770a8f916
  | 5, 0, 2 => 0x911dc2a3e45a54770a8f9168ee151f2209a3b8547cc116
  | 6, 0, 0 => 0x4770a8f915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f2669bc7f0c01f87e1018320ffe007f060032007fff
  | 0, 1 => 0xc1b00c60c1867060000006659003320601986700c030000619
  | 0, 2 => 0x30f800007800003e00001ef1ff3ce0dffff06ccb3836640
  | 0, 3 => 0xe03cf8701e0038003c1c00000003cf8000078000f32000780
  | 0, 4 => 0xf00000001e07800f0019f67dfc1b3ece0d997f06003d80601e
  | 0, 5 => 0xc1bf2cf81f87fc0f03de3f87ef1bc0ff81e07bc0f001e0001e
  | 0, 6 => 0x3c000001e00000001fc7f9ff1bf2ff8de07bc6ccb3e30000
  | 0, 7 => 0xe000060dffe706ffc1836659c18000001ffe400ffc0007fe0
  | 0, 8 => 0xffc00078dffffc6f03de30000f03fff781e07838fffe1c079f
  | 0, 9 => 0xfffff07ffe07bff0f3fffe659
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4282089e2669a85a0c0178561038220ab400550a0022002a8a
  | 0, 1 => 0xc3b32ce1d99670e88a3876659813324615986700c430852619
  | 0, 2 => 0x56974fab4ba7d5a553ea82a9ee3fb3ce1dbb6f0eccb3876659
  | 0, 3 => 0x5e97cfaf4be7d7a5f3ebd05155e97cfaf4be7d2a5f36102f8a
  | 0, 4 => 0xf4280a7a1ea7a80f515bf6fdfcbb7edebdbb7f5eddbfa86a9e
  | 0, 5 => 0xe3bf6dfb5fa7fdafd3feafafef6bd4ffa1ea7bd0f53de87a9e
  | 0, 6 => 0xa97ff554bffaaa5aac1fd7f9ff7bf6ffbdfb7fdeecbbef5455
  | 0, 7 => 0xffeabaf5fffefaffff7d7f779ebeab8f5fffefaffff752ffea
  | 0, 8 => 0xffeabafffffffffffffffd575fd7fff7ebfffbffffffffffff
  | 0, 9 => 0xffffffffffffffffffffff77d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_41_L7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_41_L7 goalM u ys) : RunD dom_x01_41_L7 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_41_L7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_32 : ∀ i, 32 ≤ i → i < 34 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 32 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 34 → Z 3 i = true := (range_split z3_0 z3_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split z4_0 (range_split z4_32 z4_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_x01_41_L7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 6 → RunD dom_x01_41_L7 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_41_L7 roots_x01_41_L7 goal_x01_41_L7 7 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_41_L7

theorem low_x01_41_L7 : Lower dom_x01_41_L7 roots_x01_41_L7 goal_x01_41_L7 7 := S_x01_41_L7.noCircuit

def dom_x01_50_L6 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal_x01_50_L6 : Nat := goal_all
def roots_x01_50_L6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_x01_50_L6
def pairsG : List (Nat × Nat) := [(15, 79), (23, 87), (29, 93), (31, 95), (71, 79), (71, 87), (75, 79), (77, 79), (77, 93), (83, 87), (85, 87), (85, 93), (89, 93), (91, 95)]
def r1sG : List Nat := [15, 23, 29, 31, 71, 71, 75, 77, 77, 83, 85, 85, 89, 91]
def r2sG : List Nat := [79, 87, 93, 95, 79, 87, 79, 79, 93, 87, 87, 93, 93, 95]
def mpG : Nat := 0x3fff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_50_L6.map (· &&& dom_x01_50_L6)
def goalM : Nat := goal_x01_50_L6 &&& dom_x01_50_L6
def NN : Nat → Nat
  | 2 => 3
  | 3 => 16
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x64906d092b58310f209cf3b7
  | 3, 0 => 0xf0767a21afad6f82a4f2322a8811f83c6bb9f6306a901bda68e96554686ccb915e4854545dcbba913ea327a92e9a726e1c3eae60124554a10ccb97ee02d23e2f
  | 4, 0 => 0xdc0a183dd210be7ebfb4fa70b041e3fe6a901bda35fe37ce35819e0b17ffc1a916590b230bb7fa23
  | 5, 0 => 0x17ffc1a9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a00000a0a000000000000000000000a000a00000000000a000a000a000a0000000000000000000888888880000000088888888888888880000000000000000808080800000000080808080808080800000000000000000
  | 0, 1 => 0xaaaaaaaa0000000000000000aaaa000000000000aaaa0000aaaa00000000000000000000aa00aa0000000000aa00aa00aa00aa000000000000000000a0a0a0a000000000a0a0a0a0a0a0a0a00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xd4036433b603
  | 3, 0, 0 => 0xcb924d8434db804db814b8634db834d8534ed514b8734eb714e7534da834da924db824ca934cb834
  | 4, 0, 0 => 0xeda935edb835edb925ecb9350db834db9835edb915edb935ed9535eb9735
  | 5, 0, 0 => 0xedb935
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038c00063418089ee27000ec030
  | 0, 1 => 0x3ff0f83be00c7371c036fcdb0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcbbf2ee7779dd9bee6fb9bee6fb
  | 0, 1 => 0x3ffffcbbf2ee7779ddfffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_50_L6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_50_L6 goalM u ys) : RunD dom_x01_50_L6 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_50_L6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_x01_50_L6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 5 → RunD dom_x01_50_L6 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_50_L6 roots_x01_50_L6 goal_x01_50_L6 6 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_50_L6

theorem low_x01_50_L6 : Lower dom_x01_50_L6 roots_x01_50_L6 goal_x01_50_L6 6 := S_x01_50_L6.noCircuit

def dom_x01_61_L6 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_x01_61_L6 : Nat := goal_all
def roots_x01_61_L6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_x01_61_L6
def pairsG : List (Nat × Nat) := [(71, 79), (71, 87), (73, 105), (75, 79), (75, 107), (77, 79), (77, 93), (77, 109), (81, 113), (83, 87), (83, 115), (85, 87), (85, 93), (85, 117), (89, 93), (89, 121), (91, 95), (91, 123), (97, 105), (97, 113), (99, 107), (99, 115), (101, 109), (101, 117), (103, 111), (103, 119)]
def r1sG : List Nat := [71, 71, 73, 75, 75, 77, 77, 77, 81, 83, 83, 85, 85, 85, 89, 89, 91, 91, 97, 97, 99, 99, 101, 101, 103, 103]
def r2sG : List Nat := [79, 87, 105, 79, 107, 79, 93, 109, 113, 87, 115, 87, 93, 117, 93, 121, 95, 123, 105, 113, 107, 115, 109, 117, 111, 119]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x01_61_L6.map (· &&& dom_x01_61_L6)
def goalM : Nat := goal_x01_61_L6 &&& dom_x01_61_L6
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0e43ff987e07485
  | 4, 0 => 0xe9372a3a3ed6af8a2e9225d718286e9e
  | 5, 0 => 0xe9372a3a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa888888880000000000000000aaaaaaaa808080800000000000000000aaaaaaaa000000000000000000000000aaaa0000aaaa00000000000000000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a000000000000000008888888888888888000000000000000080808080808080800000000000000000
  | 0, 1 => 0xaaaaaaaaa0a0a0a00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6432487434
  | 4, 0, 0 => 0x543215543205754325854315
  | 5, 0, 0 => 0x543215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc186ffc0003ff0000003ff0000f03f3c038e3ccc186f000003
  | 0, 1 => 0x3fc38e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffebeffffafbfffa9652abff4255f43f7c17aebccc38ef010a2b
  | 0, 1 => 0x3ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x01_61_L6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_x01_61_L6 goalM u ys) : RunD dom_x01_61_L6 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_x01_61_L6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_x01_61_L6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 5 → RunD dom_x01_61_L6 goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_x01_61_L6 roots_x01_61_L6 goal_x01_61_L6 6 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_x01_61_L6

theorem low_x01_61_L6 : Lower dom_x01_61_L6 roots_x01_61_L6 goal_x01_61_L6 6 := S_x01_61_L6.noCircuit

def dom_leaf : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_leaf : Nat := goal_all
def roots_leaf : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_leaf
def pairsG : List (Nat × Nat) := [(15, 79), (23, 87), (29, 61), (29, 93), (31, 63), (31, 95), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (71, 79), (71, 87), (73, 105), (75, 79), (75, 107), (77, 79), (77, 93), (77, 109), (81, 113), (83, 87), (83, 115), (85, 87), (85, 93), (85, 117), (89, 93), (89, 121), (91, 95), (91, 123), (97, 105), (97, 113), (99, 107), (99, 115), (101, 109), (101, 117), (103, 111), (103, 119)]
def r1sG : List Nat := [15, 23, 29, 29, 31, 31, 41, 43, 45, 45, 47, 47, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 71, 71, 73, 75, 75, 77, 77, 77, 81, 83, 83, 85, 85, 85, 89, 89, 91, 91, 97, 97, 99, 99, 101, 101, 103, 103]
def r2sG : List Nat := [79, 87, 61, 93, 63, 95, 105, 107, 61, 109, 63, 111, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 79, 87, 105, 79, 107, 79, 93, 109, 113, 87, 115, 87, 93, 117, 93, 121, 95, 123, 105, 113, 107, 115, 109, 117, 111, 119]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_leaf.map (· &&& dom_leaf)
def goalM : Nat := goal_leaf &&& dom_leaf
def NN : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 29
  | 5 => 41
  | 6 => 78
  | 7 => 83
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x79ad977c18fe8b38
  | 3, 0 => 0xe6fc38bfdf0cc0dec1d172e1addeed45864d2c7b7f6bde216e50dd775a344fe5507e798c35a19a6428295512
  | 4, 0 => 0xfdac2548efaf7331ef95f518ecd22c3eecba7f64df61844bd4d29409ca3e4779ca2ccdb1c64f3e02af6168518dec132e8bf954bd8835ca1c7ac5a6f15df31ce44c5b6221432a63ad427f449e3c3bc6613c1319ac36bb2116277a6e3e15315de2115424d80b8d6c530a8f9de901cc360d008ed346
  | 5, 0 => 0xf2b73e65f266a7a6ebd9cdf2eb413a8be294daa2e24b3b86d6dc3d7dd0f7c67ec69d08ecb4224068acbece5fa997b696a92ae410a77f1d78a34609b79f2133519ae23cc3893ef8d7837497fa80055d9b7ea2b13e79641e0b6c41c92566fc262f6419783161d6e0fb5e9b40585c47318958e07bbf5823d6a64839eace43be613042d7c31936cf23ee359f20dd23929a851c892b381131b26c0b052e46082db9f903c88db0
  | 6, 0 => 0xc5c75c36c3c1aa3cc374de3cbaa351ccba102088b7c1e24cb51d131ab338cfecb128812ca9d01880a40e1236a34036e3a1a7b2f4a0c39b71a02c0c659f66fb499caf0af59720278e8be87e68871ed5b58491cc5a819d44797fcebaae7b7bfe5679ced95a791a6d5a710c57246efee2396dd1f5ec65ad471b62dffb8462b1f33960fc38fc5f75a79e5b20f8f1554da12c54188d4454051bf452e237c04fe1a4144ab9d234470b463345e1e5b14322573c41c0c588399047fb386a34b22f3f35a22ee535452b38f5c929847109258ef6711ae5e1351887fc42170fd60c1532ec151462567a140b52841272f9f60f3325430aa1497c08a37bb9065f0a9002dc9eb7
  | 6, 1 => 0xff8492bdf790f282f4643937f1818b39f0377930eacf0e8cdd8f6651d8d1af43d7d1977bd5448e20ce6a4de8cba85df2cb03981ec9df35bb
  | 7, 0 => 0xc4f12cdac0076a35bfc00b32becde4b6be169e29b93c185cb4822d6cb457e961b35389e3b30c6d4eafa5b784ac539a1fa5e8836aa54c27a59cf1e2689a410e09991de7c59600f1c89373e86d8db5c5f48cb166768b0270ec8866636086e631dc866cee3e85213d57826a49107a82743773a7e5866a5610a3687e1061684b547267d210d46666983e64c5c97361c43ff35e27d0c3599bf44e5535c1a4549965df52bfaef251bb4f744bf01ada4b76d73c486b25ff432962893d03042e381bfb0f35ba2c7833663b9d3167e26f2e09ee982d8c938d2ae4e57326ce28f11ab881df1a3f3e4119811da50e8a41ff0e10fe610328ce210322202e02a8dc9001a47d12
  | 7, 1 => 0xfcdaf173fbd94878f632ebbbf5968ff6f5592ee0f41d199bf2bc6aaeefaeace5e9685016e8d41e34e8a4e25ce7b3cb56e7693949e3da4e9bde002e45d8174843d6b7568fd43eb49dcde43d6a
  | 8, 0 => 0xf64b555ccfa931efb10e548594b31aed7ef670296417ddb7637b81f2574d42124be520414ae0c0c345158c29449c488b1ff39a40
  | 9, 0 => 0x8dd88c3c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000000000000000000000000aa00aa0000000000aa00aa0000000000aa00aa00000000000000000000000000aa00000000000000aa0000000000000000aaaaaa0000000000aaaaaa0000000000aa00aa00000000aaaaaaaa000000000000aaaa00000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xaa000000aa0000aaaa0000aaaa00000000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aa00aa00aa00aa00aa0000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaa000000000000aaaa0000
  | 0, 2 => 0x222222222222222222222222222222220a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa000000000000000000aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa
  | 0, 3 => 0x8888888888888888000000000000000088888800888888008888880088888800888880808888808088888080888800008888000088880000888800008888000088808880888088808880888088008800880088008800880088008800880088008080808080808080808080808080808080808080808080808080808000000000
  | 0, 4 => 0xa080a080a080a080a080a08000000000a0808080a0808080a0808080a0808080a0808080a0808080a080808000000000a0808080a0808080a0000000a0000000a000a000a000a000a000a00000000000a0000000a0000000a0000000a00000008a8a8a8a8a8a8a8a8a8a8a8aaaaaaaaa88888888888888888888888888888888
  | 0, 5 => 0xaa00000000000000aa00000000000000a8a8a8a8a8a8a8a8a8a8a8a888888888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0000000a0000000a0a0a000a0a0a000a0a0a00000000000a0a08080a0a08080a0a0808000000000a0a00000a0a00000a0a0000000000000
  | 0, 6 => 0xaa00aa0000000000aaaaaaaaaaaaaaaaaa00aa0000000000aa00aa00aa00aa00aa00aa0000000000aa00aa0000000000aa00aa00000000000000000000000000aa000000aa000000aaaaaaaaaaaaaaaaaa000000aa000000aa000000aa000000aa000000aa000000aa00000000000000aa000000aa0000000000000000000000
  | 0, 7 => 0xaa888888aa888888aa888888aa888888aa888888aa888888aa000000aa000000aa888888aa8888880000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa0000000000aa00aa00a000a000a000a00000000000
  | 0, 8 => 0xaaaa0000aa000000aaaa000000000000aaaa0000a0a00000a0a0000000000000aaaa000000000000aaaaaaaaaaaaaaaaaaaa000000000000aaaa0000aaaa0000aaaa000000000000aaaa000000000000aaaa0000000000000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa88aa88aa88aa88aa88aa88aa88aa88
  | 0, 9 => 0xaaaaaa00aaaaaa000000000000000000aaaaaa00aaaa0000aa00aa0000000000aaaaaa00aa00aa00aaaa000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000aaaa0000aaaa00000000000000000000
  | 0, 10 => 0xaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aa00000000000000aaaaaaaa000000000000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 11 => 0xaaaaaaaaaa000000aaaaaaaa00000000aaaaaaaaaa000000aa000000aa000000aaaaaaaaaa0000000000000000000000aaaaaaaaa0a0a0a0a0a0a0a000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa808080808080808000000000aaaaaaaa808080800000000000000000
  | 0, 12 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaa000000aa000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa000000aaaaaaaaaa000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x29cf4874a7a63
  | 3, 0, 0 => 0xc74e8244a73dfab4a541ead4a319e184c74a8264a53dfad4a329e254a329c184b129e234b129e284a721d244
  | 4, 0, 0 => 0xa32de2c38b4653f78b168ca78b0f2e3a741fab5a721d324cb4653c5c6168ca78b0ead294f5e2d5a32a02c34b728ca786168ca789d02d195051a05a329e2c42b4e43a446568cc78a102e3a529e265
  | 4, 0, 1 => 0x64a729d265c76a53c46b4e43e74b568ca78a902e3a541fad5b34653c58b8ed4a78a168ca788cc2d194f14a05a329e2c36b4653c506168d064b102e4a721e265
  | 5, 0, 0 => 0xa721d2d4481a8ca78b11a06a329e2c4031805178b100c5a73643c5a81add390e992d6a329e2c5081b1e194d569f6a32a03c5881a9c874c96996014653c58616ed394f169f6014653c585d68ca78b101c6a329e325881b1e286f16996
  | 5, 0, 1 => 0xa329e2c4069a8ca82f16206a721fba64b5805194b10105c7865355a65b15194f169f6c78a1bc5a7db1d394f11986a73a53a5a81a8ca78b10166c74e53c5061a8ca78b10186a33253c5881a8ca78b10176c74a53f78b5b25394fdd2d6
  | 5, 0, 2 => 0x28cb94f16206c94e43f78b5b0d194f169f6a329e2c4041805194f10165a34253c5881a8ca78b96206a721d325a7db1d394fde2b6
  | 6, 0, 0 => 0xc74e53c66b50380c6b501018298063a6f162018c032d194b50106c78a44378b50380a6b501018018000a329e2c40b4e54874d56a07c74e53c58a10380c78a1bc5a81b1e1a329e2d40f8e9ca78b50027c78a9c978b50380c74e52d4045b1d39b29e2d40f8ea4a86f16a07
  | 6, 0, 1 => 0xc74e53c5a802b80c729dad4029b1d394f1cad40f8ef5394f16a07c74e53c5880b3e3a729e325681f1d394ed6a022e01e2d40305006c74e53c5a808be3a729e2d403dc05390e992d40d8eed394f16a07018e9c95a808363c34e53b5a81f1e094f17ad40f8e9ca78b11a07
  | 6, 0, 2 => 0xc75253c6ab503e3ad4e53c5a81f1d394f16a026f8e9ca76c96a07cb4653c64b503e3a729e365a81f25390f192d40f8e9ca78b50037018e9ca58808300c725e2d4029b25394f182d40f8f0ca74d56a07c74e54778b503e3af4e53c5a81f1dfa729e2d40f8f14a84f16a07
  | 6, 0, 3 => 0xc74e74a78b503e3a72a23c5a81f1d392f18ad40f8e9ca8af16a07a7221bc74b50380c7865355a81b1d394f16a002e031d394f10166018e53c58805363a729db15a81f1e194f1a2d40f8e9ca78b500b7c74e53c62b503e3a725e325a81c04a5a8080a00d8ead394f16a07
  | 6, 0, 4 => 0x31d394f16a008f8e9c874c96a07c74a53c64b503e4a729d325a81f1d392f16a01af8e9ca78dd6a07c74e53c5a80abe3a729e325881c063a6ed6a018c032d178b500c6c74e53c5a806be3a729e2d401dc063a6f16a01ad8f15194f16a07
  | 7, 0, 0 => 0x14e53c64b50007018e9ca78b50087018f0d394f16a07c98e9ca78c96a0801971ca78b500a7c74e53c74c16a08018e9ca90b50107c74e8ca78e96a08014e8ca78b50007c74e54378b50008018e53c74b500a7000253c5a805006c74e54884f16a08c74e53c74b500a8014e53c5a805007014e53c6ab50007
  | 7, 0, 1 => 0x14e54378b50007018e53c5a805067c74e53c64c16a0800031d35a8080c6018e54878b500a7c74e53c64b50148cb8e9ca78c96a08c74e8ca78c96a08c74e54878b500a8c74e54878d56a08c74e54878e96a08014e54878b50007018e53c64b500a7018e9ca86b50107c74e53c64b500a8018e9bc5a806007
  | 7, 0, 2 => 0x31bc5a8060a600031d394ed6a0600032d194f16a06018e9bc5a8060a7018e9bc6ab500c701529ca78b50007018e9ca5a808007018e9bc74b500c700029bc5a806006c74e53c74b50128018e9c878c96a07c74e54878c16a08018e9ca78c16a07c74e8ca90f16a08018e9ca78b50147c74e54378e96a08
  | 7, 0, 3 => 0xc74e54878b500e8018e9ca74d56a07018e53c5a805007018e53c5a805097018e9ca78b500e7c74e53c64bd6a08018e9c886f16a07c74e53c5a805008c74e53c6ab50008018e9ca92f16a0700031d392f16a06c74e53c74d16a0801971d378b500c7018e9d178b500c7018e9ca78b50067014e54878e96a07
  | 7, 0, 4 => 0x18e9d194b50107018e9ca78b50097018e9ca74c96a07018f05394f16a07c78a9ca90f16a0800031ca5a8080a6018f15394f16a07c7869ca78e96a0800031d394f16206c74e53c64b50008c7829ca78c96a08018e9ca5a8080a7018e9ca78ed6a0700029ca5a808006018ea5394f16a07018e9ca78b50127
  | 7, 0, 5 => 0x18e53c5a805087014e53c74b5000701971d394b50107
  | 8, 0, 0 => 0x18e9ca78b50007018e9bc5a806363a72a1bc5a81f1d39521e2d40f8e9ca78c96a07cb8e9ca78b503e3a74653c5a81c06394f16a014d8e9ca78b500a7c74e53c6ab503e3a729e3a5a81c05394f16a000c031d394b50106
  | 9, 0, 0 => 0x31d394f16a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000000000f03f00003d00f03f00000000f00000003c000fffc00003000fc0c0003f00003fc0003f0000003fffff
  | 0, 1 => 0xfc03ff03eff003fffffffff003fc00fffff003fc00fc100003f3c0ffd00ffffc0003f00ffffc0000000ffc000003e
  | 0, 2 => 0x333e790cd34c0ff1c73c30ffff0fffffffffff0fffc3ffc3ff0fffc00000ff0fc0ffffffff0fc0c3f03fff0fc0c3f002
  | 0, 3 => 0xccc186c0000000c186332cb3c0c180f32c3200c180332032c0c006f30cb100c006300cb1c00000c30c33c00000c30c00
  | 0, 4 => 0xc00038c30f00c00000c30c3fc00000c30c00c00000c0003c000038000f0000000000003ccff1c7ff3cffccc186f32cb3
  | 0, 5 => 0x3c0000fccfbef3efb3f00e38c3cf3ff00e38c3cf00f00e38c0003c000e3803cf00c00e00c3cc00000e0003c000
  | 0, 6 => 0x3fffff0000003c0ffd0000003c0fc000000000000000f0003fffff00f0003c003c00f0003c000000f000000000
  | 0, 7 => 0xccf186ff2cbfccf186fc003cccf186c0000000f03f3c0ffd00f03f3c0fc000f03f00000000f0003c0fc0000038000f00
  | 0, 8 => 0xf0003ff000000e0003c0000000003fffff0000003ff03e0000003ff000000000000000f0fe3fffcffdccf1bfff2fff
  | 0, 9 => 0xffff00000000ffc03c0fc000f03f3ff000f0fff8ffff3eccffc6fffcbf00ffc03ff03e00ffc03ff00000ffc0000000
  | 0, 10 => 0xff0fffffffc3ff0fc0ffffffff003fffffffff00003fffffff00003fffc0ff00003c0000ff000000000000ffff3fffff
  | 0, 11 => 0xfff0003fffc0fff0003c003cfff000000000ff0e38c3cf00ffc186fffff3ff0000ffffc0ff0000c30c00ff0000c00000
  | 0, 12 => 0xffffffffffc0fffffffc003cffffffc00000ffffc03fffc0fff03f3fffc0fff0003ffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x569080002a00541a40002900541a40002900541000002800028ac0000300028080000200000a400001000000154514
  | 0, 1 => 0xaa0bc097f51655002f554fd555002f400ac155002f400ac155002f554fd500569ac0002b00569ac0002b00569080002a
  | 0, 2 => 0x333c710cd34c0fa1452830c0ff0befd7ffd7ff0befc2bac3ff0befc2bac3aa0bc097f516aa0bc082b002aa0bc082b002
  | 0, 3 => 0xccc38ee228a3ccc38ef32cb3c8c38af32c3388c380b32432c4c28ef30cb344c00e710cb1c0428ad30c33c0428ad30c33
  | 0, 4 => 0xd056bad74f3fc0569ad74d3fc0569ad74d3fc0569ad74d3f50543a554f3d00541015453ccfe3cffb3cf3ccc38ef32cb3
  | 0, 5 => 0xa0003d4514fcdfbef7efbff05ebad7cf3ff05ebad7cf3ff05ebad7cf3ff05ebad7cf3fe05e9ad7cd3fa05e9097c53e
  | 0, 6 => 0x55a0253d4fd455a0253d4fd455a0253d4fd455a025280ac000f4103d453c00f4103d453c00f4103d453c00f410280028
  | 0, 7 => 0xccf79eff6dbfccf79eff6dbfccf79eea28ab55f43f7d4ffd55f43f7d4ffd55f43f680ae955f4353d4ffc55f43f7d4ffd
  | 0, 8 => 0xaafd503ff53caaffd0bff53eaaa9403ff514aaa9403ff514aaa9403ff514aaa9402ab000f5febfffcfffddf7bfff6fff
  | 0, 9 => 0xffffffeabaebfffff5bffffefffd7f7ffffdfafffaffff3feeffdefffdbfaaffd0bff53eaaffd0bff53eaaffd0aab02a
  | 0, 10 => 0xffabefffffd7ffabe5bfffd6ffa96f7fffd5ffa9653fffd4ffa9653fffd4ffa9653fffd4ffa9652abac0ffffffffffff
  | 0, 11 => 0xfffd753ffffcfffd753ffffcfffd752abae8ffffffffffffffebeffffff7ffebeffffff7ffebeffbbef3ffebefeabae3
  | 0, 12 => 0xffffffffffffffffffffffffffffffeabaebfffff5bffffefffd7f7ffffdfffd753ffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 102 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 102 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 102 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 102 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 27
  | 5 => 90
  | 6 => 605
  | 7 => 652
  | 8 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf29aa96b94aea6175c13e053411a37822933e9c9
  | 4, 0 => 0xfb1bf900f7aa308ce50f669bde7dd683cd262541b7014c9ab4762d27b35b2365b355fe7099be2d388fa13cb287236347852f33ca80680c3c6a17a307613ddf8a5a2cd3365907fc54569374d35072dd4b47382d4c2e4370ea2e2d5089227c08e81ba8a6f9170fd60c1649bd13
  | 5, 0 => 0xc24c574dbe288de7bbd7671dba48635fb7c1e24cafba20b1afa5b784a8a79191a70ce35da7013840a07f2c059f9f41dc9e40b6cc9766281b9600f1c8946ed9b29373e86d931bd83290b0cf0b8fadf40b8f09a9f78dd88c3c8cb90a6d8af8b8ff879cf7ef8585894080c5ff3a7e4de4027d66be6b7cd6f9eb7a22926c770c094f76e61a9f715662645e9008785d3feda559cb02175681757b54aa09f85434d7d44ea328084e7516854b699c3b4a1a426e491534ec406a20653ace02f9336a67b42beb6bcd2be34bf52b6f5b252975876827660c291f7928ae1d094fba1af7a9c514993c7b140b5284135b88690a50258f045cea2b03d780330346554a02e0887f
  | 5, 1 => 0xfc2cba20f9b6c2adf738ca29f729b952f6cab059f5522b6ff3bf5145f13ee003f0fe9086e7b3cb56e6700f5ce3286bbae1f81a22e02d8798dfb658e8dd9a789edc31619ddc06b0f4dbcab07cdb0bfa61d9c37529d46ce920d2702b57c9be2628c886b398c686254c
  | 6, 0 => 0x1be4e5591be4939a1b9fa71b1a6f72f41a47aa0419f62f56194d17c51916d12a181880a417e3c074177829a81772084e1751893616870c7f15deb6f413fc44571357a505130b859611e9cba71182cf0b10e8073d107b8e301069037e1050c3d8101214e50fa11a4f0f2019cc0f10bd480ed78bf00e5784aa0d8d94040d8659a70d8029dd0d4365db0d0dd35a0bf6a7890ba7b43b0afc54170ae9939f0ae7abce0ae3200a0a01788209e1b3ae08a330b3087ed4dc0832dac10773193806d66fbc05ff588305d8c450055f80b20557a028055361b40531286204d7aa9d04010a5003947141028d4cc20269e18901e99ba101df88cd011f8f08009dc0040063a74c
  | 6, 1 => 0x405fe39240237f9440161cc43fb9a8503f980e393efa71913e69b0cc3e224e1b3dab39b93d4c93703d44dde13ce5be6f3c52eea63abb98513a6fa87f38b51d7f35d916b435c23d3935be40ba3528c9303453a5c533bfe78c339fd5a033663b9d33135c2431da8ece3167e26f308652c9307d97e0301e46002fd2854c2fa502622cf262142ceb26d32cb04b522c1e33122c1680382bd405542b750f4d2b2d6d8f295a503328c55eed285166a82807c335279b8020271e741726e5dec62556eed62433c892240ad47d23bef40223b4844c232376c922f872bb22aab0ec2298e38621ead03c215a54c821251d9b2116d2951ff39a401efc65e41d29e5cc1ce944d7
  | 6, 2 => 0x5a01264159b749e158fa1e37585e9179583b4b8d581de43e57d2ea8057c6b9d557c45c82577112d4574d4212570a79b656d4124a56723b935650941755d2774f5590dae3558ecaea55765314545056f454372094540d85cd53c6c19f53a344775382def853354e1c531afeb85309264f525fca5751817b1f502694764ffa94bf4f46a6884e9bc0834df2f21c4db78b774daa11c34d3df1b54cc4ae174cb821e04be520414b1d4b024ae0c0c34ab0e85a4a59f9bf4a11d65b4a08135549d61e9c49774b0849489b7b492c7ef64923168c481d4de44800dc36471ce31446d47800451be72c45158c2944eac5f9449c488b43bce49f4376f26a43457232417a8c9e
  | 6, 3 => 0x74c3a22c747e30e3747c88e173f06da273e9ff0173a7e58672c9ac2372684e727227843c71c2a9fa71a85a216f773d0b6f1b50c66e77ce906df801a06db24b896da2f2646d6551686d27927e6cadec0b6c4043436c27bb726c2725076ba3e77e6ad6157e6a3256476a2170866a0d01b8699ab2176998a7d0695eb25867af85e967a54cec66fd003466e5a64a66e2b77166ab6c5a666973d365f7c28765a27c6564e2170f64be5f24641c45106417ddb7640ef0dd637b81f2637ae458636520b2632d291062c8619b6255dd4e61f90afa61cd375c613c57426036dc145f79eaea5f54956a5eaf4de75e8306ce5e14544a5d8dce2c5cea37ee5be61c535bbf6fbe
  | 6, 4 => 0x933fc42591639fa490fd4edc90b0cf0b906c6a1690401c5f9022ce288fe7dc488ed5cb928eb112948eb0d6c18dd88c3c8d95c4cd8d185fef8ceb56d88caf1d948c5834348b4d1fdd8b46851d8aa25b0489fe493589f64a0288db22f188d9befa88c4f35b88b97bc28814424887f83c2c879cc75c876940a7863e21f185e508ff85cc812e85be2cf48548ad3a84c635b284c24e2d845297668413306883d71c038331239982afc015827c112a82367c778212791b81df44b481855eda80c0fc8c808eca9e806f0fad7f32fa687ef670297defcdcf7dd24b7b7d62c3a97cf283c47c8f25237c26e94e7ae11cfe77241b27770c094f762a296a75ffeaa37552c3e9
  | 6, 5 => 0xaa085ed5a9c793e4a944add5a92e5066a9294bf6a894002ca8521970a811fb27a7bb7b25a78550dda78032c7a681c9a2a5c05f5ba5155b48a50318baa4eb4ad9a4bbffdda43f6898a39b0fbea32d649da3025060a2c9a87aa22adfc4a11a2ddaa11281bca0ad5685a0a1db909f62f2b09f49e7859f092dbb9ef0cb439e8ca2109e7787a59e5f445a9da78b9b9d745d449d4904e09cf1e2689cdb80799c9913269bec37be9b9c4df99b88f82a9b75ece29b4b2be29b3b9ed29afb55b09ade371e9a4e771e995f2e639926df2e9858f6e59817ae98981041d49794938b96c229d196083d139600f1c895cbaf0a958d44f394f84bc094b31aed941784d59401103d
  | 6, 6 => 0xc3fbefc9c35b33afc353e64ec2c15d63c25f6f52c1fc02d6c0f15919c0c4b217c06ea346bec236e1be7c1c6abdf31cd1bdd559e5bda17896bd56c10cbd24b262bccd003cbc90a415bc7dc33cbbef8d8cbbe52fd5bbb8ec4abb7885adbb48508abb2cc106bb0312f7ba871760b936ba11b9225fcab8a7c97fb6da3289b693e105b6804635b5e627e9b5c03faab590fd7ab58f8187b564726bb54b5968b54113b5b4967237b3dd4557b3c847cdb3b2e05fb3b18872b3a58475b333364fb30c6d4eb2ef30d0b212b41db1fdbca1b10e5485aff3aad3afc4a561afc44cedafa5b784af9af126aeeae676ae239556add3d955ad6ebe23ac59c07bab878998aa534550
  | 6, 7 => 0xdba92390db384d45daf41ad9da6f4d60da57bf14da2cd289da269fb7d9ef8afed9aae622d9a40006d9258b42d90f5bacd8f59162d8ab43ead8a7234dd89ab832d8915960d8174843d77a1fa1d75db66bd6c9781ed696b9bad5bb4c0bd582d105d563f688d49cffb7d45c61a4d43eb49dd42a02cad408a3d5d30dc59ad2db7fcdd28204a2d24d4ed9d1c1782bd10e1c59d0f115abd0e811b4d0d932efd0a97b81d062daa2d03c4287d03037e3cfa931efcf650566ce5b0859ce2a42b6ce297f34cdd9c2dccc33e146cba53c27cb920d56cb4483a4ca6e5512ca612b74c9c3a698c8bee2ddc88fac32c84ef4eac7d4836fc7cdae9cc73152d7c67491bbc4be95c8
  | 6, 8 => 0xf5760e94f5592ee0f54d810bf5169a32f5146fcbf4dd1301f4833046f4368fcff41f55dbf393f12ef3690d9ef2e2db63f29fdf24f1fc4b12f0f7bed6ef53960ceea5544fee8e5a07ee3c6996edc4622dedc17a85ed4f2787ecda20c0ebc55073ebc05533eb32e4e1eb2c2351ea8cd770ea8422a8ea0bd073e9d48ed3e8d41e34e8a5db86e879a1bee8211190e75d1bbce6d7d601e62019f5e5166a0ce400bf50e3da54c7e38ffff0e38a2c76e36ae52ce363fd1ae2f0b5fce279a5dae1d5a7b6e1540f33e103f1a3e0ce43ade0b6d267e0828d0be063aca1df5a4d83df1522f7de860430de56a64ade413a52ddb2a474dd8c5c14dd2e3fa5dca29c85dc5442a8
  | 6, 9 => 0xffdb3e4fff9cf8baff913997ff7e5212ff3d46f2ff33e0b5febdc653fe73bae8fe481fe4fe3e5318fdce398dfc957bb8fc748885fc4e3f70fb6c0bb5fafb6165faf69487fab1f663fa730969f9d838c7f9afe907f8b6aae6f8af43d1f8595204f7d9b5fdf7b133fdf6f18275f6751eb8f64b555c
  | 7, 0 => 0x1a7683d41a1576a019fcc22d196c7b94196a34881946f0a8190e607718cdad0a18c803ad18c1432e17ed0a8b17533c351750aec6172085bb171ec799161c263d160aa33e15a06d2115392d9514f25f7e1455769913e8f27a138025ad11ee3fd811bdaebb115c5e2111117e2d10c0025c1050f1a30fd7ae050fb0d56c0f354a0a0e95236b0e76705b0e0212b70d948ef70cfdb3390bb6a5c80b3323f10b226ee60ab2464a0a0c50f608ed54c808635943081b7f2807e2764707327e9f06b93b010699c5630640479e061991c604f79b0f04e711b004b4c95e0491c27c046dce120409c94d03ff4f6f021dc0b001df88cd012a481300f16f8d009262cb008dec4e
  | 7, 1 => 0x2de878f82d740bbc2d3812dc2d114dc52d0468302cf037c82ca728dd2c8b24922c75ea832c3af0932bebd84a2b7ea6912b3b83af2ac2401129f1b74329b6e0ec285f8ad2278d5f39278c889a2688291c2682d6e12634d02d25dee036259874682564e3fe24db2508243eba1923e9633e23dc301923bef402234d077922d7d09b22bb5e062288a78c225f90ab225b2a63224b9f5d222471bc220be9eb21d11613218815f7213f070c212323812120123e21078a6d20bcf4822083b679206502e52043b0e4201684c01fc8fbba1f8407b91f1225421e1fbd791d6f15f61d0c9c011c98f6231c9358631c28242d1c08da851b54dda41b3c55d31adb9a061ac31235
  | 7, 2 => 0x41f79b57412ab3964118a7414113629f410a349a402654183fda787b3fbf46103f4f69c83f3c1e193f3768893f22ea4b3effe04f3ed618fd3ec7f5b03ebe24eb3dbc57c73daa8be93d7339983cec0aab3cb17dbd3ca243dd3c2435523c0eed8f3bfea4b03bbc44143ba25b6d3b82b0d93b7291ca3a9dfbef3a5b1f7e3a3ea76139e1dbe039bad36d39a24b9c390ae46338dd8eee3891a0c53849423637de0c5437ace6713633701634e1b56334d2c755345983b733d3fc4832ffbf2832f4aa6b32cf9cca32cb9cfd32653dcd320b17c731c58549313275483106b849307dece6306b04a52f5343312f4451ea2eb849942eb6e76c2e84ae712e3ac3db2e18e853
  | 7, 3 => 0x5d3888085c091a025bf02e285be582265afe766d5adaba2c5abf12bc5a9dd88259a5472f595d710c5946a83058c11547580d35f15770da2c56ed800156d00d635677f126559b06165547599e551d39d35484a0745466915e53d518e353ba715a53b3713253a0ccee5338bd1e5327d4a851d06637516f1e7250cc06b950c8961150a0f8314ec88cda4e9bc4634e3d255e4e20bee14d38c5e04cb3c5bd4c9e73da4c92d5674c06b9be4be520414b7d48754b6a5df94b429a4c4b00d21f4adfe8094a878e814a3dd53d4a31d5a349df37cd49a17978488847c1476d914647175ada470a7d3e46f44da846cb1fd94606fca14522f53e45029d23433b19904281f1b3
  | 7, 4 => 0x7279e0ff7204815d7173780471328f5470dfda0c70b083da705a8346703736c06fdc9e326fda6ba36f1ae88a6eb3ab556e69567e6e16890c6d7924426ce9f4466ce35e746cbb9c4b6caa2ac56c70b0a86c4043436c394cc36bc009256ba46e236b73fa076b4338576af26c686ad9e4976ac0ec256aa00ea56a5251ed6a0323ad697ac5736966c7e868e47f6c680fc1da6807963366e54c306679fc9b666fe2d465d3870f65a203bc652af5bd651c67af64e3815964d4da0b64cf14ef64c8e18c645b966d63cab57163327307633100a7624aa4286209f0bb61ecbc5c6104e8615fee80675f33144b5edcb0d25e52d4ef5e39ba175dff80d75d9d5e525d863d39
  | 7, 5 => 0x8bd2a3c88b61f2ab8b4fea0f8b3b9e518a9f428c8a57a8a08a4ce7a689f8ae4289d3a408894bbec98905645d88a87327880bc69c87b73f96874da60087351e2f86cc402d86b14a3b85e508ff85d4fe1685d0feda85c7e0af853fb904852668f684e1b61f8470561983d72b99837e5ec3833acfd481613629814e75467ffcac157f8368777f21aa2f7ecee0157e7102ac7d5bb6167d01d2657cedb2597cdb99d57ca1f6f47c6576a07c4f1dc57c49b9ff7c47fbdd7b25a05b7ad912737a830a5b7a56161a797eaadd79184c8978e1461378b5f071770c8ff475258d59747c924d743c037e73d159e773b9885e7355e92a732b46fb7308e0db72ebc86372b528e0
  | 7, 6 => 0xa61a30c3a5cffb99a521c5d7a503acbfa43d0646a3da966ea38fd5c6a2b7848da27da7ffa2769ef6a26bd1dca22c3872a22adfc4a21a93f7a2046461a117135aa115b5dea0cb8fb1a0909632a012b3dc9efefda39eb5be0b9e62a1de9d92086c9d1980099cd0c9329c849d8f9aeb6b739a9e60e39a679be29a477f429a37086999ce3ba498fd308c98d4e47597e064d797d084f797b25a9697344c0b970b200a96b27226965b421895ae12a895a042a19392808c935dbfb89294642c923461fe92196c0c9205505d91c62465918c0cbf913d1fe7911c7bbe901ce8e090181c408fe2de0e8f699a708f4a48a08ed4f74d8dd88c3c8cb5bcde8c094f608bec45d4
  | 7, 7 => 0xc4284a67c3636db4c2201ff7c1c01321c1a6dc59c186bad6c17ff98dc0e39dc8c0c715dcbfa548ffbf666d1bbe4289c0bdf31cd1bc87830abbd6db87bb3bcea1ba376f23b9ecc78bb9dd9015b949d0d0b8ad750bb8a3451cb86847d2b7e8e336b7980df6b6f99a7bb660b509b61cdae3b5cf2975b4b55de8b47268cfb46c3a89b4502e6ab3f2f6ebb366e3ffb36659a2b365c2e5b2d469abb21eceb9b107a1ebb06b4626aee52f9cae5699beae48d3d7ad9d0f9bad885549acbcdd99ac7f352babf400baab3030e5ab097b0daaafbc6faa3659d1aa208230a9ab998ba94f3934a94d3c17a94b1897a8b2dd6fa848dc99a7a041c7a76b24e3a6cad846a653e7da
  | 7, 8 => 0xe08615c0dfc51fc7df806cd2dee71fadde6ddc0fde3a3163ddbba744dcfbcec7dc714ce2dc5e8bffd9ea766ad8e2bca2d832151fd785f6b3d7309a2dd6fb010ed683c0a0d5f6a190d59477e5d457d5e0d4286342d408a3d5d3c8c714d36e8c17d3537662d30fe7b9d30bc71cd2d23052d201370cd1f2bdb5d1f13526d0cda267d02b6cf6cfb22958cf9a3ad9ce426534cd4f7419cd381aaacc8aa6d7cc721f06cc33850fcbee4b12cbe6345dcb72c028cae75cbecabd6d48cab98fe8ca7cb9dbca3dfc65c9f84933c9cb0e4fc9c3c20ec8efb40fc81e346fc80ec7a4c80b23c6c7eb5491c74f79f2c70e9d33c6a3f072c67fd7b0c61a03dec51c2824c42dcba6
  | 7, 9 => 0xfbee02cafbdba66afb9b0299f9fe457df929a0abf8eab8fdf8a35a79f8874d00f871755ff825412df7eaaa18f77d9a0cf6ccf289f64b555cf645b002f61a63eaf57fddacf51d335cf5169a32f45fac6ef2defa38f25a0c93f21b36c3f1e0c8f5f18e5d21f172cfa2f11ed596f0ed2fe0f06d31bcf04e8cf5efdab263ef687fd1ef2dbe84ee9162bfee4d1e89ec46f7f0ebf57471ebf3c83eeb90e8b1eb53fcb8eb21bc61ea44657cea40ad96ea12a12fe9e50e06e8f78a9de88ebea7e7f32b1fe655c3bae6089088e5b6b3c5e567bf59e4b25447e4ac3547e363fd1ae2fa087ce2ac410ee26322dfe227f685e1aeb2e7e1a2df21e1227185e0e724afe0b6ce87
  | 7, 10 => 0xffba4d15ff9cf8bafeb5ed97fe126921fdfe18b9fde9713bfd4d1576fd25e40dfc4e3f70fc369b52fc25cc97fc0103f7
  | 8, 0 => 0xfd2f3a9ceb40a812e30a7f55dac85070d8a5de21d30fe7b9c8bfac28b5acf459b4fc4cd6ad97da1ea6c280ea93c3d232903091598dd88c3c87fa689c831e1f9181cde4767d95c76875c7684373fe83c2697ff49565cf9c1463ff55e66209f0bb5913f1b64ff57eb24daa11c341adb9103b1d0ca62aeaf69827aa1fc018ee6d090ae3200a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x51081204a210240884100812928010251081206
  | 4, 0 => 0x2044100060882000401048421840e004004100080083431082070010820948414818006088200081106000802094843481800800824010c207a40804000040041800408825210d2048021040f48414810006088300104107002002080010041a188690100000001
  | 5, 0 => 0xa421a40800000002888690200104107000000000000000400820838000000400000008000000128086900c350c204000000090c42081c0000000d210d2060000000c00000000000000200000006a421a4080000000400000034310d2020020820e0043441a9086900c350c2040020820e00000022988490200000004
  | 5, 1 => 0xa421a402c93208121886901000000010021a2080041041e90869005110d2010000000c0000001000000008010c107002102080000001288869000000000186a18401484348100086083800000018621040e000000000084083800000010020820e0041041c000000300104107a62124080000001a988490200108107
  | 5, 2 => 0x840825110d2010021020f0d430806128410200000004000000080041041c0086083d010d200000000080042041a888690200000001000000020000001a8086900800000010000000149430812888490200000001a221a40d4843481a1a861014350c206
  | 6, 0 => 0x841084000002840690869000000e1000020820e000284180082083800000000018a2000000001d90841010010c107000000000e0488028086900058842000000000e0041040800090815110d2020000001000000022908690000000007a421a40d50038800000000400000007a40244000000000a888690300000008
  | 6, 1 => 0x188202164208000000003001041008420840400048400000000380108101000000100000001c00000000010d1060000001000000008000000203812202a801c404004344128805100028122000b208404004204101c09100d40062008210840544324800000508080000004a021a40000320410008408300000006
  | 6, 2 => 0x142094443481a90869024350c200000242034c21080400420800001210400000010000484180007080d100e20000000001480388098882101421042000501c400000000102c8690000000007a401c400000000100084083800000040002420c0032441a9a821005110d2000000c2014843480800000038000e101
  | 6, 3 => 0x100003841a106410080084102841904000032041000000015210d20000000000000000180084083d010d200000000094843480000000020010810484190404000484069007100800000088621a4054d41080400420805200e200a221a401484148029a821004350c2000000000800420418008688200012106
  | 6, 4 => 0xa021a401480188029a4210000000006001922000000002000000045210d2000001c20104310800006208000000008a421a4000000001a88869035110d200a421a408004204182c84100000000008621a4000004841000000030000e104a021a400004104021a86101000121008621040000410406888690100000008
  | 6, 5 => 0x24202000000182c821000010c1070b1084014443480a0842100d3484201a6a084040a04880400070800010d102000000114d21080400000035210d20686a184055032480000840810008410086a184040042041ea042100059042000021a20c0000001c0000004001081070021820806028800000000400084101
  | 6, 6 => 0x86a1840800430418000000200000008a221a4040000002000000000000000800000005444348100c051008010d1000000000c00430402908690054084200a221a4000000001000820815110d2000302440000434412908690100000002a68244010d43081000000014310d2020000c203484348080c0510053504200
  | 6, 7 => 0x1006038800000000400012104a6a104015021080280869005400e200841084014843480a88869000010d10686a184000a03880288869010010c10786a184095031480000090820010c10700000011444348029086900001081070b1084020043441288869000010810086a184000032441000000010180a202
  | 6, 8 => 0xa421a401444348000086083d010d20084108402000284000009080d210d20486a18400004104069a8410000012101001902020004840688869024350c2000502440150038802084210000084100a221a4054d21080288869020010c107a401c4014443480290869025100e200000000100a048802a04210080000001
  | 6, 9 => 0x501c4000042041a1a8610300000008000142054d0188028886900000000000000000c0043441000000040000000086a184000042041a9a091015100e200050244054843480288869010000a1068420840144434800140710000108102050244030d4308082c4210000108104a421a4050d4308029a0510000000008
  | 6, 10 => 0x1108210808000000154085200a682440544038800000000442104201a221a4040000002280869000280e201a201c4050d430808000000200000007000000110d4308081c091005110d20100210209444348029086901000000080000000d4443480290869000010c1070021a20400420400000000400000007
  | 6, 11 => 0x94843480000000010000e1040000000e000000100009080c310d200030244034443481a8086900000000000020820e0000001000050805210d2020020820f0832080290869004310d2000000000948434802a262100058842020021020e00028406a242100d210d200a201c4020a038808000000400084100
  | 6, 12 => 0x100000002288869005210d2020019020d484348040000003800000080001c208002104040084882000000070021020d4d21080a1a861005210d200a221a408000000229086900800c8100002082030431080000840835210d2000001c20348434818000000305908200000000000042041c000308080000008
  | 6, 13 => 0xa68244014043480000000040000e104821884020003841800000030010c1040b2104020603880290071000010d102a221a404164108000082083d110d2000b210404002104069a8210000000007a221a4094d04880400090824350c2020019220800038406908690100108107000000100000002210641008000e106
  | 6, 14 => 0x21020c0042040610821014350c20100210209444348080c0910000104101a68244001641080400090808000a100a421a4010d43080800860830000e104a021a4001621080400090800010c1070000000c0000000a90869024310d206000000100043441a90869005110d2000021a202004304040c0910000000007
  | 6, 15 => 0xa021a4014843481800868825110d20100218208000000028884900410c42020021a2040000001c0c0710001812201000000090d43081a188690100108104a6a1040144434802908690154084201a421a4014d04880400000010010d102a221a40400018400000708053412200002102021643080000050820010c107
  | 6, 16 => 0x86a1840000000002a005100001081040000001108210806a0071000008410182108400000000100c071000480e200a89904014443480a9a421005010d2000002420c0000000a888690000006102000000090d430808000508203812201a81084020042041a1a8610000000008a221a404000000100c091015210d202
  | 6, 17 => 0x8621a409500388000003080540c4200a69084020043441800000005010d2008620840016210802888690000000001002102080042041000030808180e2020021020e000000200005082000000020000000c000000200c05100540852000301c403444348029a84100d210d20200210209404348040042080d3508200
  | 6, 18 => 0x6a20244000042040608621008000000000210209502108000000004000000000000000c0e048802908690100000006a81904000000001aa042101000000070000000f48434800008688200012104000000034d4208080000002520c5200a801c4020000001e084210080012100
  | 7, 0 => 0x1420400320400000708100012102001882040003841800030810000e1000019020c0021040000000038000a10400000008000184080082081000121020000000e0032040000030800010d1020021020c0000001000070810001210600210204000000080000002000000080021a2000032040800030800010c100
  | 7, 1 => 0x14200000184000000003800000010001c20400000010000000400012104000000080043440000868800000e1020021820000038410000708300000004000242000004840400030810010c1020000000e00018400006408300000006002102080043440800000020010c1020000000800048410000308000012106
  | 7, 2 => 0x1c204000384100009080000000040000c2020000001c0007080000c41020000000e0003840000860810000000700188200004104000000003800c81020002420000038410008408000000007000000080004840800090800010410200014204000484080086081000841000000001000410400000000400012100
  | 7, 3 => 0xc0003840000000020000a100002082040000001c0007080000121020001c2080021040800000038000e104002082000004840000000030010410000188200000000100007080000c4100002182000043440800030810010c1020000000e0002840000860810010d1060001c204000000200086083000c4102
  | 7, 4 => 0x242040000001c0086080001041000001420c0004840000868820000e1040021820800000010000000200104100000242000003840800050800000e100001882040021040000640810000e1000021020000048408006208000012100000000080043441000070810010d10200218208004204100062081000c8104
  | 7, 5 => 0x210204000384080009080000841020000000e0031040800070800010d100002182040003840800820800010c10000014204003104000000003000121000010820000430410000708000000008000000100032040400640800010d1020000000800420410000708000012106002182040031040000820810010d100
  | 7, 6 => 0x1c20c0004840800000010000e10100190200003104040005082000841000001c2040043440800070800001210000218204000384000082081000c8104000242040043440000000020000e10000218200004204000082080800061000001c2000004840400000020000e1000000001000310400000908100000000
  | 7, 7 => 0x1c204000384180000003800121020000000e000184080005080000841000001c2020043440800070810010c1020021a200004304000042081001081020000000c003204080007080000841000000000c0004841000868800000000600024200003204100086080000000040001c2040003840000620810010c100
  | 7, 8 => 0x1420800430408008408200000008000000080021040800030810010d101002182020004840800050830008410000190200004104000007083000c410200024200003204180000000001041020000000e0001840000840830010c106002102080000001c0000000800c81020021a20000420418008608000012106
  | 7, 9 => 0x3104000007081000000020000000c0004840000840800000e1060018820000000018000000380084100000000080000001c0000003001041020000c20400028400008408100012102000000100041040000090800000e10000108200004304080000004001081000000c2000031040000000040010d102
  | 7, 10 => 0x242040003840800090800000e1000000c2000043441800050810000e10200210204004304180007080000c81040000000c00000000008408000000007000000000000001c0042080000000060021a200000384000003080000c8100001082040043440000070810001210400190204000384000042080000c4102
  | 7, 11 => 0x1c2000000001800860810010d10000218200003104040084083001081020002420c000000200064081001081000000000e000384000000003800c81000001c2040000001c0000004000000040000000c00310408006408200000007001082040042040000868800000a1000021820000048400004208080104102
  | 7, 12 => 0x242000032040800070810000000600188204003204000064080001081010001c20000048418006208000000002000142040004840000000030000e1020000000e0041040800050810001210200000008000384180009082000c81060020820000048400000308100108100000000000032040000420810010d102
  | 7, 13 => 0x108200000284000000001000c81000001c204000284100009081000121040020820000434400000000200000006000000100003840000090800000e10000218202003204000000000000c41000021a2040021040000860810000000000024204000000100007083000841020021020400434418008208000104100
  | 7, 14 => 0x484080000001000c81010000000e0000000000000038010d102002182040043440000000040010c1000000000c0000002000820810000e10000208204003204000003080000000060000000c0004840000000038010d1060001c200004344080086083000c410000014204004204000042081000c8102
  | 7, 15 => 0xc00000008000000200000004000242080004841000868800010c1000000000c00420400000508000000000000000100042040800840800000e102001882040004840000420810010d100002182000000002000090810000000600014204003204080000004000121060001420000038400008408000104102
  | 7, 16 => 0x2082000004840000840810001210200000002000184080000004000121000021020400000020004208100000001001882040000002000000038001210400210204000000180005080000841000001c2080000001c000000300000000000000080004840400000038000e1020021020000434410008208100000006
  | 7, 17 => 0x21820800028418008408000000004000242080004840800000010000000400024200002104000000003000c8102001902000032040000000020000e1000000000c0031040000050810000e104001082000000001c00030800010d102000000080002840000000010010c10200014202000484000000003800c8100
  | 7, 18 => 0x21a200004304000042081000000040019020400000010000908100000007000000080000001c00090800010810200210200000384000064081000c410000024204000484000007082000c4100000000080004841800000040010410000108202000384000082080000121000021020400434410000508000000004
  | 7, 19 => 0xc003204000003080000000080001c20400410400000908080000006000242000031040800030810000a1020001420000048400000000300006100000000040021040800000038000e1000000000c00410408008408000012102000000020000001c000708200108102000242000001840000000020000a100
  | 7, 20 => 0x1c2000000002000620800000000700190204004344100086082000000080000000e00048408008608000000004
  | 8, 0 => 0x1000000000000000c00000008000000100000000000000000000001800000010000000100000000000000000000001000000000000000000000008000000000000000000000040000000000000020000000400000004000000180000000000000020000000000000010000000000000004
  | 8, 1 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x01_10_L8 roots_x01_10_L8 8 s ws hint
  | 1 => checkCutEntry dom_x01_11_L8 roots_x01_11_L8 8 s ws hint
  | 2 => checkCutEntry dom_x01_21_L8 roots_x01_21_L8 8 s ws hint
  | 4 => checkCutEntry dom_x01_31_L7 roots_x01_31_L7 7 s ws hint
  | 6 => checkCutEntry dom_x01_41_L7 roots_x01_41_L7 7 s ws hint
  | 7 => checkCutEntry dom_x01_50_L6 roots_x01_50_L6 6 s ws hint
  | 8 => checkCutEntry dom_x01_61_L6 roots_x01_61_L6 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_leaf goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_10_L8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_11_L8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_21_L8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_31_L7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_41_L7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_50_L6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x01_61_L6 _ hc
  · contradiction

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_leaf goalM u ys) : RunD dom_leaf goalM u (ori ys) := h

def Z (s : Nat) := bar dom_leaf goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 29 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_64 : ∀ i, 64 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 64 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 78 → Z 6 i = true := (range_split z6_0 (range_split z6_32 z6_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_64 : ∀ i, 64 ≤ i → i < 83 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 19 64 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 83 → Z 7 i = true := (range_split z7_0 (range_split z7_32 z7_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := z8_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_0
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
  scr dom_leaf goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull : ∀ s, s ≤ 9 → RunD dom_leaf goalM s xsM → False :=
  noRunFull_gen (xs := xsM) (idx := idx) (R := RootG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq
    (by decide +kernel) ori_ok cutHitH_sound checked (fun _ => rfl) rootChecked (by decide) (by decide)

theorem noCircuit : Lower dom_leaf roots_leaf goal_leaf 10 :=
  lower_of_full pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG
    (fun s hs h => noRunFull s (by omega) h)

end S_leaf

theorem low_leaf : Lower dom_leaf roots_leaf goal_leaf 10 := S_leaf.noCircuit

def dom_T : Nat := 0xffffffffffffffffffffffffffffffff
def goal_T : Nat := 0xffffff00e0c0c000a000000000000000ffffff00e0c0c000a000000000000000
def roots_T : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_T : Lower dom_T roots_T goal_T 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 60, 61)] (by decide +kernel) (by decide +kernel) low_leaf

def target (x : Fin 7 → Bool) : Bool := (340282346708086522474945413698360967168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_T.testBit r.val = true →
    roots_T.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_T.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_T, Avail mask256 roots_T v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_T hfan 0 roots_T roots_T rfl hsup0
  set out := (execN C.gates roots_T).getD C.output 0
  have hout : out &&& dom_T = goal_T &&& dom_T := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_T.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_T < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_T r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_T).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_T)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_T).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_T &&& mask256 = dom_T := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_T = goal_T &&& dom_T := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_T, hd63, hout]
  have hncT : ¬ IsConst dom_T goal_T := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_T (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_T roots_T w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_T, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_T roots_T 0 roots_T from rfl) hwsD
  have hL := low_T q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_109634__k11.Helpers

theorem PEqualNP.Outside.V_meta_109634__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346708086522474945413698360967168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346708086522474945413698360967168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109634__k11.Helpers.upper, PEqualNP.Outside.V_meta_109634__k11.Helpers.lower⟩
