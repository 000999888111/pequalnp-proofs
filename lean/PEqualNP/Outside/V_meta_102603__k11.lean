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

namespace PEqualNP.Outside.V_meta_102603__k11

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
def goal_63 : Nat := 0xffffffeeffffffeeffffff00e0a0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 67), (5, 21), (5, 69), (6, 14), (6, 70), (7, 15), (7, 23), (7, 71), (8, 40), (8, 72), (9, 41), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (12, 14), (12, 44), (12, 76), (13, 15), (13, 29), (13, 45), (13, 77), (16, 48), (16, 80), (17, 21), (17, 49), (17, 81), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 21), (20, 52), (20, 84), (22, 23), (22, 30), (22, 54), (22, 86), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (28, 92), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (64, 65), (64, 66), (64, 72), (64, 80), (68, 69), (68, 70), (68, 76), (68, 84), (96, 97), (96, 98), (96, 104), (96, 112), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [1, 2, 3, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 64, 64, 64, 64, 68, 68, 68, 68, 96, 96, 96, 96, 100, 100, 100, 100]
def r2sG : List Nat := [65, 66, 67, 21, 69, 14, 70, 15, 23, 71, 40, 72, 41, 73, 14, 42, 74, 15, 43, 75, 14, 44, 76, 15, 29, 45, 77, 48, 80, 21, 49, 81, 50, 82, 23, 51, 83, 21, 52, 84, 23, 30, 54, 86, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 92, 40, 48, 41, 49, 97, 42, 50, 98, 43, 51, 99, 44, 52, 45, 53, 101, 46, 54, 102, 47, 55, 103, 65, 66, 72, 80, 69, 70, 76, 84, 97, 98, 104, 112, 101, 102, 108, 116]
def mpG : Nat := 0x1ffffffffffffffffffffffff
def pool6G : List Nat := [14324794409487, 24220399583511, 74852778186068, 105695191242081, 105699351465570, 38530523860523, 38564732081459, 40738137050669, 41876151866678, 14349570543118, 7726665574414, 6622993197070, 11038221222158, 11038355439886, 24220935467031, 24283881941006, 11038154113294, 11038623875342, 105716531072610, 110110447046245, 14324794933775, 70476457055553, 110114591018598, 7727202445326, 11038639534094, 11021173921038, 11021174445326, 6623011684878, 14324794935317, 41944671666446, 6623461709070, 41944735880462, 14324794409493, 105712501198433, 36339888688705, 38530523860547, 37478172988738, 70424917448001]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 18
  | 6 => 156
  | 7 => 1229
  | 8 => 813
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xcd97cc4c2dbac691
  | 4, 0, 0 => 0xc633edb6a4b0bb5e93acb4b07c949fba5371deeb2656e7fb04d3b5a3
  | 5, 0, 0 => 0xfd6fd70df9b9a0c7d09fde13b5088015b19f1119acdaa4f59d4cdcc87530c1246f6a9f166f2700246ac5a3c253ad8ecc4c0e00553934e143316ebf7c2a8acdfd177bd6770e563dad
  | 6, 0, 0 => 0x45388f8b43e843bd41fca2d2404f78d73d5604293ce2630f3cd55bfb3a573a4339fde452398e05e937816df835676fd034a9d88634621f4a33c2586f30f3b06e2ed4534c2bef967b2b2e99d72a0ae0e628b09d1e28a97f7226d15ce925c7edae25ac826225a47e28255ec6a92326ef671f6738ca1d3febac1b4488cc1af6fd461a29539f17c970a91765177c15f85c08149fbec3135de71d1303ea77127ca5cc111e27ad10a7124d104dd055101dfea20efce4280e8a297a0e601a260dcba73d0ce585130bec93520aed16d309a14814090172de08ebe29c08eb0ef308d13e430887ae8e05f5af5405a84f39058df0c0053e33750533acbf04ae2fd901032424
  | 6, 0, 1 => 0xa6a2c4c69f76d7e89982d3fe98d7ccc69661f32093ff01c293f2c81c924c542f91dc6f5890acb4068e1e6f838da5d2638acf24d0893d264588b8002b88651f908655f17082c8be9c825d1c668241e87181f82e7781d764e480ab5aa47e5e00467e5b91de7df848ec7d92be1f7c7e25b67c504ffc78e7198a76f159ed74553b23709a5f816ed7273b6e06ff5f6d7347f76a8c5f4b698b5cc66815796d626f6e2861d3f152606e52135f290ec85e559f905b3eb1e456f147f35654b845555056e154d72a7854d0787c53d57ec452567b7b514a9cda5115deaf4d24b3264c49b0364c38e9394ae7ebba4964cebe47b08a3b46dfd3814678e91745ea5c28458eb8f8
  | 6, 0, 2 => 0xfd639900f255c231ee94c589ddde8c7edb25a1a6da390997d81eec1cd7341609d4a8b80cd2e42436d2a63aecd2677d13d208953dd0d28fd9cc3a0f6acc0d4e80c93bff7dc783e32ec663e269c26a27f9bf083472bd7e0b5eb8cb351db7abb72ab60d19f4b25ed27bafc48d77a7b8cd25
  | 7, 0, 0 => 0x667c8a7065e56540643cb7c0640bd29063b55da060d6c1a05f5258205d58c8b05967e120589fab305738c2a0555f57a05337f7305275a9504e8e55e04d7499804d5c74904cda31604bea2cf04a11475049aa950043c7508042227a4041a02a203fcca1403fca8ce03fa14fc03f9246703dbae6503b967ff039267d6036ecce9034af3ac030dbb05030722b802e4273602dea85902c34099029287f2027c1df1027ac19702627d5f024788e90243dcea022ee2260217a36d01e8c8c00178fef60158b7650147724701476d6d013e6c3f01241bd30123cff800d75d2200ce04c900ccf31f00bb65c600a7a91900a36dce0090a989007da08000617a4c00062c87
  | 7, 0, 1 => 0xe66f3c10e1eb6070dc3b64f0d9ed9d30d868bed0d6b3ae50d3be02d0d3777f10d24c1c40d1d690c0d12da760d120b120d0dd31f0d01b7ef0cef17ff0ceb76960ce5c2280cd8e1f60cc8a6b80c9866010c8a7b3c0c89973d0c3593660c2304560bf93dc70bf5cdc80bea63b20bcddf390ba59b0a0b776b710b6501150b1b459a0b1406f40b0a5dce0af5a4d00a995a330a795da20a6da3950a5df4a10a5b91ee09fbe64b09e973ab09db6f3a09bb506f096bfff0096af3e7095841960920d07908782df60837030a08344bd9080c23670800dc3807d4501107bdd1b207bd535c07a34477077882840770f5c907604dc207037b8f06b798ca06af1c55068c442a
  | 7, 0, 2 => 0x162cf3fb160e8bca15cb77d515ae8e1715abf6091599898415771db515384884150bf8c014d5993b13ffd3ac13ed4fc113de8f9b13b5ad27137e60fa133a3d8c132f2b5e1328523c1309b79c12c5750912aa87131281c8861269338112666c991263be2912461ab1120ec13f11eed6d411e745af11dbb87311d6b3e911c7727911aa38351194df4e116275541161e8b41140825e112d944e1106385a10db53e8108a44cb107755a51070c643106ef6a4106de3ad1065381e104b83ba104a5ec8103259ff102e546b100db8a2100c198210018ec40ffb2aab0ff248750febe3790f6da60f0f6c7fca0f5a146f0ed548310ebc3cd80e70104d0e6ea8640e6b7e98
  | 7, 0, 3 => 0x1e4666951e355e391e1a00d31e0c14f11df8c2931df6589c1ddfc5c01d9799841d6db1581d5afcdf1d491c551cdb9f341caef1081ca19f941c7962841c73c29a1be9bce31bdadf7f1bdaa6871bd0afa21bc5f9631bb873a11b784a611b5bc9601b39061e1b1f39391b1ce7181afa5c481aebaa9d1aa0c8bc1a63e4ca1a3f1e651a0d7c471a055f8f19c801af1999842219668c851965cf46192623d018fa9b8718d6b49518c10d2c18121a111812132117da3d2017c5141517c46a5e17c00aba17b444841765d47017530f0917432701173a89c0171ce9df1702d01616ca765a16c1f4bb16b4080316b3089b16b23742169646e516772100166b28a316345784
  | 7, 0, 4 => 0x28554900283e5e33283b6f11282ecdc127f698c627d619af27cfb1eb27c47c6227afdd222759695a274c38402744f98a2728e2ec26c9dcb726b4d6ac2655aa192633ac1c25e9aaad25bdd01c254d56a2253d9777253aa5a6252f983f2513b2d724d3370c24c108ce2471d6df23e2da2123d4e00223c37b68235cfa642323c1dc2304854822e1516c22ceae8122bafb6b22b0d24522993a002272090b22619bee2260e48a215a523f211040852106666320ad38a320a43e932097aa002040bce31f80268d1f64a1541f5e51c01f42e5811f384d231f2d7f5f1f209f391efa118c1ed3c0ef1ec67ca71ec0a6421eb8297b1ea136641e9d37b11e8024361e520352
  | 7, 0, 5 => 0x31f3991231e36ce031b9428a3171506b316f0a5f3160eff9315f6b4c315a0b94313185a130fd6b5230e5003330e2234a30ab9fd93048e9402f9dc0c02f623c1b2f5a7d822f49b5c32f2598632efa68fe2eb43efc2e94fe9e2e7e0f592e7cb4e02e61e49a2e40da442e17a1b52e10aa512df4e2a02dd9ca922dcb94d92dc45c2b2d8c361e2d7bafee2d5985f62d2daba42cee593c2cb2f2f82c9d903e2c90cb142c7baf6f2c531b552c3a71872c1bd4912bf72bd62b7fd96e2b65e9e22b1f1ffb2b0868a02ac9d6192aba57722a9c716a2a191d7f2a14bc7129d7e2cf29d7278d29d1ea9029b839cb297353d3290773fb28c84fe5289df1f128638bec28589114
  | 7, 0, 6 => 0x392828b838f0f03638d43e6d38c7d07d389d9cdd38717c4738628365384aa19b3812191c380d8b8a37f6bf4037e03f5d37d45eea37d08e5637bca470379586dd37652ac3371fdd42371992233711e2b536eff42e36e177ed367551be3642a6aa3636e0e9361899763602dd9935b4179f35b33966357ea767356ec6fb355f23c9351304cc350ec77634febc8f34ea8c0e3473684634732f4e345185cc344117223438e4463404a4be33bde5b733b4aaef337ab218336a1c1d335b4d5b3338164e3337461c33350cf2332e9f383325c87c331f8e23331c87a9329de856329ceceb328ec4b832882f913275f9823259b61a32593c19324bed3f323b67143229c2cd
  | 7, 0, 7 => 0x44bd332c4437381844365ba043fbd0cc43e74e7943dc004943db53f643bf2ce0430df6fe42d699e642b9f43642a774c242a437e1429769db42157f0741ebade341d3a03341d171fe41135f6440fa750540d0c39a40b534f540923fb5408602324043a54f402772044015e48f3fc270193f894e5a3f7bf4eb3f4d8cae3f2cc9483ef395333ee226633ee0bfbc3e6b01e23e4151623e3768d73e1b09373e0b4f7a3e01cdd23df1a8a93deccb693db8cb6e3d71831d3d4e837f3d366e0c3d29a2ab3d24f3273cffbcc93c77bc643c16bca53bfb14223ba9a45c3b24e36a3a9c301a3a79571a39d6a77939c07261399a748a3994f649398efcc0397a255d392cc010
  | 7, 0, 8 => 0x4fc830924faaa40d4f6ef46b4f504a774f1a14374ef93d824ec8fed54e780b3c4e70c2a14e0bc0b64dccc14f4db4640c4daea5124da367fb4d9ca29d4d742ad14d5df0444d53e0574d246e6a4cd13fdf4caa7ffe4bc2fa964bbb62be4b6b49634b54d5b04b1eeec94b1ae22f4ac407dd4a986a154a51b29c4a3795364a19d4aa4a17282449f7a89649e0fa9e497f6db2496efbba494428a04941eeb24933148a4922eab64907faa848e001f1485f9274484d52954838842b4835193e480c53aa47e1879747b18a2e4795e72d4758ab6d471b75574712d2a946f9683b468870db467fc188466c0bb446607dc9463bdb9345a769c745a638d6452e342944f8bfa8
  | 7, 0, 9 => 0x59558ba0593993dc5929aa295921478b5908663b59036eb258e1bab258bf591658b79c1558b4ed5b58b1179a58ac8a7a586406d3584a4dca583bdff257b9de0f57424f5756f147f356da9bfe569f5e7a568da528567160bb5653e868564a3fd2563f41d856140a0b55d4dbaa55a9b7ba5593b3df555c23465552b1555538fd6554fdff2754f158b954ea80be54e541be54cb86cd54ac7a8454939ce954898f0d547001fc545ee6105425b5565423087d53d8bd295393cb5b5390f6005390bd08534865aa5340171353258c6a53125dcf52f356bd52db737152a5f5595257e84d5255e0785224a49351bb761051a1d7b85057792a50552d37502e0fa4500e4b5b
  | 7, 0, 10 => 0x633aa956631cd31f62f4d09262d25a9a62c9b3b36284c626627873a062706c3e6258c95561fd25e561ace8d561aa6c496184bda2613950fe61296a54611ba85560a44429609d652a606e5213606412ea6060a936604457576041696f6027b9785fef1d365fedb7515f74ffe05f54d0a05f37458e5f03201b5ebd9c1b5e754b8d5e3cdc055e3363535df3249e5dda9f555daf11995d1ef4205d066ed75cf702db5cc500575cc206985cbc7fa95cb462335c90105d5c3a84c75bec75c35bd491e65bc0102c5b80482d5b41279c5ac4244c5ac1380d5a9767ed5a84c5025a6c28fa5a5dd2fe5a5bd8585a5976a95a4adc1e5a35c20759c397e459859345596828ee
  | 7, 0, 11 => 0x70441a94701d73726fddf1b16f9353146f75c9446f72baf16f71e7226ee3b3a26e87f3426e3d37956e39a0286e03c6d36df7f25e6df207e56d87ca826d825a5b6d7aa5126d6c38cb6d6a0c4f6d5123906d2c725a6ccff2da6cc001ed6c1624fe6c0467306b3b6e906b028b8d6aaafcbe6a9f1c236a67c1986a59b6c76a1c7cc169e1959769b636be6958bd786915f94268b7d05668aa36fe6861b65a682e4e8f68257c556811aa4567e8e4c567ce6f5367a850de678aadd167605cd56700ecb266f75be166b5cf25669abe97664b99eb6616432465fc343f65e7f38b65dd903b65654f05655d24d364f98fd364bec17564b5d44f649932896462166a6377e516
  | 7, 0, 12 => 0x7aec0ce27aab60997a944fe17a6ed6717a63a5f27a5749767a48694b7a2eb32d7a25018f79dd441379d6068479abde6c798b6338791de141791a119578de649278c3ceb47858687f78292b7d77b942ef77a20e1577981dba76c92aaa76bd459076b2161c768fc6fa7647f864763fd0e77601e70b75f95a1e75d46c1f75cf618975c6fbdb75b01350758192117567912e75235b1d75216df0751e9b2174f28ffe74f18be874c4924774c46f1a74bbba017475498b74729c51741b8ce174078697738d8fb67330cbfe72d68bb4723db6d4722232b37207cc2f71fac3b671f3763871e9c1d271d9675371ccf4dd716b020b70ba3e7270ba0dce7064942c704a6e3c
  | 7, 0, 13 => 0x87e2d21787d4037987bd15fc879e2549878dee9a8761c446871b11de871632fd86c9974c86bc82f386af886786a3b7ff85daf18485b84c518573016e85513b2b84ef416684e37ffb84ba38c2848c8e6d84104c7883f2c5f383f1cd8a83891662836cabba83601c23835aeb2d831694b08301166182d14f7482cba1e082c1eece82ad5f598254b22a824ebc6e823390f181f98f0281529b09815200318143f48a81074eb980fabb4280ca18b280c8ab3680859ec780441453801a3af280018e0a7fc57c687f60db607f1a083f7ed4c8bb7dfbf72e7de6c2d57d1b0b717d16e2327cf6279c7c9b73f57c4400427c36a91e7b60aa307b1b07a77b10210e7b0ecc6e
  | 7, 0, 14 => 0x9812f95297d23d7c97b2388e9742a819973c49e695bf41fc9591ad39957a502e9569146a95390475950a7f2294f1f9d994dc890994b3991b94a2df35948c7a2c93f2c81c93b2ad6b939eafae92c6ca2692ad84d1929413a1921d8d4e91d1f8ad91b66a08918dd797918221d59128a717911b807890c3a52c90af83a890af41fc8ffa3a118fe769ba8f482e6c8f2171dd8f15a0dd8f1260878eeee9378eda3cb08ebf2d158e69e73e8da1e7918d17f1b88d05739c8cc1ed898cb31fd98c26187d8c1970018ba8c35f8b96d1dc8b1698f38b0f15ca8b05abb78ac97b2b8a88bb1889c416d589854f52895d0b23892edb8a88f9577c88898608880aaa708800632d
  | 7, 0, 15 => 0xaa14d362a9b8d128a99bf664a9800632a8dde0b4a8b50a08a808ca72a7744ba0a76fa9e4a7488dc1a71ca1a6a7005c37a6dbaf5da67e5cd0a63a372aa5f28dcca5389f26a502219da46b4af9a3f0ca01a3e79e79a3c52ee8a36d1508a357158ba2f830e6a2bdd941a28aa725a25f46d8a18b7568a14c2d44a0ce66eca05bd060a054ee8fa03536c1a029b815a01854a3a01619aba00d58569fc3d0c99f6659189ea2c0659e31c69c9d11a1b89c8efec09c4457d19c37d6a39c0f7b6e9b999f289b6c18189b5d7cde9b5cedfb9afea4f19a9ad0ad99f9f8e699d1d453999f70fa9996d120999524f3998da9f7991da12498dae80498a14b669888edfe981407bc
  | 7, 1, 0 => 0xbcfc05fdbcda6c4abcc1e701bc99967cbc3b3e78bba05136bb3e80e4bb3e0978bb28d622bac4e965ba59f28bb9eb02b6b9d36baeb9be5685b99f2c59b92a07d4b8e87c50b8cdd7f7b8cb351db8892991b876bff9b8576a6bb7c6a8cdb746a4ebb7319576b68b5d2fb67fd7f2b6674fc7b64d34a5b5ae2f59b5ac3799b55aa660b484aca0b481de0fb3f605a5b38ebeaeb32d901ab2753a4cb22a9f67b1c5d0fdb1c3acecb1bed1a2b1ba6f99b0fec8b2b0ef8667b0d3f7c2b0c37192b0ac5656b0483644b04634d1afe132e6afd4c605af9adcf9ae9bab3cae8b9b54ae8246bcae6a1063adb67f79ad883979ad0d13b6ac918191ac357f72ac1a7a77ab9d0aa4
  | 7, 1, 1 => 0xd6b3e2d8d5edb6fdd5d94cefd56955f6d507dff3d4a33c24d4778a28d42ae8f1d40405f7d3a2d148d31860a3d22f328ed210c079d1da7896d1d9c0d1d0c09b23d05d6572cec91627ce66b06dce64643acdce1d0bccee313fcc806eeecc626491cc577c34cc207513cb7ba471ca7da925ca5a944dca5195a7c96eb143c8fcb7d0c804f4d0c7fc7860c6c84ba6c6c830eec6a415f2c6859db4c6249030c5f4f5bcc5b437fac55c5635c53bca4ec5215ac8c4ca42c2c3e66254c3312773c2fbf8c9c2d712f1c274a345c229e807c13be1acc127be18c11ea885c0ed68a9c0d60b2ac0c63d66c0234c09bf2d773bbe7ddf5abe276b92bd9015cabd6d7351bd5ba88b
  | 7, 1, 2 => 0xf3dbe4c0f38bdc38f333686af2dacb36f28caa7bf2114f24f082300ff06d04a0ee408fc9ee0e4d07ee00ff4aed88cee3ece008aeec96300dec2a257eebdda727eb761033eb3bfb74eb32152bead41176e9935b8fe9544612e82b8afde7b7c85ae77e8791e7575a7fe65dc718e620f207e5e5bea8e5a08af9e5533ae4e5421deae4d9c2eee371fa3be3228a81e2198683e20b2679e1bd0d31e19cb343e12e0f7ae03c363fe02ecff4e004d1aedff02197de59486fdda594a2dd7e1c81dd0c40b9dccd54e9dc67891fdc2cbba6db9c7e0fda92ddb1da7dd4f7da6b3499da4e8238d9fa8c8fd97e9282d9778045d8bf738fd8154317d7daa089d73d035ed71416b4
  | 7, 1, 3 => 0xffeb010afe99bd0efe971a34fc91d987fc645ee5faaa7332f9c2d2caf9a47c60f917232df833b978f794b42cf5d61f9df530571c
  | 8, 0, 0 => 0xc2c436e0bcddf390bbbac360b776b710b2db3d00b04c3e20a9ce4ac0a67702b0a0bf20509c6793a09a3ae72096ffb3d0943fbe008de546608ba7ec60800dc3807d5c2b707d528f507b677c3075c2f200715c43206ed7e7606c9779006bad7710694030f06820fe70635c33f054da4640528621e0517e1d804edf26d04deb48f04854f56040f32a304089e2d0403650b03e619b303d09c0d037fdb64035429b0033246f00322261e02eb63fe02eafacf02dea85902dc1db702dbca0502d61c5902b7f01402aea2cb029eab51028db085023b976d021acad801e9c04b019f7aa00178fef60168904c015d2a780102141d010095d300d95bd3002aaa10000454f7
  | 8, 0, 1 => 0x188679421803737217d51b63175cf48f1756166a17530f0917444dc0173a89c0173899c316b63e901694e3fd1660efb01650ed95161e799215fd9d4c1595e54e1585827e15710767156b739915598cd7152d660a151583ee1512e0b614ba1d8614ae717e1454950b14527a061442d34b1437ccfe13a9746713a0d198138b3b281337430a1308435312a926da12a75c8f129425101259c16a1251847d12461aeb1241de1911aa3835119c12571118420910f80bf110ddd07410473bb810150ca10faad39c0f3a1b830f12632b0ee8ab340e6ea8640e6d54710e2ab6fd0e15cce70df5bf9b0defaaa20dc6d3e20d4184630c98ed460c76df7b0c371e7b0c2c66f3
  | 8, 0, 2 => 0x266a59e2266450a3264d59e5260b0c3025daae3625bbe61f2581b7d724ef29b224eec3b624ee3e6824d3370c24c108ce24bc570d24bb8174248e050d23b82a8f236ad84b23356d732332ccc822a55cf5229c3a7621da44e021b2ed8b2112e16020f043e820bd085a205c46b3202e08b020132d7f200e37031fda8b651fcfff6f1fc764931fc006cb1f6200571f42e5811ee029911e6933a71e1bcabf1dc932111d84fac61d5b13751cbc9ba11ca9a8741ca126f41c7c0f251c2ed5a11c1ed3891bdaa6871ba532061b77c9541b26394c1a96b1321a4a6f1119ff83a319ae5d4c19a4387a19991e9a193058b3191b8cb31914432d18e6435e18cbd48c18a3c203
  | 8, 0, 3 => 0x3229c2cd31c8e17a31a17bd4319e1f5f3192699d3150d7db311176b83108ed58300e1d212ff4185e2fdb93152fbba0df2f16a1f32ef978772ee2db502ec17cb72ea8a5392e99737a2e897d552e7e0f592e63d5782e23dc022d8c361e2d51a29f2cc5843f2cba46602c7ef51c2c531b552c388d7c2b9b85722b9b5dbb2b75fe822b5903602b2f19e32af2455b2ada5f492a8a4f0c2a83b6552a4b418a2a2b4ce129f582fb29e9a78d299247ad2936cdda2916ab492901db4728dfc47f28dbc5d6285348c6281b157f2800646c27f698c627f6360727f6251c27cfb1eb27bf0f6227ad0268276fb2fb275b3af826e0c83a26ddaade26dcfbae268ec42c268a3f53
  | 8, 0, 4 => 0x3ef827de3ee226633e936cda3e90b1373e7f8e113e7f8c7d3e7e385f3e5da76b3e46fddf3ddc8ade3dd90faf3d67accb3d212a383d03d7dd3cffbcc93cfdb7c43cb6ae303c8a0aae3c23007c3bbeb4ae3ba7d3433b5b28503b58b66c3a43c7063a3eb15c3a3d17e03a1ee6ac3a17a26839e74fa3398d5dc5397a255d393bc9f4391c953138b6ac5438588f92380fac3e380d8b8a37f84aed37f6bf40379a84e03787f12e36ff42a136b848f53661bad83642a6aa3632a1f3358be7ea35863663354c52653519541b350ec77634990fd0348e952134732f4e34676e0a3410521b33f51d473338164e33381453331c87a932fdb01532c83b9432a9eced328ec4b8
  | 8, 0, 5 => 0x4d8da3c44d171dca4cf5f5734cdfeaed4cb6355f4c7a7cf04c2aea984c295e834be28b314b9638dc4b1eeec94b005a174acd211a4a5e18d94a1f2c404a04bea349b2ad8e49b003d9498a43ab497de28c4940808f48fc490548f163b8488cf5824883cb304860f30547fd523947e34cb8475cb1014758ab6d4712d2a946925993466c4cf5460cfc1d45ea2b6645e9e9de45a8598a45a769c744ee938d44e3d93044bd332c44982e39443546af43b8e5d2428e0bc2427c607c4252fb2d41d03bff414f0639413d9bd44131cd79411e4f4840653eee406475ac4050d222403dd541400b2bce3fd418913f7458223f5d48273f4c0e493f473da13f4306ce3f36ccab
  | 8, 0, 6 => 0x5d8f9ce25d066ed75cff19a95cbc7fa95c64701a5c62630a5c5e82495bc0102c5b7ab6dc5b38b1d45b293b8a5b0f9a1d5a5dd2fe5a40a70d5a35c20759aacdff59859345597c434d5949aab4593c9b3d58be316058b26883586406d358132db5580dc33057761d4c5676c0bf55ef278055b59862557f489255613e35555c2346546980245467422554609cf0542b06df542862ec5414825253bbbf2d53a757bc5393cb5b5390bd08532ddfd552a5f559528740d9521b2eb2520e5e7a520c64d851d8e42651b744f2518c4d5351849b63515b7a8050e66f3450aa01c84ff91ba44fb251044f3491e24ed92e994ec8fed54eb7cd2b4e1706314e0a7b6e4dc6c741
  | 8, 0, 7 => 0x71ad5bc170dbc07870b744b67056342370441a94704418216fcd3f616f3c570e6f2be8646eb3a8b46e6579ef6dfeae696daf3c5c6d825a5b6d30e6326c70d3df6c4e04186bfdc3fe6afb50c16ab3c6966aaafcbe6a980aab6a8cede56a5034856a3d02a76a3c525c69fb105669b984276987252969136428688bed2e682e4e8f6805c5e0678aadd1676a082a673beb07672df7586714f099664f7b3965ded17865cc2e8d65800aac65146ca16507b9206469c1726462166a644a5e96638ea1d6629d476a6284c6266213b42e620eef2061ad64b061ab997c6185465d60d091766086997c6012f0585f9776ad5f5111195f37458e5e754b8d5ddbcefa5dd3bfd7
  | 8, 0, 8 => 0x8341a3de831694b0830f96398306542582cf51f182acae5f824ebc6e81e855ba818177b2815a1004812dc2748077360a8050f2f6803be6737ff4d7ec7f66e1277f4e319e7f460a747f167e787ed558357eb197907e634a217e1105d67dca972f7dbb6c6a7d919a2f7d4f35ba7d3b6d777cf5e2417c498c377c1d0ec77b9e54b17b8b841f7b60aa307afdccfd7ad2fa3b7a9d06c57a4e2f5b79dd441379b4b92779a7f0d5796c4c647930939178ef4fb678dd7b4e78b65c5c789730f47858687f77d3b634775cb4c576a91bc176406ec376331b5075eff8c975d572f475d46c1f759509b1751a0d96750cb53a74fd02477290327972804eb4724ada337215bdff
  | 8, 0, 9 => 0x9afea4f19a9dd80e9a273e3798a979c0981407bc9807ea7c9803a61a976d820896a4298495d3cb0f95899fbd950d868394f1f9d994e1456594b9f50d9494e3ec9476451593fa54f093f2c81c9283b3be923333f0918dd79790af83a8904ca6759001bf3990016b628ff94e328fe769ba8fc82acd8f2171dd8ecfb2228ec72a638eb720d78e0535d48cff8e738ccedadb8c93b32b8c4827bd8bf7f5398bda69128b8c8bc78b18d77b8aba78a48aa7adc08a7f8ede897b86a4893d667c8924316b8878de6688266fdd8770f205871632fd86d51860865ae921864ff2358618eb28856c6380851eac40851c18d984f11ab384920acf842aca8c83d1bea183690663
  | 8, 0, 10 => 0xbb6bac35bb1f1ce4ba2c7ebdb9c81901b7c93b5ab7319576b6d72508b64d34a5b6191365b551f4f9b372a881b32d901ab3285238b2b31539b22b7bdab1b5c8f8b1b491c9b18e7070b101e40ab0bf5b51b038bac5b0251a08afd4c605afc6b6c0aea3a6eeae9bab3cae74d464add210b0adc4f3d1acbe482dac93d171ac1a7a77ab90793aaa6f049baa3e35e8aa366535aa2dfb81a8f2afe3a8b6c2bba841bf25a7d28d36a797c631a6d72df7a4e70c1da38875eca36c785ba3059841a20ec490a1b09ccfa18b7568a17c1074a0f1f750a0e658b4a051e8ad9fac569e9f7d9ce59eca601c9eb3c21b9e96d8a89de120009d613baf9cdca2629c018f2a9b48df10
  | 8, 0, 11 => 0xda92ddb1d9fb37fbd9bead33d969274dd911fdecd7c7d879d7ba4fe2d71416b4d5d94cefd5252884d40405f7d3f49867d38dc7e9d32eff1bd26f5887d22c4d23d210c079d121be80d0c09b23d0a0d847d011ac4dce60cb44ce229b60cd1814d2cc806eeecc626491cc0f3ac8cb85089ccb7950a0caeb435ac903c7c0c875cf5ac8365531c7e10007c7dfefddc741b3c4c67fbfa3c62a1927c6298dafc532c63ec4d5320ac46fd254c3063336c2c53a79c28eff45c28ceee7c26536bec14cbec9c0f598e4c0c81df8c0af6e6fbea31826bdd50fccbdc05003bd7c8c4bbd7208f2bd6d7351bcfeadbabcdd73abbcc1e701bc34b42ebc0d505fbbe507a4bb907fc8
  | 8, 0, 12 => 0xffc4ca46fed345c3fd1e5140fc1919bcfa1d745af95dc23cf942f438f8569dd9f7554521f5d61f9df50cd27df39b169cf28caa7bf25fb688f0e63fa5f068e1cef066bcdcf01d1a35efef8ad4ee9c4b5aee7a5644ec96300dec2a257eeaf38507eaad708eea75f0cee7742531e7575a7fe6dcb133e56085c5e5421deae4ce9ae2e371fa3be35caca2e2a7803ae2846ce9e0f45e4ce0c7ac67def9e882deba6bccde00c386dccd54e9dbb75705dba4cefddab6f126
  | 9, 0, 0 => 0xf7554521f28caa7bd9bead33d7c7d879d5d94cefd32eff1bd121be80c0c81df8b6d72508afd4c605ac93d171a3059841a18b756895d3cb0f93f2c81c7f66e1277b8b841f77d3b6345c62630a5b7ab6dc597c434d4ec8fed54692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a173a89c01241de1911aa38350715c4320403650b
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000ffffff0000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa000000003333333300000000ffffffff00000000333333330000000033333333000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff000000000000ffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000fffffffff0f0f0f00000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffffffffffff00000000000000000000ffff0000ffff0000000000000000000000ffffffffff000000000000000000000000ffffffff000000000000000000000000f0f0f0f00000000000000000000000000f0f0f0f
  | 0, 1 => 0x330033003300330033003300330033000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccccccccccc0000cccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa00005555000055550000555500005555000033ff000033ff000033ff000033ff0000333300003333333333333333333300003333000033330000ffff0000ffff0000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ffffffffff000000ffffffffff000000ff00ff00ff000000ff00ff00ff000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000f0f0f0f000000000ffffffff0000000000000000
  | 0, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a05050505050505050505050505050505030303030f0f0f0f030303030f0f0f0f03030303030303030f0f0f0f0f0f0f0f0303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00000000ffffffff0000000000ff00ff0000000000ff00ff0000000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff000000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f000cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00550055555555550055005555555555005500550055005500550055005500550033003333333333003300333333333300330033003300333333333333333333003300330033003300ff00ff00ff00ff
  | 0, 3 => 0x3333333333333333cccccccccccccccc33333333333333333f3f3f3f3f3f3f3f333333333333333333333333333333333333333333333333330033003300330033333333333333333030303030303030333333333333333300000000000000003333333300000000ffffffff0000000033333333000000003333333300000000333300003333000033330000333300003300330033003300330033003300330030303030f0f0f0f030303030f0f0f0f03030303030303030f0f0f0f0f0f0f0f022aa22aa22aa22aa22aa22aa22aa22aa1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f115511551155115511551155115511551111111155555555111111115555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f00000f0f00000f0f0000
  | 0, 4 => 0x99999999999999999999999999999999888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa55555555aaaaaaaa55555555aaaaaaaa5555555555555555ffffffffffffffff55555555555555555f5f5f5f5f5f5f5f55555555555555555555ffff5555ffff55555555555555555555555555555555555555555555555500000000000000005555000055550000ffff0000ffff0000555500005555000055550000555500005500ff005500ff005500ff005500ff005500550055005500ff00ff00ff00ff00550055005500550055005500550055005050505050505050505050505050505044444444cccccccc44444444cccccccc4444444444444444cccccccccccccccc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33333333ffffffff33333333ffffffff
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa8888aaaa8888aaaa5555aaaa5555aaaa5555aaaa5555aaaa2222aaaa2222aaaa2222aaaa2222aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000
  | 0, 6 => 0xcc00cccccc00cccccc00cccccc00cccccc00cc00cc00cc00cc00cc00cc00cc00cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bbbb3333bbbb3333bbbb3333bbbb3333afafafafafafafafafafafafafafafafafafaaaaafafaaaaafafaaaaafafaaaaafaaafaaafaaafaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaffaaffaaffaaff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff0000aaff0000aaff0000aaff0000aaaaffffaaaaffffaaaaffffaaaaffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 7 => 0xcceecceecceecceecceecceecceecceeccccffffccccffffccccffffccccffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccffffffffffffffffccccccccccccccccffffffffcccccccccccccccccccccccccfcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00cccccccccccccccccc88cc88cc88cc88cccccccccccccccccc00cc00cc00cc00ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc000c000c000c000cccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00cccccccc00000000ffffffff00000000cccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc44cc44cc44cc44cc44cc44cc44cc44
  | 0, 8 => 0xeeeecccceeeecccceeeecccceeeecccceeeecccceeeecccceeaacc00eeaacc00eeeecccceeeecccccccccccccccccccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaae0a0e0a0e0a0e0a0eeaacc00eeaacc00eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececccccccccececececcccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0c000e0a0c000e0a0c000e0a0c000dddddddddddddddddddddddddddddddddddddddd55555555dddddddd55555555cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcfcccccfcfcccccfcccfcccfcccfcccfcccfcccfcccfcccececececececececececececececececcffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccccccffccccccffccccccffcccc
  | 0, 9 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f0a0f000f0a0f000f0a0f000f0a0c080f0a0c080f0a0c080f0a0c080f000ff00f000ff00f000ff00f000ff00f000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeeeaacc00eeaacc00eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeecccceeeeeeeeeeeecccceeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeee00eeeeee00eeeeee00eeeeee00
  | 0, 10 => 0xf0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 11 => 0xfcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfcccfcccccccccccfcccfcccccccccccfafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaaaaaaaaaafaaafaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff0000f0ff0000f0ff0000f0ff0000
  | 0, 12 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ffffffffffffffffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefef0f0f0f0f0f0f0f0fefefefef0f0f0f0fefefefef0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 13 => 0xffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaacc88ffaacc88ffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ff00ff00ff00ff00ffa0ff00ffa0ff00ffa0ff00ffa0ff00ff88ff00ff88ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555ff33ff33ff33ff33ff33ff33ff33ff33ff33ff3333333333ff33ff3333333333ff33ff00ff33ff00ff33ff00ff33ff00ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff00ff0fff00ff0fff00ff0fff00ff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ffffffffffffffff
  | 0, 14 => 0xffff000000000000ffffffff00000000ffff000000000000ffff000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcf0f0f0f0f0f0f0f0fffcfffcf0f0f0f0fffcfffcf0f0f0f0fffafffafffafffafffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00ffeeffeeffeeffeeccccccccccccccccffeeffeeccccccccffeeffeeccccccccffccffccffccffccffccffccffccffccffccffccffccffccffccffccccccccccffccffccffccffccff00ff00ff00ff00ffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ffccffccccccccccffccffccccccccccffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccccccffccccccccccccccccccccccffccccccccccccccffccccccccccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 15 => 0xffffaaaaffffaaaa0000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffff0000ffff0000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff5555ffff5555ffff5555ffff5555ffff5555ffff55555555555555555555ffff3333ffff3333ffff3333ffff3333ffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f00ffff0f00ffff0f00ffff0f00ffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000000000000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000
  | 1, 0 => 0xfffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeeeccccccccccccccccffffeeeeccccccccffffeeeeccccccccffffccccffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffffccccffffccccffffccccccccccccffffccccffffccccffffcc00ffffcc00ffffccccffffccccffff0000ffff0000ffffccccffffcccceeeecccceeeeccccffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 1 => 0xfffffff0fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0f0f0f0f0fffffff0fffffff0f0f0f0f0f0f0f0f0fffffff0f0f0f0f0fffffff0f0f0f0f0fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffccffffffccffffffccffffffccccccccccffffffccffffffccff00ff00ff00ff00ffffffccffffffccccccccccccccccccffffffccccccccccffffffccccccccccffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaff00ff00ff00ff00ffffffaa00000000ffffffaa00000000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffffff00ffffff00ff00ff00ffffff00ffffff00ffffff00f0f0f000ffffff00ffffff00ffffff0000000000ffffff00ffffff00ffffcc00ffffcc00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff00f0f0f000f0f0f000ffffff00ffffff000000000000000000ffffff00ffffcc00ffffff00ffffcc00ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ffaaff00ffffff00ffaaff00ffffff00ff00ff00ffffff00ff00ff00ffffff00f0f0f000ffffff00f0f0f000ffffff0000000000ffffff0000000000fffffcfcf0f0f0f0fffffcfcf0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 2 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a00000ffffffffa0a00000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff80808080ffffffff80808080ffffffff55555555ffffffff00000000ffffffff33333333ffffffff33333333ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffff000000ffffffffff000000ffffffffff00000000ffffffffffffffffffffffff00000000fffffffff0f0f0f0ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000aaaaaaaa00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000
  | 1, 3 => 0xffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcfffffffff0f0f0f0fffffffffcfcfcfcffffffff00000000fffffffffafafafafffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffffafafafaf0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0ffffff00f0f0f000fffffffff0f0f0f0fff0fff0f0f0f0f0fffffffff0f0f0f0fafafafaf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000fffffffff0f0f000fffffffff0f0f000fffffffff0f0c0c0fffffffff0f0c0c0fffffffff0f00000fffffffff0f00000fffffffff0a0f0a0fffffffff0a0f0a0fffffffff000f000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeffffffff00000000ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffe0a0c000ffffffffe0a0c000ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffff00000000
  | 1, 4 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffff00000000f0f0f0f0ffffffffffffffff000000000f0f0f0fffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffff00000000ffffffffffffff00ffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffffffccccffffffffffffccccffffffffffffccccffffffff00000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffffff00000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0fffffffffff0fff0fffffffff0f0f0f0fffffffffff0fff0ffffffff00000000fffffffffff0fff0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
  | 1, 5 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0fffffffffffffffffff0fff0f0f0f0f0ffffffffffffffffffccff00ffccff00ffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000ffffffffffffffffff00000000000000fffffffffffffffffafafafafafafafafffffffffffffffffafafafaf0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f0f000f0f0f000fffffffffffffffff0f00000f0f00000fffffffffffffffff0f0000000000000fffffffffffffffff0a0f0a0f0a0f0a0fffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffe0a0c000e0a0c000ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc000c000c000c000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000
  | 1, 6 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff88888888ffffffffffffffffffffffff0f0f0f0fffffffffffffffffffffffff00000000fffffffffffffffffffffff0f0f0f0f0ffffffffffffffffffffff00ffffff00ffffffffffffffffffffff00ffff0000ffffffffffffffffffffff00f0f0f000ffffffffffffffffffffff0000000000fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffaaaaffffaaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffe000000000001fffffffe0000000000000000fffe0000ffff80001e1ffc007800fe007f003f800f0000003c007f003f801fc00000000001f83c7c003f0f980000000000e38039cf1c673a01fe000007ffffffffffffff00ff000003c0f8707ff81e0c8007800ffe1ffc07fe03ff01c003c00000ffffffffffffffe001e0000007ff01ff80ffc0700ff0000000007fffc0001ff807f800001ffffffffffffffc03fc0000000000000ffffffe0001ffffffffffffffffffff0000ffffffc007f003f801fc00007ffffe000000000000000000000000ffffffff00000000000000007fff00007fffc000000ffe003c007f003f801fc00007e0fc01f83c7c003f0f980000718e3f1c7fc630e398c4000007c0ff81f0e0fff03c190000001ffc3ff80ffc07fe0380007ffffe0003fffe0000ffc0003fffffffffffffffffffe0001fffff800000007ffffff0000ffffffffffffffffffff8000000001ffffffffffffffc000000000f001fc00fe007f000000000007ff01ff80ffc07
  | 0, 1 => 0xffff03e07c0000707c00000c8787800ffe1ffc07fe03ff01c3c3c007ff0ffe03ff01ff80fffffffffffffffffffffffffffff000000000000000000007fffffffffffffffffffffffffffc00000ffffffff0000001fffffffff800000007ffffffffff000000000000000000007f807ffffe000000000000000000000000fffe0000ffff800000000000000000007fffc00f0f0ffe00000000003f801fc00007e0fc01f83c7c003f0f980003f07e00000000001f87cc0001c738e071c01ce78e339d0000e39c7000000003c719ceffff8e31c6000000001c7318bfffffffff00000000fe07ffffffe07c0ff81f0e0fff03c19fffffffffc00000003ffffffffff81f03e00000001fc0f0643c3c007ff0000000001ff80ffffffffffffffffffffffffffffffffffc0007fffc0001fffffffffffe0003fffe0000ffffffffffff0000000000007fe01ffffffffffffffffffffff00fffffffc00000000000000007f800001ffffffffffffffc03fc00000f001fc00fe007f001fe00000000000000000000
  | 0, 2 => 0x1c703ff80e7007fe0280000000001ffc000003ff0000000007fc0ff803fc01fe00e0000003f007e001f000fc0060000001c7038e00e7007180287878001c6038c00c600730083c3c0001f0ffe03ff01ff80e1e1e003ff87ff01ff80ffc070f0f00007c00f8007c001e00fffffffffe0003ffffffffffc0000000000001ffffffff801ffffffffffffffffffffffffff00fffffffff80003fffe007fffffffffffffffffffffffffffffffff0001ffff00007fffffe00000000000000000000ff00fffffc000000000000007f807ffffe000000000000000000000000ffffffff00000000000000000000ffff8000000f0f0ffe003c007f003f801fc78787ff001e003f801fc00fe3c3c3ff8000001fc0000007f00001f83f007e0f1f000fc3e60000fc1f8000078f800001f3000071ce381c700739e38ce7400038e71c0000039c000073bfffe38c71f8e3fe31871cc62ffff1c638c0007f18c0000317fff81f03fe07c383ffc0f067fffc0f81ff03e1c1ffe07833fffffffff8000ffff80003ff
  | 0, 3 => 0xfffffc1f803f078f8007e1f37fff81fffffffc3fffffff07ffffc0f81ff03e1c1ffe07833fffe00000781f00007f03c00ffff03e003c0007003f8000c7fff800000000000000000003fc03fffff000000000000001fe0007c0f8000000000000000000000003c0f8707c0000000000000001e07c0001fc0f003c3c00f800f001fc00fe007f1e1e1ffc007800fe007f003f80000e39c7000e00e73c019ceffff803ffffffc3ffe1fff01ffffc718e3f007fc630e018c5fffe00c01f8e3fe31871cc62ffff03e07fc0f8707ff81e0cffff803007e00c38061c03003fffffffff0fffffff01ffffffffe38fff87ffffff80ffc67f0f0ffe0003ff80ffff801fc7ffffffffe1ffc07fe03ffffc3ffc007ffffffffffffffffe1fe0003fff800fe007f003f80f0fffffffffffffffffffff8787fff001e003f801fc00fe03c3c007ff0ffe03ff01ff80e1e1e000000000000000000000f00fffffc000000000000000780000ffe0000000000000000000000000ffe03ff01ff80000000000007ff01ff8000000
  | 0, 4 => 0xffffe07c0ff8187e0c3f07c20000700e001c0007000380e100000000000000000000000000001c03800000000000000000000000000380000000700000000700000000000000000e03fffc7f8fff1fffc7ffe3f8f600003f07e00fcf03e781f07bffff1c7ffffffffffc3ffe33ffffffffffe38ff8c7ffffffc00038e71cf1c7fc63f1c673bfe0038c71871c01ce78e339dffffffffffffffffffffffffffff8e3ffffffffffe1fff19fffffffffff1c7fc63ffffffffffe38c71f8e3fe31871cc62ffff000000000000000000000000000001fffffffe0000000000000000f1c7fc63000000000000000078e300007fffc000000000003fff80003fffe000000000001e38c00001c73003c3c071800f001fc000e000c000003807007e0f1f000fc3e60000fc1f803f078f8007e1f300000e01c00383c0c0007018bfffc0fffffffe1fffffff83fe1e007ff07fe00ff07ffc01effffffffffc0fffffff81fffffffffffffe07c383fffffffc0003f07e0f03e1c1f01f87cdfffe07c0ffffffffffffffff
  | 0, 5 => 0x38e00e73c71800000071c0001c700739e000e600000000000e38039c00000000001c7000071c000078e3398000000000038e00003c71800000071ce001c000701e380e7000038e00000000000f0007300001c0380070001c000e038400001c638fc71ff18c38e631000000000000000000000000000038e71c0e38039c00000000001c738e0000000078003980000e39c7038000e000701c2007ff1ce39e38ff8c61c7318800038e71c000000000000000000000000071c01ce78e30000000e01c0038e00e700701c27fff8e31c61c7007381c7318800000e01c0e38039cf006032000000000071c01ce000000000000000000000000000000000000000000000000000000000000000000e380000f1c60000000000000000000000000000f0fe3838c0718018fc0e7cd000071ce3800000739e000e7400038e71c00000000f1c673a01e1c70007800fe007f003f80000ffe003c007f003f801fc000071c00000000001e000e60000000000000000000000000000000000000000007800000
  | 0, 6 => 0xfc1f803f00000007e1f300000000001f80000003f00000000000000fc0000000000000001f83800700f1c000e03e40000fc03800707818000e1f100007e0fc00003c7c00000f980003f07e00001e00001f87cc01e1f80007800fe007f003f80000fc0000000780000001f000000000000000000000000000003f0000000000000000001ffffc7f8fff1f0fcfffe3f9dffff03e07fc0f8707ff81e0cffff81f03ffc7c3f3ffc0f0643c3f8e7ff0ffe03fff1fff3e0001c738e07ff01fff8e339d0000e39c703ff80e73c7ffce800071cff81ff007f9e3fce7ffffffffff0001ffff00007fffffffffff871cffff80003ff000000000038e7fffc0000007ffffffffe1c700739ffffffc00038e71c0e38039cfffff3a01ffc738e7ffffffffffffff0000ffffffffffffffffffff80007ffffe1c700739e38ce7400038e7ff0ffe03fff1fff3e0001fffff871c01ce7ffffff0000e39c7038e00e73c719ce800071ce381c700738000000000038e71c00000000f0007300001c738e000000000000000
  | 0, 7 => 0xff9ff03f078ff007e1fffffffffffe1f83c7c1ffffffc03fff07e0ffffffffffffffe01fe000007ffffffffffffff0000ffffffffffffffffffff80007ffffe1f83c7c003f0f980003f07ff0fffe3ff01fffce0001f83f007e0f1f000fc3e60000fc1f803f00000007e00000007e0fc00003c0000000f800003f07e000000000000000000000000007e0f1f000fc0000000e01c003f000e0007e1c200000000001f80000003f00000003f07000e01e38001c07c80001f80000000f00000003e000000000000000000000000000000000001f83c7c003f0f980000000000000000000000000001f83f007e0f1f000000000000fc1f803f00000007e00000007ffffe0000000000000000003f07e000000000000000000000000000000000000000000000000003f078f8007e00000007e00001f83c7c00000f800003807000fc1e3e001c0709fffe07c0f87e0f1f07f03c1900000000003f078f8000000000000000000000000000000000003f00000fc1e00001f87c000003807007e0f03000fc062
  | 0, 8 => 0xfc1f803fe78ff007e1f300000000001ff0073803f00000003f07e00fc1e3e001f87cc0001f83f007e0f1f000fc3e60000e39c7038e00e73c719ce800071ce381c700739e38ce740000000000ff9e3fc00000000001f83f007fcf1f078ff3e60000e39c703fe00e73c7f9ce800071c00000000001e000e600000000000ff8039c01f80000001c738e07fc01ce78e339d00000000003fe00003c7f80000007fcfc01f83c7c1e3f0ff80003fe7e00fc1e3e001f87cc0001ff38e071cf1ce78e33fd0000e39c7038e00e73c719ce800071ce381c700739e38ce740003fe0000001e000f0007f00001c70000000000078003980000000000000000000000007ffffe3fc7ff8fffc61ff3f9bfffff1fe3f1c7fc630e398c41e1ff83ff87fff1ff80fffe70f0f001ffc3ff80ffc07fe038787fe0ffe1ffc07fe03ff01c0003f07e00fffe3ff01f87cc0001f83f007fff1f000fffe60000fc1ff03fe78ff007f9f3fffffffffe1f83fffe03f0ffffffffffff0001ffff00007fe0001f83f007e0ffff80fc3e6
  | 0, 9 => 0xf0f001fffc007f00007fe038078000001e003f801fc00fe0000000000f001fc00000000000000000000000000000000000000000000000000000000000007fc001e003c001fc00fe00003f0000f001e000fe007c00001c7000780000007f003980000000003c0000003f800000000700001e00000000000e00000000000f0000000ffff80001e0000007800fe007f003f80000ffe003c007f003f801fc0000000001e0000001fc00000000000000f000000000000000001ff3fe07fcf1fe78ff3ff0000ff9ff038e00e73c719ce80007fcff80000000000000000003f07e00ff9e3fc01f87cc0001c738e07fc01ce78ff39d00000000003fe00e7007e00000007fc0000003c001e000fe00003f07e00fc1e3e001f87cc0001c738e071c01ce78e339d00000000000000000000000000007fcff81ff3c7f803f0f980003fe7fc0001e000f0007f00001ff3fe07e0f1f000fc3e60000ff9ff038e00e73c719ce800071ce381c700739e38ce740003fe7fc00000000000000000000000007fcf1fe78ff000
  | 0, 10 => 0xffffffffffc007f003fffffffffffff001e003f801fc00fe3ffffff81ff001fc00fe07ff3ffffffffff800fe007f003fff0ffffe003fffffffffffffff87ffff001e003f801fc00fe3c3fc00000fffffffffffffffe1e1fffffffffffffffffffff0f0ffffffc007f003f801fc78787ff001e003f801fc00fe3c3c3ff800000000000000001e1e0000007800fe007f00000f0f0fc0003c007f0000001f07878000001e003f8000000003c3c3fe0000001e000f0007f1e1e1f80000000f00000003e0f0f0001ffc3ff80ffc07fe03f878000001e003f801fc00fe3c3c000000000000000000001e001ffc007800fe007f00000f000ffe003c007f0000001f078007ff001e003f8000000003c003ff8000001e000f0007f1e001ffc00000000007800398f00fffe0003ff80ffc07fe03f8007ffffe000000000000003c003ff800f001fc00fe007f1e001ffc00000000000000000f00000000000000000000000000071c001e003f801fc00e60000000000f001fc00fe000000001f80007800fe0000003e0
  | 0, 11 => 0xf000ffff803f078f8007e1f378007fffc0000000000000003c3c3ff800ffc1ffe0fe007f1e1e1ffc007800fe007f003f8f0f0ffe003c007f003f801fc00007e0fc1ff83c7c1fff0f980003f07e00fc1e3e001f87cc0001f83f007e0f1f000fc3e6f0f0fffc73f8e7fe73ff19fef8787ffe39e003f801fc00fe3c3c3ff800f001fc00fe007f1e1e1c738e071c01ce78e339df0f00000000000000000000078787ffe39e003f801fc00fe3c3c3ff800fe39ff9cfe007f1e1e1ffc007800fe007f003f80000000003f8e7fe7000000078787ff001e003f801fc00fe000038e71cfe38039cffc673a0001c738e071c01ce78e339d0000e39c7038e00e73c719ce8000000001fc700001ff8c003c3c3fff00fe01ff80ffc07f9e1e1ffc007800fe007f003f8f0f0fffc03c007f003f801fc7ffffff1c7e38ff8c7fc73febffc3ff8e3f001fc00fe007f1ffffffc007800fe007f003f8ffffffe00fc01ff00ff807fc7fffffffffe003fffffc00fffffc3ffffff001fc00fe007f00000000007800ffff8000000
  | 0, 12 => 0x3fff80003fffe000000000001e0000001fc00000000000000000000000000000000000000780000007f0000000000000003f00000007e00000000000001c700001e38c0000003fffff0001ffff00007fe0000000000000000000000000000000003fff800000000000000000001e0000001fc000000000000000fc0000001f8000000000000071c000078e300000ff0000000007fffc0001ff80007fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000003fff80003f800000000000001fffc000003f0000000000000fffe0000f1c6001fffffffffffff000000003ff0000000003fff800000000000000000000000000000000000000000000000000000000001e1e1ffffe7ffcfffe7fff3fff0f0ffe003c007f003f801fc78787ffff9e003f801fc00fe3c3c3fffe0ffc1ffe0fff87fde1e1ffff07800fe007f003f8f0f0ffe003c007f003f801fc7878000000000000000000003c3c3fffe0f001fc00fe007f1e1e1ffc007800fe007f003f8
  | 0, 13 => 0xe39c7038e00e73c719ce800071ce38000000000000000000000000fffe0000ffff8000001c7000780000007f003980000e39c7038e00e73c719ce800000000000000000000000000038e71cfffe0000ffff8000000000007fff00007fffc000000e39c703fe00e73c7f9ce800071ce381c700739e38ce7400038e71c0000000000000000000000007fff01ce7fffc000000000003fff80003fffe000000700e01fffc073803f0e1000038e71cfffe039cf1c673a0000000007fff01ce00000000000000003fff80003fffe000000000001fffc0001ffff000000000000fffe0380ffff801fffe38c71fffffe31ffffc62ffff1c638fc71ff18c38e6317fff8e31c7e38ff8c61c7318bfffc0f81ffffe1c1fffff833fffe07c0ff81f0e0fff03c190000000003fff8707ffffe000787800ffffffc07ffffff01c3c3c007ff0ffe03ff01ff80e0000000007fff01ffffffc00fffffffffffff80003fffffffffffffffe00000001ffffffc03fc00000ffffffffffffffe0001ffffffffffffffffffff
  | 0, 14 => 0xfffffc000000000000000000000000000000000000003c3c3fffe0ffffffe0ffffffde1e1ffc007800fe007f003f8f0f0ffff83c007f003f801fc78787ffe39ffffff39ffffff7c3c3ff800f001fc00fe007f1e1e1ffc007ffffe007fffff8f0f0000003fff80003fffe0078787ff001e003f801fc00fe3c3c3ff800f001fc00fe007f1e1e1ffc007ffffe007f003f8f0f0ffe003c007f003f801fc78787ff001e003f801fc00fe00003fe7fcffffe3fcffffffe0000000007fff00007fffc000000fc1f803f078f8007e1f300007fcff81f83c7c003f0f980003f07e0ffffe3e0fffffcc0001f83f007e0f1f000fc3e60000000003fff80003fffe0000007e0fc01f83c7c003f0f980000000000000000000000000001f83f07fff00007fffc000000000003fff80003fffe0000007e0fc01f83c7c003f0f980003f07e00000000000000000000000007ffff1f07fffc000000fc1f803f078f8007e1f300007e0fc01f83c7c003f0f980003f0000ffffe000fffffc00001c738e7fff01ce7ffff9d
  | 0, 15 => 0x71ce381c700739e38ce7400038e71c0e38039cf1c673a0000000007ffffffff8e30000000000003fffffffc0000000000000001fffffffe0000000000000000ffffffff00000000001c03807fffffff80e03840000000003fffffffc0000007fff8e31c7fffffffe1c7318bfffc718e3f1c7fc630e398c5fffe07c0fffffffffff03c190f0f001ffffffffffc07fe038787800ffe1ffc07fe03ff01c000000000ffffffff01ff801fffffffffffffffff80003fffffffffffc0007fffc0001ff807f800001ffffffffffffffc03fc00000ffffffffffffffe0001ffffffffffffffffffff0000000003fffffffc0000000000000001e003f80000000000000000000e38039c00000000000000000000000000000000000000003fff800000000000000000001e003f80000000000000000000fc1e3e00000000000000000071c01ce00000000000000000000000000000000000000001e003f80000000000000000000fc1e3e00000000000000000071c01ce0000000
  | 1, 0 => 0xf0f0ffe003c007f003f801fc78787ff001e003f801fc00fe3c3c000000000000000000001e001ffc007fffffff8000000f0f0ffe003c007f003f801fc78787ff001e003f801fc00fe3c003ff8000000000000000000000000007fffffffff000000000000003fffffffc0000000000000001fffffffe0000000000000000ffffffff00000000001f83f007e0f1f000fc3e60000ff9ff03f078f8007e1f300007e0fc1fffffffe03f0f980003f07e0ffffffff00000000001f83f007e0f1f000fc3e60000000003fffffffc07e0000000000001fffffffe00000000003f07e00ff9e3fc01f87cc0001f83f007e0f1f000fc3e600000000000000000000000000007e0fc1e003f8000000f800003f07e00fc1e3e001f87cc0001f83f007e0f1f000fc3e60000fc1f80000000000000000000000001fffffffe03f0000000000000ffffffff00000000001f80007fffffff80003e00000e39c73ffffffffc719ce800071ce381c700739e38ce74000000000ffffffff00000000001c738e071c01ce78e339d
  | 1, 1 => 0xf0f0ffe003fffffffffffffc78787ff001e003f801fc00fe3c3c3ff800f001fc00fe007f1e1e1ffc007800fe007f003f8f000ffe0000000000000000000007e0fc1fffffffffffff980003f07e00fc1e3e001f87cc0000000007fff00007fffc000000fc1f803f078f8007e1f300007e0fc01f83c7c003f0f9800038e71cfffffffffffff3a0000000007fff00007fffc000000e39c70000000000000000000000001ffffffffffff000000000000ffffffff00000000000000007fff00007fffc000000000003c007f003f800000000000000000000000000000000000000ffffffff01f80000000000007fffffff80000000000000003fff80003fffe000000000001e003f801fc000000000000000000000000000000000000007fffffff80fc0000000000003fffffffc0000000000000001fffffffe0000000000000000fffe039cffff8000000000007fff00007fffc000000000003c007f003f800000000000000000000000000003c3c3fffe0f001fc00fe007f1e1e1ffc007fffffffff003f8
  | 1, 2 => 0xff00fffffc38e00e73c719ceff807ffffe000000000000003fc0000000000000000000001fe01fffff871c01ce0000000ff00fffffc000000000000007f807ffffe00000001e000e63fc03fffff000000000000001fe01fffff870001c000e0384ff00fffffc000000000000007f807ffffe000000000000e03fffffffff000000000000001ffffffffff81f0e0fff03c19fffffffffc000000000000007f87fffffe1ffc07fe03ff01ffc3ffffff000000000000001fe1e003ff87ff01ff80ffc07fffffffffc0007fffc0001fffffffffffe000000000000003fffffffff00000000ffffffffffffffff800000000000000fffffffffc000000000001ffff807fffffffffffffffffffffc03ffffff001fc00fe007f1fe01fffff87ff01ff80ffc07ff00fffffc000000000000007f80000000000000000000003fc0000000000000000000001fe0000000000000000000000ff00ffe000000000000000007f8071ce38000000000000003fc0000000ffffffffffffffffe0000000000000000000000
  | 1, 3 => 0xff00fffffffff800000000007f807ffffe000000000000003ffc3fffffffc1ffe0fff87fdffe1ffffff800fe007f003f8fff0fffffc000000000000007ff87ffffffc73ff39ff8cff7ffc3ffffff001fc00fe007f1ffe1ffc007800fe007f003f8fff0ffffffc007f003f801fc7ff87ffffe000000000000003ffc000000f001fc00fe00001ffe1ffc007800fe007f003f8fff0fffc73c007f003f801fc7ff87ff001e003f801fc00fe3ffc000000000000000000001fe01ffffff800fe007f00000ff00ffffffc007f0000001f07f807fffffe003f8000000003fc03ffffff0000000fe00731fe01fffff800000000000000ff00fffffc3fe78ff3c7f9ffff807ffffe000000000000003fc03fffff0001e000f0007f1fe01fffff800000000000000ff00fffffc3f078f8007e1f37f807ffffe000000000000003fc03f07e00fc1e3e001f87cdfe0000000000000000000000ff00fffffc3f078f800000007f807ffffe000000000000003fc03fffff0fc0000001f8001fe01fffff800000000000000
  | 1, 4 => 0xffff00000038e00003c718007ffff1c00000000001e000e63ffff807000e00038001c0709fffe38c71f8e3fe31871cc62ffff03e07fc0f8707ff81e0cffff800ffe1ffc07fe03ff01ffffffffff0001ffff00007fffffffffff800000007ffffffffff000003ffffffffffffffffff800001e003f801fc00fe3fffc000000ffe03ff01ff80ffffe00000000000000000000ff00fffffffffffffffffe007f807ffffe000000000000003fc0000000ffffffffffff801ffe1fffffffffffffff003f8ff00fffffffffffffc07e1f37f807ffffe000000000000003fc03ffffffffffffff1c673bfe01fffff800000000000000ff00fffffffffffffc0000007f807ffffe000000000000003fc0000000ffffffff0000001fe0000000000000000000000fff0fffffffffff003fffffc7ff87fffffe003f801fc00fe3ffc3fffff000000000000001ffe1ffc007800fe007f003f8ff00fffffffff80003fffe007f807ffffe000000000000003fc0000000fffe0000ffff801fe0000000000000000000000
  | 1, 5 => 0xffff000003fffffffc0000007fff800000000000000000003ffffff800fffffc00ffffff1ffffffc007800fe007f003f8ffff000003ffff8f83fffe007ffff1ce39fffc0739ffffe77fffc00000fffe0000ffff801fffe00000000000000000000ffff000003fff800000000007fff800000000000000000003fffffff1cfe39ff9cffc67fbfffffff8e7800fe007f003f8ffffffe003c007f003f801fc7ffffff000000000000000003fffc00000f001fc00fe00001fffe000007800fe000000000ffff000000000000000000007ffff1c001e0000001fc00e63fffc00000f0000000fe00001ffffff3fe07fcf1fe78ff3ffffffff800000078003c001fc7fff800000000000000000003fffff07e00fc1e3e001f87cdfffff83f0000000000000000ffff0000003f078f800000007fff800000000000000000003fffc000000fc0000001f8001fffff80000000f00000003e0ffff000000000000000000007ffff1ce381c700739e38ce77fffc000000e38039c0000001fffe00000000000000000000
  | 1, 6 => 0x7ffffffffffffffffe0000003ffffffffffffe0000ffff801ffffffffff800fe007f003f8fffffffffc3f078f8007e1f37ffffffffe1c700739e38ce77fffffffff0e00038001c0709fffffffff87ff01ff80ffc07fffffffffc000000000000007ffffff001e003f801fc00fe3fffc00000ffffffffffff801fffe000007fffffff8000000ffff000003c007f003f800007fff800000000000000000003ffffff800fffffffffe007f1ffffc738e7ffffffff8e339d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc000002edb5db5aedb4d4004400000176daedac4000420011000000bb6c4000bb6d14001e0dbc007924fe427f243f800f0000002c925d212e921fc00110000005682c58026d0f980044000001a282694b14473a01ba0000059363a4b5d269b900dd00000240b0505aa0140c80078006de1b6c06f6036f01c003c000003b6c66d6336d35e001e0000004920129009280700bb0000000004db580001af803b8000006490c90976daffc01dc00000000000009b6d5ee0000dbdb7bb6d76d6bb6d5a800006dedbddb6bb6b5db6ad4000036f6de89251252892500000012524a76daedad2000210000049492bb6d20003b6d4a000006de001c923b211d920d400003606c04d81c34025b068000003186360c2c8210618840000003c07a80d0606b2014080000000dbc124804a4024a00000024a49400015b5a00004200000929253248648476dab50000049492800000002b6d4a00000000000c9219210c920d400000000006490c90864906a0000000000324864843248350000000000000000000000000
  | 0, 1 => 0x99990340680000707c00000c8587800db4124806f6024a01c2c2c007ff0492037b009280eefff6d6daddb6bb6b7ffffff77ff9212422494494a24952bbbbbfffffeedb5db5bffffffddddf6d6da76daedada9256beeeef6d6da800000006fffef777779212400000000224952bbb805b5b6a000000008925001111092925bb6c4000ffff940888849492800000006fffca07070b6a0000000000379217811115a0b405682c58027f0f98888ad05a00000000013f85cc22234528a0d14134a78e339d1111a294500000000347194ab3330a1142000000001c73189ddde4ac9500000000cc07caeaaaa07c0fa80d0606f603c19555526a4d4000000037b7e58aaaa81502a00000001980f0441c1c005b50000000001b780e67ff242485db6bb6b5db6bff33bb9212400004db580001af9999edadb400015b5a0000d7cccce484900000000000004ae01fedbdb7fffffffffffffff00ff6dedbf36de6def36df2b807f80000176daedad76daffc03fc00000bb6d76d6bb6d7fe01fe00000449289294492a57
  | 0, 2 => 0x505001cf436d80c6006de02820200024a1b6c0000036f0000c0c007fc0db0037801b600e0404003f006c001b000d80060101001c7030c00c6006180287070001c6030c00c60063008343c0001f0936025b012780e1a1a001bf825b009d804bc010d0d00007c00d8006c001e00fffffffffe00037fffbffffff3331b7b6f0001bfffdfffb5177ffb6b6d5db6ffffddb6bffbb44db5b6aedb324a6edb4505dddfffffeedb7fffeedb5ffeeeef6d6da0001bfff00006bf777724248000089290000257bb00fffffd124a24a5124a005d806dadb400011252000000222212524a76dbffff20002111110929250000dfff8000108b0f0db4002c927f212e921fc58587ff000e493f908ec90fe2c2c36d0000001bc8400006b04445f83f01360f1f0096c3e62222d81b0000068f800001a30888f1ce382c304f38e184e7444470c6180000279c000063b55dc3086150a2ec318514862aaaa1843080006618c0000214cee81a0352058383f500a06666640f81f501a1c1f640283333329692d00005edf8000119
  | 0, 3 => 0xdddd6e0dc29b93c6ca6b74d8eeee81f6ffa97c3a7fd92f06777740f81fd03e1c1fec07833bbba0540ae81f08097603c11dddd03e04340b0705bb0140ceeee81002100482025100a0477401bfb7f449289294492801ba0007c0fa0090404a201400888801402b40f8707c800004222200500ba07c0001d80f00343c00f800f2497c84fe487f1a1a0dfc0079247e427f241b81111c3987040e09e7380198ee7e7803fff9b6c36f61b6f01fbbb8618c3c00798630c0188599dc00c01f0a3ac218714c62cccc01e03f4078703db00e046666003007800c30061803002feff6d7ff0db7bfff01b7ebf5f5e30bff86dbcdbd80dbc477878b6a92836d80def7921781f9fc90ffe1b6c06f6036f95c3ffc007ffbfff77ffbbffffe1fe0003ffdb6dbad6dd6d7f80f0f6dfffdfffbbffddffed78787b6f920f6d9ddaceeda6bc3c3c007ff0db6037b01b780e1e1e002480492012900928070f006dfffd124a24a5124a000780000ffe09240252012500030300036f0db6037b01b780010100012506db01bd8000000
  | 0, 4 => 0xcccce07c0f3818ee0c7707c20000700e001c0047002380e100002004000800020001004080001c03800200008000400000000200400380000004700400000700000040041002080e03fffc7f8fff1ffdc7fee3f8f666663f07e18fce23e711f07befef1c7fffb7df6dec3efe33ffffdf7befc38fb0c7bfffbde6666ab556e1c7d863d1c652bdc2238c71ad55575adaaa79deeee7defbfdf7ff7bdfbeef577770e37dfcbafb2d61d7718bbbb8f39e7e1c7d8635efb9c5dddc38c71f0e3ec31871cc62eeee10020204144108208421444424a495efbffbde4000422222021042e1c7d8630000000888849492f0e320006fffca0444424a497df790001fbee502222021043c38c80001c73083838071800e041d8000e080c044443807015e0f17009bc3e622227c0f809f0787804be0f111110e01c0438380c0047018b7f7c0ffffddbe1f7fedb783fa5a407ff06ec40fb276d801effffdbfb7f40feffffb01fafffffdbfb7fa07c383fffffbfeaaaad55aad03e1c1f33f85ddbbfe07c0ffdbfbf6fffb7fff
  | 0, 5 => 0x1111e39c7078e09e73c719ce8888f1cc303c704f39e288e7444470c6181e38279ca10463a2223c728a0f1c134a78e339d1111a2945078e00843c7194a8888f1ce203c504f29e388e7444478e4101a282694f14473a2223c4388071011c848e239511118e71cda38b28c61c731a8888c1082010400421020885444038e71c1e38279c60822102221c738e0b0c12c678613981100e39c7038408e214709c208f771ce394aaaa294955618844038e71c0410010840820000000c31860f1c13ce78e31880000e11c2078e09e70c701c633332a95523c704f385c735a844450e21c1e38279ce0062320000821040f1c13ce100010800000000002080084000000000002084100820021000000000000821041e380000f1c61000000000000410000040820001e1ee3838c4e38939fc1c7cd0888f1cc3024104f39e080e7444478e51412082484f1c673a21e1c70005924ba427d243f81010efe001c923b213d921dc080871c00024104909e080e60000104000120824842000210000041000090400007820080
  | 0, 6 => 0x2222b41680bf0100004fe17300001202405f80800027f02800000000002fc0400000000004041f83801720f1c009e43e42222fc03808f07838049e1f111117e0d804483c7c02490f98888bf05a02241e08013f87cc41e1f80005924fa425d243f82020fc0000890782004921f010104800000002000000009008003f0000000080000000001bbbbc7f8fef1f1fcffee3f9ddddd83f07f60f8787fb41f0eeeeea1f43fbc7c7f3fd80f4647c7f8e7ff1fbe27fff1f7f3e3233c73af0fdf13fff8e339d1515e39cf47ef89e73c7dfce8989f1cff83f704ff9e3ece7eeeef6d6da0821bfff81046bf7777b6b6d0f1cdfff900035f888849492878e6fffc8000843bbbfbdf7a3c704f39ffffffd55579ef3d1e38279cfffff7a23ffc738e5fbebbef7df7bff1111effdfdfbebbef7df7bde8888f7fefebd755f7bebade7444478e77f1eba27bdf1d6f3a2223cf79e8f1c13ce7bef7bd1111e39c7078e09e73c719ce8888f1ce383c704f39c30cc7444478e71c1e38279cf1c673a2223c738e0618018c60c3215
  | 0, 7 => 0x3333ff1fe0bf079ff04fe1ffbbbbff5fea5f83c7c1bffffdc8bfff07e0bfedf7f6bbfd7fe45ff202405db6bb6b5db6bff2222fdffbdff6fbfb5dfebf711117effdedfa7d7d2aff5f98888bf07ef2fd3e3e913fafcc4445f83f017e0f1f009fc3e62222fc1f80bf070d804fe17311117e0fc05f83c7c027f0f98888bf07e00d81836001b048c4445f83f017e0f1f009fc3e62222f41e80bf058f004fe1f311115a0b405f82848027f0b98888bf07802f41e3c013e87cc4445f824015a0f16009b43e62222b41200ad0509004da17311114809005682c58026d0f98888a4048009010240012048c4401f83f017e0f1f000481002200fc1f80bf0304804fe05011007effde8925125289250008803f07e004808120009000044012024000000000000000000006c0d80bf078f804fe0d010107e04805f83c7c02490f800003a07402fc1e3e011c0708aaaa9552a97e0f1f06603d110000480900bf078f8000008000002404800901024000000008083f01202fc1e08013f87c04444780f017e0e03009fc0e2
  | 0, 8 => 0x2222fd1fa0ffe79ff0cfe1f711117a8f507ff2cfb867f0fb8888bf07e02fe1e3f013f87cc4445fa3f417e8f1f409fc3e61111e39c707ce49f73c719ce8888f5ceb83d714f79e38ce740001242483ff9e7fc20002104445f93f21ffcf1f079ff3e61111e79cf0ffe19e73cff9de8888f3c82076d0cd29e6d8ef40001943283ff8679c33f83502223c738e1ffc33ce78e339d0000248490ffe10003cff85019197fcfc07f93cfc9e7f0ff8c88bfe7e02fc1e3e053f87cc6263ff38e1f3cf3ce79e73fd3131f39c7078e49e73c719ee8888f3ce387cf0cf39e79cef4c0c3fe0003249e484f2487f02021cf0001924324279243b80000650000c9219210c920d477777e3fc7df8ff7c63ff3f9bbbbbf1fe3e5c7d9630eb98c45e5ff83ff97fbf1fd89fffe72f2f901ffc36dc0dec06df239787fe0ffe1b6d06f6036f01ca8abf07ea2ff7e3fb13f87cc4c4df83f297fbf1f009fffe62323fc1ff0bfc78fe04ff9f3ddddffaff45f83fffe27f0ffeeeef6d6da0901bfff01206bf5555fabf517e0ffff89fc3ee
  | 0, 9 => 0x87874956d7c927f21086de87c07824a001e493f9097490fe2020125000f249fc84200021101000000040008800000000080004940010002200000000038387fd001e493c909fc90fe18183f2800f249e080fe487c0a0a1cf400792432427f243b8404065a003c9219213f920d40000728001e490c9086490ea1111092925f2484000ffff94081e0494007924ba427f243f840406de003c923b213f920d42020125001e4908001fc90280000000000f248400020000006667ff3fe1ffcf3fe79ff3ff3333ff9ff07ee69ff3c7d9ef9999ffcff81b6306f1836c95ccccffc7f83ff9e7fcb3fc7fe6667ef3de1ffcb3ee79ff3ff3333f71ee0ffe59f72cff1ff9999ffc92076d3cda9e6d8ffccccff87f02fe1e3f093fc7ee6667e73ce0f9c93ee78f33df33339212402484094204912b99917fcff87ff3cff8e7f4fb8ccc3fe7fc36d9e5acf2da7f06645ff3fe17e8f1f429fd3e63311ff9ff07ae29ef3c759ce9988f9cf383c704f39e38ce74cc03fe7fc0490812840920000000db1b61ffcf3fe79ff1a8
  | 0, 10 => 0xf7f7fff6d7c927f213fffffffbfbfff921e493f909fedafffd7d7ff815f249fc84fe4fff3e7e7ffe487924fe427f243fff0ffffe003edb7fb5bfdb5fff87ffff001f6dbfdadfedafffc3fe48000bb6d76d6bb6d7ffe1e1ffdb7fb6dfed6ff6d7f8f0f0ffedbfdb6ff6b7fb6bfc78787ff001e493f909fc90fe3c3c3ff800c0019800cc004a1e1e1ffc007924fe427f243f8f0f0ff4003c927f212e921fc78786da001e493f9095000d63c3c3fe000b249f484fa487f1e1e1fc0005120f8404d243f0f0f0920dbe124c44a6224b2878784900016492e9097490fe3c3c2480008001100088004a1e181ffc007924fe427f241a8f0a0ffe003c927f211d921f478407ff001e493f908c800423c0c3ff8007249ec84f6487f1e021ffc00290456427a20398f00fffe00124922949149403f8007ff6de892512528925003c003ff8007248ec847648351e001ffc00200044002200000f00092000000000000000000686877f001e493f909fc90ee30301b7800f249fc84fe483514141fa8007924fe4219243e8
  | 0, 11 => 0xf222ffff81bf07af815fe1f379007fffc0890112408920003c3c3ffa40ffc9ffe4fe487f1e1e1ffd207b64fed27f243f8f0f0ffe003ed27f213fda1fc31317e5fc1ff93c7c1fff0f99898bf07e0afc1e3e09bf87ccc445f97f037e0f1f02bfc3e6f1f1fffc73f9e7fe73ff39fef8f8fffe39fcf3ff39ff9cff7c7c7ffc10fa69fe94ff4c7fbe3e3e738e4f1c9bce7ce33ddf1f19210422084484224112af8f87ffe39ecb3fb19fd94fe3c3c3ffa08fe79ff9cfe487f1e1e1ffd047b2cfec67f243f88080494823f9e7fe7080008478787ff001f4d3f909fe98fe145479ef1cfe78679cffce77aa2a3c738e4f1c13ce7ce339d5111e7bc7178e09e73d719cea020125209fcf08001ff9c283c3c3fff00fe49ff84ffc87f9e1e1ffe007d24ff427fa43fcf0f0fffc03d927f613fb21fc7f7f7ff1c7e79ff9cffcf3febfbc3ff8e3f2cbfca5fe58ff1fbfbffc087936fe4b7f26bf9fcfcffe00fc93ff21ff927fc7dfdfffdb5e493fffffc90fffefc3ffedaf249fdadfe487f11110929257924ffff9000108
  | 0, 12 => 0x444424a497fff90003fffe50222212524bfffc8001ffff281111092925cdb60000cdb78008888494007db620007fb68a04444240482bf9100026ff45022221042093e780001f3ce20111112524a8924adad8925210888800000449200004492800440024a497fff90001924a00222012524bedb48001fdb52811000929256fd2400057fa940880049492af5d00007aeb48044bb24a495124cdb59124bafa20036f6deedb5db5aedb56a1100092925449200004492800880000000000000000000000404024a003fff90003f920500000120241fffc800067f0280000082104fffe4000f1c61006667242487fff200010002570000000003fff900008000000000000001124800000000000000000000449200000000001e7e7ffffe7ffcfffe7fff3fff3f3fff243eda7fb53fdb1fff9f87ffff9edb3fb59fdb4fe3cbcbfffe0ffc9ffe4fff87fde5e5ffff07fe4fff27ffc3fef2f2fff203ed27fb13fda1ff797949090112022481124095bcbc3fffe0f6c9fda4fed87f1e5e1ffe407924fe427f243f8
  | 0, 13 => 0x5555e7bcf77ef89e73f7dfceaaaaf3de7b9b6c06319b6f85555569ad35fffe4210ffffd6aaaabcf6087db6334a7fb6bbd5555e39c727cf09e73e79dceaaaac1082112480421124a85555139ef3dfffe4108ffff940aa894d69affff20007fffca05511e7bcf5ffe99e73dffbdeaa88f3de7abd744f39ebade7554039ef3d4492010844928008888cb596ffff33ce7fffda8444424a497fff90843fffe500000728e51fffccf3867f0eb044478e71cfffe679cf1c673a0000821047fff33ce10001085454a6a497fff90003ffff58222232d24bfffcc909ffff6a1111192b25fffe6380ffffb41dddc79cf3ffffec31ffffce2eeee1c638fa79f618e3cf63177771e73cfcbafb0c69d7718b77749f93ffffe5c1fffff973bbba4fc9fea5f0e0ff64bc19cccc25e4bffff9707ffffe5427a7925ffffffc86f7ffff29d3d3c007ff8db6037b89b780e9898495b7ffff21bdffffca07777b6b6d7fff90003ffff7bbbbbdb5b6a89240001bfffbdd13fc92925ffff76d6ffffffe8888dbdb7ffff76d6ffffda8
  | 0, 14 => 0x88006dedbd124a24a5124a00440024a494892512520000003dbdbfffe5ffffffe4ffffffdededffe407db6ff627fb6bfef6f0ffff97db6ff693fb6bfc7afafffe7bffffff39ffffff7d7d7ffc10fb6dfe94ff6d7fbe9e9ffc92fffffe427fffff8f4f4b6a497fffd4003ffff787a7a7ff001f6dbf909fedafe3d3c3ff925f6dbfc84fedaff1e1e1ffc007ffffe427f243f8f0f0ffe003edb7f213f921fc78787ff001edb7f909fc90fe1dddffeffdffffe7fcffffffeeeef6d6daffffa1287fffef77777fe1fc2bf978fc26ff5fbbb917fdffadfa7c7d0aff5f99999bf2fe5ffffe3e0fffffcccccdf97f2f7fbf1f06ffffe66666b4b697fffd0903ffff7333337e0fc15fcbc7c137faf99999a4048089250240892548ccc89f97f2ffff60907fffca06644b4b697fff90003fffe5033117e5fcadfa7c7c0aff5f999803f2fe54492812044928008888d95b2fffff1f07fffda02222fc1f82bf978f804fe1f311117e0fc0dfa7c7c027f0f999193f2925ffffe080fffffc0aaabcf79effff33ce7ffffbd
  | 0, 15 => 0x99998210422494494a04110acc88f5eebcbd755f7be38ce7664478e71c1e38279cf1c673b1110d39a77ffffffff8e3188888849492bfffffffe841084444434e69dfffffffec10442262632d24affffffffa0006311111d2ba57fffffff98e038c8888c9592bfffffffc84018677772eb5d7fffffffe5c735abbbb8718e3e9e7da730e398c5bbba97d2ffffffffff603d198f8f495ffffffffffc86de87c787a4affe9b6d16f6036f01e32312536fffffffff21b7a117777b6b6d7fffffff900035fbbbbdb5b6a2496fffc0001afc47fa4a495ffffffff76daffe23fc00000bb6d76d6bb6d7ff1110dbdb7ffffffffbb6d5a8888849492bfffffffc800084444424a495fffffffe400042222212524adfbfbfff200021111109292566dbcdbd80000008888000003fffd4948800000444424a001f6dbfdac4000422222120240afe5f3f200002011110821044f9e9bef1000108888800000224944948000000444024a495edb7fb5a400042220012524a6fd3ebe900002011000929252f5d57de9000108
  | 1, 0 => 0xf8f8ffe92bfffffffff921fc7c7c7ff001f6dbfdadfc90fe3e3e2480008925125288004a1f111ffd257fffffffb200108f8f0ffe92bdb6ff6b7f921fc7c787ff001e493f909fc90fe3e003ffa4a4492892944000019190dbd257fffffffff241a8c8c849492bfffffffea00084644436f495fffffffec800422eeef6d6daffffffffa1246bf7777fc3f857f2f9f949fe3f7bb22ffdff9bf4fafa54fe9f355557eafd5fffffffe67f0fbaaaabf57eaffffffff21b069d5555fabf577fbfdfd89fc3e6aaaafd5fabfffffffccfe1f755556cad95fffffffe4240d3aaaabf47e8bffdf7fe33f87dd5555f83f057f2f9f909fc3e6aaaa9012022494494804812355507eafd5edb7fb5a65b0fa2a88bf57ea6fd3ebe913f87cd5445f83f017e0f1f009fc3e6aa00fd5fa9124a24a4024000444436a6d5fffffffe67f06a22221b536affffffff20902115151fa9257fffffff99243e89999ebdd7bffffffffc719ceccccf5eebdbf7f7fffe38ce7666672d65affffffffa10463b3333c738e4f9e9bef78e339d
  | 1, 1 => 0xfcfcffedbffffffffffffffc7e7e7ff6dffffffffffffffe3f3f3ff800fb6dfed6ff6d7f1f9e1ffdb7fb6dfed6ff6d7f8fc00ffedbd124a24a5124a0077777effdffffffffffffffbbbbbbf7fefeff7fbfbdffffcddddd696d2ffffa9297fffee6eeeefc1f82bf97cfca6ff5f377117effdedfa7d7d2aff5f9b7777bff7ffffffffffffff7bbbbb4d69affffa9297fffeb5dd00effdfd124a24a5124a00666636f6dfffffffffffff6a33331b7b6fffffffffedb7a119998dbdb7ffffedbdffffca0cccc6dedbffffffffffffed4666636f6df9b6f36f79b6f0033331b536affffffffbbfd3519998929257fffffffd492908cccc24a497fffd494bfffe50666636f001f6dbfdadfeda6a33330000008925125289250019910dbdb7ffffffffbbfd5a8cc886dedbffffffffd924a84664424a495fffffffe40004233111b7b6ffffeefbdffffb519888dbdb7ffff6494ffffca0ccc06dedbfdb6ff6b7fb6ad4660036f6de892512528925003ebc3fffeaf6dbfdadfed87f1f1f1ffd257fffffffff243f8
  | 1, 2 => 0xff11fffffd7aeabef7d75bceff88fffffe996516738b2d857fc464849008200210810442bfe01fffffaf5d57deb249508ff00fffffd32ca2ce5124a007f887ffffead355b5be9a5e63fc03fffff569aadad6492a11fe01fffffa74955d4aae9784ff00fffffd324a2ca5164b027f807ffffe8d255352a9a5e03ffbbfffffc597996b4cb3885ffbbfffffea5f4e9ff64bc19ffddffffff12da64ef325e08ff87fffffe9b6d16f68b6f01ffc3ffffff4db68b7b45b780ffe1f243ff86db01bd80dbc07ffbbfffffd124efffd124bafffddfffffe892736f6892595ffddffffff44928929dfffdeffeeffffffa2494494e6dbe57ff33fffffd124a24a5124b2bff807ffffeedb5db5aedb56a3fc03fffff76daedad76dab51fe01fffffa2494494a249400ff00fffffd124a24a5124a007f807ffffe892512528925003fc036d6da449289290000001fe016d6daa24900002249400ff00fff241000220011000007f8079cf38082002108104003fc0248490324864843248351fe0124248000000000000000
  | 1, 3 => 0xff00fffffffffb24a5924a007f807fffff9b6d12528925003ffcbfffffffdbffedfffaffdffe5fffffffedfff6fffd7fefff2ffffff364e6da736cb2b7ff8fffffffdf7ff7bffbdff7ffc7ffffffefbffbdffdeffbffe3ffe487d34ff4a7fa63fdfff0ffffffdb6ff6b7fb6bfc7ff87fffff892732539925943ffc3ffffff6dbfdadfedaff1ffe1ffedafb6dfe427f6d7f8fff0fffe73d967f633fb29fc7ff87ff921e493f909fc90fe3ffc2484908001100088004a1ff81ffffffb6dfed6ff6d5a8ffa0ffffffdb6ff6b5db6bf47fc07fffffedb7fb5ac925423fd43ffffff6daedadfedaf71fe81fffffe2494494e649400ff33fffffdffefbff7dffbffff99fffffe9b6716f38b6d95ffcc3fffff76dbedadf6daff1fe01fffffbb6d76d6bb6d5a8ff22fffffdbf4fafa55febf37f917ffffe9b2716d28b6591bfc8bf87f02fc1e3e013f87cdfe4524248048081200090246ff00fffffdbf4fafa5124a807f807ffffe9b2716d28925003fc03fffff6fd2c92957fa941fe41fffffa249c494a249640
  | 1, 4 => 0xffffb296527cf4494be79d6bfffff9c921365a6dadf2caf7fffffc87908f2533d299e57afffff3ce79f4f3ed39c79ee77ffff93f27f64fc797fb49f2fffffc90fff1b6e26f7136f95fffff6d6da8925bfff89256bfffff6d6dac49289296fffef7ffff921242edb5db5aedb5ffffffc9092176daedad76daffffffe484908925125289254afffff24248449289294492a57ffccfffffffffffffffffed47fe67fffff9b6f36f79b6f003ff33fffffffffffffffffb51fff1fffffffffffffff6d7f8ffaafffffffffffffddfebf77fd57fffff9b6f36f68b6591bfe67ffffffffffffff5d6f3bff33fffffe6dbcdbde2cb615ff88fffffffffffffd924a847fc47fffff9b6f36f68925003fe236d6daffffffff2000211ff1124248449289290000000fff4fffffffffff6b7fffffc7ffa7ffffffffffb5bfffffe3ffd3fffffcdb79929cdb7ca1ffe9ffe487db6fe427fb6bf8ff44fffffffffb24a7fffe507fa27fffff9b6d12539b6f003fd12dadb5fffe4000ffff941fe8924248449200004492800
  | 1, 5 => 0xffffdb5b6bfffffffea495afffffedadb59b6f36f7124a95fffffffdb5fffffed6fffffffffffffedaffffff6b7fffffffffffebfd7ffffcfcbfffffbfffffbdf7bfffeefbdffffffffffedadb5ffff5252ffffdefffff6d6dae6db892966dbe57ffff921243fffd494aa4952bffffc909219b6e24a5124a95ffffffff9cff7dffdeffef7fffffffffce7fbeffef7ff7bfffffffff243edb7fb5bfdb5fffffffff921924b34a59a4a95fffffffc90fb6dfed6ff6d7ffffffb6a487db6ff6b5492b5fffffdb52432496694a24952bfffffbd921f6daedadfedaffffffedac90fb6d5252ff6d5efffffff3fe5ffefbff7dffbffffffff9242edb7db5bedb5fffffffb892176daedad76daffffffff87f0afe5f3f29bfd7effffffc3f846d2c9b944daa57ffffda1b42bf97cfca2495abffffed0da11b4b26e5124a95ffffed85b0afe552529bfd5effffffc24855b2f9694db6bf7ffffb61242ad95494a6db57bfffff9cf393e7a6fbdf3cef7fffff4c6989f3d37dea9256bfffffa634c469a89ad4492a57
  | 1, 6 => 0x7fffffffffffffffffdb6fd7ffffffffffffffdb7bffffdefffffffffffffffffffffffffffffffffffbfdfefef7ffffbffffffffffbf7f7ffffbeff7ffffffffffcfb7bbfbddf7faffffffffffe6dbcdbde6dbe57ffffffffff36de6def36df2bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6dbf5fffffffffffffffffffffffffffffffffff9b6f36f79b6f95fffffffedaffffffffff6d7fffffff7bef7ffffffffcf3bdf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa51308ca68491d308caaa4
  | 4, 0, 0 => 0x29430cf88ca685a51eb67d309a164755a944ae325a52474d9308c969491d0b4c232591cc33e232aa96477ad9f4c2aa5
  | 5, 0, 0 => 0xa5247559154c2326a51eb67d309b6676a5247849c04363263e0c3a522e4c93d6a51eb30d9f3e2686a52473e0c34da3263e0c37ad9fb1ec36558c367deb8e6c2691d5667e947ad2b6a52477ad9f4d9306a524730cf842e32691d56a50c347a326a524750130702326a52477ad9f42d30691d563ca942f6326558c37ae2ea50f26
  | 5, 0, 1 => 0x91deb30d9f3e2aa6a5247559306ca326
  | 6, 0, 0 => 0x1eb558c371a83ae19eb558f830ec76fab97002947ad9f558f82c980091deba50b9144f06002477ad9fa50923c1800558f830e32adec767ad563e0c374247b1dc003e0c37ad9fac6c76a52477ad404c19f701c00558c33e19f0e2c260029491d9f30cf84fd800558f830d9f89ebe60024767d5630cf80e580067d5630e0ca2abf691d56a50bd3e0de8c9c00a51eb67d563e0946
  | 6, 0, 1 => 0xa51eb67d384c24799dc007ad9fa5247304f063e0c37ad9fa522e9ddc007ad563e1bda8ac76002947ad9f559309599563e294b1cc267e327002947ad9f4917297da9491cc34361267e3270024767cf88021eafd800a524767cc33e06b691d56a519f7acc3479cf830deba522e559327558f830deba522e8c1c00558f830ec78c6b960019f558c33e215b1d800a51eb67d30962776
  | 6, 0, 2 => 0x558f830deb67e2eb09d5630d9f7ae22a5237791cc33e13d8ca94ab5e9491cf8500c3702327002947ad9f4925f9dd80091deb67e944a89e6a515691d9f30d308a1c0091d9f7ad5630c7f60019f558f8b1e02afd800a52477ad9f5589860029491deb67cf829da9491deb30d9f3e10b73e0c37ad9f91e94b0dc00a524767d5630c816000f830deb67c65b0995630d9f37a12afec77
  | 6, 0, 3 => 0x558f82f59f8ca94b1dc0091deb30dcbaa6b360024767cf8802b3afd800558f830e2cae6c76001563e0c37ae2eae5a4730cf27ae32a52b370024755a9467d2c83d8f830deb67ec5b1ecc7001563e0c37ae24b098007ad563e1b6a0eb86002947ad563e0c364d8f830deb67e94552467001563e0c38c98bb099563e19fa522e30cac7558f830ec767e31b11c0091d9f3e203a86b36
  | 6, 0, 4 => 0x1eb3e247a50c16799563e1eb67e942fe467000f830deb67ec2b198003e0c37ad9f8f2c2691d5630cf28ca94afdcf830d324f632a52c770029491d9f7acc3211a9491deb3e19f30d367558c33e19f8cac2b11c007ad9f3e0c300a9660029491d9f558c3391800a52477ad9f5589f6a524755a12701308c9cf830deb67e23a52c770029491d9f558f8255a9467deb30d3091e6f7
  | 6, 0, 5 => 0x558f830deb8ba94ae5c0067d563e201a8ac76000f830deb67eb3b0980091deb67d563e0b760015630cf88928baf98007ad563e1bd97aa26558f830dc07aec5b1dc00a51eb558f830c536002947ad9f3e0c31a1800558f830d9f7aec260015630d9f7ae36b0980091deb67cf830d4f6001563e0c38b282ae580091d9f7acf0a50b960029491d563e0c36318003e0c3a52c7679ea6
  | 6, 0, 6 => 0x29491d9f558f82b98003e0c37ad9f506c263e0c37ad9facec5b1dcf830deb67e47a52757a51eb55a4765530701c00a51eb67cf830d4760019f7ae94b1cf63058f830deb67e948bacc7001eb558f8b1dbfae580067d5630e12a9ec763e0c37ad9fa522e8f9c0091deb558f830d996001563e1eb67c90b098f830deb67e94b1e2f70024767deba50ba3c1800a524755917819cd6
  | 6, 0, 7 => 0x19f558f880ea1b1da9491d562b0de4c2327001eb67cf830ec7a558007ad9fa50b9088f063e0c37ad9fa5246505c007acf8a5247678b96a52477ad9f558f830de9491d4030d3067e327001eb67d563e0c308d8007ad9f558f830e416001eb67cf830ec7a59800a52475591784a32691d567ad9fa50bf3d1cf830deb67e22a52b17a52477ae1267dc0435c0091d9f3e175806a26
  | 6, 0, 8 => 0xf830e47a519e7a9a9491d567ad9f4c1b270019f558c3832bfb1d80091deb67cf830c666a5247558c33e1158c9d5630d9f7ae948ba3973e0c37ad9f8ba94acdc0067d563e20197aa26000f830deb67e77b098007ad9f3e0c303ec76558c33e2947ad9f8b9c0067d563e200afec763e0c37ad9f50694b09cf830deb67eb191ec77558f830ec767e31afde9491d567ad9f455307
  | 6, 0, 9 => 0x19f7ae47a50f6305a9491d563e0c36ca32791d5667cf2a51eb2f5c00558f830deb67c0363e0c37ad9fa522e505c0067deb3c0b9a52c76001eb3e294b1cc167980091deb30d5672ea460024767deb3c0102e58007ad5630dcaa0ab96002477ad9f3e294459800a5247558f830c556
  | 7, 0, 0 => 0x29467deb558223e12377ad9f558f830d2791ec780019f558c30e2943e266700294558f830d9189e837001eb67d563e010038907a52477acf85019f30dc08002477ad563e0c314ab97002477ad563e0102a5c070029491deb67cc3558db70029491d9f7ac7d289777002947ad9f3e0c391d2570029467deb558e948e677002477acf867d56a516c70024767cf8196947ae0070029491cf830d9f5596070024767deb30d563c0107
  | 7, 0, 1 => 0x24767d5630cf8a51f770019f558f87adfea52c770019f558f87acc3a528c7001563e0c3146947ae8a70029467d5630cf877a8b70019f558c30e07da52c770019f30cf87aebfb1ecc70024767d5630cf80de9870024767cf8558a2a52017002477ad9f3e294558c5791cc33e1eb4f59fa52ad80029467cc30e2473e1817001eb67cf830c65902c77558f830deb8ca94b1ecd80019f558f8a51eb8028a70029491deb3e0c3144657
  | 7, 0, 2 => 0x558f830deb67e94b16468001eb67cf830c1091e52700294558f891d9f6d8387002943e0c367d5691e1670019f558f8a52c77acc270019f558c33e2947a2ce7001eb67d563e0c300a4077ad563e19f30e9491dbe80024767deb30d1fa52b370024767cc33e29401c38791d5630cf884a32a52b980024767d563e2947adf570024767d5630c103e20e70029491d9f30d0d7ae127002477acc33e1cba52b37002477ad9f2407da52b37
  | 7, 0, 3 => 0x2947ad9f3e0c3962777001eb558f82a5c0a52c770029491cf830c514f6207001eb558f830c10088517002477ad9f3e29430ca37001eb3e0c3a519f91e7470024767cc33e06578ebf7001eb558f830c51142c770019f7acc3558f0a52c7791d563e1eb67e94b14bf80029467deb5587d91d237002947acf830e47050517002477acf867cc3a51bc70029491d5630d1f67e327002477ad563e294669c070019f558f87acc391ea07
  | 7, 0, 4 => 0x2477ad9f3e090536b37001eb3e0c3a52c7b319e70029491deb67d5630d0370029491d563e0510e0907001eb67cf830e9455a767001eb558c3a52c767dcc70024767cc37acf8a51537002477ad9fa50c34a5757001eb67cf8a50c35d65e70029467cf87acc391d70791d563e19f30dfca52bf80019f558c33e1e3a2abf7002477ad563e29430ccd7001563e0c3a524767e31700294558f830e2791e83700294558f82424767e277
  | 7, 0, 5 => 0x1563e0c3146477aebe70019f30cf8196947ae8a7002947ad5630d9f7166770019f558c3a520e91e677001eb67cf830c100395770029491deb3e0a267d6d7001eb67cf830e52a52c77002477ad5630c101447d7001563e0c37ad9f91ec2700294558c33e19f8883870029491d563e0c315a32700247558c37acf8a523870019f558c33e20ea52c77001eb3e0c391d9faceb8791cc33e19f8cab3a52bf8002947acf830d919de837
  | 7, 0, 6 => 0x247558c3146947ae0c70024767d563e01030e0170024767d563e2947920370029491d9f5589038e1270019f7ad56a50f84a2667002477acc367cf8a517b7001eb3e0c314647a52cc7001eb558f830e4767d9270029467cf8242477ae1b70024767deb30cedaa6b370024767d56a51eb8020c70029491d5630d9f3e20670019f7ad5630e943e0ea70024767deb30e943e1837002947ad5630e47655cd70029491deb5599f240e07
  | 7, 0, 7 => 0x1eb67cf830c100886570029491deb67d56269307001eb67cf830e409cac770024767deb30eb33c0107002477ad9f558c3a50f170029467d5691deb30d267002947ad9f3e0c355a567002477ad56a50c34a5bd791d563e0c32b232a52b98001eb558f8a50c36f65e791cc33e13d67e32a52b380019f558c33e294038387001eb3e0c31469491e727002477ad9f55a9430c6f70029467deb558c305ce97001eb67cf830e40b1ecc7
  | 7, 0, 8 => 0x29491d9f3e0381949070029491d563e0c3131f070019f558c33e2947ac1270029467d5630cf8045de70024767d567acc3a52147002477ad9f3e294accc570024730cf8a51eb87a2b7001eb558c31447da52c77002477ad9f3e0c3ace9a7002947acc3146473e1817002477ad563e0c3a51d07001eb67cf830e9491c167001eb30e9467dca91e777001eb558c3146943e2667002947ad9f3e09091e777001eb67cf830e479c6cc7
  | 7, 0, 9 => 0x1eb67d563e0c3042477001eb67cf891cc3a5278700247558c33e038662b970024767d5630de3832bf7001eb558c3a519f3c82270029491deb558f810ca97001eb67cf891e949dcc170019f558c391cf87aea67002477ad5630e943c9cd70019f30cf877a8ba52b370019f558c33e2477ac0570024767d560e29430d29700294558c33e24767da2700247558f830d988b2b97001eb67cf830c1091e497002477ad9f3e2942e6b57
  | 7, 0, 10 => 0x19f7acc3accf0a52c77002947acf867cc34e022700294558c33e03891e247a51eb67cc34e2473e2678001eb558f830d9f912c770024767deb30c101947d70019f558f830e01a52c77001eb558f830e83646b870029467deb30c7d5127770029491d9f558907ad1f7002947ad563e24767c447002477ad9f3e0c302eb37002947ad563e2476d8517002477ad56242943e1cb70029491cc33e13d67e1870019f3e2947acbd91e777
  | 7, 0, 11 => 0x558f867cc3701ebafec780019f558f8a52c730de970019f30cf80403891e777002947acf867cc391e6d70029491d9f30cf84f6047001eb67cf830e76a52b370019f7ad5691cf8a512270019f558c3a50f87ae6270024767cc3196947ae0c7558f830deb8cab9a52c780024767deba50f83c0b97001eb558f830e9467c4f7001eb3e0c367d56a526c791d5630deb3e19fa52bb8001563e0c391d9fa522670019f30cf8196477aebe7
  | 7, 0, 12 => 0x1eb558f82424767eb870029491d563e0c3144cb70029491deb67cc33e10d70029491deb67cc34e07d7001eb67d563e0c3a52c77001eb67cf830e47a502170029491deb67cf830d637002477acf830d9875ab970019f7ad5630c7da529770019f7ad5630e943e07970024767deb30cf8a516470019f30cf8a52477ae1f70019f7acc3196943e26670019f558c3a51eb8328a7002477acc3558f867ea370024767cc33e294878387
  | 7, 0, 13 => 0x2947acf891d9f6d86570019f7ad5630e940087d7a5247558ac3e13067e3280024767cc33e29479ac170024730d9f3e206a52b37002947acf830e471456170019f558c33e1eba22c77002947acf830d9f7542270029491deb558c30fcde700294558f830deb67c1f70019f7acc31947da52c7791d563e0c3701eba52c58001eb67cf830e9491d4570024767cc33e2940e15e7558f830e3291e83a52bf8001eb558f808a9467dbb7
  | 7, 0, 14 => 0x67d5630e94b1cf87ae118002477ad561f69467dbb70029467deb558c30887d7001eb67cf830e94b1c0070029491deb558c3144ff70029467deb55a472cd3070029491deb3e0c31b5d870019f30cf80e277a52c77001eb67cf8a524730d767002477ad9fa52b330cf17002477acf830c104c9d8791d563e294afcbd67e328a51eb5599f30d3091e61800294558c33e2477ac2770029491d9f30cf8181f37002477ad9f558903b6a97
  | 7, 0, 15 => 0x1eb67d563e0b6a8ac770029491cf8558c37adae791cc33e19f8c941a52bf80029467deb3e12391e777a5247559eb8499f701308001eb3e0c391e949dd9e70029491d560e19f3e1177002477ad561469430d2970029467cc33e1eb0893e70029491deb3e051194907001563e0c37ad9f91eb670029467d5630deb8242270029491deb67d56240db70029491d5630cde7ae3a7002947ad9f558222793070029491d9f559eb30cd27
  | 7, 1, 0 => 0x29467deb55a473e07070029467cc33e02206c387002477ad563e2942edc07002477ad9f3e0c3042b37002943e0c37ad9f8886570019f558c33e2947aded70029491deb67cf8168a27001eb3e0c367d56a528570024767d563e201a52a27002947ad9f3e02230d7270029467d563e09077a8b70019f7acc3558f8a526070029491deb558f867d0e7002473e0c37ad9fa522a77ad563e0c3702b991ec78558f830deb67ec591ec78
  | 7, 1, 1 => 0x29491cf830c6562e3270029467deb1f64730d7270019f7acc31f694b1ecc70019f7acc3a50f891e7c70024767d563e2947acc473e0c37ad9f8ca94b1ecc8001eb3e0c391d9fa528470024767cf8a51eb8021e7001eb67cf830e940386570029467deb30cf85fa777002477ad5630e9467c4870019f558c33e1eb012c77001eb3e0c34c9d8a52c77001eb67d563e0c3092c77002947ad5630e4767da87001eb67d563e0c3a52577
  | 7, 1, 2 => 0x2947ad9f55a473e10970029491d563e19f0e0c97002477ad9f1969430d2970029467d563e2477f8387002477ad9f3e0c302d587002947ad9f3e0c30525270029491deb3e15667ccf70029491deb558de45dcd7001eb67cf830eb3a52c7791d563e0c37ad9fa52c58002477ad5630e9467c417001eb67cf82429455a7670019f7ad56a52473e12f7a519f55a477ade03e13080024730cf8a51eb878517001eb67d563e0c3976c77
  | 7, 1, 3 => 0x7ad9f558f830e9491d2e8001eb558f830c106468370029491deb67cf830c5d73e0c367d327ad3da52c780029491d9f30cf87ad4070024767cc3a51563c03870029491d9f7acc335d857001eb67d563e0c303a4a70029491d562419f3e2067002477ad9f242943e18370029491d9f3e1567acd070024767d56a51eb30d2d70015630cf80e19fae6c770019f558c33e1eba26c770019f558c33e2c77a2bf70029491deb67d561b89e7
  | 7, 1, 4 => 0x29491deb558513e11770024767cf87ad56a50be7001eb67cf830e779c6c770029491deb67cf816cd170019f7ad5630e941f653791cc33e0de7ae32a52b38002947acc367cf891ddb7001eb67d563e010038c67002477ad9f3e0c30429a7002477acf830e9467d3370019f7acc30887da52b37558c37acf838d9fae6c780029491d5630cf863a3270029491d563e0382a5c0791d5630d9f3ca947aebf80029430cf8196477ae247
  | 7, 1, 5 => 0x2477ad9f558f80409070019f7acc391e94b30f67001eb3e0c391d9fa52bc70029491cf87acc36d13770019f30cf8a51eb87a8a70029491deb67cf845d0c70029467cc33e03891e52700294558f830c2267e277002947ad9f3e0c3051447002477ad9f3e0c302c107558c367cde7ae12a52c780029491cf830d5667df170024767cf8a50c35d601791cc33e15667e32a52b08002947ad5691cf867db77558f830deb67e948ca928
  | 7, 1, 6 => 0x1eb67cf830e77a5297700247558c3a50f27ae3270024767d5630cf8011e37002477acc367d56a517970029467cf87acc39727770029491d9f3e1eb558a570029491d9f558f82b2037001eb67cf830c22536b370024767cc33e29479a2070024767deb55a942e1307002477acf830e9467c4a700294558c33e0220e05170024767d5630e12a52a77002477ad5630c1067dca7002943e0c391d9f756277002947ad9f558f8064c87
  | 7, 1, 7 => 0x15630cf891deb892be7001eb67cf830c0ba52c770029491deb30d56144da700247558f8a50c3805bd70029467deb30cf8088d87002477ad5630e943c9cb7001eb558c391cf8a51c770029491deb558f844dc070029491cf830d387ae32700294558f891cc37ae2570024767d563e1eb2f41070024767cc3a50f07ade6700294558c31f64767e2770029491deb558c31d9a970019f30cf891d56a51ea7001eb67cf830e9aa52c77
  | 7, 1, 8 => 0x294558f891cc367dfa70029491deb67cf84349070029491deb1959f3e11770029491cf830deb67d5c7001eb67cf830e9491c017001eb67d563e090a52c77001eb67cf830e9400a7770029467d5630c2238e127002947ad5630e4767dc670019f7ad5630e943e018700294558f891deb7f851791cf830deb67eb3a52c58002947ad9f3e24730ca470029467cc37acf891e0a70029491d9f30deb558d97001eb558f830e9467e827
  | 7, 1, 9 => 0x2477ad5630d9f3b6a57002947ad9f558f82c65f7002477acc3a51563c05170029467d5630cf80da4d7001eb3e29467dbb91e777002947ad9f3e0c308a777001eb558f830c51ae6c77558f87acc32b19fae6c78002477acf867cc3a51d97002473e0c37ad9f5041070029467deb30ce999e777002477ad9f3e0c35ceb37001eb67cf8a51562e4227001eb558c367dcaa52c77001eb67cf830d44a52cc700247558c33e2947ae2b7
  | 7, 1, 10 => 0x29491cf87acc367d427001eb67cf8a50c391e7370029467cc391deb8261b7001eb3e0c3a519fa0a8670024767cc3a51eb8321e7001eb67cf830e470415770019f558f87acbda52c77002477ad563e29430dbd70029467cc33e0220e06570029467cc391deb86c7d70024767deb30e943e1077001eb67cf8a52c7558c17002477ad9f558f823e9c70029491d9f30deb3e15d70024767cc3a52b33c038700294558c367cf891e057
  | 7, 1, 11 => 0x24767deb30e943e05870019f7ad5630e943e0fc700247558c3146943e20e70024767deb30e945587e700294558f830e328898b7002477ad9f3e0102897770024767cf8a52b37acbe70029467d56089eb30d1f70029491d9f7acf8194ce7002947ad9f55a4730d247002947ad9f3e0c306e477001eb558c308a943e1cb7002477ad9f3e0b65d6a270029491deb558f8229ac70029467deb558221f4907002477ad9fa51562e47d7
  | 7, 1, 12 => 0x24767deb30e943c06570019f558c33e1ebafec77001eb3e0c31959fae6c770024767cf82b203a52b37002477ad5630c7da51cb7002947ad9f3e2472d27a7002477ad9f3e010242b370029467cf891deb7f86570019f558c33e0100e2c7700247558f830e9467c4d70019f7acc3558f8a527b70029491d5630d9f7ad007000f830deb67d41a52c770029467cc37ae0991e7770024767d5630cf80e2947002947ad9f2793091e777
  | 7, 1, 13 => 0x1eb3e0c391d9f756b87002477acf830e9467dd67558f830d9fa0debafec78001eb558f830c0267eb970029491d9f7acf82891070029491deb3e156144a67001eb67cf830e47a52967001eb67cf830e9491c1c7001eb67cf828977a52c7700294558f830deb88a2470029491deb3e0652a5c07001eb558f830c2267eb870029491d5630d9f3e02d7002477ad563e0b66f6a270019f30cf8a52b391dea70019f7ad56042473e1237
  | 7, 1, 14 => 0x1eb558c31f64767eb8700247558f81469430e017001eb67cf8a52b32e42270024767cc3196943e20e70024730cf87ae2ba52b37001eb67cf8242b3a52c770029491cc33e1eb195a470024767d563e0382daa270019f7ad5630c223b6a97001eb30e4767dc6a52b370029430cf87ad5667e3b7001eb3e0c367e82a52b3700247558c3a50f867e2d7a5247558f8848c37023280019f558c33e2477ac3b7558c33e19f8ca8ba52c78
  | 7, 1, 15 => 0x24767deb55a943e12870019f558f891deb7fabe70019f7acc3a52c73e184791d563e2947acbd67ec580029467deb5592391e677001eb67cf830c1003a777002477acf830dbda52b370029467cc37acf891e217002947ad9f55a4730c887001eb67cf830e941965170019f7ad563e123a52c77001eb67cf82c65fa52b37001eb3e0c3a52c75599e7002477acc3a52b33c05170029467deb558c3202677001eb558f891cc3a51b87
  | 7, 2, 0 => 0x19f7acc3a50f091ecc791d5630e9467eb97acf48002947ad9f3e0c391d657001eb67d563e0c3902c7791cf830deb67d41a52c580024767cc33e038a52b37002947acf867d5691d6b700294558c33e19f88a8b70024767d56a51eb2f52d700294558c33e24765e3270024767deb30e94acc7e7001eb558f830d9fa524e70024767d563e2947ae007001eb67e4730d24a52b37002477ad9fa52b32e47d791cf8a52b32e59f7ae328
  | 7, 2, 1 => 0x1eb558f867cc3a7ec770024767cf81969430e0170029467d5630dde8268b7001eb67cf830e47a529570029491d5630d9f0e0df7002943e0c367e2791e7770024767deb30e945587b70019f558c33e1eb041df7002947ad5630d9171a8370024767cf87acc3a86b370029467d5630c7d77a8b70029491d563e0907adb470029491deb67cf830d0c70024767d5630cf882ebf7002477ad9f3e01002c9070024767deb558c349ea97
  | 7, 2, 2 => 0x19f7acc308a943e18370029491cf830deb67c617002947ad5630e4767c4270024767deb30e9401cf07002477ad9f3e090a517570015630cf867e32afec77001eb67cf830e47a515a70024767deb558f8a510f7001eb558c367cf8a96c770024767d5630cf878ebf7a51eb55a4767ceb30d3080029430cf80e05191e7770019f30cf8acdebafec770024767deb55a9430cd37002477ad9f3e2b32e54d7001eb67cf830c10512777
  | 7, 2, 3 => 0x1eb67cf830c10196c77002477ad5630e9467c7c7002947acf830e4767c3e70029467cc338e1291e77700247558f8242947ae2b7002477acf867cc34e0107002477ad9f3e0c3196947001eb67d563e0c3042977002947ad5691d9f718907001eb558f82429467e8273e0c3a51567ad9f8ca76800294558c30899f3e2067002477ad563e0512daa2700247558f830e9479e3270019f558f891deba51fd7002947acf830e4767c4b7
  | 7, 2, 4 => 0x558c33e294b1deb67e3080024767cf87ae00a52b37001eb558f830d9f142c7791cf830d564ca32a52bf8001563e0c367d917aebe70019f7ad5630c103a6677002947ad9f3e0c391c147002477ad5667cc3a51cf70024767deb3e128a52b37002477ad563e090a51bd7001eb67d563e0c30081070024767cc33e038a529a7558f830dc07ae32a52c78002947ad9f3e022242777001eb67cf8a50b991e77700294558c33e038646837
  | 7, 2, 5 => 0x29467deb30d1f91e777001eb67cf830e40acec770019f7ad5630e94038fa70029491deb30d9f195047001eb3e0c391d9f75410700247558c3a519f72a2c7001eb30e943e1cb91e777001eb3e19f30d38a52c77002947ad9f2407d91e77700247558f82429467e2c7001eb558f830d9fa0eb870024767cc33e29402c387002947ad9f3e24706c9070029491d9f30cf84f6207002477ad563e01067dbb7001eb67d563e0c3040227
  | 7, 2, 6 => 0x19f558c33e2940e24c70000091d9f7ae943c0b960024767deb30e94acc7b70024767d563e203a52a170029491d5630cf87ada77001eb67cf830e479c6b37002947ad563e0c3152837002943e0c37ad9f88a3c7001eb67d563e247040c670024767cc3a50f07ad3d7002477ad9f3e0652daa2700247558c30e29467dca7001eb67d563e294302ca70029491d9f558f80e0907002473e0c37ad9fa5154700247558c33e22ba52bf7
  | 7, 2, 7 => 0x294558f891deb7fa247002947ad9f3e0c34342270024767cc33e1eb876b37001eb558f867dbba52c770029467cc33e24778a907001eb67cf830e940882170019f558f8241ebafec77002947ad9f5593091e5870024767cc33e1e3acebf70024767d563e2942f4387001eb67cf830e94b1ec870019f558c391deb8241070019f558c33e2477aebe7002477ad9f558102793070024767d563e2947ac917001eb67d563e0c349ec77
  | 7, 2, 8 => 0x19f7ad5630e943e266700247558c367deba5237791d5630cf87ae32a52a58002477acf82429467dd67001eb67cf830e94559597001eb67cf80424730d727001eb67cf830c10b1ecc7001eb3e0c367e479deb87001eb67cf830e9491e727001eb3e0c367dd5a52c7730cf867e3291e77a52bf80029491d563e1eb2c1c070024767d5630deba520c791cc33e21267e32a52b38001eb67cf830e47a52cc7002477ad563e0c3031a07
  | 7, 2, 9 => 0x19f558c37ae09a52c7700294558f830e3291e7f70029491deb67d304349e7001eb67d5627930a52c770029491deb3e19f30c5f7a52473e0c3435eb67e328558f830deb67e32a52c780019f7acc33b6479dea9700294558f87acc367e33791d563e1c07ae32a52a280029467deb30e473e18170024767deb30e941f56470029491deb55890379cd70019f558f87aebf2f6c77002947ad563e24767daa70029491cc33e19f504387
  | 7, 2, 10 => 0x1eb67cf830d4d9dab37001eb67cf830e94556cc700000558f830deb67ec26002477ad5630ced72ea9700294558c33e2477ac3570029467d563e2477ac3070029491d9f3e038289777001eb67cf830d72a52c77002477acf867d56a50bc7001eb558c391d9fa50f770029491d9f558f87acad7001eb67cf830e94559467002947ad563e24767db670029467cc33e1de86e8b7001eb67cf8a50c397a797002477ad9f3e0c3a50077
  | 7, 2, 11 => 0x1eb67d563e090902c7700294558c367deb88a3670024767cf80e090a52b37002477ad5630c51a51ca70024767deb30cd7a518370029491deb558f81449070024767d56a50c37ae0d70029491d5630cf87adad7558f830deb67e9491e2e8558f830deb8ca22a52b980029491deb67cf830c72700247558c3a519f3e20f7002477ad5630cdea51cb7002477ad9f558f8024b67001eb67cf830c1008ab37001eb67d563e0c303ac77
  | 7, 2, 12 => 0x19f7ad5630e47a50ee7002947acf830d9f91d617001eb67cf830e949de7677ad9f558f830e47a52c980024767d56a50c34a60170019f558f8a50c38065e7002477ad563e29430c8b700247558f8a51eb2f451700247558c33e2947ac267002947acf830c656468370029467d560e2473e12370029491d5667d177ae1270029491d563e19f30ccb7002473e0c367d56a5217700294558f830d9f7ae227002947ad9f3e247241657
  | 7, 2, 13 => 0x247558c33e0100e05170029467deb30c2235d8570019f7acc33e266a52b370029491deb5599f30cff7558f867cc37adfca52c7891cf830e94acd9c7ae328001563e0c30424767e2770029491d563e0c362e327002477ad9f3e0c3a5168700294558c33e1eb6462470019f7acc391d56a50f670024767cc37ae0ca52b370024767d563e200a52bf7001eb67d563e0c303a9470029491d5667cc34c20670024767d563e09078ebf7
  | 7, 2, 14 => 0x1eb67cf830e9491c0f70015630cf8a52c77ae3070029491deb3e0512897770029491deb5599f3e07170029467cc33e2477adf27001eb3e24767db6a52b370019f30cf87ad56ac2c770019f558f8242947ae8a7002947ad9f558f84865f70029491deb67d562190a70029467cc37acf891d4b70029491deb67cf81949073e0c37ad9f8cab3a52c780029430d9f3e20691e7770024767d563e2bf2f5e37002477ad9f3e0c319eb37
  | 7, 2, 15 => 0x1eb67cf830c1091e777002477acf814490a52b37001eb67cf830d4dacec770019f558c37acf8a528e70029491d9f3e0904f6207001eb67d563e0100889070015630cf80e051a52c77002477acc367cf8a51dc7002947ad9f3e2470509070029467cc391cf87ad7c7001eb67cf830c1002c2270024767cf8a51eb2f46570029491d9f30deb5007d7001563e0c367e27a52c77002477acf8a52b367cbc700294558c33e2477ae247
  | 7, 3, 0 => 0x2477ad9f558901f4107001eb67cf830e94008017002947ad563e247651c070024767cc33e1eba515e7002947ad56146473e12370024767cc33e0100e0657000f830deb67e22a52b37002477ad9f558b64a6a270029467cc33e038512777001eb67d563e0b697aa270029467deb558c31e25470029491d9f558c320a127001563e0c37ad9fa527e7a5247558f830deb67d2080029467d563e0222b20370029491d9f30cf80a53d7
  | 7, 3, 1 => 0x2473e0c362e32a52b37002947acc391d9f719d570019f7acc3a52b391cf67001eb67cf824247a52cc7001eb67cf830c0ea52b37001eb67cf891cc3a52b470015630cf808a947ae2b7001eb558f830dc0ae6c7700247558f830deb8a6b97001eb67cf830c1ba52977001563e0c37ad9fb16c7700247558f87ad9fa50bf7002947ad5630d9f7182270024767deb558c3028fb70024767d56041eb30d1f7001563e0c37ad9fa52467
  | 7, 3, 2 => 0x2477ad9f55a9430c8770029491deb5599f3e1177001eb558f808a9430dbd7002477ad9f3e0c3a51877001eb67d56242943e26670019f30cf80e065a52c770029491cf867cc34e03870029491deb558c320dcd70024767d5630e947ac2c7a5247559eb2b19f3793080019f558c33e038a52977001eb67cf82429491e727002947ad9f3e0c306e7770019f558c33e28a7aebf7001eb67cf830e77a52c770019f558c3a52477ae107
  | 7, 3, 3 => 0x2947ad9f3e0c391e6970029467d5630c383a6677a51eb55a473e19530dc08001eb558c3a51cb91e67700247558f8a519f6ee2c7002477ad9f3e29401c9070029467deb196473e12373e0c367d564c9ebafec780024767cf8558c3a51f97002947ad9f3e0c306c227002947ad9f3e2472d17770019f559eb30d1fa52c770019f558c33e294008387001eb67d562407da52c770019f558f830e03afec77001eb67cf830e47a514e7
  | 7, 3, 4 => 0x29491d9f558c30c4fe73e0c37ad9f8c941a52c78001eb558f830ec767eb87001eb67cf830e94558157002947ad9f3e0b15ca5f70029491d9f30deb195057002477ad5630e943e1017002477acf867cc3a52ae7002477ad9fa50b93e0d77002943e0c391d9f754387002477ad561f69430dbd70024767d5630e0ca52bf70029467d5630cf8088387000c33e2477ae24a52b370029467deb5587d2c65f70029467cf8558c37ae597
  | 7, 3, 5 => 0x2947acf830e4767d3470019f30cf80e294b1ecc70024767deb30d56a50f07001eb67cf830e9402c0e791d56a519f3c9eb30cac80019f7ad5630e9491cfa7002943e0c37ad9f91e7070029491deb3e0c3125627558f830deb67e9491e918002947ad9f91cc34917270029491deb67cf825d777001eb3e0c308a9467dd67001eb67cf830e9490e77700294558f87ad9f8889070029491d9f55838279307001eb67cf830c22a52967
  | 7, 3, 6 => 0x1eb3e0c391e94b319e7002477acc31f69467dd670029491d9f30e12500e37001eb558c3a524767dcc70029491d563e09062e327002477ad9f3e0c3040a370029491deb3e0c34e05170029491d9f7ad4030d307001eb67d563e29403890791d563e1eb2b1c0a52b983e0c37ad9f91e77a52c580029491deb558f82a5c070019f558c31f5ebafec77002477acf8558c3a51af7558c33e19f8c9ebafec7830cf85593d67e32a52c78
  | 7, 3, 7 => 0x294558f830deb67c287002947ad5630c513a6677002477ad563e090662b970024767d563e0c37febf70019f558f808a947ae0077ad563e19f30e94b1dbe8001eb67d563e0c300a977002947ad9f3e0c391e527002477ad9f55890a51297002943e0c37ad9f506227001eb67d563e090a525e70019f7ad5608a943e1287002943e0c37ad9f91e3c7001eb67cf830c1055a7670029491d9f558f80bcca700247558f87acc3a51b37
  | 7, 3, 8 => 0x29467d5630deb81e6770024767d561f6947ae007001eb67cf830c65a52977002477ad9f558f824ea270029467d5630cf8079ee7002477ad9f3e1562da9e70019f558c33e0100383870029491cf830e325058b7002947acf830e4775451700247558c30419f3e20670019f7ad5630cf8040ea70024767deb30c103e18370019f30cf808838a52b37002477ad563e051a51bb7002477ad5630d9872ab97001eb67cf830d56a52517
  | 7, 3, 9 => 0x29467deb30c653a66770024767deb30cf0a52b370019f30cf87ad5691eaf70024767d563e29430e0170015630d9f3e206a52c77001eb67d563e2943025f70029491d567acc347db47001eb67cf830e940086570019f7acc33e183a52c77002477ad9f3e2942e5757001eb67cf830e940895a70029467cf82b20391e7770019f558c33e02278ebf7001eb67cf830e940395770029467deb30e473e1067001eb67cf80409091e777
  | 7, 3, 10 => 0x29491deb67d563e0c37001563e0c37ad9fa52c270024767d5630e943e02b70019f558f891cc3a51e9700294558c367deb91e367001eb67cf830e9491e4970024767cc33e038536b37000c33e2947ae2b91e777001eb67cf824277a52c7791d563e0c37ae32a52b98a5247558f84c1c07ae328002947acc367dc691e7770029467d5630e477ac327001eb3e0c3a519f9de827002947ad9f3e0c3088657002477acf82a5c0a52b37
  | 7, 3, 11 => 0xa5247558c32b0f837a32800247558f87acc3a5234700247558f8a50c367dfb70029467d563e0220e090700294558f830deb67e4b7002947ad9f3e02206c907001eb67cf830e470414570029467cc33e0224f62070029491deb67c65279307001eb3e0c391d9fae2bc7002477ad9f3e0c3434107001eb67d563e0c3042c77001eb3e29430dbd91e77700247558f87acaca51bd70029491cf87acc367d377002947ad9f3e0c3050227
  | 7, 3, 12 => 0x1eb67cf830c22a52cc70029491d9f5587d24038700294558c367deb91dc27002477ad9f558f82daa27001eb67cf830d0da52c770019f30cf8a52c77ae1f70024767d5630deb82ea97002943e0c37ad9f91d4c7001eb67cf830e9400acc70029491d9f30c7d4f62070019f558c33e1eb7b2c770029491deb3e19f30c6c7001eb3e0c3a519f91e8670024767deb30e943e0747001eb67cf830e47a500070029467cc33e03891e777
  | 7, 3, 13 => 0xa5247559eb30d9f3e11580024767d563e29430c8e73e0c37ad9f8ca9491e728001eb67cf830c10038657002477ad9f3e0c3a52ab70029491deb67d56265307558c33e0de7ae32a52c780019f558c391deb826be70024767deb30e9401cf970029491cc33e1560e135700247558c3a519f3ca0f70029491d5630deb1f5a77001eb67cf830c22a527270029467deb30e473e07570024767deb558d7a512870019f30cf89ddebafec77
  | 7, 3, 14 => 0x2947ad561f64767db67002477ad9f3e2942e5777002947ad563e0221449070024767d567acc3a511d70029491d5630deb67cdf70019f7ad5630e94a5cee70019f558c33e2477a2bf70019f7ae943e12891e777002947ad9f3e09091e5270029467deb30c7d91d817001eb67cf830c10acec77558c33e2c77ade867eb98002477ad9f3e0c3a52b3791d5630d9f7ae948ca378002947ad9f3e0c391d497001eb67cf830e9401c227
  | 7, 3, 15 => 0x294558f830c2262e3270019f30cf878e479debf7002477acf8558a2a51bd7002477ad9f3e0c301d4d70019f7ad5630e94088ee700247558f830e947adef7558f830deb67ec5a52c78002477ad563e29467c467002477acf830d9f041337002477ad9f3e0c31929a70019f7ad56a52c73e12f70029491cc33e038144657002947ad9f3e0c391d677001eb67d56a512991e5f7001563e0c37ad9f8cac27001eb67cf830e409dec77
  | 7, 4, 0 => 0x2477ad5667cdea51287001eb558c391d9f718107001eb558f830c1067e827002947ad9f558f8242477001eb67cf830c1002ec77002477ad9f3e0c302e94700247558c367deba51c37001eb558f830c5191eb87001eb67cf830e77a52b27558f830deb8ca9491e8180019f30cf80e29455a767002947ad9f3e0c391d867002947ad9f3e0221949070024767d563e0102b2037002477ad9f3e0c3a529a77ad9f558f830e94b1d2e8
  | 7, 4, 1 => 0x294558c391deb8262470029491deb3e0c367d3a70029467cf80e09091e77791d563e0c38cab9a52bf80024767d563e1eba50bd70029467d567acc391e137001eb67cf830c1008a7770019f558f82b203a52c77558f830d9fae6c77aece80019f558f87acc3a525b7002947ad9f558c391d1170024767cc30e2943e183700247558c33e0107ae2b7001eb67d563e010242c770019f7acc3a52c7b30f670029491deb67c901f4657
  | 7, 4, 2 => 0x247558f830e32a52b77002473e0c37ad9fa52b17001563e0c37ad9fa522e70029491d5630dcd37a067002477acf830e9467da570024767deb55928a52a973e0c37ad9f8ca22a52b38002477acc367d56a50ef70024767d5630cf804038791cc367cde7ae12a52b380015630cf87ae2ba52c77001eb67cf830e94b1c0170029491cf830d9f7ad417001eb67cf830e4706c107001eb67cf830e94a5d4e70029491deb5599f3e0737
  | 7, 4, 3 => 0x1eb67cf830e9491e4870029491d9f30cf84343870019f558c33e038a52c77002477acf830c1067dd670029491d563e1eb30c8c73e0c37ad9f8ca77a52c78001eb67cf830c1ba52c77001eb67d563e0c3082977002477ad5630d9f726a97001eb67cf830e940894e70019f7acc3a50f899a777002947ad9f3e0c31a6777558f830deb67e948ca468002943e0c37ad9f91dd27002477ad5630e943e0407001eb67cf830e9491d577
  | 7, 4, 4 => 0x1eb67cf830c65a527670024767deb558103e1287001eb3e0c367dd6a52c770029491d563e1eb30ccc70029467cc33e24778a207002947acf81449091e777002477acf8a50c367d6e7558f830deb67e22a522980024767cf87acbda52b37001eb67d563e0c3a52557001eb558f830e946768370029491d5630c513e2067002477acc3146943e18370029467d567acc391d1c7002477ad9f3e090a52b37002477ad563e29467dab7
  | 7, 4, 5 => 0x19f7ad563e128a52c77002477ad9f3e090a529a70029467d5691deb825fe7002943e0c362e3291e7770029491cc31959f3e2067002947ad9f3e0c306d5b7001eb67cf830e9403a777002477ad563e1bda52a270019f558c391deba52087002947ad5667cc391dce767d5630ec73e0f57aebf8002947ad9f3e0c39de5270024767cc33e0100e2b37558c33e2947ade867d9d8002943e0c37ad9f91e237002943e0c37ad9f88a777
  | 7, 4, 6 => 0x1eb67cf830e47050107002477acf830e9467c3d70019f558c33e1e3afec770029467d5691cf87ad1a70029491cf830d324f63270029467deb30e473e0597002477ad9f3e0c3040657002947ad9f3e0c3512777002477ad9f3e0c301e9a7001eb67cf830d569c6c770019f558c33e2947addf7002477ad9f3e29402c9070019f30cf80e2b3a52c77001eb67d563e0c3b1e977a5247559eb3e19f30db28002947ad9f3e0c308a527
  | 7, 4, 7 => 0x1563e0c3a519f8b2827001eb67cf830c14a52c77001eb67d563e0c308a947001eb67cf830e47a52c87002477ad5667cc3a50f377ad9f558f830e58a52c780029491cf830d564c6327001eb67d563e0c3a526a7001eb67d563e0c3a500270029491cf830deb67c6a7002477acf8a50c35d5bd70029491cf87ad9f504907001eb67cf830c65a52c770024767cc33e01002c3870029491d5630cde84a327001eb67d563e0c3a52977
  | 7, 4, 8 => 0x1eb67cf830e94b1ecc70029467cc33e1eb866777002477ad9f3e0c301c1070019f7acc391cf8a518070029491deb67d562793070029491deb67cf8225667001563e0c37ad9f88ac270019f30cf891deba521a70029467cc33e0220e2777558f830deb67e32a52c280019f7ad5630c103e266700247558c33e038a522b7001eb67cf830c1091e727002473e0c37ad9fa51d37001eb67cf830c1091ecc7002947acf830e4767dd57
  | 7, 4, 9 => 0x1eb558f830c51a52827001eb67cf830c22a52b373e0c37ad9f5069491ec78001563e0c37ad9f888107002947acc367d5691d787001eb67cf830c07a52c77001eb67cf830c02a52b370029491d563e0512b2037002477ad563e0101449070024767d56a50f87ad1b7001563e0c37ad9fadec770024767deba51563c0b97001eb67cf830e97a52b37001eb67cf830e72a52c770029467cc33e24706c387001eb67cf830d56041467
  | 7, 4, 10 => 0x1563e0c362e32a52c77002477ad56a519f3c8907001eb67cf830e470400f70029491d563e0c30958b77ad9f558f830e94b1ec980029491d9f3e0652b2037002477ad9f27930a52b3791d5630d9f7ae12a52a58001eb67cf830e9490ecc791cf830deb67e32a52b380029491d9f559eb2bd30791cf830deb67e94b1554800247558f830c1062e327558f830deb67e94b1e2e8001563e0c37ad9fa52927001eb67d563e0c3038107
  | 7, 4, 11 => 0x2473e0c37ad9fa523d7001eb67cf830c109dec77002477ad9f3e0c3a51517001eb67cf830c1003ab37002947ad9f3e0c391e777002477ad9f55930a529d7001eb67cf830e9402c227002947ad9f3e0c318a5270029491deb67ca235d3070024730cf8196947ae2b7001eb67cf830c22a529a70024767deba50f0accb970019f558c33e038902c77002477ad9f3e0c3536b370029491d5630cf80e05170029491d5667cf87ad147
  | 7, 4, 12 => 0x1eb67cf830c0b0400e791cf830deb67e32a52b18558f830deb67e948ca2e8001eb67cf830e9491e507001eb67cf830e94558637002477ad9f3e0c3a512a70024730cf80e051a52b37001eb67cf830e945567770019f558c3a52c77ae107002943e0c37ad9f504227001eb67cf830c2206c1070029491deb67d562407d7558f830deb67e22a52c58
  | 8, 0, 0 => 0x29467deb30d563e2473560007ad9f558f830c22a52c78002477acf830e94acd9faf6000a52477ad5630c7d67cde80029467d5630cf891deb7ba000a51eb558f830e4767c1d80024767d5630cf80e29478e000a51eb67cf830cb191e77800000a52477acf830c51195c00a524767cf8195eb30cac891d9f30d563e0d7a51ebafe400a524767cf80e15630ca280029491deb558c31f59f7360007ad9f558f830e94b1c028001eb558f830e4767e946421eb67d563e0c327a9491ec79
  | 8, 0, 1 => 0x29491deb558f830d9f746000a519f558c391cf87ade180024767deb558c31f6943b6000a52477ad9f558f8240c380029491d9f7ad5635cc34c2000a52477ad5630d9f1f5a98002477ad5630e9467d9872a000a51eb558f891d9f645b68002477ad563e090a519f66200091deb558f830d9fa50508002947acf830e475599f65a000a51563e0c37ad9f91e93800000a519f558c33e1dea2dc00a51eb67cf830d560881b8002947ad9f558f830c2206600091d9f7ad5630cf80400a8
  | 8, 0, 2 => 0x19f7ad5630e473e294aa200067deb30e473e0e9a52b38002477ad9f558f830e9449e00091d9f558f8a51eb30cbd80029491d9f558f87acc380e000a519f7acc33e0d791e7780019f7ad5630c7da5247b1e000a52477ad9f3e0c35589a8558f830deb67e32a5247b1e40067deb558c308a943e2a980029491d9f558c33e1eb7e200067deb558c3a50f891e668001eb67d563e0c391c1092a00091deb67d563e29430cc78001eb67cf830e4790294ace000a51eb67cf830e47558698
  | 8, 0, 3 => 0x29491deb30c51558f86160000029491d5630d9f3e20670029467cc33e27791deba2e0000024767deb30e943e1837002947ad9f3e0c34c2479de000a524767d567acac3e13080024767deb558c31f694aa6247558c367deb8ca943e2a990029467d5630cf87ae4793600091deb67d563e2942408f8002477ad9f3e294558c35d2000a51eb67d563e0c391c9c80024767d5630cf87ac1003600091d9f558f8242947aebf8002477acf830e94acd9f672000001eb67cf830e9455a767
  | 8, 0, 4 => 0x29491deb3e0c32899f4ca00091d9f558c3a50f87ade5800247558f830c51a51eb78e000a52477ad9f3e0a230d77800000a51eb67cf8242479ddc007ad9f558f8a50c391e4280029491deb3e051558c328a000a51eb67cf891cc3559488002947ad9f3e0c35582256e000a51563e0c37ad9f91e2280029467d5630deb3e24798e000a519f7ad5630e473e01780029491d9f3e0907ad564f600091d9f558f87acc3a50ab80024767d563e2947aebf2f6000a519f558c33e0227adde8
  | 8, 0, 5 => 0x1eb67d563e090a5247902000a51eb3e0c30899f5593280029491deb67d563e09042a000a5247558f80e19f30dc08002477ad563e19f30e94aea000a5247558f87acc367db480029491deb30d5635d9f736000a51eb67cf80895630d778002477ad9f3e0c3a5156536000002477ad9f558f830c107002477ad9f3e0c324294ace0007ad9f558f830e9491c0e8002947acf830c2267d56762000a52477acc367d563e17a80029467d5630c7d91deb77a000a51eb67cf830d5691e528
  | 8, 0, 6 => 0x2477ad9f55a9430cb64a6000a519f30cf87ae2091e778001eb67d563e29430cb697a00091d9f7acc3558d7a50ed80029491deb3e15630d9f5aa000a51eb67d56088f830c9e80029491deb30c7d67d5676200091d9f7ad5630c103e07d80024767cf87acc380e94ace000a519f7ad5691cf830cb380029491d9f7acc3194f861600091d9f558c33e2947ac3a8002947ad5630e473e19f722000a519f7ad5630cf891c7880029467deb55a473e0c348e0007ad563e0c30424767e838
  | 8, 0, 7 => 0x1eb67d563e0c3a501003a000a524767deb30d563e08580019f558c33e2947ae47916000a519f7ad5630c223e2678002947ad9f3e0c391d565120000029491deb67cf830d0d70024767d5630e947acf8832000001eb67d563e0c3a52c770024767cc33e065a51eb78e000a524767cc33e1560e15f8a5247559eb3e21267cc3702400a524767deb1f55630d7780029491deb67cf8194c328a000a51eb67d56242473e0e980029467d5630deb3e247a3e247558c367cf837a947aebf9
  | 8, 0, 8 => 0xa519f7ad5630c221f5c00a51563e0c3089eb67e3280029467deb558c31f64799e000a51eb30d9f3e0de91e778002947ad9f3e247558c32d200067deb558c33e07da52c780029491d9f558c37ac7d1de000a51eb67cf830c225586580029491deb67d5630cf821a000a51eb30d9f3e1cd91e7780029491d9f7ad561f4c327a0007ad563e0c367e83a52c7800247558c33e2947ad9f8ae00091d9f7acc3a5156accf080029467cc33e1eb55a479ba00067d5630cf8a51eb78e8a8
  | 8, 0, 9 => 0x29491deb3e0c367d56126000a5247558c31f59f7ae328001eb67cf830e77a5247b1e000002477ad9f3e0c3042b37001eb558f830e4767e94b3600091d9f30cf87ad56a513c891deb558f8a501067cc3702400a524767deb30d561947d800294558c33e2477ad9f65e00091d9f558f80e29430ea280024767cc33e1eb55a94ac200091deb558c3a50f867d9b80019f7acc3a50f83b6479de000a5247558c33e0de7ae3280019f7ad5630e9491cf83d600091deb558f8a50c367dbd8
  | 8, 0, 10 => 0x2947ad9f3e0c391c2206e00067deb30e479de943e2a980029491d563e0c3145eb0e200091d9f558c3a51eb78e0c80029491deb67cf830d5659a000a52477acf8558c367ca0800294558f830e4767deb89e000a519f30cf80e24755a7780024767d5630cf8a5038a620007ad9f558f80424730cb180024767deb30d563e29460a00091d9f7ad5630d30a52a980029491deb3e19f558c35b600091deb558c3a50f83b5cb8002477ad9f3e0c353694ace000a52477ad563e05130dc08
  | 8, 0, 11 => 0x29467cc33e2477adde86e000a52477acf830d32559d88001eb67d563e0c32c694b1e00091d9f7acc3041563e0d78002947ad563e02267cc32a6000a519f7ad5691cf83a5238002477ad563e29430d9f2a200091deb558f830dc0a52b98001eb67cf830e4751294ace000a519f558c33e247088388000007ad9f3e0c3ace94b1dc0091d563e0c37ad9fa52c5800247558f830e9467deb79e000a51eb558f830e4767c1380029467deb558c33e0223f6000a51eb67d563e24730e5f8
  | 8, 0, 12 => 0x29491d9f558f830deb2362473e0c367d56762947aebf90029491deb558c367cf811e0000029491d9f30deb3e14070029491deb3e06567cc370200091deb67d56a50c33e129800000a524767deb30cd7615c00a524767d5630ce37ae1280029491deb558f830c51116000a524767d5630cf80e0fe80029467cc33e1eb55a47866000a52477ad9f3e0c35598880029491d563e1eb30d9f8d600091d9f7ad56a50f830cb880029491d9f30deb558f839a000a52477ad5630cde67dcd8
  | 8, 0, 13 => 0x29491d9f30cf87ac381960007ad563e0c367eb991ec780019f7ad5630e473e2943a200091d9f558c33e2940e0378002477ad9f3e0c3a5156ace00091deb558f81469430ea28002477ad9f558103e0c34c22473e0c367d564ca947aebf90029491deb5587d67cc32a62477ad9f558f830e9427a9d9002477ad5630d9f37a943b60007ad563e0c308a9467d9880024767d563e0c380e94afe000a52477ad9f3e0c35588980029467cc33e1eb77a479de29467d5630e47089eb3e2129
  | 8, 0, 14 => 0x2477ad9f558f8a50c324e00091deb558c367dcda52a980029491d563e1eb67cc36c60000029491d9f558f82b20370029491cc33e1eb5599f8fe00091deb67cf8242945594d80000091deb67d563e010241c0091deb558c31f69467d9880029491d9f7acc3558f815e000a524767cf8558c37aca180029491deb558f830c5167e000002477ad9f3e0c30400b791d9f558c33e09ea51ebafe400a52477ad9f558c33e11280019f7acc3558f835e94b1e000a51eb558f830d9f089a18
  | 8, 0, 15 => 0x7ad563e0c3a519fa09c00a51eb67cf830c9e91e7780024767deb558c33b694aa600091deb558f830e9467eb980029491deb558f84c19f7020007ad9f3e24730e5fa52b380029491cf830d564c9eb8ca000a519f7ad5630d3091e678002947ad5630d9f3e247716000a52477ad9f3e0c34c10d8001eb67d563e0c34c294b1e000a51eb3e0c367d3291e778001eb558f830e4767e94ae2000a51eb67cf830d7791e7780019f558c33e022a51ebafe000a52477ad9f5589e30d308
  | 8, 1, 0 => 0x294558f830deb67e479fe00091deb67cf830d56a529a800000a51eb67d563e0b197dc00a5247558c367cf87acdd80024767cc33e0107ad56882000002947ad9f3e0c308a7770029491d5630d9f3e0de81a000a519f7acc33e26791e7780024767deb558c3a50f802200000247558c33e2947ae2b7002947ad9f3e09091d56512000001eb67d563e090a52c770024767d5630c7da51ebafe247558c33e19f8ca947aebf9002477ad9f3e065a50c3a8a000002947ad5630e4767dc67
  | 8, 1, 1 => 0x24767cc33e2947ade387a00091deb558c30419f3e1cd8002943e0c37ad9f8ca479de000a51eb558f830e4767d91800000a51eb67d5691cc3491c0067d5630cf8a52c77ade8800000a51eb67cf830e4706dc0091deb67cf830e945580b80024767deb30d563e29435a000a5247558f830deb1444c80029491d9f30c7d7ad564f6000a51eb67cf830c6591e7780000091deb558f8a50c36f5e47558f830deb67e948ca2990024767deb30e943e0ed60e000a52477ad9f558f8240868
  | 8, 1, 2 => 0x29491d563e0c367deb7c2000a524767d5630c383e07d80029467deb558c3088f83a600091d9f7ad5630c103e0ed8002477ad9f3e15630e94ad6000a515630cf80e24767e8380029491d9f558c37acf838e00091deb558c30419f3e0de8002947ad9f3e0c391e77052000a51eb67cf830e470886580019f30cf87ad5688294b1e00091deb3e0c367c51a52b380029467d5630cf8779eba2e00091deb558f830d9fa5299800000a524767d5630cf80e1c007ad9f558f830c22a52408
  | 8, 1, 3 => 0x2947ad563e0c391c5113a000002477acf830e9467dd670029491deb3e0c35599f17a00091deb67d563e29430cb68001eb67d563e0c304247b1e0007ad563e0c391d9fa528080029491deb67cf85589059a00091d9f7acc3a50f8559508001eb558c367cf873694b1e000a52477acf830d9f195a68002477ad9f3e0c3a5156562000a524767d5630deb3e2128558f830deb67e32a5247902400a5247558c37acf867dc480000067d5630cf87aebfb1de47558f867cc32a6947aebf9
  | 8, 1, 4 => 0x19f7ad5630cf83b694b1e00067deb558c391cf8a526480029491d9f30cf87ac651820007ad9f3e0c391e949decc80029491deb30d9f558f8386000a524767d563e1eb30c2e80029491d9f3e1eb30d565c6000a519f7ad5630c7d91ce980029491deb30d563e19f7060007ad5630d9f3e0dea52c78002947ad5630d9f7364799e00091d9f7acc3a51563e0f080029491cf830deb67d56506000a5247558f830deb67d8b80029467d5630cf87ac2207a00091deb3e0c3ace9467eb98
  | 8, 1, 5 => 0x2477ad9f3e090a5156ace00067deb558c3a52c73e2cb8001eb3e0c3a519f662479de000a51eb67d563e02230c908001eb3e0c391d9f64694ace0000024767d563e2947ae007002477ad9f558f830c10a52000a52477ad9f3e1562408980000091d9f7ad56a50f84a1c007ad9f3e0c3a52475595580029491d9f558f87ac90236000a52477ad9f3e0a2559778002947acf867cc32a6479de00067deb558c3a50ed91e6780024767deb558c3040f8aa600067deb558c3a52473e2658
  | 8, 1, 6 => 0x29491deb558c3144f81f629491d563e1eb0e19f30dc090024767d5630cf8a51eb7b2000a524767cf8558c37ad6f8002477ad9f3e294accc3ad6000a519f558f8089eb30e0380024767cc37acf838e94ace000a519f558f80e24730cb18002947ad563e0c314647a0e000a52477ad563e19f1449080019f558c33e01091deb77a00067deb558c33e2a9a52c780019f558c33e294b1debb3a000001eb67d563e0c3902c770000091d9f30cf80e294acdc00a524767d563e1eb30cac8
  | 8, 1, 7 => 0x19f558c33e1eb77a94b1e000a524767d561f5eb30e0380024767deb30e94accf83c200091cf830deb67d8ba52b38001eb558f830e9491d9f67629467d5691cc32c5eb3e21290029491d5630cf88499f8ca00091deb67cf830cb6a52b380029467deb30e47558f85fe00067cc33e2479de947aebf80000091d9f558c33e1e3afdc0091d9f30deb3e212a52b38558c33e2477ae8ba519fae6400a51eb558f891cc367db980029491deb5599f30cf8462000a52477ad9f558c32407d8
  | 8, 1, 8 => 0x29491d9f7acc3194f81f600091deb558f830d9867eb980029467d5630cf891deb0f200091deb3e0c3a515667dd78002947ad9f558f830e4796200091deb67d56040f830c9e8002947acf830c6591d9fa0e000a519f30cf891deb5594a80029491d5630cf87ad9f0d2000a52477acf830d9f5586d8002477acf830c1067d564ca0000029491deb67cf830c6570029467cc33e1eb55a47a4200091deb67cf80415630d7780029491d563e0c362d9f8ca0007ad563e0c3a524767e818
  | 8, 1, 9 => 0x1eb3e0c367d564ca94b1e000a51563e0c37ad9f91d8980029491deb558c33e05140a00091d9f3e1eb30caca52b38001eb67cf830c22a5156536000a51eb558f830d9191e8380024767deb558c33e294a6e0007ad9f3e15630d77a52c7800000a524767cc33e13d881c00001eb67d563e0c30402270019f7ad5630c1091cf899e000002947ad9f3e0c391c147002477ad9f3e0c304294ace000a524767d560e0f830d308002477ad563e19f30e946ea000a519f30cf87ad5691d3b8
  | 8, 1, 10 => 0x7ad9f3e0c391e94b31c00a524767deb30d563e18580029491d9f558907acf884a000a51eb67cf830c225594480019f7ad5630cf899e94b1e000a519f7ad5630cf891e5480000067d5630cf891debaf9c00a519f7acc391e773e27d891cf830e945594d7ad9f8ca40091d563e0c3041eb67e328001eb67d563e0c327a94b1e0007ad9f3e0c3a524091e778002947ad563e05191cc32c600091deb67cf830c10558658002947ad9f3e0c3511569de0000029491d9f558f80e0907
  | 8, 1, 11 => 0x91deb67d56a50103e0c34c2400558f830deb67e32a52c780029491d9f558f830c380be0000029467deb30e473e18170029491d563e0c37ad9f09600091d9f558c33e2947ade380029491d9f30cf80e1568820000019f7ad5630e943e26670029491deb67cf8558c328a000a524767cc37acf85597d80029491d563e0907ad9f62e0007ad9f3e0c355865a52c78000007ad9f3e0c3a52479c9c00a52477acf867cc35593880000091d9f558c3a51eb831c00a519f7ad5630e471f4788
  | 8, 1, 12 => 0x2947ad9f3e0c3242479de0000029491deb558f81449070029491d5630c3867cf837a00091deb558f830e9467c068002947ad9f3e0c391c6518a00091deb558f80419f30ca98002947acf830e479dd9f65a00091deb67d563e2940409080029491d5630c3867cf8736000a51eb3e0c391d9f559d58002477ad9f3e0c3a501002e000a519f558f891cc37ade0800000a51eb558f891d9f6d9c00002477ad9f3e0c3a50077002947ad9f3e06591cc32c6000a51eb3e0c391e7767e878
  | 8, 1, 13 => 0x2947ad9f3e15630e4796a000001eb67d563e0c3a500e70029491deb67c653e0c34c20007ad563e19f30ca9a52c780029467deb558c391cf820200091d9f7acc33e185a52b380019f558c33e038a5247b1e000a51eb67cf891cc3559728001eb67cf830e94b1d56b3200091d9f7acc3558f8a52a480029491d9f7acc33e06542200091deb558f830c1067d9880029491d5630cf867c3868e00000294558f830deb67e2270029491deb3e0c367d5658a00091d9f558c30e2943e0ed8
  | 8, 1, 14 => 0x29467deb30d563e2475fa000a51eb558f867cc391db580029491d9f7acc33e06517200091d9f558c33e0107aebf800000a52477ad9f3e065241c007ad563e0c367d98a52c7891d563e0c37ad9fa5232b1640091d9f7ad5630cf8a507a867d5630deb3e212a5247b1e400a52477acf8558c367dda80024767cc33e1eb78e94ace000a519f7ad561f64730e5f80029491cf830c517ad5688200091deb67cf830ca2a52b380029491d9f558c33e1eb7d20000029491d563e0c362e327
  | 8, 1, 15 => 0x29491d9f30cf8195eb8820007ad9f3e0c3a514d91e778002477ad5630c51a50f83b62473e0c37ad9f8ca9455ab39000007ad9f3e0c3042479ddc0067d5630cf87aebfa52c780029467d5630cf80e24777a000a52477ad5630c513e0de8a5247559eb30cac67cf837a40091d9f558f87acc3a52a18002947ad563e0c30899f146000a52477acc3558f867ddd80029491deb558c3144f873600000294558c33e2477ae247002477ad5630e9467cf872a0007ad9f3e0c308a9455ab38
  | 8, 2, 0 => 0x2477ad9f558f8a50c3a8a000a52477ad9f3e090558a280029491cc33e03867d564ca000a52477ad9f558c33e0dc80029467cc33e247559eb872000a51eb67cf830d4491e7780029491deb30c6567cf8736000001eb67cf830e77a52c77002477ad9f3e0c353556ace000a52473e0c367d567ae188001eb67d563e0c304247902000a52477ad563e19f30c4580029491cc33e1eb5599f63e000a52477ad5630d9f1447d8a5247558f830c517ad9f8ca400a52477ad563e0c367c9b8
  | 8, 2, 1 => 0x2947ad9f3e0c391d569de0000029467d5630cf80883870029467d5630c3891cf899e00091deb558c367cf8a51c98001eb67d563e0c390294b1e0007ad9f558f830e47a5297800000a51eb67cf830c2206ddeb558f891d9fa0e9430ea290029467d563e1eb30e47972000a52477acc367cf8559398002947ad9f3e2479dcc32d2000a524767cc3558f87ae0480024767deb30c65a50f83b6000a524767d560e0f830c9e80024767d5630deb3e294a9e0000029491deb5599f3e1177
  | 8, 2, 2 => 0x29467d5630c227acf884a000a5247558c33e03867e328002477ad9f558f8a5090a7200091d9f30cf87ad56a521d80029467deb558c33a64799e00091d9f558c33e1e3a52bf8002947ad5630c7d91d9f646247558c33e2947aebf67ec59002477ad9f558f830e94ab20007ad9f558f830e9491c0280029491d9f30cf80e15619600091deb67cf830e9419464800294558f830c5191deb77a000a524767d5630cf87ad198001eb67cf830e4755a949c60007ad9f3e0c31969491ec78
  | 8, 2, 3 => 0x29491deb3e0c34c99f7620000029491deb558f82a5c070029491deb3e051558c35de000a52477acf830d5667da68002477ad9f558f830c1031e000a524767d563e0ac30e0380000091d9f7acc3a51563c1c00a524767d5630deb3e0fe80029467d5630e477acf83b2000a524767d5630c7d7ace3800294558f830c227ad9f62e0007ad9f558f808a9430cb68001eb67d563e294b1cc330200091deb558f8a519f30cbb80029467d563e1eb30e472aa000a51eb67d563e0c308a478
  | 8, 2, 4 => 0x29467d563e0227acc32b2000a51eb558c3146473e2678001eb67d563e0c3a524792a000002947ad9f3e0c391e527001eb67d563e0c3a501008a0007ad9f3e0c3a5247b1ecc8001eb67cf830e945594d9da000a524767cc33e1560e0338002477ad9f3e0c3a8a94ace00091d9f7ad5630e943e00a80029467cc33e06591deb77a00091d563e0c37ad9fa518a80024767deb5587da50c32da2477ad9f55a94040f830c9e90029491deb3e0c3145564ca000a524767d5630c7d7ae128
  | 8, 2, 5 => 0x19f558c33e2477addeafa000a52477ad9f194f830c9e8001eb67cf830e4708a94ace000a52477ad563e19f241ac80029491d9f5587d7acc32b2000a51eb558f830d9f91c4e80029491deb3e0c31959f4ca00091d563e0c3a519f6622c80024767d5630cf8a51eb036000a51eb3e0c367c5191e77891d563e0c3a50107ad9f8ca647558f830d9fae6947aebf90029467d563e2477acc32d6000a5247558f80e19f30ca98002947ad9f558f82c4c397e0007ad9f3e0c391e77a52b38
  | 8, 2, 6 => 0x24767deb30e943e15660e000a524767deb558f830cd4800000a52477ad9f558f830dc0091d9f558c33e038a52bf8002947ad9f3e15630e479ea00091d563e0c37ae32a52b9800000a51eb67cf830c22195c00a519f7acc3196473e26780029491d563e1eb30d9f63600091d563e0c37ad9fa52b78002477ad9f3e0c3041565360000024767deb30e94accf07002477ad9f3e0c3a515619e0000024767d563e29430e017001eb67d563e0c391c1003a000a51563e0c391d9f646278
  | 8, 2, 7 => 0x91deb67d563e0b6a89c007ad9f3e0c355944a52c780029491d9f558f830deb7da000a52477ad9f558f830c99800000a519f30cf80e2479dde947ad9f55a47088f830d3090029467d5630e477acf8826000a51eb67cf82424755a7780029491deb558f8144c32a6000a51eb558f830e4767e838001eb67cf830d5653694b1e0007ad9f3e0c304247559448000007ad9f558f830c10b1dc00a52477ad563e0c367c8a80029491d9f30d5635deb84a000a52473e0c3195eb67e328
  | 8, 2, 8 => 0x29491deb558c367cf840a000002477ad9f3e0c3a52b370029491d9f7ac7d558c328a000a52477ad5667cf8379178002947ad563e0c391c5193e000a52477ad9f3e0c35590d800247558f830c51a51ebafe000a524767deb30c7d5598580029491deb3e06567cc32a6000a519f7ad5630e471f65480024767d563e1eb30e94b02000a50f830deb67d8b91e778002947ad9f3e022558c328a00067d5630cf80e29491e4080029467cc37acf884a479de000a51eb67d563e247088908
  | 8, 2, 9 => 0x29491cf830d9f559eb4c6000a52477acf867cc37013880029491d9f7acc3558f842200091deb558f830c1067c51800294558f830deb67e3288a000a5247558c367cde7ae128002947ad563e19f7024797e00091deb67cf830c1055ab380024767cc33e065a51ebafe000a5247558c367deb3e0e78002947ad9f3e0c355a4718a000a52473e0c367d327ad3d8001eb67cf830e94042479de0007acf830e4767e83a52b38002947ad9f558f891cc32c600091d9f30cf87ad56a52c18
  | 8, 2, 10 => 0x1eb67d563e0c391e940820007ad9f3e0c3a515691e7680024767d5630deb84a94aa600091d9f30cf8a51eb5595280024767d5630e943e0ed83a000a524767deb30d563e05c800000a52477ad9f558f8241c007ad563e0c367c51a52c78a51eb5599f30dc091cf899e400002477ad9f3e0c3a500b7a51eb558c33e13091d9fa0e4007ad9f3e0c355ab3a52c780029491d9f558c338cf884a000a519f558f87acc391e8d80029491deb67d563e0c34c2000002477ad9f3e0c3a529a7
  | 8, 2, 11 => 0x24767deb558c33b4f8aa600091d9f558c3041eb3e2128002477ad9f3e0c34c294ace000a52477ad9f3e0c35596980024767cc33e038a51565360000024767d5630cf80403870029491d9f30cf87ad568820000029491cf830deb67d4170029467d563e2477adde7fa00091deb67cf830d560400b80029491d9f559eb30cf847e0000024767d563e2947acbd7002947ad9f558f830e479ae000a519f558c391cf87ace28001eb67cf830c65a5247902000a51eb558f82424767e838
  | 8, 2, 12 => 0x2947ad9f3e0c391d5606e0007ad9f558f830e9491ec780019f558c37acf884a94b1e2947ad9f55a47088f830c9e90024767deb5587da50c3a8a0007ad9f3e0c3a52479027280029467deb558c391cf806a000a51eb67cf830c2255a7780000091deb67cf824294acdc0091d563e0c3041eb67d8b80029467cc33e03891d565120000019f558c33e038a52c77001eb67d563e0c3a5022a5e000a524767d5630deb3e082800294558c33e19f8ca47a2e00091deb67cf830d56041588
  | 8, 2, 13 => 0x1eb67d563e0c304294b1e00091deb3e0c3a519f559d68001eb67cf830e94b1d5655600091d9f558c33e1eb041ec80029491d9f558f87acc325a00091d9f558f8a50c37ae01891d563e19f30dc0a51ebafe694558f830e47089eb67e32900294558f830d9f645eb77a00091d9f30cf87ae20a52b380029467deb30e473e0e960600067deb558c391cf8a52cb8001563e0c37ad9f62e94b1e00091deb67d563e0c3a509d8002477ad9f3e0c355a94192000a524767d567acc33e0e58
  | 8, 2, 14 => 0x7ad9f3e0c319694b1dc00a52477acf830d9f559328000007ad9f558f830e94a5dc007ad9f558f830e9491c2480024767cc33e038a5156ace0007ad9f3e0c3ace9491ec780029491d563e19f30deb6c200091deb67cf830c65a514d80000091deb67cf830c10195c00002947ad9f3e0c3512777002947ad9f3e0c391d5656e00091d9f30cf8a51567ade68001eb67cf830e9455a4790e000a51eb67cf830e471965280029467d563e09091deba2e000a52477ad9f558903e1308
  | 8, 2, 15 => 0xa52477ad9f5589e4c1c00a51eb67d563e0c391d2180029491d563e0c37ad9f8ca1eb67d563e0c34c29491ec79001eb67cf830e94ace4790e000a52477ad9f3e0c3195568002947ad563e0c30899fa0e000002947acf830e4767dd5700000a51eb67d563e0c3089c007ad9f3e0c391d56a51438000007ad9f558f830e94009c00a519f558f891deb30dfe80029491d9f30cf87ad560a6000a52477ad9f558f830c9e80029491cf830deb67d56752000a51eb67cf830c6591d448
  | 8, 3, 0 => 0x2477ad9f3e0c319694ace000001eb67d563e0c30400e70029491d5630cf80e19f62e000001eb67cf830c22a52b37001eb67cf830e9491d569ca000a519f7ad5630e473e0fd8001eb67cf830e4755a94b32000a5247558f830deb67c568002477ad9f3e0c327a94ace000a524767d567acf830caf8002477acf830d9f4ca94ace000a51eb67cf830c2291e778000007ad9f3e0c3a52c7b31c007ad563e0c3a519f91e828002947ad9f3e0c391d560520007ad9f3e0c391e949de718
  | 8, 3, 1 => 0xa5247558f830d307ad9f8ca4007ad9f558f830e4091ec78a52477ad9f558653e0c34c240091d563e0c37ad9fa52298001eb67cf830e94ace47b3200091deb67cf830e941969a80029491d9f558c37acf80aa000a51eb67d56088f830d3080000091deb67cf830d4dacdc000029491d5630cf80e05170029491deb3e09067d5676200091deb67d563e0c3a529d80024767d5630cf8a50100e200091deb67cf830e94558078002473e0c37ad9f8ca94ace000a52477ad9f30ca23e0d78
  | 8, 3, 2 => 0x91deb67cf830e94040658001eb67cf830d569de94b1e0007ad9f558f830c1091c2280029491cf830deb67e32506000a52473e0c3195eb67d8b8001eb67cf830e4755a94aca0007ad9f3e0c30424755a7780029491deb67d563e0c31ba0007ad9f558f830e9491e40800000a52477ad9f558901f5c0091deb67cf830e94acc078001eb67d563e0c3a5022082000002947ad9f3e0c391e777
  | 9, 0, 0 => 0xa5247558f830deb67d8b891deb67d563e29430cb68a524767d5630deb3e2128a524767d5630deb3e0e380029491d9f558c33e0387a51eb558f830e4767d91891deb558f830e9467eb98a52477ad563e0c367c51891deb67cf830e9455ab38a51eb67d563e24730e5f8a51eb67cf830e47559448001eb67d563e0c3a52c7791deb67cf830e945594d8002477ad9f558f830c107a524767d563e1eb30e038a52477ad9f558f830c908
  | 9, 0, 1 => 0xa524767cc33e1eb55a2080029491deb67d563e0907a52477ad9f558f830d308a51eb67d563e24730cb18002477ad9f3e0c3a52b37a51eb558f830e4767e8380029491deb67d563e0c37a51eb67d563e0c391c228a51eb67cf830e4755a77891deb67d563e29430ea2891d9f558c33e2947ade38a52477ad9f3e15630ca28a524767deb30d563e18580029491deb67cf830c657a524767d563e1eb30cac891deb67d563e0c3a50108
  | 9, 0, 2 => 0x7ad9f558f830e9491e408002947ad9f3e0c391e777a5247558f830deb67e328a52477ad9f3e0c3558658002947ad9f558f830c227a52477ad9f558f830c9e8a52477acf830d9f5593287ad9f558f830e9491ec78
  | 10, 0, 0 => 0x29491deb67d563e0c37
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 97 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 97 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 719 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_576 : ∀ i, 576 ≤ i → i < 640 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_640 : ∀ i, 640 ≤ i → i < 704 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_704 : ∀ i, 704 ≤ i → i < 719 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 15 704 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 719 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_64 wireD_ok_all_128)) (range_split wireD_ok_all_192 (range_split wireD_ok_all_256 wireD_ok_all_320))) (range_split (range_split wireD_ok_all_384 (range_split wireD_ok_all_448 wireD_ok_all_512)) (range_split wireD_ok_all_576 (range_split wireD_ok_all_640 wireD_ok_all_704))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 719 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 719 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 144 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 156 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1229 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1216 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1229 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216)))))))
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
theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_800 : ∀ i, 800 ≤ i → i < 813 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 800 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 813 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592)))) (range_split (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))) (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_102603__k11

theorem PEqualNP.Outside.V_meta_102603__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286217992715681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102603__k11.upper, PEqualNP.Outside.V_meta_102603__k11.lower⟩
