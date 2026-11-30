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

namespace PEqualNP.Outside.L_meta_87947_aux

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

section RunFacts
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
end RunFacts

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

def ccAt (D : Nat → Nat → Nat) (i : Nat) : Nat := fld (D (i / 128) (i / 8 % 16)) 256 (i % 8)
def ccPr1 (pairs : List (Nat × Nat)) (D : Nat → Nat → Nat) (i : Nat) : Nat := projBit (pairs.map Prod.fst) (ccAt D i)
def ccPr2 (pairs : List (Nat × Nat)) (D : Nat → Nat → Nat) (i : Nat) : Nat := projBit (pairs.map Prod.snd) (ccAt D i)
def ccWD (nd : Nat) (D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (i : Nat) : Nat × Nat × Nat :=
  if i < nd then (ccAt D i, P1 i, P2 i) else (0, 0, 0)
def ccWS (nd : Nat) (D : Nat → Nat → Nat) (i : Nat) : Nat := if i < nd then ccAt D i else 0
def ccOK (pairs : List (Nat × Nat)) (D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (i : Nat) : Bool :=
  (P1 i == projBit (pairs.map Prod.fst) (ccAt D i)) && (P2 i == projBit (pairs.map Prod.snd) (ccAt D i))
def ccSWD (idw nd : Nat) (D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => ccWD nd D P1 P2 (fld ids idw 0) :: ccSWD idw nd D P1 P2 n (ids >>> idw)
def ccSWS (idw nd : Nat) (D : Nat → Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => ccWS nd D (fld ids idw 0) :: ccSWS idw nd D n (ids >>> idw)
def ccSD (idw nd : Nat) (D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (SB : Nat → Nat → Nat → Nat) (SW : Nat → Nat)
    (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (SB s (j / 256) (j / 16 % 16)) (SW s) (j % 16)
  ccSWD idw nd D P1 P2 (packed &&& 15) (packed >>> 4)
def ccSS (idw nd : Nat) (D : Nat → Nat → Nat) (SB : Nat → Nat → Nat → Nat) (SW : Nat → Nat)
    (s j : Nat) : List Nat :=
  let packed := fld (SB s (j / 256) (j / 16 % 16)) (SW s) (j % 16)
  ccSWS idw nd D (packed &&& 15) (packed >>> 4)
def ccHAt (H : Nat → Nat → Nat) (s i : Nat) : Nat := fld (H s (i / 64)) 32 (i % 64)
def ccIdxH (H : Nat → Nat → Nat) (N : Nat → Nat) (fu s h : Nat) : Nat := bsr (ccHAt H s) h fu 0 (N s)
def ccIdx (H : Nat → Nat → Nat) (N : Nat → Nat) (fu s : Nat) (zs : List Nat) : Nat := ccIdxH H N fu s (hk 0 zs)
def ccCut (CN : Nat → Nat) (CH CV : Nat → Nat → Nat) (fu : Nat) (cbi : Nat → List Nat → Nat → Bool)
    (s h : Nat) (ws : List Nat) : Bool :=
  let i := ccIdxH CH CN fu s h
  decide (i < CN s) && (ccHAt CH s i == h) && cbi s ws (fld (CV s (i / 32)) 52 (i % 32))
def ccOri (syms : List (List (Nat × Nat))) (zs : List Nat) : List Nat := pickMin 0 zs syms zs (hk 0 zs)

def ccZ (dom goal : Nat) (pairs : List (Nat × Nat)) (mp : Nat) (pool : List Nat) (NN : Nat → Nat)
    (HT D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (SB : Nat → Nat → Nat → Nat) (SW : Nat → Nat) (nd idw fuN : Nat)
    (CN : Nat → Nat) (CH CV : Nat → Nat → Nat) (fuC : Nat) (cbi : Nat → List Nat → Nat → Bool)
    (syms : List (List (Nat × Nat))) (s : Nat) : Nat → Bool :=
  bar dom (goal &&& dom) pairs (pairs.map Prod.fst) (pairs.map Prod.snd) mp (ccSD idw nd D P1 P2 SB SW)
    (ccSS idw nd D SB SW) NN (ccHAt HT) (ccIdxH HT NN fuN) (ccOri syms) 0 pool (ccCut CN CH CV fuC cbi) s

def ccRoot (dom goal : Nat) (roots : List Nat) (_pairs : List (Nat × Nat)) (_mp : Nat) (pool : List Nat)
    (NN : Nat → Nat) (HT D : Nat → Nat → Nat) (_P1 _P2 : Nat → Nat) (SB : Nat → Nat → Nat → Nat) (SW : Nat → Nat)
    (nd idw fuN : Nat) (CN : Nat → Nat) (CH CV : Nat → Nat → Nat) (fuC : Nat)
    (cbi : Nat → List Nat → Nat → Bool) (syms : List (List (Nat × Nat))) (s : Nat) : Bool :=
  scr dom (goal &&& dom) s pool (roots.map (· &&& dom)) ||
    ccCut CN CH CV fuC cbi s (hk 0 (ccOri syms (roots.map (· &&& dom)))) (ccOri syms (roots.map (· &&& dom))) ||
    found (ccSS idw nd D SB SW) NN (ccIdx HT NN fuN) s (ccOri syms (roots.map (· &&& dom)))

def ccSide (dom goal : Nat) (roots : List Nat) (pairs : List (Nat × Nat)) (mp : Nat)
    (D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (nd : Nat) (syms : List (List (Nat × Nat))) : Bool :=
  (dom &&& mask256 == dom) && !isConstB dom goal && decide (roots.map (· &&& dom)).Nodup &&
  (mp == maskP pairs.length) &&
  pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 && (goal &&& dom).testBit p.2) &&
  span (ccOK pairs D P1 P2) nd 0 &&
  syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dom == dom) && (applyMoves ms (goal &&& dom) == goal &&& dom)) &&
  (roots.map (· &&& dom)).sublists.all (fun zs => zs == roots.map (· &&& dom) || !unorientedCov pairs zs)

theorem ccSpanAdd {f : Nat → Bool} : ∀ {a b o : Nat},
    span f a o = true → span f b (o + a) = true → span f (a + b) o = true
  | 0, _, _, _, h2 => by simpa using h2
  | a + 1, b, o, h1, h2 => by
    rw [Nat.add_right_comm]
    simp only [span, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ccSpanAdd h1.2 (by rw [show o + 1 + a = o + (a + 1) by omega]; exact h2)⟩

theorem ccProjBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

theorem ccWD_eq {nd : Nat} {pairs : List (Nat × Nat)} {D : Nat → Nat → Nat} {P1 P2 : Nat → Nat}
    (hw : span (ccOK pairs D P1 P2) nd 0 = true) (i : Nat) :
    ccWD nd D P1 P2 i =
      (let w := if i < nd then ccAt D i else 0; (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)) := by
  unfold ccWD
  split
  · next hi =>
    have h := span_ok hw i (Nat.zero_le i) (by omega)
    simp only [ccOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp_all [ccProjBit_zero]

theorem ccSWD_eq {idw nd : Nat} {pairs : List (Nat × Nat)} {D : Nat → Nat → Nat} {P1 P2 : Nat → Nat}
    (hw : span (ccOK pairs D P1 P2) nd 0 = true) (n ids : Nat) :
    ccSWD idw nd D P1 P2 n ids =
      (ccSWS idw nd D n ids).map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [ccSWD, ccSWS, ccWS, ccWD_eq hw, ih]

theorem ccCut_sound {dom Y : Nat} {CN : Nat → Nat} {CH CV : Nat → Nat → Nat} {fu : Nat}
    {cbi : Nat → List Nat → Nat → Bool} (hcut : ∀ s ws hint, cbi s ws hint = true → ¬ RunD dom Y s ws)
    {u h : Nat} {ys : List Nat} (hc : ccCut CN CH CV fu cbi u h ys = true) : ¬ RunD dom Y u ys := by
  unfold ccCut at hc
  simp only [Bool.and_eq_true] at hc
  exact hcut _ _ _ hc.2

theorem ccNoCut {dom Y : Nat} (s : Nat) (ws : List Nat) (hint : Nat)
    (h : (fun (_ : Nat) (_ : List Nat) (_ : Nat) => false) s ws hint = true) : ¬ RunD dom Y s ws :=
  absurd h Bool.false_ne_true

theorem ccLower (dom goal : Nat) (roots : List Nat) (L : Nat) (pairs : List (Nat × Nat)) (mp : Nat)
    (pool : List Nat) (NN : Nat → Nat) (HT D : Nat → Nat → Nat) (P1 P2 : Nat → Nat) (SB : Nat → Nat → Nat → Nat)
    (SW : Nat → Nat) (nd idw fuN : Nat) (CN : Nat → Nat) (CH CV : Nat → Nat → Nat) (fuC : Nat)
    (cbi : Nat → List Nat → Nat → Bool) (syms : List (List (Nat × Nat))) (lo n : Nat)
    (hside : ccSide dom goal roots pairs mp D P1 P2 nd syms = true)
    (hcut : ∀ s ws hint, cbi s ws hint = true → ¬ RunD dom (goal &&& dom) s ws)
    (hchk : ∀ s, s ≤ L - 1 →
      span (ccZ dom goal pairs mp pool NN HT D P1 P2 SB SW nd idw fuN CN CH CV fuC cbi syms s) (NN s) 0 = true)
    (hlo : roots.length = lo + 1) (hn : L = lo + n)
    (hroot : span (ccRoot dom goal roots pairs mp pool NN HT D P1 P2 SB SW nd idw fuN CN CH CV fuC cbi syms) n lo = true) :
    Lower dom roots goal L := by
  simp only [ccSide, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hside
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hnc0⟩, hnd⟩, hmp⟩, hpairs⟩, hw⟩, hsyms⟩, hproper⟩ := hside
  have hori : ∀ {u ys}, RunD dom (goal &&& dom) u ys → RunD dom (goal &&& dom) u (ccOri syms ys) :=
    fun {_ ys} h => pickMin_runD 0 ys h syms ys (hk 0 ys) hsyms h
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at hnc0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dom)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dom)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dom)
  · subst heq
    have hl := run_len hrun'
    rw [List.length_map] at hl
    have hrt := span_ok hroot s (by omega) (by omega)
    unfold ccRoot at hrt
    rw [scr_no pool hrun', Bool.false_or, Bool.or_eq_true] at hrt
    rcases hrt with hc | hf
    · exact ccCut_sound hcut hc (hori hrun')
    · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
      exact bar_all hd rfl rfl hmp (fun s j => ccSWD_eq hw _ _) hpairs hori (ccCut_sound hcut)
        (fun s hs i hi => span_ok (hchk s hs) i (Nat.zero_le i) (by omega)) s (by omega) _ hf.1
        (Run.perm hf.2 (hori hrun'))
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := List.all_eq_true.1 hproper zs (List.mem_sublists.2 hsub)
    rw [Bool.or_eq_true, beq_iff_eq] at hbad
    rcases hbad with hbad | hbad
    · exact heq hbad
    · rw [hcov] at hbad; contradiction

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeaa8eaa8c880c880eaa8eaa8c880c880eaa8eaa8c880c880eaa8eaa8c880c880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_62_1 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_62_1 : Nat := 0xfffffffcffc0ccc0fffffffcffc0ccc0fffffffcffc0ccc0fffffffcffc0ccc0
def roots_62_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeac0c880eac0c880eac0c880eac0c880eac0c880eac0c880eac0c880eac0c880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59_4 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_59_4 : Nat := 0xeeeeeeaaeecccc88eeeeeeaaeecccc88eeeeeeaaeecccc88eeeeeeaaeecccc88
def roots_59_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31_32 : Nat := 0xffffffff00000000
def goal_31_32 : Nat := 0xeaeaeaa8eaeaeaa8eaeaeaa8eaeaeaa8eaeaeaa8eaeaeaa8eaeaeaa8eaeaeaa8
def roots_31_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23_32 : Nat := 0xff00ff00000000
def goal_23_32 : Nat := 0xeaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8
def roots_23_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaaaaaa0aa000000aaaaaaa0aa000000aaaaaaa0aa000000aaaaaaa0aa000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61_2 : Nat := 0xcccccccccccccccc
def goal_61_2 : Nat := 0xfafafaaafaf0faa0fafafaaafaf0faa0fafafaaafaf0faa0fafafaaafaf0faa0
def roots_61_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaaaaa88aa008800aaaaaa88aa008800aaaaaa88aa008800aaaaaa88aa008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xc880c880c880c880c880c880c880c880c880c880c880c880c880c880c880c880
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29_2 : Nat := 0xcccccccc
def goal_29_2 : Nat := 0xfaf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0
def roots_29_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_58_1 : Nat := 0xa0a0a0a0a0a0a0a
def goal_58_1 : Nat := 0xffffffccff00cc00ffffffccff00cc00ffffffccff00cc00ffffffccff00cc00
def roots_58_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaeaa8a8c0c08080eaeaa8a8c0c08080eaeaa8a8c0c08080eaeaa8a8c0c08080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27_4 : Nat := 0xf0f0f0f0
def goal_27_4 : Nat := 0xeecccc88eecccc88eecccc88eecccc88eecccc88eecccc88eecccc88eecccc88
def roots_27_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa8a8a8a880808080a8a8a8a880808080a8a8a8a880808080a8a8a8a880808080
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa88aa8888008800aa88aa8888008800aa88aa8888008800aa88aa8888008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54_1 : Nat := 0xaa00aa00aa00aa
def goal_54_1 : Nat := 0xfffffcfcc0c0c0c0fffffcfcc0c0c0c0fffffcfcc0c0c0c0fffffcfcc0c0c0c0
def roots_54_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60_1 : Nat := 0x2222222222222222
def goal_60_1 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaeaeaa8eac0c880eaeaeaa8eac0c880eaeaeaa8eac0c880eaeaeaa8eac0c880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 37), (6, 7), (6, 14), (9, 11), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15), (13, 45), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [6610123361031, 11020937135886, 5510999122695, 9909045895947, 6619285229063, 11034511609355, 36305411180325, 36296854931235, 36296922041123, 11008102762251, 11021442426126, 5510662064903, 36322591050537, 46193011721995, 41795032320775, 46205814514958, 41824947873038, 48391952605959, 48404837769998, 48422017377038, 48542276723470, 39724321213221, 11008641011211, 6619100685063, 6619100947207, 36296922303267, 36310359083813, 36296989149987, 36327471843113, 44122837485353, 37525869891107, 39724858084133]
def NN : Nat → Nat
  | 3 => 5
  | 4 => 44
  | 5 => 292
  | 6 => 301
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9993eabf2701ee0b63986d581ac31755910fac9
  | 4, 0 => 0xc6698d2bc4125c52b736d9c9a333762c95d8063b8fc5b0a68e3432078dd7bc5d8ce4fcb98c5e8ebd8bf6ee5f86e0237e85b4c1f4841bd6bd832260c882de71e5814fbcef716b2e8862136c7d5dc6dc025d10716c587de0635508174b526659f34b56af504af444df442d8f85423229743ee1bf573cb0954f3738cef7334691ea2d09d9d22aa8c9a2250ce41324554dac1ee72f531ea84e101db30a860f1fce070b3114160a76c17907f4c03702a02536
  | 5, 0 => 0x23cd47362366326d2244a8d721ce392c214a53a5213b9d1b20561c45203b9a0d200dc7ec1d659a0a1d265e9b1b611a6c1b2929df1a73398218919047188d164d188b6e5617d57fe61796f9df165492e315d1737615cfccf713a8caa413645f70124dd9571209bd7c11e4d69a11dd3ed2116a631a111d0f9d10a32918104151d3102c32d11003753c0f88ef700f1fce070ee39d4f0db104600d17bcb30cd6cffb0c8aedb30b1e95130afba44c0ac98d47086cf2f108085dfe08032b9107e6cd7f07ca27c905f59e8c050ef42204cfb8b30494f17f046b38fc041d4be3041ac98e040f1dd303d488a803b0c7d702ff9580029f811a024a8d6401bac5cf00476cd4
  | 5, 1 => 0x51a1f9c5511e285050b5378c509b6f81508fc3c6505c341250316dca4ff2325b4fada6a44f20270d4eb608604e3b6bc24dfc30534d7ce16d4d7c89ad4c57da304bd51c6a4bb740094a3628d04a30f431496ec3d248d3f849483bad0742c1d77f42829c10418738264094391b404aac813e8076bf3e2f27e63de953c23bb430ab3b21efc13ada8b763a82c52f3a0ffe2338ec646738764369377d979735a27ebe35750a433513303f34d4e3e1349ded32333dc02532d2ed613293b1f231f6c3562f0f7a852ef484f32e2f88992df04d2a2d4f60b52d40d1b02b9c38162ab1aeb02a48ff95290acf4c28e211b7278ebc78271eec22260895b524e6a591245c5ea4
  | 5, 2 => 0x852dceeb84c38f6c8191e8717f30553e7d833eb57d193cfe7bafbdaf7b233af678f32e1f78e4f27078cf64e478bceb9e787ea386773e3a2d76ca54b87690ad43768a6a19754c39d075237c3b71f40ace7144c06b713ec2a070a49ff87090e1b26fa9a6b36e17cc2c6dc90c816d2fe2996b701b71688fb968681d2dc967ae8f756792a062676a94636761e80f676144bc65f7e3b464f919d66385dac8613f753e5fbabc955fa5c9f45f0c569b5d03d8a75cee84bb5ceb529c5cd035365cc1a4fb5c30efa35ba073fa5b61388b5b1757cd59d9a5b459b230dc59156e5358943391577c4a3f5626a3a35525a41654a4de8e54a4b847545d95db52ee9a9e52a3c682
  | 5, 3 => 0xc6e4fed4c5f6c2bdc454bbf7c41369a4c3afb488c3105b70c0cb43f5bf1e832cbf166c36bd99f6a1bc2a4ca6bbabb5fdbaf7c76fb5f63ac2b5c2d765b3d0dd22b3be2df9b38b4dd3b254d98eb0b16c77af799c90ae5fd19babc4a205aa0cd13ca9fc4b5ca945432ba7a6b37ca783563ba7435342a6054621a50e2b11a441f492a4161c69a3b174bca2734473a21f3a7ca1c0b4b8a0a13b5d9fbdb2ec9fae45009f3005229bef11289ae2d4e69a6df02396cc9693969b00159269f21e924e90c191f55d28915d40018fc0c7968f90669e8f41cecb8f418e578f0342038d1d3c5c8ce93d168cccd4978b82428a88e2183d8888432e887bcc0387a295b486ac15f7
  | 5, 4 => 0xffe57488ff547677fec1ac28fbbb0714f965343af5b6e4fff007752dee021f3ceb1109bbe7838a1fe382dd75e31ba608e2ce1001e24e8d55e185a2f0e0030ad1df9f6c58deda4548dd9eaa85dc954257dc8f8c52d869cec3d7baed2fd7426cefd686efded562be30d54d9339d4c9adb2d2698301d0371329cd7275c0c9c4a939c985ac32c9649dd5c9161bcbc84becb2
  | 6, 0 => 0x2a60ff8f2a48ff95290acf4c28f0a53928e211b7289d02bc270b03de25a509332557ae112514d4b5246ba9d92261f78e21c0242c21428e212120566c20a500061efef9231ce122ff1bd3fd841b2929df1b171b191ad9a3b21a928cca19cb622219464faa18a26f791782a15e171c8c0517108ead1694a22e1600589415d81e4815d0da49149f753e13645f701266a7c7125878620f6491320f5336310f1fce070e2c67630da784ce0c1f3c870bcb4f2c0b6e94320afba44c09a3c65f08c86a63086cf2f1085ae9b3072d757706e68d6605ee8e6b05c6879905549da10548be780506640d041ac98e040f1dd303b0c7d70366aa41029f811a01bac5cf00d7f0ac
  | 6, 1 => 0x5292e42851aa8be751a2e52d5196082551635f9050d47de6506b5b5b505c34124fada6a44f8fff5f4f7d8c634d7c89ad4d7877b94cb623674b5a61c14b22a4df4a21a9704a0593be49c6266e469eff2645fc993a45197eaa4449c6e043533e7742e7b68d42c1d77f42829c104279b182427373404214f79241cafd144183e62c4036f8073f93c8db3f2d04c03d9dc1363d5c70f23ce2a0a53b21efc138ec6467372650b93655ea94360accc53588d347354997d834e789673499db3e3412153c33cafe54339eec9c33431395331095e931dae103318663ed3147287e308db4e42fef2b282f733ea92e52b2fc2e1b67d12d40a9f42c9d50862c582d4b2acab2b2
  | 6, 2 => 0x802a35f87fed28667ef90a3a7ea52a9a7d0eb13b7c6fd11b7a9c0dc478ec8121787c5af677a6a4ab7445a6b5737f75f7734c6e6271f40ace7162838070ae07ab6fa9a6b36ee798d96ea570046e41b5e36d1e8b116c7e6f8d6b7180a36b3e4af76a837b956a16deaf6991ce246949f7d66934f681686e9bda685c28de67ae8f756713f9e666014baf65c68e1f6594bfe264c1853164bd0a7d640b49fc63f1beb46280fe876241c31861dff08a61dfb4a75ebaa3da5e9639f35e6e33215ba073fa5b670a3a5b61388b5aaef20b5a282ac1598d301e5986e0e159159482583a84f9580158be577f0e465605b14d55c13d205400e09b53d6c8e3535b9b9552ee9a9e
  | 6, 3 => 0xd02990d9ceb72ff8cd6d2e54cae6951ec93e5f53c764d267c6e0ece0c3023110c0871139bec67373be935888bc534931bc383761b9da9e6eb9abea8fb91eb561b7b2eb27b58b625ab5290c62b4b0065eb47f2618b35bb289b232091bb1d62a66af799c90ae8ffcf9ac1eaa63ac1af8eca9bd72b6a871c0faa7188f03a67f7706a60109aca23e1564a202a7a4a1c0b4b8a1712e8ba12a17a3a07379059fc6ee879f3b309b9f39fa529d9588649a88cb9399b7469a969b00159674c19395fc1c0b9572c4119174d4f7915d40018efb7c7f8c5e12728c06420b88e2183d889292108888432e884b7b28876f7b85865b5dd7855f8c8383bbed1f829806918148d888
  | 6, 4 => 0xff6d1ffeff547677fbeade87fbbb0714fb0f828bfa667ec4f9642421f8d81426f835a693f80d9fc1f6cb9bb6f61b0ba9f5d38d0ef359f987f16bb5a5f0f748ecee021f3cedd24642edb2990fed6b8227eb7b64d6e86223d1e6883c41e505bdfae4d9f5cae2b26cfde1d71101e0ff3f70e0ef09ffe0195e6adf376d53defd3509dea6adbbde9f3bb1de29fa58de257fa4dd179b7bd89f7cf6d86c0d65d5f42528d54d9339d53a666ad4c9adb2d385f72ed1d9f73b
  | 7, 0 => 0xe505bdfaaf799c90a1c0b4b8a1712e8ba12a17a39f39fa5295fc1c0b8c5e12728888432e7ea52a9a7445a6b56b7180a36949f7d6686e9bda6594bfe25ba073fa5b61388b55c13d204d7877b92fef2b28270b03de160058940f1fce070da784ce
  | 8, 0 => 0xf1fce07
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000033ff00000000000000000000000000000000000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000000f0f
  | 0, 1 => 0x5f0000005f000000000000000000000000000000000000000000000000000000550000ffff000000000000000000000000000000000000000000000000000000550000005500000000000000000000000000000000000000000000000000000033000000330000000000000000000000000000000000000000000000000000000f0000000f000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ff00
  | 0, 2 => 0xff0000ffff000000000000000000000000000000000000000000000000000000ff0000ff00000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aa000000aa
  | 0, 3 => 0xf0f00000c0c00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000c0c00000c0c000000000000000000000000000000000000000000000000000005ff000005ff00000000000000000000000000000000000000000000000000000505000005050000000000000000000000000000000000000000000000000000030300000303
  | 0, 4 => 0x22220000222200000000000000000000000000000000000000000000000000001f1f00001f1f000000000000000000000000000000000000000000000000000011110000ffff000000000000000000000000000000000000000000000000000011110000111100000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00003f3f00000000000000000000000000000000000000000000000000000f0f00000f0f
  | 0, 5 => 0x33cc000033cc000000000000000000000000000000000000000000000000000033330000ffff000000000000000000000000000000000000000000000000000033330000cccc00000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000333300000000000000000000000000000000000000000000000000000000000033000000330000000000000000000000000000000000000000000000000000003232000032320000000000000000000000000000000000000000000000000000303000003030
  | 0, 6 => 0x55550000000000000000000000000000000000000000000000000000000000005500000055000000000000000000000000000000000000000000000000000000505000005050000000000000000000000000000000000000000000000000000044440000444400000000000000000000000000000000000000000000000000003f3f00003f3f00000000000000000000000000000000000000000000000000003f3f000000000000000000000000000000000000000000000000000000000000373700003737000000000000000000000000000000000000000000000000000033ff000033ff
  | 0, 7 => 0x5f0000005f00000000000000000000000000000000000000000000000000000055ff000055ff000000000000000000000000000000000000000000000000000055aa000055aa000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000000055550000aaaa000000000000000000000000000000000000000000000000000055550000777700000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000555500004444
  | 0, 8 => 0xa0000000a00000000000000000000000000000000000000000000000000000009999000099990000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088880000000000000000000000000000000000000000000000000000000000008080000080800000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000000066660000666600000000000000000000000000000000000000000000000000005f5f00005f5f
  | 0, 9 => 0xaaa00000aaa00000000000000000000000000000000000000000000000000000aa880000aa880000000000000000000000000000000000000000000000000000aa550000aa550000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000000a8a80000a8a80000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a0a000000000
  | 0, 10 => 0xaaaa0000a8a80000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000088800000000000000000000000000000000000000000000000000000aaaa000080800000000000000000000000000000000000000000000000000000aaaa000055550000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa80000aaa8
  | 0, 11 => 0xafaf000000000000000000000000000000000000000000000000000000000000af0f0000af0f0000000000000000000000000000000000000000000000000000aaff0000aaff0000000000000000000000000000000000000000000000000000aaff000000000000000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000bbbb0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000aaa0
  | 0, 12 => 0xc8880000c8880000000000000000000000000000000000000000000000000000c0f00000c0f00000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000bbbb0000bbbb0000000000000000000000000000000000000000000000000000bbbb000000000000000000000000000000000000000000000000000000000000afaf0000afaf
  | 0, 13 => 0xccc80000ccc80000000000000000000000000000000000000000000000000000ccc00000ccc00000000000000000000000000000000000000000000000000000cc880000cc880000000000000000000000000000000000000000000000000000cc800000cc800000000000000000000000000000000000000000000000000000cc330000cc330000000000000000000000000000000000000000000000000000cc000000ffff0000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c80000c8c8
  | 0, 14 => 0xcccc0000ffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc0000ccc00000000000000000000000000000000000000000000000000000cccc0000cc000000000000000000000000000000000000000000000000000000cccc0000c8c80000000000000000000000000000000000000000000000000000cccc000088880000000000000000000000000000000000000000000000000000cccc000033330000000000000000000000000000000000000000000000000000cccc00000000
  | 0, 15 => 0xeaaa0000eaaa0000000000000000000000000000000000000000000000000000ea000000ea000000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000dddd0000dddd0000000000000000000000000000000000000000000000000000cfcf0000cfcf0000000000000000000000000000000000000000000000000000cf000000cf000000000000000000000000000000000000000000000000000000ccff0000ccff0000000000000000000000000000000000000000000000000000ccdd0000ccdd
  | 1, 0 => 0xeeaa0000cc000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ee000000cc000000000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000ecec0000cccc0000000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eaea0000c0c00000000000000000000000000000000000000000000000000000eaea00000000
  | 1, 1 => 0xf000000000000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000eeee0000aaaa0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000eecc0000cccc0000000000000000000000000000000000000000000000000000eeaa0000eeaa
  | 1, 2 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f0f00000f0000000000000000000000000000000000000000000000000000000f0f00000e0e00000000000000000000000000000000000000000000000000000f0f00000c0c00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000f00f0000f00f0000000000000000000000000000000000000000000000000000f0000000f000
  | 1, 3 => 0xfa000000fa000000000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000f8f80000f0f00000000000000000000000000000000000000000000000000000f5f50000f5f50000000000000000000000000000000000000000000000000000f3f30000f3f30000000000000000000000000000000000000000000000000000f3f00000f3f00000000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000f0f00000f3f3
  | 1, 4 => 0xfafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000faf00000f0f00000000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000faaa000000000000000000000000000000000000000000000000000000000000faa00000faa0
  | 1, 5 => 0xff00000000000000000000000000000000000000000000000000000000000000fefe000000000000000000000000000000000000000000000000000000000000fe000000fe000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc0000cccc0000000000000000000000000000000000000000000000000000fccc0000fccc0000000000000000000000000000000000000000000000000000fc000000fc000000000000000000000000000000000000000000000000000000fafa0000fafa
  | 1, 6 => 0xff050000ff050000000000000000000000000000000000000000000000000000ff000000ffff0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff000000fc000000000000000000000000000000000000000000000000000000ff000000fa000000000000000000000000000000000000000000000000000000ff000000cc000000000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ff00000000ff
  | 1, 7 => 0xffaa000000000000000000000000000000000000000000000000000000000000ffa00000ffa00000000000000000000000000000000000000000000000000000ff880000ff000000000000000000000000000000000000000000000000000000ff800000ff800000000000000000000000000000000000000000000000000000ff550000ff550000000000000000000000000000000000000000000000000000ff300000ff300000000000000000000000000000000000000000000000000000ff110000ff110000000000000000000000000000000000000000000000000000ff0f0000ff0f
  | 1, 8 => 0xffee0000ffee0000000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffcc0000ff000000000000000000000000000000000000000000000000000000ffcc000000000000000000000000000000000000000000000000000000000000ffc00000ffc00000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffaa0000aaaa
  | 1, 9 => 0xffff000000000000000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffc000000000000000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fffa000000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000fff00000ff000000000000000000000000000000000000000000000000000000fff000000000
  | 1, 10 => 0xffff000088000000000000000000000000000000000000000000000000000000ffff000055550000000000000000000000000000000000000000000000000000ffff000055000000000000000000000000000000000000000000000000000000ffff000044440000000000000000000000000000000000000000000000000000ffff000033330000000000000000000000000000000000000000000000000000ffff000011110000000000000000000000000000000000000000000000000000ffff00000f0f0000000000000000000000000000000000000000000000000000ffff00000055
  | 1, 11 => 0xffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000ccc00000000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000ffff0000c0c00000000000000000000000000000000000000000000000000000ffff0000c0000000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff0000a0a00000000000000000000000000000000000000000000000000000ffff00008888
  | 1, 12 => 0xffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa076513ca67513cf674f3a46d51397874e3
  | 4, 0, 0 => 0xb58b7d45400cfb59746400b0977659400b5977159400cf976b59400a59f7649400c2a47651400cfbe68594009769514e400cf917659400b59787454cfb5977659500b5976751400cf765922400976d514c400caa276514
  | 4, 0, 1 => 0xcf976d4f400cf9f6849400cfbe8276400b2977055400b597592d400978551454009076514f400bd978d59400cf97763d400b5977455400cfca7f76400b5a56849400cfa07659400b597763b400cfca6759400c69787594
  | 4, 0, 2 => 0xcfa2764f400b57d514540097765916400cf867d45400c1978959400cfb59741400b59776524009276514c400cf97764d400cf97592f400b2947059400b59776544
  | 5, 0, 0 => 0xcfb5977658500cfb5977650500ddb5765920500ddb5977639500b5978e450a500e3b5977655500cfb4977659500d6b5977659500bfb5977659500cfa297764c500e3af977659500cfb876591c500dcb597765950097592c150a500b59776593c500cf978576595
  | 5, 0, 1 => 0xcfa47659155009759512c15500cfb5975929500cfb5977659500b597817659500b5a5976859500cfba977659500b597765902500cfb5976227500b5765f5920500cfc297764c500cf7a765920500cfb5947659500c697695951500cf9786592c500cf97765d105
  | 5, 0, 2 => 0xcfb5a8764f500cfb5977657500cfbd977659500b597763c04500cfb5ac6539500cfb57d5945500cfca976d59500cf9f977659500b5978e5145500cfca9f7659500cfb5765926500cfb5a87640500978b765915500ddc6976959500b597765c59500d3b597592b5
  | 5, 0, 3 => 0xb597775905500cfb5764919500cf9769590c500dab5765120500cfb5392c20500978676590a500cfb5978959500cfb5977c345009776591504500cfb56d5920500cfb5976d39500b5a2977651500b597592c0a500cfb59b5928500cfb5a86849500cfb5926d595
  | 5, 0, 4 => 0xd4b59776395009786765951500b5a5765920500b5a5977639500cfa49f7659500d7b5977659500cfb576591d500dcb5937659500b5978b7659500cfb5a47659500b59759512c500dab597763c500b5978d5944500b597765925500cfc2a4764c500cfb57666595
  | 5, 0, 5 => 0xcfb5976859500cf9776591a500b57639200a500cf7d765915500b597765904500cf9788764c500d697763915500b59d765951500dbb5977659500cfb5975931500cfb59776385009776514515500b597765909500cfb2765920500cfb2977639500ddb597592c5
  | 5, 0, 6 => 0xcfb5765520500bfb5927659500cf9776590f500cf9f765949500cf97765912500cfb59a592c500b576513920500cf76592015500cf97763915500e397765917500cfb5765e595cab5a7765951600cfb5a37659500dfb5977459500cf92765915500b5978359515
  | 5, 0, 7 => 0xcfbe907659500b5a6977651500b5ae977659500d6b5765920500bfb5765920500d6b5977639500e3af765920500e3af977639500cfca907659500dcb5765920500dab597512c500b576593c20500b597763c39500cfb5957659500b597765145500e2b59476595
  | 5, 0, 8 => 0xb5ac65590a500cfb5765920500cfb5977639500b5a597592c500cfb9977659500cf976d594c500cf978e45155cfb59776514f600cfc2764c20500cfca765923500cfb597765a500cfbe766559500cfb3977659500cfcaa27659500cfb57d7659500cfc292764c5
  | 5, 0, 9 => 0xcf977e7659500b597392c0a500cfb5977859500b597765103500cfb5a8492c500b593765900500b5976d590a500cfbc977659500cfb297592c500cf9f977639500b697765908500d5b5977659500cfb5976759500b59761592c500cfb5978245500b597766a595
  | 5, 0, 10 => 0xb5978b7639500cfb5a47639500b59751392c500cfb5978e45500b59776514a500b5976d5951500cf9769594e500b5978d5145500cf97592c15500b58b7d7659500cfb5977f76500cf9776593f5cfb597764f45600dfb2977059500b597766251500cfc69769595
  | 5, 0, 11 => 0xb597763904500b597705901500dfb5977055500b5a876490a500d6b597592c500e3af97592c500b59776514f500b597593c2c500b29776590a500b597767055500d0b5977659500cfb597552c500df97705915500cbb5977659500cfc2a47659500cfb59773595
  | 5, 0, 12 => 0xb59776550a500dfb5977059500ddb2977659500cfb5974524500d6b5977651500cfb5977559500cf76392015500b5978e8b45500b5a8765149500cf9f97592c500c1af977659500977659150a500cfb597592c500cfc6975930500cfb5685920500b2977659515
  | 5, 0, 13 => 0xb597765134500b5978b592c500cfb5a4592c500c19776594b500b59776590a5009785765951500b59776453c500b597765551500cfb57d7639500cfca907639500cf9076590b500dfb597592e500cfb57659215009776595115500b59776590e500cfb59e65595
  | 5, 0, 14 => 0x9f97765951500d8b5977651500b597592c04500cfac655915500b597765951500cfb5987659500b5978d7059500b597765953500d6b5977637500d5b59776395cab597765145600b597807659500cfad9776595009f9776590a500b597765142500cfb5ab65595
  | 5, 0, 15 => 0xb59751452c500d2b5977659500b597765932500b597765104500cfb597763a500d1b576591e500cfb5846559500b5a8a57649500cdb59776595cfbe97766c59600cf592c2015500b5a476590a500cf977959115cfca76696559600cfb58e7d45500cf9076594f5
  | 5, 1, 0 => 0xb5a1977659500cfb576591f500b597765906500cfb5976f59500cfb2977655500765920150a500dab5977651500cfb597392c500cf867d7659500cfb5978d45500cfb59c7635500d6b597392c500cfb5978e42500b5a4765951500cfca90592c500b5978b76455
  | 5, 1, 1 => 0xb5978c76515cfca90766e59600ca90765951500b59776390a500b597765b04500cfb7977659500b5977661595007659512015500d4b5977659500ca9076590a500b59762512c500deb5977659500cfb2947659500b5a3765951500dfb5977039500b5976551455
  | 5, 1, 2 => 0xb597767251500cfb5977655500cfca766359500b5977651395
  | 6, 0, 0 => 0xcfb5947659500cfb597766859600cfb5978b7659600c2b59776590a600b59776705951600cfb59759512c600cfbbb5977659600d8cfb5977659600b5977669590a60000d6b597765950000bfb597765950000e3af977659500cfb59776392060000dcb597765950000b59776593c500cfb59b97592c6
  | 6, 0, 1 => 0xcfb597765904600c2b59776595160000cf9f977659500cfb597767459600cfb8b5977659600cfb5ac97592c6cfcab597766e5970000cfb5977659500dacf97765915600cfb597765915600cfb59793592c600b59776655951600cf999776591560000cfc297764c500cab597765951600b597907659516
  | 6, 0, 2 => 0xb5977659510a600cfccb5977659600ddb59776695960000b597592c0a500e3b5af977659600cfb59759492c600cfb5978e592c600cfb597765900600c1b597765951600cfb59759452c600cfb597766359600cfb6b5977659600e2cf97765915600cf9776591514600cfb5af977659600cfb59776593e6
  | 6, 0, 3 => 0xcfb59776514560000b5978b765950000cfb5a47659500e2dfb597765960000b59759512c500b5ac9776590a600dacfb5977659600cfc0b5977659600b5979376590a600cfb5ac976559600cfb57b765920600cfc2b597764c600cfc4b5977659600cfb5a897592c600cfb597765927600cf978e8676596
  | 6, 0, 4 => 0xb5978e76590a600b59776595148600cfb59762592c600b59793765951600b5977659450a600dfcfb5765920600dfcfb5977639600cfb597592c20600e2cfb5977659600cfb597765914600cfb597655945600d1cfb5977659600d6cfb5977639600cfb59776594b600b59776590a05600cfb59f9776596
  | 6, 0, 5 => 0xcf9776591510600b59776595145600cfb5978e7645600cfb597797659600e3cfb5977639600cf9776592c1560000cfb597685950000b597765904500cfc7b5977659600b5ac97765951600cfc2b5976d59600cfc6b5765920600cfc6b5977639600cfc697766959600cf9776593915600b5977659490a6
  | 6, 0, 6 => 0xcfb597763936600cfb597765956600b5977659200a600cfb5978f7659600b597765b590a600cfb5977c7639600cfb597592c28600cfb597777659600cfb59796765960000cf7659201550000cf97763915500cfc9b5977659600d6b597765939600cfb597763934600b59776595149600b5978e7659516
  | 6, 0, 7 => 0xcf9776655915600cfb597765918600cfb597767259600cfbbb5977639600cfb59776591b600e6cfb5977659600cfca9776591560000d6b597763950000cfca907659500cf9790765915600cf977659151360000b597765145500cfb597765939600cf9776705915600cfb597765908600cfb5978c76596
  | 6, 0, 8 => 0xcfc29776591560000cfb5977639500cfceb5977659600cfb576592015600e5cfb5977659600cf9776695915600cfb597765910600cf9776591511600e2cfb5937659600b59776595120600cfc5b5977659600cfb59776592c600e0cfb5977659600cfb597765917600cfb59776645960000cfb57d76595
  | 6, 0, 9 => 0xcfcab5907659600cfb5978a7659600cf977659150a600cfb597767059600d3cfb5977659600cfb59776592b600cfb5978e5945600cfb597947659600cfb5af765920600cfb5af977639600cfb597765943600cfaf97766959600cfb59e977659600dfb597767059600dfcfb597592c60000cfb57659205
  | 6, 0, 10 => 0xcf97592c15500cfb597765923600cfb59776592e600dfcfb5977059600cfb5a2977659600e4cfb5977659600cfb597766559600cfbeb5977659600e3cfb597592c600cfcab5766559600d9cfb5977659600cfcab5977659600c2bfb5977659600cfb597907659600cfb59776591360000cfc69769595
  | 6, 0, 11 => 0xcfb597765933600cfb597766059600b5977659513c600cfb59776590a600b59776590a07600e2cfb5765920600d1cfb5765920600cfc1b5977659600cfc3b5977659600dfb59776590a600cfc2b5977659600cf9776595115600dacfb597763960000cfb5978e45500cfc8b5977659600cfb5ab9776596
  | 6, 0, 12 => 0xddcfb5977659600e3b59776595160000dfb5977059500cfa897765915600cfb597765951600cfb59782765960000977659150a500cf977659491560000cfb597592c500cf978e765915600cfb59b977659600cf9776594515600dfb597765951600e3b59776590a600cfb59776592a600b597765951446
  | 6, 0, 13 => 0xcfb597867659600cfb576655949600cfb59776392c60000b59776590a500cfb597765949600cfb5978e7659600dacfb597592c600b5978d765951600cfb590765949600cfb597765945600cfb597765935600cfb597592c27600cfb597765905600009776595115500cf9776594c15600cfb5ac9776596
  | 6, 0, 14 => 0xcfb597766539600cfcab5977639600cfb597766e59600cfb597907639600cfb59776590b600cfb597765b59600dacfb5977651600cfb59776703960000b597765951500cf97765d5915600cfa89f977659600cfb59776590d600b6b59776590a600b59776590a04600cfb597765937600cfcab5a876596
  | 6, 0, 15 => 0xcfc6977659156cfb59776696559700cfb59776594f600cfb59776390a600cfb5a476594c600dab597765951600cfb59759392c600cfb59776594a600cfc2b5977639600cfb597765924600cfb5a5977659600b5978e8b7659600dfcfb2977659600cfb597766259600dab59776590a600cfb5977659036
  | 6, 1, 0 => 0xb5977659390a600cfb593765920600cfb59770592c600cfb5a8765949600cfb59776593c600d3cfb597592c600cfb597592c2b600cfb5aa977659600cfb597765139600cfb597765901600b5977776590a60000dab5977651500dfcfb597765560000cfb597392c500cfb5a9977659600cfb5b19776596
  | 6, 1, 1 => 0xcfb597763937600cfb597765955600e1cfb597765960000b59776390a500b59776595139600cfb597764939600cfb5978e7639600cfb597764539600b59776592c0a6cfcab597765951700dfcfb5977659600cfb59765592c600cfcab597592c600cfb59790592c600d6cfb5977659600cfb5977659446
  | 6, 1, 2 => 0xcfb5978d765960000cfb5977655500cab59776590a60000b597765139500b5979076590a600cfb5977659476cfcab597765945700cfb5977c7659600b5977670590a600cfb597592c0a600cfb597765942600b5977659512c600cfb5977659346
  | 7, 0, 0 => 0xcfb597592c5cfb59776590a6cfc2b59776596cfb5977665596cfcab59776596cfb5979076596cfb597767059600cfb5765920500cfb59776395cfb59776592c6cfb5977659396e2cfb59776596dacfb59776596cfb5af977659600cfb59776595cfb5977659156
  | 7, 0, 1 => 0xdfcfb5977659600b597765951500b59776590a5cfb5977659496cfb5978e76596cfb5977659456cfb5ac9776596cfb5977659516
  | 8, 0, 0 => 0xcfb59776595
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 52
  | 8 => 44
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x387800000000000000000000000000000000000000000000000000000000000037ff0000000000000000000000000000000000000000000000000000000000000667000000000000000000000000000000000000000000000000000000000000319f0000000000000000000000000000000000000000000000000000000000000e6000000000000000000000000000000000000000000000000000000000000039ff00000000000000000000000000000000000000000000000000000000000039980000000000000000000000000000000000000000000000000000000000000787
  | 0, 1 => 0x1fc06700000000000000000000000000000000000000000000000000000000001e3fff00000000000000000000000000000000000000000000000000000000001e0060000000000000000000000000000000000000000000000000000000000005c018000000000000000000000000000000000000000000000000000000000003c0070000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000003f9f0000000000000000000000000000000000000000000000000000000000003f80
  | 0, 2 => 0x1fffff00000000000000000000000000000000000000000000000000000000001fff8000000000000000000000000000000000000000000000000000000000001fc07f00000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000001c007800000000000000000000000000000000000000000000000000000000001bc07f00000000000000000000000000000000000000000000000000000000001a0067000000000000000000000000000000000000000000000000000000000001c01f
  | 0, 3 => 0xe3c6070000000000000000000000000000000000000000000000000000000000e3c0000000000000000000000000000000000000000000000000000000000000e1c7870000000000000000000000000000000000000000000000000000000000e007800000000000000000000000000000000000000000000000000000000000c206070000000000000000000000000000000000000000000000000000000000ffc67f0000000000000000000000000000000000000000000000000000000000e20600000000000000000000000000000000000000000000000000000000000021c180
  | 0, 4 => 0x1f1980000000000000000000000000000000000000000000000000000000003e7cf870000000000000000000000000000000000000000000000000000000003243fff00000000000000000000000000000000000000000000000000000000032408000000000000000000000000000000000000000000000000000000000000ffc7ff0000000000000000000000000000000000000000000000000000000000fc07f80000000000000000000000000000000000000000000000000000000000e3ff9f0000000000000000000000000000000000000000000000000000000000e3c787
  | 0, 5 => 0x33a39e7000000000000000000000000000000000000000000000000000000000325ffff000000000000000000000000000000000000000000000000000000000325c667000000000000000000000000000000000000000000000000000000000325f998000000000000000000000000000000000000000000000000000000000325c0000000000000000000000000000000000000000000000000000000000003203980000000000000000000000000000000000000000000000000000000000305f9980000000000000000000000000000000000000000000000000000000003043818
  | 0, 6 => 0x3fe00000000000000000000000000000000000000000000000000000000000003e00e0000000000000000000000000000000000000000000000000000000000031c08600000000000000000000000000000000000000000000000000000000000da06600000000000000000000000000000000000000000000000000000000003e7ff9f0000000000000000000000000000000000000000000000000000000003e7c0000000000000000000000000000000000000000000000000000000000003e7ff9800000000000000000000000000000000000000000000000000000000033ff9ff
  | 0, 7 => 0x3e00f800000000000000000000000000000000000000000000000000000000003ffce7f0000000000000000000000000000000000000000000000000000000003e1ce1f0000000000000000000000000000000000000000000000000000000003fe3fff0000000000000000000000000000000000000000000000000000000003fe319f0000000000000000000000000000000000000000000000000000000003fe3ff80000000000000000000000000000000000000000000000000000000003fe0e600000000000000000000000000000000000000000000000000000000003fe0660
  | 0, 8 => 0x300000000000000000000000000000000000000000000000000000000000032408070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffff80000000000000000000000000000000000000000000000000000000000dbf7f80000000000000000000000000000000000000000000000000000000003ffcfe7
  | 0, 9 => 0x3198000000000000000000000000000000000000000000000000000000000000318700000000000000000000000000000000000000000000000000000000001e31e000000000000000000000000000000000000000000000000000000000000031800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301f00000000000000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000000000000000000
  | 0, 10 => 0x1f01f000000000000000000000000000000000000000000000000000000000001f018000000000000000000000000000000000000000000000000000000000001c007000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000001ce60000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000319f
  | 0, 11 => 0xe3c0000000000000000000000000000000000000000000000000000000000000e3f78700000000000000000000000000000000000000000000000000000000001ff1ff00000000000000000000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000001ffff000000000000000000000000000000000000000000000000000000000001f99f000000000000000000000000000000000000000000000000000000000001f19f000000000000000000000000000000000000000000000000000000000001f198
  | 0, 12 => 0x700000000000000000000000000000000000000000000000000000000001c0078000000000000000000000000000000000000000000000000000000000018006000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000325f99f000000000000000000000000000000000000000000000000000000000325c0000000000000000000000000000000000000000000000000000000000000e3f79f
  | 0, 13 => 0xd806670000000000000000000000000000000000000000000000000000000000d806600000000000000000000000000000000000000000000000000000000000c006070000000000000000000000000000000000000000000000000000000000c006000000000000000000000000000000000000000000000000000000000000c5c6180000000000000000000000000000000000000000000000000000000000c03fff0000000000000000000000000000000000000000000000000000000000c006000000000000000000000000000000000000000000000000000000000000180067
  | 0, 14 => 0xda3fff0000000000000000000000000000000000000000000000000000000000da06670000000000000000000000000000000000000000000000000000000000da06600000000000000000000000000000000000000000000000000000000000da06000000000000000000000000000000000000000000000000000000000000da00670000000000000000000000000000000000000000000000000000000000da00070000000000000000000000000000000000000000000000000000000000da39980000000000000000000000000000000000000000000000000000000000da0000
  | 0, 15 => 0x1f19f000000000000000000000000000000000000000000000000000000000000318000000000000000000000000000000000000000000000000000000000001830780000000000000000000000000000000000000000000000000000000003fe0e670000000000000000000000000000000000000000000000000000000000fbc7e70000000000000000000000000000000000000000000000000000000000e007800000000000000000000000000000000000000000000000000000000000dfc67f0000000000000000000000000000000000000000000000000000000000de0667
  | 1, 0 => 0xc1c6000000000000000000000000000000000000000000000000000000000000c037800000000000000000000000000000000000000000000000000000000000c006000000000000000000000000000000000000000000000000000000000000da367f0000000000000000000000000000000000000000000000000000000000da0667000000000000000000000000000000000000000000000000000000000019f1ff000000000000000000000000000000000000000000000000000000000019c060000000000000000000000000000000000000000000000000000000000019c000
  | 1, 1 => 0x30000000000000000000000000000000000000000000000000000000000000000dbf7ff0000000000000000000000000000000000000000000000000000000000dbc6670000000000000000000000000000000000000000000000000000000000dbf19f0000000000000000000000000000000000000000000000000000000000dbc0000000000000000000000000000000000000000000000000000000000000da37e70000000000000000000000000000000000000000000000000000000000da06670000000000000000000000000000000000000000000000000000000000c1f79f
  | 1, 2 => 0x31c387800000000000000000000000000000000000000000000000000000000031c380000000000000000000000000000000000000000000000000000000000031c307800000000000000000000000000000000000000000000000000000000031c006000000000000000000000000000000000000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000003003818000000000000000000000000000000000000000000000000000000000303f8070000000000000000000000000000000000000000000000000000000003003800
  | 1, 3 => 0x300398000000000000000000000000000000000000000000000000000000000031c387f00000000000000000000000000000000000000000000000000000000031c38780000000000000000000000000000000000000000000000000000000003fe3e7800000000000000000000000000000000000000000000000000000000033df9f800000000000000000000000000000000000000000000000000000000033c39f800000000000000000000000000000000000000000000000000000000031ff87f00000000000000000000000000000000000000000000000000000000031c39f8
  | 1, 4 => 0x31df87800000000000000000000000000000000000000000000000000000000031df19f00000000000000000000000000000000000000000000000000000000031dc00000000000000000000000000000000000000000000000000000000000031c39f800000000000000000000000000000000000000000000000000000000031c3878000000000000000000000000000000000000000000000000000000000301f99f000000000000000000000000000000000000000000000000000000000301c0000000000000000000000000000000000000000000000000000000000003003998
  | 1, 5 => 0x3e000000000000000000000000000000000000000000000000000000000000003dfc0000000000000000000000000000000000000000000000000000000000003c03f800000000000000000000000000000000000000000000000000000000003de3e7f0000000000000000000000000000000000000000000000000000000003de06670000000000000000000000000000000000000000000000000000000003da3e670000000000000000000000000000000000000000000000000000000003c03e0000000000000000000000000000000000000000000000000000000000031df9ff
  | 1, 6 => 0x3e23f800000000000000000000000000000000000000000000000000000000003e03fff0000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003e03e000000000000000000000000000000000000000000000000000000000003e039800000000000000000000000000000000000000000000000000000000003e006000000000000000000000000000000000000000000000000000000000003e031800000000000000000000000000000000000000000000000000000000003e0007f
  | 1, 7 => 0x3e1c0000000000000000000000000000000000000000000000000000000000003e03f980000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003fe3fe00000000000000000000000000000000000000000000000000000000003e43f980000000000000000000000000000000000000000000000000000000003e43f800000000000000000000000000000000000000000000000000000000003e3ff87
  | 1, 8 => 0x3fbffff0000000000000000000000000000000000000000000000000000000003fa3fe70000000000000000000000000000000000000000000000000000000003fa3f800000000000000000000000000000000000000000000000000000000003fa00000000000000000000000000000000000000000000000000000000000003f83fe00000000000000000000000000000000000000000000000000000000003e1ff9f0000000000000000000000000000000000000000000000000000000003e1ff800000000000000000000000000000000000000000000000000000000003e1f19f
  | 1, 9 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003fe3fff0000000000000000000000000000000000000000000000000000000003fe00000000000000000000000000000000000000000000000000000000000003fdffff0000000000000000000000000000000000000000000000000000000003fdc0000000000000000000000000000000000000000000000000000000000003fc3ff80000000000000000000000000000000000000000000000000000000003fc3f800000000000000000000000000000000000000000000000000000000003fc0000
  | 1, 10 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003ffce600000000000000000000000000000000000000000000000000000000003ffce000000000000000000000000000000000000000000000000000000000003ffc6600000000000000000000000000000000000000000000000000000000003fff9980000000000000000000000000000000000000000000000000000000003ffc8000000000000000000000000000000000000000000000000000000000003ffc7870000000000000000000000000000000000000000000000000000000003ffc060
  | 1, 11 => 0x3ffc6670000000000000000000000000000000000000000000000000000000003ffc6600000000000000000000000000000000000000000000000000000000003ffc6000000000000000000000000000000000000000000000000000000000003ffc0600000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003fff19f0000000000000000000000000000000000000000000000000000000003fff0180000000000000000000000000000000000000000000000000000000003ffc007
  | 1, 12 => 0x3fffff80000000000000000000000000000000000000000000000000000000003ffffe70000000000000000000000000000000000000000000000000000000003ffff9f0000000000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000003fff8780000000000000000000000000000000000000000000000000000000003fff8000000000000000000000000000000000000000000000000000000000003fff7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c690000000000000000000000000000000000000000000000000000000000001eeb0000000000000000000000000000000000000000000000000000000000001eeb00000000000000000000000000000000000000000000000000000000000012ab0000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000002900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282
  | 0, 1 => 0x240040000000000000000000000000000000000000000000000000000000000001eeb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004801000000000000000000000000000000000000000000000000000000000000240040000000000000000000000000000000000000000000000000000000000001eeb0000000000000000000000000000000000000000000000000000000000001eeb0000000000000000000000000000000000000000000000000000000000001ec2
  | 0, 2 => 0xedeff00000000000000000000000000000000000000000000000000000000000eded600000000000000000000000000000000000000000000000000000000000ec03d00000000000000000000000000000000000000000000000000000000000ec01400000000000000000000000000000000000000000000000000000000000c803900000000000000000000000000000000000000000000000000000000000ec03d00000000000000000000000000000000000000000000000000000000000a402d00000000000000000000000000000000000000000000000000000000000ec03d
  | 0, 3 => 0x634386000000000000000000000000000000000000000000000000000000000063410400000000000000000000000000000000000000000000000000000000006343860000000000000000000000000000000000000000000000000000000000610382000000000000000000000000000000000000000000000000000000000042428600000000000000000000000000000000000000000000000000000000000ec03d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210100
  | 0, 4 => 0x125a11000000000000000000000000000000000000000000000000000000000006343860000000000000000000000000000000000000000000000000000000000001eeb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fc3bf00000000000000000000000000000000000000000000000000000000006d83bb00000000000000000000000000000000000000000000000000000000006343860000000000000000000000000000000000000000000000000000000000634386
  | 0, 5 => 0x12b612d000000000000000000000000000000000000000000000000000000000125bffb000000000000000000000000000000000000000000000000000000000125bffb000000000000000000000000000000000000000000000000000000000125a110000000000000000000000000000000000000000000000000000000000125a1100000000000000000000000000000000000000000000000000000000001212100000000000000000000000000000000000000000000000000000000000125a110000000000000000000000000000000000000000000000000000000000104a010
  | 0, 6 => 0x29000000000000000000000000000000000000000000000000000000000000002900c400000000000000000000000000000000000000000000000000000000002900c400000000000000000000000000000000000000000000000000000000002900c40000000000000000000000000000000000000000000000000000000000167e396000000000000000000000000000000000000000000000000000000000167e114000000000000000000000000000000000000000000000000000000000125a11000000000000000000000000000000000000000000000000000000000012fe13d
  | 0, 7 => 0x2f10fc200000000000000000000000000000000000000000000000000000000029ecc7d00000000000000000000000000000000000000000000000000000000029ecc7d0000000000000000000000000000000000000000000000000000000002901eeb00000000000000000000000000000000000000000000000000000000029012ab0000000000000000000000000000000000000000000000000000000002900c400000000000000000000000000000000000000000000000000000000002900c400000000000000000000000000000000000000000000000000000000002900c40
  | 0, 8 => 0x100300000000000000000000000000000000000000000000000000000000000004a52af00000000000000000000000000000000000000000000000000000000004a52af00000000000000000000000000000000000000000000000000000000004a400400000000000000000000000000000000000000000000000000000000000810290000000000000000000000000000000000000000000000000000000003b5ad500000000000000000000000000000000000000000000000000000000003b5ad500000000000000000000000000000000000000000000000000000000002f34fc6
  | 0, 9 => 0x16db3bb00000000000000000000000000000000000000000000000000000000016b73af00000000000000000000000000000000000000000000000000000000016133820000000000000000000000000000000000000000000000000000000001613382000000000000000000000000000000000000000000000000000000000161210000000000000000000000000000000000000000000000000000000000014ef2bf00000000000000000000000000000000000000000000000000000000010cb03900000000000000000000000000000000000000000000000000000000010ca010
  | 0, 10 => 0x16ff3bf00000000000000000000000000000000000000000000000000000000016ff13d00000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016ff13d00000000000000000000000000000000000000000000000000000000016fed5400000000000000000000000000000000000000000000000000000000016fe11400000000000000000000000000000000000000000000000000000000016ff3bf
  | 0, 11 => 0x16fe114000000000000000000000000000000000000000000000000000000000163738600000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016fe11400000000000000000000000000000000000000000000000000000000016fffff00000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016ff3bf
  | 0, 12 => 0x2da5eef00000000000000000000000000000000000000000000000000000000029c9c790000000000000000000000000000000000000000000000000000000002981c6900000000000000000000000000000000000000000000000000000000029800000000000000000000000000000000000000000000000000000000000002901c4000000000000000000000000000000000000000000000000000000000016ff3bf00000000000000000000000000000000000000000000000000000000016fe11400000000000000000000000000000000000000000000000000000000016ff3bf
  | 0, 13 => 0x2da5eef0000000000000000000000000000000000000000000000000000000002d81eeb0000000000000000000000000000000000000000000000000000000002da5eef0000000000000000000000000000000000000000000000000000000002d81eeb0000000000000000000000000000000000000000000000000000000002d49ed20000000000000000000000000000000000000000000000000000000002d01eeb0000000000000000000000000000000000000000000000000000000002d01ec20000000000000000000000000000000000000000000000000000000002da5eef
  | 0, 14 => 0x2da5eef0000000000000000000000000000000000000000000000000000000002da5eef0000000000000000000000000000000000000000000000000000000002da5eef0000000000000000000000000000000000000000000000000000000002da5ec60000000000000000000000000000000000000000000000000000000002da5eef0000000000000000000000000000000000000000000000000000000002da52af0000000000000000000000000000000000000000000000000000000002da40040000000000000000000000000000000000000000000000000000000002da4004
  | 0, 15 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003f13fc200000000000000000000000000000000000000000000000000000000039cbc790000000000000000000000000000000000000000000000000000000002da5eef0000000000000000000000000000000000000000000000000000000002fb5fef0000000000000000000000000000000000000000000000000000000002f11fc20000000000000000000000000000000000000000000000000000000002dedeff0000000000000000000000000000000000000000000000000000000002da5eef
  | 1, 0 => 0x3ffffd60000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003fffd7d0000000000000000000000000000000000000000000000000000000003ffe114
  | 1, 1 => 0x39020000000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003fff3bf0000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003fb7fef0000000000000000000000000000000000000000000000000000000003fb7fef0000000000000000000000000000000000000000000000000000000003ffffff
  | 1, 2 => 0x39cbc7900000000000000000000000000000000000000000000000000000000039cbc5000000000000000000000000000000000000000000000000000000000039cbc7900000000000000000000000000000000000000000000000000000000039cbc7900000000000000000000000000000000000000000000000000000000039ca01000000000000000000000000000000000000000000000000000000000039cbc790000000000000000000000000000000000000000000000000000000003927c440000000000000000000000000000000000000000000000000000000003903c40
  | 1, 3 => 0x3f13fc20000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003defc7d00000000000000000000000000000000000000000000000000000000039cbc790000000000000000000000000000000000000000000000000000000003bdbd790000000000000000000000000000000000000000000000000000000003bdbd7900000000000000000000000000000000000000000000000000000000039efc7d00000000000000000000000000000000000000000000000000000000039cbc79
  | 1, 4 => 0x3fffd7d0000000000000000000000000000000000000000000000000000000003fff3bf0000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003fdbffb0000000000000000000000000000000000000000000000000000000003fdbd790000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003fdbffb
  | 1, 5 => 0x3f121000000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003da7eef0000000000000000000000000000000000000000000000000000000003d03ec20000000000000000000000000000000000000000000000000000000003ffffff
  | 1, 6 => 0x3f13fc20000000000000000000000000000000000000000000000000000000003f13feb0000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f133820000000000000000000000000000000000000000000000000000000003f12129
  | 1, 7 => 0x3ffe1140000000000000000000000000000000000000000000000000000000003fdbffb0000000000000000000000000000000000000000000000000000000003fb7fc60000000000000000000000000000000000000000000000000000000003f93feb0000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f5bfd20000000000000000000000000000000000000000000000000000000003f13fc20000000000000000000000000000000000000000000000000000000003f37fc6
  | 1, 8 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003fb7fef0000000000000000000000000000000000000000000000000000000003fb7fc60000000000000000000000000000000000000000000000000000000003fb61040000000000000000000000000000000000000000000000000000000003f93feb0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffd60000000000000000000000000000000000000000000000000000000003fff3bf
  | 1, 9 => 0x3ffe1140000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003fdbffb0000000000000000000000000000000000000000000000000000000003fdbfd20000000000000000000000000000000000000000000000000000000003fda110
  | 1, 10 => 0x3fff3960000000000000000000000000000000000000000000000000000000003ffed540000000000000000000000000000000000000000000000000000000003ffed540000000000000000000000000000000000000000000000000000000003ffed540000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003ffe1140000000000000000000000000000000000000000000000000000000003ffe3960000000000000000000000000000000000000000000000000000000003ffe114
  | 1, 11 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffd60000000000000000000000000000000000000000000000000000000003fffd7d0000000000000000000000000000000000000000000000000000000003fffd540000000000000000000000000000000000000000000000000000000003fff3bf0000000000000000000000000000000000000000000000000000000003fff13d0000000000000000000000000000000000000000000000000000000003fff3bf
  | 1, 12 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffffd60000000000000000000000000000000000000000000000000000000003fffd7d0000000000000000000000000000000000000000000000000000000003fffd540000000000000000000000000000000000000000000000000000000003ffffff
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
def Z := ccZ dom_47 goal_47 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 231 8 10 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : span (Z 3) 5 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : span (Z 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : span (Z 4) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : span (Z 4) 12 32 = true := by decide +kernel
private theorem z4 : span (Z 4) 44 0 = true := (ccSpanAdd (ccSpanAdd z4_0 z4_16) z4_32 :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : span (Z 5) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : span (Z 5) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : span (Z 5) 16 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : span (Z 5) 16 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : span (Z 5) 16 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : span (Z 5) 16 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : span (Z 5) 16 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : span (Z 5) 16 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : span (Z 5) 16 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : span (Z 5) 16 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : span (Z 5) 16 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : span (Z 5) 16 176 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : span (Z 5) 16 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : span (Z 5) 16 208 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : span (Z 5) 16 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : span (Z 5) 16 240 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : span (Z 5) 16 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : span (Z 5) 16 272 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : span (Z 5) 4 288 = true := by decide +kernel
private theorem z5 : span (Z 5) 292 0 = true := (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z5_0 z5_16) (ccSpanAdd z5_32 z5_48)) (ccSpanAdd (ccSpanAdd z5_64 z5_80) (ccSpanAdd z5_96 z5_112))) (ccSpanAdd (ccSpanAdd (ccSpanAdd z5_128 z5_144) (ccSpanAdd z5_160 z5_176)) (ccSpanAdd (ccSpanAdd z5_192 z5_208) (ccSpanAdd z5_224 z5_240)))) (ccSpanAdd (ccSpanAdd z5_256 z5_272) z5_288) :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : span (Z 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : span (Z 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : span (Z 6) 16 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : span (Z 6) 16 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : span (Z 6) 16 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : span (Z 6) 16 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : span (Z 6) 16 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : span (Z 6) 16 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : span (Z 6) 16 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : span (Z 6) 16 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : span (Z 6) 16 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : span (Z 6) 16 176 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : span (Z 6) 16 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : span (Z 6) 16 208 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : span (Z 6) 16 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : span (Z 6) 16 240 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : span (Z 6) 16 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : span (Z 6) 16 272 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : span (Z 6) 13 288 = true := by decide +kernel
private theorem z6 : span (Z 6) 301 0 = true := (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z6_0 z6_16) (ccSpanAdd z6_32 z6_48)) (ccSpanAdd (ccSpanAdd z6_64 z6_80) (ccSpanAdd z6_96 z6_112))) (ccSpanAdd (ccSpanAdd (ccSpanAdd z6_128 z6_144) (ccSpanAdd z6_160 z6_176)) (ccSpanAdd (ccSpanAdd z6_192 z6_208) (ccSpanAdd z6_224 z6_240)))) (ccSpanAdd (ccSpanAdd z6_256 z6_272) z6_288) :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : span (Z 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : span (Z 7) 8 16 = true := by decide +kernel
private theorem z7 : span (Z 7) 24 0 = true := (ccSpanAdd z7_0 z7_16 :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : span (Z 8) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 8 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, z3, z4, z5, z6, z7, z8]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_47 goal_47 roots_47 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 231 8 10 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 5 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_47 roots_47 goal_47 9 :=
  ccLower dom_47 goal_47 roots_47 9 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 231 8 10 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 5 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_62_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 37), (9, 11), (9, 25), (9, 41), (13, 15), (13, 29), (13, 45), (17, 25), (17, 49), (19, 23), (19, 27), (19, 51), (21, 23), (21, 29), (21, 53), (33, 35), (33, 37), (33, 41), (33, 49)]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [9909046421785, 5510999122695, 14306890024715, 9909045895947, 36305411180325, 18730909247769, 36296854931235]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4ced5003
  | 5, 0 => 0xcafd92a087892162534137d94ced50030e619fdd
  | 6, 0 => 0x4ced5003
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000888888888888888800000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 0, 1 => 0xaaaaaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x865435
  | 5, 0, 0 => 0x854315875435865425865435654305
  | 6, 0, 0 => 0x865435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f807000000000000000000000000000000000000000000000000000000000007f80000000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000000000000000070718000000000000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000007f1ff800000000000000000000000000000000000000000000000000000000007807ff000000000000000000000000000000000000000000000000000000000007ffff
  | 0, 1 => 0x780000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ffb6f000000000000000000000000000000000000000000000000000000000047fa400000000000000000000000000000000000000000000000000000000000224fe20000000000000000000000000000000000000000000000000000000000172719000000000000000000000000000000000000000000000000000000000009e12f0000000000000000000000000000000000000000000000000000000000761ed000000000000000000000000000000000000000000000000000000000003805bf0000000000000000000000000000000000000000000000000000000000036b6b
  | 0, 1 => 0x7c9494
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
def Z := ccZ dom_62_1 goal_62_1 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 9 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 5 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : span (Z 6) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 6 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5, z6]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_62_1 goal_62_1 roots_62_1 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 9 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_62_1 roots_62_1 goal_62_1 7 :=
  ccLower dom_62_1 goal_62_1 roots_62_1 7 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 9 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 3 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_62_1

theorem low_62_1 : Lower dom_62_1 roots_62_1 goal_62_1 7 := S_62_1.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (6, 14), (6, 22), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [6610123361031, 11020937135886, 6619016007175, 9908843513611, 22016154995478, 11008102762251]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xac05225e
  | 5, 0 => 0xc98702aec5159104be3fb924ac05225e5299e96d3a6b8d41
  | 6, 0 => 0xac05225e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x987645
  | 5, 0, 0 => 0x986545876405987425987645986415987635
  | 6, 0, 0 => 0x987645
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x18e1c3c000000000000000000000000000000000000000000000000000000000061c33b000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000db8c70000000000000000000000000000000000000000000000000000000001f2473800000000000000000000000000000000000000000000000000000000019e3cc4000000000000000000000000000000000000000000000000000000000071e3c30000000000000000000000000000000000000000000000000000000000001fff
  | 0, 1 => 0x1ffe0000000000000000000000000000000000000000000000000000000000001f01fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1cede3d000000000000000000000000000000000000000000000000000000000167cf7f000000000000000000000000000000000000000000000000000000000146ce3d0000000000000000000000000000000000000000000000000000000000bdb9cf0000000000000000000000000000000000000000000000000000000001424630000000000000000000000000000000000000000000000000000000000098308000000000000000000000000000000000000000000000000000000000003121c20000000000000000000000000000000000000000000000000000000000000f5f
  | 0, 1 => 0x1fff0a00000000000000000000000000000000000000000000000000000000001f93fd2
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
def Z := ccZ dom_31 goal_31 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 6 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : span (Z 6) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 6 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5, z6]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_31 goal_31 roots_31 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_31 roots_31 goal_31 7 :=
  ccLower dom_31 goal_31 roots_31 7 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 3 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_59_4
def pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (6, 7), (6, 14), (6, 22), (12, 14), (13, 15), (13, 29), (13, 45), (20, 22), (21, 23), (21, 29), (21, 53), (28, 29), (28, 30), (36, 37), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62)]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [6619016269319, 30876621473565, 14319775188750, 13220263564814, 22016222365462, 14319892631047]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x89a9a1a26e872b21
  | 5, 0 => 0xfc11aec49980a90d89a9a1a26c7847d93789d78a16a2ecc7067ec379
  | 6, 0 => 0x89a9a1a2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 0, 1 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa98655098754
  | 5, 0, 0 => 0xa98635986505a98655a98525b98655a86515986545
  | 6, 0, 0 => 0xa98655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7001c000000000000000000000000000000000000000000000000000000000007001c0000000000000000000000000000000000000000000000000000000000001dc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe23c0000000000000000000000000000000000000000000000000000000001f8ffe300000000000000000000000000000000000000000000000000000000001f81ff0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x1ff801c0000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001e07e0000000000000000000000000000000000000000000000000000000000019861e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffd77f000000000000000000000000000000000000000000000000000000000157467d0000000000000000000000000000000000000000000000000000000000a9bdc70000000000000000000000000000000000000000000000000000000000a9910200000000000000000000000000000000000000000000000000000000015642380000000000000000000000000000000000000000000000000000000000a8b98200000000000000000000000000000000000000000000000000000000001b816f0000000000000000000000000000000000000000000000000000000000006efd
  | 0, 1 => 0x1ffd77f0000000000000000000000000000000000000000000000000000000001ff91020000000000000000000000000000000000000000000000000000000001e47e9000000000000000000000000000000000000000000000000000000000019a69e8
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
def Z := ccZ dom_59_4 goal_59_4 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 12 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 2 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 7 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : span (Z 6) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 6 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5, z6]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_59_4 goal_59_4 roots_59_4 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 12 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_59_4 roots_59_4 goal_59_4 7 :=
  ccLower dom_59_4 goal_59_4 roots_59_4 7 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 12 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 3 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_59_4

theorem low_59_4 : Lower dom_59_4 roots_59_4 goal_59_4 7 := S_59_4.noCircuit

namespace S_31_32
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [37525870486819, 41923883442981, 39724860188965, 41923916997923, 37525870487843, 46321963509027, 55118191273251, 44122839589673]
def NN : Nat → Nat
  | 4 => 5
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xacefab916ad2ce7e5f5ce351550bda7407c952e2
  | 5, 0 => 0xb740b46e7523d75b608578e95f5ce351550bda7430c7babe
  | 6, 0 => 0x5f5ce351
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000ff00000000
  | 0, 1 => 0xffffff0000000000000000000000000000000000000000000000000000000000ffff000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x96424096534876545096544065404
  | 5, 0, 0 => 0x876425876535765415876545096544986545
  | 6, 0, 0 => 0x876545
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e000000000000000000000000000000000000000000000000000000000000c631e00000000000000000000000000000000000000000000000000000000000318dd0000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ce722f0000000000000000000000000000000000000000000000000000000000003fff00000000000000000000000000000000000000000000000000000000000001ff
  | 0, 1 => 0xfffe000000000000000000000000000000000000000000000000000000000000ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e840000000000000000000000000000000000000000000000000000000000e739e20000000000000000000000000000000000000000000000000000000000b5add100000000000000000000000000000000000000000000000000000000005ad67f0000000000000000000000000000000000000000000000000000000000a5298000000000000000000000000000000000000000000000000000000000004a522e0000000000000000000000000000000000000000000000000000000000003ef70000000000000000000000000000000000000000000000000000000000000073
  | 0, 1 => 0xffff8c0000000000000000000000000000000000000000000000000000000000ffc108
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
def Z := ccZ dom_31_32 goal_31_32 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 5 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 6 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : span (Z 6) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 6 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5, z6]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_31_32 goal_31_32 roots_31_32 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_31_32 roots_31_32 goal_31_32 7 :=
  ccLower dom_31_32 goal_31_32 roots_31_32 7 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 10 4 4 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 3 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_31_32

theorem low_31_32 : Lower dom_31_32 roots_31_32 goal_31_32 7 := S_31_32.noCircuit

namespace S_23_32
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 49), (34, 35), (36, 37), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37526005228835, 41924018184997, 39724994933029, 41924051739939, 37526005231907, 55118191273251, 52918933136177]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaccce520
  | 4, 0 => 0xaccce52098540f3c02e399fd
  | 5, 0 => 0xaccce520
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000550055000000000000000000000000000000000000000000000000000000000033003300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb1a4
  | 4, 0, 0 => 0xb1a4b194b104
  | 5, 0, 0 => 0xb1a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | 5 => 16
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000000000000000000000000000000000000000000000000000c70000000000000000000000000000000000000000000000000000000000000036800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000c97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc40000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf0000000000000000000000000000000000000000000000000000000000000a400000000000000000000000000000000000000000000000000000000000000496
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
def Z := ccZ dom_23_32 goal_23_32 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : span (Z 3) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 3 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 5 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, z3, z4, z5]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_23_32 goal_23_32 roots_23_32 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_23_32 roots_23_32 goal_23_32 6 :=
  ccLower dom_23_32 goal_23_32 roots_23_32 6 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 3 3 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_23_32

theorem low_23_32 : Lower dom_23_32 roots_23_32 goal_23_32 6 := S_23_32.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 37), (9, 25), (9, 41), (13, 29), (13, 45), (17, 25), (17, 49), (21, 29), (21, 53), (24, 25), (28, 29), (33, 37), (33, 41), (33, 49), (36, 37), (40, 41), (44, 45), (48, 49), (52, 53), (56, 57), (60, 61)]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [18730909247769, 36357051586865, 36322826066217]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x995298d1
  | 5, 0 => 0x995298d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff80000000000000000000000000000000000000000000000000000000000001e07e0000000000000000000000000000000000000000000000000000000000019861e000000000000000000000000000000000000000000000000000000000015459900000000000000000000000000000000000000000000000000000000000039ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff95500000000000000000000000000000000000000000000000000000000001e27ea00000000000000000000000000000000000000000000000000000000001996be0000000000000000000000000000000000000000000000000000000000154d9900000000000000000000000000000000000000000000000000000000001fffff
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
def Z := ccZ dom_61 goal_61 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 5 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_61 goal_61 roots_61 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_61 roots_61 goal_61 6 :=
  ccLower dom_61 goal_61 roots_61 6 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_61_2
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (6, 7), (6, 14), (6, 22), (10, 11), (10, 14), (18, 22), (19, 23), (19, 27), (19, 51), (26, 27), (26, 30), (34, 35), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (50, 51), (50, 54), (58, 59), (58, 62)]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [11020937135886, 11008102762251, 6610123361031]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf32b5140
  | 5, 0 => 0xf32b5140
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000008888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000f03f000000000000000000000000000000000000000000000000000000000000cc30c000000000000000000000000000000000000000000000000000000000000380380000000000000000000000000000000000000000000000000000000000000e07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc8040000000000000000000000000000000000000000000000000000000000f23f200000000000000000000000000000000000000000000000000000000000cd34d20000000000000000000000000000000000000000000000000000000000aba3b9000000000000000000000000000000000000000000000000000000000054de4f
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
def Z := ccZ dom_61_2 goal_61_2 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 5 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_61_2 goal_61_2 roots_61_2 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_61_2 roots_61_2 goal_61_2 6 :=
  ccLower dom_61_2 goal_61_2 roots_61_2 6 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_61_2

theorem low_61_2 : Lower dom_61_2 roots_61_2 goal_61_2 6 := S_61_2.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (9, 41), (10, 11), (17, 25), (17, 49), (19, 27), (19, 51), (24, 25), (26, 27), (33, 35), (33, 41), (33, 49), (34, 35), (40, 41), (42, 43), (48, 49), (50, 51), (56, 57), (58, 59)]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [9909045895947, 9909046421785]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc38274813e4b3c2e
  | 5, 0 => 0xc3827481
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2b4428b104
  | 5, 0, 0 => 0x56885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff00000000000000000000000000000000000000000000000000000000000003e8fe300000000000000000000000000000000000000000000000000000000003c0fc00000000000000000000000000000000000000000000000000000000000330c3c00000000000000000000000000000000000000000000000000000000002a8b2300000000000000000000000000000000000000000000000000000000000073df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff29200000000000000000000000000000000000000000000000000000000003edfef00000000000000000000000000000000000000000000000000000000003c4fc80000000000000000000000000000000000000000000000000000000000332d7d00000000000000000000000000000000000000000000000000000000002a9b2700000000000000000000000000000000000000000000000000000000003fffff
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def Z := ccZ dom_59 goal_59 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 2 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 5 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_59 goal_59 roots_59 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_59 roots_59 goal_59 6 :=
  ccLower dom_59 goal_59 roots_59 6 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 6 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 4 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15)]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [6610123361031]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa8d11512
  | 4, 0 => 0xa8d11512
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | 4 => 12
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0000000000000000000000000000000000000000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000227
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2000000000000000000000000000000000000000000000000000000000000039d00000000000000000000000000000000000000000000000000000000000003ff000000000000000000000000000000000000000000000000000000000000026f
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
def Z := ccZ dom_15 goal_15 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : span (Z 3) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 4 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, z3, z4]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_15 goal_15 roots_15 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_15 roots_15 goal_15 5 :=
  ccLower dom_15 goal_15 roots_15 5 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 3 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_29_2
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (6, 14), (6, 22), (10, 11), (10, 14), (18, 22), (19, 23), (19, 27), (26, 27), (26, 30)]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11020937135886, 6610123361031]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3162df00
  | 4, 0 => 0x3162df00
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000c0c0c0c00000000000000000000000000000000000000000000000000000000088888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | 4 => 12
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000000000000000000000000000000000000000000000000000c60000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf900000000000000000000000000000000000000000000000000000000000000e6a00000000000000000000000000000000000000000000000000000000000009dd0000000000000000000000000000000000000000000000000000000000000727
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
def Z := ccZ dom_29_2 goal_29_2 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : span (Z 3) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 4 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, z3, z4]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_29_2 goal_29_2 roots_29_2 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_29_2 roots_29_2 goal_29_2 5 :=
  ccLower dom_29_2 goal_29_2 roots_29_2 5 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 4 2 2 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 3 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_29_2

theorem low_29_2 : Lower dom_29_2 roots_29_2 goal_29_2 5 := S_29_2.noCircuit

namespace S_58_1
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (9, 41), (17, 25), (17, 49), (19, 27), (19, 51), (33, 35), (33, 41), (33, 49)]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9909045895947, 9909046421785]
def NN : Nat → Nat
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01b32dcb0b37b97
  | 4, 0 => 0xe01b32dc
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000000000000000000000000000000000000000000000000000a0a08080a0a08080000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x88841193
  | 4, 0, 0 => 0x8884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000000000000000000000000000000000000000000000000000001e300000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf520000000000000000000000000000000000000000000000000000000000000bef00000000000000000000000000000000000000000000000000000000000009e800000000000000000000000000000000000000000000000000000000000004bd0000000000000000000000000000000000000000000000000000000000000387
  | _, _ => 0
def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def Z := ccZ dom_58_1 goal_58_1 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : span (Z 3) 2 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 4 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, z3, z4]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_58_1 goal_58_1 roots_58_1 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG) 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_58_1 roots_58_1 goal_58_1 5 :=
  ccLower dom_58_1 goal_58_1 roots_58_1 5 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 5 3 3 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 (fun _ _ _ => false) symsG 3 2 (by decide +kernel) ccNoCut checked rfl rfl rootOK
end S_58_1

theorem low_58_1 : Lower dom_58_1 roots_58_1 goal_58_1 5 := S_58_1.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_27_4 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27_4 : Lower dom_27_4 roots_27_4 goal_27_4 6 :=
  lower_iso isoMv_27_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32

def isoMv_39 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_43 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_57 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54_1 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_54_1 : Lower dom_54_1 roots_54_1 goal_54_1 5 :=
  lower_iso isoMv_54_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29_2

def isoMv_60_1 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_60_1 : Lower dom_60_1 roots_60_1 goal_60_1 5 :=
  lower_iso isoMv_60_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29_2

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 37), (6, 7), (6, 14), (6, 22), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 25), (17, 49), (18, 22), (19, 23), (19, 27), (19, 51), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [6610123361031, 6619016007175, 14319892368903, 11008102762251, 26478574962457, 11020937135886, 20917047600406, 11008641011211, 5510999122695, 22016222105110, 26427035879193, 13220263298830, 14319774926606, 14319774930446, 9908843513611, 23115666623254, 20929729595147, 28677598218009, 20929729598987, 11034242387467, 28626428431883, 11034511609355, 26427573736985, 36305411180325, 41794883626262, 9908591660569, 26401803931147, 44122838994467, 9909045895947, 52918932018723, 28600827186699, 41824947873038, 9909046421785, 18730454486553, 36296922303267, 5510763320839, 14306890024715, 6610661608967, 48404837769991, 23129038722585, 48542276723470, 26427573605913, 22016222103318, 11021206293262, 14337240798745, 18730909247769, 26444753606169, 41859308135702]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 153
  | 7 => 499
  | 8 => 263
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xceed541e
  | 5, 0 => 0xff067065f10feed0d8017451a0ec28e67d089aaa5c1d97dc5b5296ea5704cfcd532a6f124eb8c47943cec45c39debcdd3294dd2631c6b0ad0058ccbe
  | 6, 0 => 0x6b4e00bb6a9a6cfe6a8c67c868af36d1687702a767aab8ca6579f191642539986363a0a5633b241c629d294a61fbdec361e2945361d7af806118463c5f51ec415d1078f45b02b2bc5aa7ff165a66dc565a657cac585dddbe533e153350838a4f5076c1ad4fe64fd44e6543824c2fdd6d4bd49b704952e2353e5004e43c90e5203a126d2a357914e53554a6da3492314e33e06d7c32c50b8031479f3130d95c6d2daeb2ee2d5b131229f1c6ed2937eecd249d0b202244ea1621fbc41420bc756a1e79a4ac1cd2605c1bd52f4c155760d810da6dcc0d3f24990c3ad8e10b09be8409d65bad07904a9206165d760407793401af582a0067836f0026e37e00054bc7
  | 6, 1 => 0xdb91cf32d83e477bd6192883d2a0aeedd0ff081ad0e3548fcffca7e7cc65015ecc48189dc9880156c7cc907dc3d9274fc376efa7c21bcc9fbeedc180bedf2cdebe657855bdcadc8db8a24e58b7a30225b6ec3491b6d5b550b64c0e50b345e4fab2d73228b1c39860b17dc892ad5c986ea885912aa6f4ec37a57708b2a55d6032a4ffb119a35c9dd6a306cbaaa2990f7f9e499af29d653d4e9cc878529ca6cc679c6c69fb9c1aaf0899aeb74597c322fe959fb12f959ce11191e40c818fbd35a68f8bfb7a8d8d598f8c75a56b865f5a4b858c4250825f3a908250d0be8222605e7f938c017b28099b78fb98747752791c6f27a3ba6ecfff346e7e7b526be0137f
  | 6, 2 => 0xfe49b287fd8359d7f97998eef656e46ef57abba3f3175066f1d24826ee51f480eca992adeacc61b6ea742c98ea40401ce82eb772e580cb8ae4dfdd3ae4a5cbd6e40c8193e3ffa8eae0f2302ee0619b8ddfa4ba20df0612a3dece3989ddad8f2fdd19f9f0
  | 7, 0 => 0x2414ae9a23f0c29e22d2ddb122986b96228b59102129b3ab204fb0ae1f3e5d811ea663541e451cd11d9945271c397d011bc7d4b01baefe3919ba301a194d51da18261f7817bcd81e16c91dcd16995adb15d3b4e4153fc09e14e907ff14b9a6ad149b001d14466a8413e2aa0513e0e2a7133d44ab13347fe7130a5a8912e127a11276385312300b71109410fb0fcb33c20f7093b80f115ba20eccb92a0ecc23a60e737a980e67dc250d6e8d170d5a81df0cb5970c0c825c970c232aad0b88cc090b2912830af197a60a7677f507ff7b8107d530e906237d4e060e01a404824cd40453118104360c77042d77d503d4cc4102abcd310166035700b91207009e65ee
  | 7, 1 => 0x3ff51cc13fd84d593fd3ef6d3fb8a6af3f3bf5403ebac68e3e0fc03d3d3e89f93c8fbcc53c346cd83c21b4153af6ada23a4fc20639c63479389cbe36389a48a73872edd93812097437a858aa3791ff6b3745c9b53722aad236b5383e3681559c35bfbca935abdc11359740203587494435787e2634a0e7ff343eb05733d8677333cd017f338d060c3330c746332a82ad32e38d4f31ae084531308a08304a85c72f8141142f2d39052f1a0c9e2df013cb2d4b28f82ce139a22c5afc882bbea46f2b7b467f2b0fca262af68de12ab923952a95810c2a245e7b28c73e9828bd116f285879f127b3f54127795cd12750b4f62713cf002648e3a8259a313724f59d08
  | 7, 2 => 0x67be1d3b67b7d8a2671ea51e66b2ba9b66abe19264edbd326407b8f163939f3362d73fc862bc93d2624d6d5b61e8177e60e1fd635f411ea25ec5fd9a5dd41be55dd08b735d71535d5d0b15675cbb87cc5c97debb5b3bed485a7ee5485a5bc665592f01985810d46d57a487195699e74756488c3a5618ad1555f5a32a54bebf6d54a96c095462936b53dd4ed0524e709e51b9f0de518d110e506c7ad04de1baa04dcf02ea4dc8be514d84259f4b6498c74b48acc94b25a97b49ae9520497f3d0349292ce2480eeebd4755b84446f1b31146de75944493839c4486548a437c154543686f9d432dfd8242ba7c52412f9b8d412c1b3840e5429a405ffdff401a1c4f
  | 7, 3 => 0x8823b6e4877779c3867960328607548a85f1f726841fb46484129c4082e2ff478265c20c81a22e7c809b47ef7f75d2d77eadd0e57c4d5ffc7bd0c6937ad7bf5b7a293263796fc1e1791c125478c1708178b0103578a666597851225b7800865577b0fd70778509c276e1a5f07677af7c766e04be75ea2a0474f68cdc74cf39e474c89d5674be702d7406feac73d425d5730c5ff87301de5f728726c9727718da72286c4f71fa161670eea42e70607efa6fb8decd6ee8713b6edb0ec36e7147e16e5e503d6df7e42c6d22b6e96cac52696c85f2fa6b50e1d96b1e96516b0959bc6b03ea386ae6f02c6a41599e6a27cc6b682c83d867fbcd3367eb4a3067c13f69
  | 7, 4 => 0xade6658dad58a5d0abd8f0d3aae6feafaada2ddaaabd8836a994b72fa8c6f4b5a828f69ba7a02c31a6a68364a692d1eba61c678aa55c31eca4ed51b6a44634c2a42bb8c3a411e8baa38ccc30a3147353a1f783b5a1f2e5c7a00b64c39f8732b19f3c616f9f19428c9edbc97b9ec11d629e75c3909e3e2dc49dbc54029d648c2e9be41d5a9a7a06c29a6914bc9985a13698b09efd985e9e28979d0535977488ac970d4168963543539551aacc94fe5d2694c5229a94a203b7949f308d94062d51932295b992b8eaa092976d649149dd848f1f96978f0aa4bd8e3f8c778ced12b28a571a718a516cc389b52b50894850958931902088e0387f88a82a54885d2a43
  | 7, 5 => 0xcbd5b4f2cb5a385fcb531a22cb2d3d5ccb08702ac9ff3712c9d915bfc97fa584c95c86a1c92b81e4c8360fbdc828f799c731841fc6dfc8e3c6cb05bec5ff83fec5e5017dc595198ec5736c6ac4d7a737c469c87ec42e642ac3b9c3cac391afb2c307bc52c27658b7c237d00fc1f2c1fcc13e825dc0ae1084bff418e7bebb555abe42d31abd41015bbc9c5c20bc1a5d6dbbf29558bbf021b9ba9cdb19ba1aa2e5b9ab745ab9910a03b94d1047b8fcb82bb89c56bbb8767b00b7dce78eb79ef288b69c07f9b6919842b65bc4eeb5f6eebfb5dd345bb58b2dc5b577eebdb50f2cb0b38eb12cb34db4edb2bdb791b272d876b1bb3c8eaf94d2ccaf616e2bae18ff3d
  | 7, 6 => 0xe52d0e51e44f55b6e3f74d18e3ecbae8e1ea8e0ce12bd4d5e0e93d17dfef646adfb031ebdf7909f5df75e0f9df1659addf03e01bde8141e7ddfb04cdddd8d9a8dd6521e7dcfabaabdcb507e7dcaf7ec7dca7d42fdbcabd8fdbc7af05dbb3608edb622daedb56751ddb542878da4b9eacda446b89da410646da3ac1adda2e6ae7d9924a17d9196516d8c3dd20d8b7122cd872797ad84d19d6d7e8ebedd7c20ef5d7abb4fbd740303ad70862e2d67f4dd9d667c94dd652cb81d60caeb3d5bcf548d52b0a13d509d304d42b6155d405b4dbd2c39f73d282ff82d23dc786d1537ebad14d3a21d0a5ce8bd019acf1cf96c9c3cf94ce8dcf0b78d5cda8d02dcd5cbbc6
  | 7, 7 => 0xff63e5f3fdfab3d3fce8b50efc82fc20fc807a7ffc465d48fc14a6affbf342e7fbec0709fbac7402fb83ad54fb755acefb30cdadf9aef702f9050bc6f8f8ed24f87e7dd9f75296fcf7271afbf6338be1f4b26941f42d11bff3e2aa94f3b0d898f34163c4f32d82bcf318916ef29edce5f2000644f19a7985f0e8b557f0e272b8f0d5c0b0efafc882eed63fa9ed3bc136ed17518dec3e9026ec3462fdebefca4beba28a2aeb0238a0eabd810bea99b7d8e9e0e609e9c35924e92ec402e7e49d16e74be456e5786fb8e56d3923
  | 8, 0 => 0x3a47663436c744ae36224d1b359f67e7354bc4fd3481847a333e196732ba82ac3122199e302ca7772f7655c82de85b922cb7e2692ba0a43a2a73350a2a6cf07129c478db2964176b28a4a83e275958f22705880d26beaf6f26488ebe26396ad42609324123e92d1222d85c9a2282fd3e20292edb1e1aa3ae1d81c57f1ca0b1831b8548e619b1d448198eb565196672e1191531f4175a929b170db67f16e8db181623f29c14f3797312baa6771234695d119811441004221f0f3d84400e8414b20e7dd0190e783ebe0d52c9a60cf91d9f0cabde0a0c867e660c22507d0b41c7720acf09dd09ee1b6f0864c5e506fd040306291d8305c61dd6058ce34a05869eb1
  | 8, 1 => 0x7260e48f6e834bca6d483b2f6cdc675f6cd622c66c4b6e046c3d1b7e6be1bd3a6bcb63fb6ababa2c69f9213969d0a4b069c0add46920920f679d352a66fb4c91651506a464f389686478994863669d956347643b63275f1562623a3561aa33685f492eb65dc82fa15c9fbd605c91de815ab946475aa8a6b959f684b259d395c7584e132a5640306854c1de1054b47b9852942b72515c291950c4b4ed5038abd6500139404f0fba7a4e2ce2974dc27b5b4c854e674c1e35cd4b0c2c394b02825d4a0d197449e125c649226c8f48b0ac9d471a8c3144cd758b43a9f848434ac032430588364214fad14079af63405c8f3d3f086e6d3c9d75a23c38e0113c21f90f
  | 8, 2 => 0xabbe6e52aab1140caaa935daaa8df529aa87c3f1aa38618daa07d0ffa9647ee6a840633ca80d8a65a6877d59a661d0dfa4a02823a499e38aa494c22fa3f2435da275c8f59e58572e9db654639d2d50bb9c97dd089c3531c39aec1f2b997d4564992721c298411d819710a45897012b8496a4b77d965f3458956125c694b8834e944ede00939a9e6193602c469117715e90061e318f9d1d5f8f6e24048e7679718d6fdaea8d3d413a8c76bee98bedc1998b7e195e8a81f0ca88f823fd88ede028872610b8869b759485f48e9f85e99b54833df90381bd8a2f804281917f5f0e0b7e22428f7d7d57bc7bf0d3337b2b17a17aa157477a85129f78925775785a1789
  | 8, 3 => 0xf9acd0faf96feb04f80fe67ff74120e2f4e77514f17a65ebf109fd47f1027f58f053c1fdf03d9387eec76f65eeae7dabec164c1ee9c49255e8b03ee3e878be20e73f702ce6f71c21e3d420a8e2f02cffe25263cde21fca1de1ccafbce1283faadede789bdd4db3aadcd6712cdaf5c757d8cf7726d87f9952d6af2d85d697c1d4d630e845d58ce416d3152e0bd2fa81f2d010ef66cea2794ccdd2d617cb46a5f8c8d8951dc70541aac5dca5abc5899ec0c33e8ebcbe907f01be4be64fbd199d0fba40b91ab84d21e0b81d78f4b55b444cb52557b8b3823d02b37ef559b253eee6b1b17014b0e1dcffb080f6ebaf1123ebae0f7c92ae064aa9ace974c5ac8a86eb
  | 8, 4 => 0xff939ceffe091979fc3e0176fb192d73fac274d4fab495f5fa101145
  | 9, 0 => 0xf2854adfdee29a6add9de376dac0e1e9d1efb8f3c3d681efc2afde01bad4da24b47be6219b34b1218a7994f87f4590c97e1a8a567cea112d76f0de33764e5f61705b5d9f61ca40085cde0cce51bb2a0f4aee73793e277fff34064f6c2efbd9642eedfa851b78d4bc1729918f1606144c1561a43a0e7e151305169eb0
  | 10, 0 => 0x42b779a3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00ff00ff0000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000000033ff000033ff0000000000000000000000000000000000000000000000000000337700003377000000000000000000000000000000000000000000000000000000ff0000ffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000003f3f3f3f
  | 0, 1 => 0x88008800880088000000000000000000000000000000000000000000000000007f007f007f007f0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000005f005f005f005f0000000000000000000000000000000000000000000000000055005500ff00ff000000000000000000000000000000000000000000000000003f003f003f003f0000000000000000000000000000000000000000000000000033003300ff00ff0000000000000000000000000000000000000000000000000033003300330033
  | 0, 2 => 0xfc00fc00fc00fc00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000a000a000a000a0
  | 0, 3 => 0x303030303030303000000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000151515153f3f3f3f0000000000000000000000000000000000000000000000001155115533ff33ff0000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 4 => 0x55555555555555550000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c00000000000000000000000000000000000000000000000037373737373737370000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000003232323232323232
  | 0, 5 => 0x5577557755775577000000000000000000000000000000000000000000000000555f555f555f555f00000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555557f7f7f7f0000000000000000000000000000000000000000000000005555555577ff77ff0000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000555555555f5f5f5f0000000000000000000000000000000000000000000000005555555555ff55ff
  | 0, 6 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a
  | 0, 7 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa8888888888000000000000000000000000000000000000000000000000aa80aa80aa80aa80000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 0, 8 => 0xaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa008800000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080
  | 0, 9 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0eaeaeaea000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000af0faf0faf0faf0f
  | 0, 10 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc33cc33cc33cc33
  | 0, 11 => 0xeaeaeaeaeac0eac0000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000ccfcccfcccfcccfc
  | 0, 12 => 0xeeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec
  | 0, 13 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeee00ee00
  | 0, 14 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000fac8fac8fac8fac8000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 0, 15 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff008800ff008800000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafa00000000
  | 1, 0 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff33ff33ff00ff00000000000000000000000000000000000000000000000000ff30ff30ff30ff30000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 1, 1 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ffc8ffc8ffc8ffc8000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 1, 2 => 0xffff0088ffff0088000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffddffddffddffdd000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 1, 3 => 0xfffff8f8fffff8f8000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffaa88ffff8888000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff888800000000000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000ffff00a0ffff00a0
  | 1, 4 => 0xffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffff88ffffff88000000000000000000000000000000000000000000000000ffffff88ffff8888000000000000000000000000000000000000000000000000ffffff88ff00ff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fffffcf0fffffcf0
  | 1, 5 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888
  | 1, 6 => 0xffffffffffff8888000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff008800
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa47157444
  | 5, 0, 0 => 0x96916247195a5964725185b1715727035b2a27157475969171471b59b7f7157445b1a17127235a5965730185967f7132025a5965047195b0a47157475b1714723035a5967132185b1a37157475a5967150275
  | 6, 0, 0 => 0xa7967f472319600967f573f3c19600968871573f38600967f5747411960096714a4723186009b7f5747190260000b1715747035009b7f71693502600a59d7f5727196009b7f7157472d600967f27231902600a59669351918600a59671693318600967f712d2723600a59b71472318600a57f715727066
  | 6, 0, 1 => 0xa59971574718600a59671472314600a5967147201860000a59671504750096857157470260096715e574718600a59b7f715745600967f7157471b60000b1a171572750096914f473f19600a5964f471908600a59b7f572719600967f69351902600967f71693302600a596574719146009b7f714723026
  | 6, 0, 2 => 0xa57f71572703600a59b957f4c47600997f71574702600b19b7e715747600a59679573118600968771573f38600b1967e712723600967f7157472b600a5965c47231860096573f271918600a57f57471906600a57f71693506600a79657271918600967871472318600a59871574718600a596714b1e186
  | 6, 0, 3 => 0xa59b7f775747600a5967b4c47186009b7157473f186007f7157473f05600a59688715745600965727191802600a59b7f716647600a5967f77272360096713f272318600af967f6d2723600967f7157471c6009671572d2718600a57f7147230660000a5967f4725500a596914f2719600a796712723186
  | 6, 0, 4 => 0xb1a17147235a5a49b7f714c477009e7f71574702600a59657471d18600967f71573f2f600a59f9b7f4c476009b7157471802600967f57271901600967f7c4c4700600967127231802600965b57473f18600a59671472316600a59b714c4718600a5968c382319600967f71574d47600a59e715747186
  | 6, 0, 5 => 0xa5968771574560000a5967f7132500ac967f572719600a59771574718600a59b71572718600a5a47d7157476009b7f71574701600a5967c472618600a57f71572705600b1a171574735600967169351802600967f71573f39600967f71272301600a57f715747046009671573f3c186009b7f714c47026
  | 6, 0, 6 => 0xa5967c4c27186a5967f715f5747700967f7157472c600967157471402600968a71472318600a5a37f715747600967165472318600a59b7f715746600967f6257471960096473f231918600a596584c4718600a59c7f715747600a59671472418600967f57471d02600a59b7f716347600a5a29b7157476
  | 6, 0, 7 => 0xa596714f2708600b29a7f7157476009d7f57473f19600965c57471802600b09b7f715747600a57f714c4706600a5967f722723600a5967f6f27236007f7157473f0660096472319180260000a5967f57305009671472d2318600a57157471806600ab967c4c4718600a57f714723036009b7f715727026
  | 6, 0, 8 => 0xa57f57471905600a59b71693518600a7967f2723196009d7f7157472d600a596272319186000096917162475009b7f71573f386007f7157470602600967f47231901600a5965b574718600a5a17f712723600a5964c473718600a59687775747600a5967157470e600b19686715747600a596604c47186
  | 6, 0, 9 => 0xa57f714723056009b7f7166473f600a59679362318600a59673471f186009b7f57473f19600a596956a2723600a59661472319600967f3f272319600a59b574719186
  | 7, 0, 0 => 0xa5968c57471918700a5967f7471272370000967f71693502600a5968f7f71572770000a59671574714600a5967f71473e23700967f71574c2702700967f715a57270270000a7967f71472360000a5967f724723600a5967f7157470c700b1967f71473f2370000967f71573f3c600a5967f57272319700a5967f71473c2370000a5967f6f47236
  | 7, 0, 1 => 0xa5967157471e1870096837f71574702700a5967f713f272370000a596714f4708600a5967f7127231870000a59b7f715727600a5967157471311700a5967f71272319700a596957f6b5747700a596917f71514770000a5967f7c4726600a5967157514718700a59b7157473518700a7a5967f712723700a5967f71272322700a59691714f473c7
  | 7, 0, 2 => 0xa596715a574718700a59b7f7157473f700967f7157362702700a59b7f71574718700a5967157532718700a596877f574719700a5967f574f2719700afa5967f5c574770000a5a17f714723600967f71574734027a596917f7157473e800a8a5967f716935700a7967f7c715747700009691714f473f600a596877f716935700968b7f71573f277
  | 7, 0, 3 => 0xb1a5967f572719700a596715747331870000a5965c574718600a596716b57471870000967f473f2319600a5a17f71574735700a5965747271918700a5968371472318700a5968c71472318700967f71573f3835700a5967f7157472a70000a59683714721600a5967f716357277000096787157471860000a5964723191860000a5967f7147246
  | 7, 0, 4 => 0xa5967f7157473b700a5967157271813700a59b7f7157470670000a5967f574847600a59b7f7d715747700a5967147231f18700a5968771574738700a596877f714723700a5967f7127230270000968a7f714723600a596915747191870000a596956a472360000967f71654723600a596574735191870000b1967e715727600a596847f5727197
  | 7, 0, 5 => 0xa5967147272318700a5967f47232119700a596957f4c4723700a596957147231870000ab967f7c4c4760000a79671572718600967f715747453f70096917f57473f19700a59b7f7157470270000a5967f7c4c27600967f57473f3519700967f71575147027009b7f7157473502700a5967f5747190870000ab967f574719600968c7f574719027
  | 7, 0, 6 => 0xa596847f712723700a5967f71573727700ada5967f572719700b1a5967f71272370096716657473f18700967f7166473f35700a5967f7c4c471870000a5967f775727600009671573f2718600a5968d7f57471970000af967f6d5727600a5967f7160572770000a6967f71472260000967f71472d2360000a57f71574706600a596574c4719187
  | 7, 0, 7 => 0x968b7f7166574770000ab967f71472360096837f71472302700a5967f7157470b700968c7f71472302700b1a59b7f71574770000a59d7f574719600a596714b472318700967f71573f3836700a5968d7f7c4c47700a5967c71472318700a596917147231870000967f47231902600a5967147352318700a596716d572718700a5967f7157473a7
  | 7, 0, 8 => 0xa5968d7f71472370096917f57471902700a596714c47231870000a59691714f27600967f5747351902700a5965747361918700967f7157473302700a5967f7757472370000967f5c574702600967f716b574702700967157473f2318700967f715747352d70000a5968c573819600967f5747271902700a5965747191815700a5967147231e187
  | 7, 0, 9 => 0xa5968c713823600967f7147272302700a5967147231815700ada59b7f71574770000a5967f5b574760000a59d7f71472360000a5967f4c473760000a5967f604c47600a596887f574c47700a596887157471870000967157271802600a5967f71574707700a5967f57474219700ada5967f71272370000a59671574716600a596947f574c477
  | 7, 0, 10 => 0xa5967f4723191870000a59b7f574719600a5967371472318700a5967f71574729700a5967f7164574770000a59b7f71693560096715747231802700967f7147352302700a596847f574719700a5967147362318700a5967f7168574770096887f7157473f70000a5967f272319600b1a5967f716935700a5967f7157472f700a5967f715743277
  | 7, 0, 11 => 0xa5967f574c473e700a5967157473e1870000a5967f73471f600a5967f7127231f700967f57473f3819700a5967f71574527700a596917f572719700a5968c7c715738700a5967f57352719700a596867f715747700a5967157473c187000000b1a1715747500967f71473f3623700a5967f7157472e700a5967f71474223700967f714b4723027
  | 7, 0, 12 => 0x96887f71574702700a5967f7157470d700967f716257473f700a596847f714723700a5967471572718700a596957f6c5747700967f7157473f3c700a596715747181070000967f6f57473f600a5967f7157453570000a5967f793623600a5967f63574719700a5967f7157473970000967f71572701600967f714c472302700a5a09d7f7157477
  | 7, 0, 13 => 0x968b7157473f38700968b7f71473f23700a5967f7a715727700967f7166573f2770096716957471802700a5967f7671574770000967f7157474060000a5967f716933600a59671573f2718700b2a59b7f71574770000a59b7f714723600a5967157271918700a596957f712723700a5965747191811700a5967f5a572719700a57f71574735067
  | 7, 0, 14 => 0x967f71473f3823700a5965747191813700a596937f715747700967f715747382d700a5967f7c712723700967f7147362302700a596907f715727700a596917f795736700a5967153472318700a596917f712723700a59b957f715747700a5967157272318700a596817f715747700b1a59688715747700967f715747230170000a5967f6935196
  | 7, 0, 15 => 0xa5967f7157472870000b1967e714723600a5967b71574718700a596947f715727700b1a5967f472319700009657473f191860000a59685715747600967f7157473c02700a596714723181170000967f714a47236a5967f716c57473c800a596716c574718700a59b917f715747700a5967f7157473d700a5967f69472319700a5968b7f7157277
  | 7, 1, 0 => 0x96877f7157473f700aaa5967f47231970000a5967571472360000a57f71574703600a5968c7f71573e700b1a5967f5c5747700a596957f716935700a5967147231813700a596887f715727700a5968771574718700a5968c7f71573c70000968a71574718600a5967f7157453670000ac967f71572760000967165574718600967f716a473f237
  | 7, 1, 1 => 0x965747191802600a596716d472318700a5967f57382719700ada5967f47231970000967f7162574760000a5967f774723600009671473f231860000af967f6d4723600967f715727230270000967157472d1860000a596914f4719600a5967169573518700a59695574c4718700a596957f4c4735700a5967f71362723700b1967e715747357
  | 7, 1, 2 => 0x967157473f3518700a596817f71472370000967f715e5747600a5967f5a574719700b1967f71573f27700a5967157471808700967f716c574702700a5967157471817700a5967166574718700a5967f71664735700a5967f71573c2770000a5967f6f5727600a5968071574718700a59f9b7f715747700a5967c574c4718700a5967f57471e197
  | 7, 1, 3 => 0xa5967f7138272370000a5967f714b1e600a596715957471870096877f7157470270000a5997f715747600a5968d71574718700a5968c7f472319700a596714c47351870000aa967f713f23600a596917f714e47700967f71574c4700700a59671574e471870000a5967f71472060096917157473f18700a5967f77574735700a5967f71573e277
  | 7, 1, 4 => 0xa5967f71474323700a596715752471870000967f5747190160096715747271802700a5969188715747700ad967f71573f27700a596574c471815700a59b7f71574738700968d7f7157473f700a5967f5747451970000a5a17f715727600b1a596877157477009671574c473f18700a596957f5747267000096714723180260000ad967f7153276
  | 7, 1, 5 => 0x967157473f1815700afa5967f71272370000a7967f572719600a5967f716a2723700009d7f7157473f6009671574735180270096847f7157270270000967f78714723600a596574c473618700aea5967f5c5747700a596715747180f700a5967157473118700a5968057471918700a596887f79573670000a59657271918600a596917f7152477
  | 7, 1, 6 => 0xa596917f472319700a596897f71574770000a596956a5727600a5965747231918700afa59b7f71574770000a59661574719600a5967157472618700a5968e7f715747700a5967f7b715727700967157473f3618700a5967f71574709700a596797147231870000a5967f5c472360000967f573f271960000a5967f57471a600a5967f472723197
  | 7, 1, 7 => 0xa5967957361860000a59671272318600968d7f7157470270000a5967f795731600a5967f47231e19700a596937f5c574770000967f714723016009671574c471802700967f714c473502700967f715747423f700967f57473f1918700a596857f715747700a596957f5c5747700a596877f715727700a5967f71474523700a59659574719187
  | 7, 1, 8 => 0xa5967f7c4c4738700ab96957f574c4770000967f713f2723600a59671473f231870000967f71572d2760000a59b71574718600a5967147231918700a596957f574c27700a596957157271870000a57f7157470560000a7967f712723600a5967147231808700a5967147232218700b1967f71665747700967f57473f2319700a59671585747187
  | 7, 1, 9 => 0x967f7157473102700a5969171572718700a5967f7157470a700a596887f57471970000967f57271902600a5967f7e712723700a5967157352718700967f7157473f0b70000a5967161472360000ac967f574719600a5967f716d2723700a596927f715727700967f7157473501700968b7157473f18700a796957f715727700a59671574715117
  | 7, 1, 10 => 0xa5966957471918700a5965749471918700a5968b7f714723700a59b9a7f71574770000a59e7f715747600a5967f71665727700afa5967f716935700967f71473f231870000a5967f7b4c47600a596715c574718700009b7f7157473f600967f7157472d18700a5967c71572718700967f574c47360270096715747361802700a596907f7147237
  | 7, 1, 11 => 0xa5967f71272321700967f7157472602700967f71574c4701700a596715a57271870096917f71573f27700967f574f473f197a5967f71574c474580000a59b7f714c47600a5967f57471911700a5967f71675747700a59b7f7e715747700a5967f71634735700a7967f7c715727700a5967f7157270870000ab967f715727600a796917f7157277
  | 7, 1, 12 => 0xa5967f57473c19700a5968e7f714e47700a5968871574738700a596887f71472370000967f71272302600a5967f715d5747700ab968d7f71574770000ac967f714723600a596958771574770000a5967169351860000967f5b57473f600ab9671574c4718700a596947f714723700a5968d7f715727700a59671574c2718700967f57472319027
  | 7, 1, 13 => 0xa5967157362718700967f7157473601700a596827f714723700a5967157471812700a5967157473418700967f71574f472d700a5967f71472311700009b7f7157470260000a5967c4c4718600a5967157271815700a5968371574718700a5a49b7f715747700a596716947231870000a7967f57471960000a59d7f71572760096847f715747027
  | 7, 1, 14 => 0xa8a59b7f715747700a5967157471f18700a5967f47382319700a5966d574c4718700a5967f57271918700967f715c574702700a59b877f715747700a596715747371870000a596714e471860000967f7157474160096917f71572702700a7a5967f572719700a5967160574718700967f7157352702700967157473f181370000a5967f57471d6
  | 7, 1, 15 => 0xb1967f71472322700967f6957471902700a5967f715742277
  | 8, 0, 0 => 0xa5967c715747187a596917f7157473c800a59691715747187a5967f715747383680000967f57471902600a5967f7e714723700a5967157473518700a5967f716d4723700a596847f715727700b1a5967f71572770000967f71473f2360000967f7157472d600a5967157472718700a5967f71695735700a596957f574c47700a59695715747187
  | 8, 0, 1 => 0xa5968d7f715747700a59671574c4718700a5967f714c4735700a5967f714723217a5967f7e71574735800a5967f71574e477a596887f715747368b1a5967f7157472380096917f7157473f700967f7157473f35700a5967f7157470870000ab967f715747600968c7f71574702700a5967f71665747700a596807f715747700a5967f7c574c477
  | 8, 0, 2 => 0xa5967f71574731700a596807f57471970000a5967f572719600a5967f7157524770000a5968c715738600967f7157472702700a5969171574f47700a5967157471815700a5967f7157564770000a59d7f715747600a5967f71575447700967f71574c473f70000967f714723026a9a5967f71574736800ada5967f715727700a5967f715957477
  | 8, 0, 3 => 0x967f71574c4702700a5967f595747197a8a5967f71574735800a5967f574723197a596877f71574735800a5967f71574726700967f7157473f36700a5967f79714723700a5967f71574742700a5967f574719187b1a5967f7169574780096917f71574702700967f71574735027a596917f716c5747800a5967f574c4736700a59671574736187
  | 8, 0, 4 => 0xa5967157534718700a596917f715727700a5967f574f4719700a5967f71573527700968b7f7157473f700a5967f71473f23700a5967f7147231870000a59b7f715747600a5967f71472319700a596957f7157277a596917f79715747800a5967f71472322700a596847f71574770000a5967f795736600a5968f7f71574770000a5967f7127236
  | 8, 0, 5 => 0xb1a5967f574719700a5967f71574c27700a5967157471811700a5967f715a57277a5967f7c715747188a5967f7157473f358a596917f715747198a5967f7157473518800a5967f716357477a596957f71574723800a5967f69574719700a5967f57494719700967f7157473f38700a5967f715c5747700a5967f7c715727700967f71574736027
  | 8, 0, 6 => 0xaaa5967f57471970000a59675715747600a5967f7157473470000a5967f7c4c476a5968d7f71574c478a5967f7157472702800a596837f715747700a5967f71694723700a59671574718137a5967f71574c4718800a5967f714f4723700a5967f71472302700967f716a57473f70000a5967f716935600ab967f71574c4770000b1967e7157476
  | 8, 0, 7 => 0xb1a5967f715747278a5967f7157473618800a5967f7157471f700a5967f6d574c47700a596716d574718700a5967f7157473770000a5967f714e47600ada5967f574719700b1a5967f71472370000a5967f77574760000967157473f1860000af967f6d5747600a5967f716057477a5967f71574735028a596957f71695747800a5967f715736277
  | 8, 0, 8 => 0xa5967f7157473819800a5967f715753277ada5967f715747278b1a5967f71574c47800a5967f7157471e70000967157471802600a5967f71573827700ada5967f714723700a5967f71575147700a59b7f71574735700a5968c7f57471970000a59691714f47600a6a5967f71472370000aa967f71573f600aaa5967f7147237b1a5967f715747358
  | 8, 0, 9 => 0xa596797157471870000a5967f5c5747600a5967f716b5747700a5967f57472719700a596837f714723700afa5967f715727700a5968c7f714723700a5967f716a5727700ad967f715753477a5967f715747382380000967f787157476ada5967f71574735800a5967f716f574770000a5967f472319600a5967f71574743700a5967f715a57477
  | 8, 0, 10 => 0xa7967f7157276a5968c7f7c71574780000a596715727186a596918c7f7157478afa5967f7157472380000967f71574701600a5967f7147231f7ada5967f71574c47800a5967f71574745700a596917f574719700a5967f57473519700a5967f715747157b1a5967f715747368aba5967f71574c478a596958c7f715747800a5967f715747337
  | 8, 0, 11 => 0xa596917f714723700a5967157472318700a5967f7e715727700a5967f714735237a596957f715747278ada5967f7157473680000a59671615747600a5967f716d5727700a5967f7a715747700967f716657473f70000967f71573f27600a5967157473f18700a5967f574c4719700a5967157471918700a5967f71472723700a596957f7147237
  | 8, 0, 12 => 0xa596947f7157477a596917f71574735800a5967f714c4723700a5967f574736197afa5967f71695747800967f7157473f237a5967f7c715747278a596917f715747278a59695917f715747800a5967f7147231e7a596957f71574735800a5968b7f715747700967f7157473f18700a5967f714b4723700a5967f7c714723700a596907f7157477
  | 8, 0, 13 => 0xb1967f7157473f700a5967f71575547700a5967f7157473c70000a5967f6f5747600a5967f71574713700a5967f57473819700a5967f73714723700967f7157472302700a5967f71473623700967f71574f473f7a596917f71574c47800a5967f71574711700a5967169574718700a596887f71574770000967f7157270260000ac967f7157476
  | 8, 0, 14 => 0xa5967f7157272370000a5a17f715747600967f7169574702700a5967f71573f2770000ad967f715347600a5967f71473823700a5967f71572718700a5967f71572719700a7a5967f715727700a5967f74715727700a5967f6a574719700a5967f716e5747700a5967f71705747700a5967f7157473e70000a7967f7157476a596917f715747368
  | 8, 0, 15 => 0xa596956a574760000967f716557476afa5967f71574727800a5967f7b71574770000967f57473f19600afa5967f7147237a5967f7c71574738800a5968c71574718700a5967f716a4723700a5967f716c57477a5967f71574723188a5967f715747383580000a59657471918600ad967f7157473f7a5967f7157471918800a5967f715347237
  | 8, 1, 0 => 0xa596714723186afa5967f715747358a5967f71574c4738800a596877f715747700a5967f71574f27700a5967f7157270270000968a7f7157476
  | 9, 0, 0 => 0xa596957f715747700a5967f7147236a5968c7f715747700a5967f5747196ada5967f7157477aaa5967f7157477b1a5967f7157477a5967f716957477a5967f71574f477a5967f715747027a5967f715747237a5967f7157473f7a5967f715747187a5967f71574719700a5967f7157276a5967f797157477
  | 9, 0, 1 => 0x967f715747026a5967f7e7157477a5967f716d5747700967f7157473f600a596715747186afa5967f7157477a5967f716a57477a5967f715753477a5967f715747387a5967f715747367a5967f71574c477a5967f7c7157477a596917f7157477a5967f715747357a5967f715747277
  | 10, 0, 0 => 0xa5967f7157476
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c01f07fe00ff00000000000000000000000000000000000000000000000000003fff0001fff8000000000000000000000000000000000000000000000000000033ff0001e7ff000000000000000000000000000000000000000000000000000033ff0001e7f8000000000000000000000000000000000000000000000000000001ff0001ffff00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000777c71f00000000000000000000000000000000000000000000000000000000ffffff1f
  | 0, 1 => 0x7000070000000000000000000000000000000000000000000000000007c1ff07fe00ff0000000000000000000000000000000000000000000000000007c1ff078e00f80000000000000000000000000000000000000000000000000007c1ff00fe00e70000000000000000000000000000000000000000000000000007c1f007fe00ff0000000000000000000000000000000000000000000000000007c03f07fe001f0000000000000000000000000000000000000000000000000006402f07fe00ff0000000000000000000000000000000000000000000000000006402f07860018
  | 0, 2 => 0x781f007f800ff000000000000000000000000000000000000000000000000000601ef07f600ff000000000000000000000000000000000000000000000000000601e0078000f8000000000000000000000000000000000000000000000000000181df077e00ff000000000000000000000000000000000000000000000000000181d0007800e7000000000000000000000000000000000000000000000000000001c0000000e00000000000000000000000000000000000000000000000000000000f0776001f0000000000000000000000000000000000000000000000000000000007000018
  | 0, 3 => 0xc63020c781e0180000000000000000000000000000000000000000000000000000000f0707c71800000000000000000000000000000000000000000000000000fffe3ff8fe3f0700000000000000000000000000000000000000000000000000fffe30ffffff1f00000000000000000000000000000000000000000000000000cff3f0cfffe7ff0000000000000000000000000000000000000000000000000039ce1fffffff1f0000000000000000000000000000000000000000000000000039ce1f387e1f070000000000000000000000000000000000000000000000000007c1ff07fe00ff
  | 0, 4 => 0xfffff0f88838e000000000000000000000000000000000000000000000000000fffe3fffffff1f00000000000000000000000000000000000000000000000000f7bc30f7f9f81f00000000000000000000000000000000000000000000000000fffe3fff8fff1800000000000000000000000000000000000000000000000000ce722fcf87e71800000000000000000000000000000000000000000000000000ce722f0000000000000000000000000000000000000000000000000000000000c83200c801e70000000000000000000000000000000000000000000000000000c6302fc787e718
  | 0, 5 => 0xffffffff8e38f800000000000000000000000000000000000000000000000000fffffff8fe38e700000000000000000000000000000000000000000000000000fffff0ffffffff00000000000000000000000000000000000000000000000000fffff0ffffffff00000000000000000000000000000000000000000000000000fffff0ffffffff00000000000000000000000000000000000000000000000000fffff0ff8ffff800000000000000000000000000000000000000000000000000fffff0f8fe3fe700000000000000000000000000000000000000000000000000fffff0fffe38ff
  | 0, 6 => 0x771c01f000000000000000000000000000000000000000000000000000000000701c0180000000000000000000000000000000000000000000000000000000000700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff8ffff800000000000000000000000000000000000000000000000000318ddf370fdff800000000000000000000000000000000000000000000000000fffffff8fe3fe700000000000000000000000000000000000000000000000000c631efc0f627e7
  | 0, 7 => 0xf00000000000000000000000000000000000000000000000000000000000000000701c718000000000000000000000000000000000000000000000000000000000001c700000000000000000000000000000000000000000000000000000000000071c707000000000000000000000000000000000000000000000000000000000001c7000000000000000000000000000000000000000000000000000000000000700007000000000000000000000000000000000000000000000000000000000001c700000000000000000000000000000000000000000000000000000000000001c700
  | 0, 8 => 0xf0777c71f0000000000000000000000000000000000000000000000000000000f077600070000000000000000000000000000000000000000000000000000000f0001c7000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f0701c0180000000000000000000000000000000000000000000000000000000f007000070000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f00000000
  | 0, 9 => 0x300c0030001800000000000000000000000000000000000000000000000000000001c0007000e7000000000000000000000000000000000000000000000000000001c00777c7ff000000000000000000000000000000000000000000000000000001c0000000e000000000000000000000000000000000000000000000000000ce722fcff7e71f00000000000000000000000000000000000000000000000000ce722f000000000000000000000000000000000000000000000000000000000039ce1f3f7fdf1f0000000000000000000000000000000000000000000000000039ce1f387fdf07
  | 0, 10 => 0x318dd0307818e700000000000000000000000000000000000000000000000000318dd03000180000000000000000000000000000000000000000000000000000318dd0000000e000000000000000000000000000000000000000000000000000318dd00070000700000000000000000000000000000000000000000000000000318dd00000000000000000000000000000000000000000000000000000000000300dc0300018e000000000000000000000000000000000000000000000000000300c003070180700000000000000000000000000000000000000000000000000364c2f37861818
  | 0, 11 => 0x1cf0001c7e0000000000000000000000000000000000000000000000000000001cf000000e0000000000000000000000000000000000000000000000000000001c00001c7e0000000000000000000000000000000000000000000000000000001c00701c0f8000000000000000000000000000000000000000000000000000001c0000000e000000000000000000000000000000000000000000000000000fffff0f8f838e70000000000000000000000000000000000000000000000000039cfdf387e1fe700000000000000000000000000000000000000000000000000378df037f818ff
  | 0, 12 => 0x318ddf0701c0f800000000000000000000000000000000000000000000000000318ddf307818e700000000000000000000000000000000000000000000000000318ddf0000000000000000000000000000000000000000000000000000000000300dc03701dff800000000000000000000000000000000000000000000000000318dd03079dfe700000000000000000000000000000000000000000000000000300c0f3000180000000000000000000000000000000000000000000000000000300c003001df0000000000000000000000000000000000000000000000000000318dd03779d8ff
  | 0, 13 => 0xc631e0000000e000000000000000000000000000000000000000000000000000c631e00701c01800000000000000000000000000000000000000000000000000c631e00000000000000000000000000000000000000000000000000000000000c031c0c001e0e000000000000000000000000000000000000000000000000000c03000c701e01800000000000000000000000000000000000000000000000000c03000c001e00000000000000000000000000000000000000000000000000000318ddf377fdfff00000000000000000000000000000000000000000000000000318ddf3001df00
  | 0, 14 => 0xc631e0c781e7f800000000000000000000000000000000000000000000000000c031c0c071e7e700000000000000000000000000000000000000000000000000c03000c001e70000000000000000000000000000000000000000000000000000fffff0ff89f8f800000000000000000000000000000000000000000000000000ce73efcf87e7f800000000000000000000000000000000000000000000000000ce33e0cf81e7f800000000000000000000000000000000000000000000000000c631e0c781e0f800000000000000000000000000000000000000000000000000c631e0c001e000
  | 0, 15 => 0xf83e00f801ff0000000000000000000000000000000000000000000000000000f83e000000000000000000000000000000000000000000000000000000000000f80000f800000000000000000000000000000000000000000000000000000000f7bdf0f7f9f8ff00000000000000000000000000000000000000000000000000f7bdf0307818e700000000000000000000000000000000000000000000000000f1bdd0f079f8e700000000000000000000000000000000000000000000000000c631efc7f7e7ff00000000000000000000000000000000000000000000000000c631ef00000000
  | 1, 0 => 0xf83e00f871ff0700000000000000000000000000000000000000000000000000f83e000070000700000000000000000000000000000000000000000000000000f83e00f801ff0000000000000000000000000000000000000000000000000000fffff0f889ffe000000000000000000000000000000000000000000000000000fe7e2fff87ff1800000000000000000000000000000000000000000000000000fe7e2ff801ff0000000000000000000000000000000000000000000000000000fe3e20ff81ff1800000000000000000000000000000000000000000000000000f9fe1ff87fff07
  | 1, 1 => 0xf9bfd0307818e700000000000000000000000000000000000000000000000000f83fc0f871ffe700000000000000000000000000000000000000000000000000f83fc0f801ffe000000000000000000000000000000000000000000000000000f83e0fff77ff1f00000000000000000000000000000000000000000000000000f83e0ff801ff0000000000000000000000000000000000000000000000000000f83e0f0000000000000000000000000000000000000000000000000000000000f83e00ff71ff1f00000000000000000000000000000000000000000000000000f83e00ff01ff18
  | 1, 2 => 0xffc000fffe000700000000000000000000000000000000000000000000000000ffc000fffe000000000000000000000000000000000000000000000000000000fe3fe0ff81fff800000000000000000000000000000000000000000000000000fe3fe0f801ff0000000000000000000000000000000000000000000000000000f83fc0ff01fff800000000000000000000000000000000000000000000000000fffff0f8f9ffe700000000000000000000000000000000000000000000000000f9bfd0f879ffe700000000000000000000000000000000000000000000000000f9bfd0f801ff00
  | 1, 3 => 0xfff1e0ffffe0ff00000000000000000000000000000000000000000000000000ffcc00fffe180700000000000000000000000000000000000000000000000000ffcc00fffe180000000000000000000000000000000000000000000000000000ffc000fffe000700000000000000000000000000000000000000000000000000ffc000fffe000700000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000ffc000fffe000000000000000000000000000000000000000000000000000000ffc000fffe0018
  | 1, 4 => 0xfffffff88838e000000000000000000000000000000000000000000000000000ffffffcf87e71800000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffe00ffffff0700000000000000000000000000000000000000000000000000fffe00fffe000700000000000000000000000000000000000000000000000000fffe00f801ff0000000000000000000000000000000000000000000000000000fffe00fffe000000000000000000000000000000000000000000000000000000fffde0fffff8f8
  | 1, 5 => 0xffffffc781e0f800000000000000000000000000000000000000000000000000ffffff0701c0f800000000000000000000000000000000000000000000000000ffffff307818e700000000000000000000000000000000000000000000000000ffffff3000180000000000000000000000000000000000000000000000000000ffffff000000e000000000000000000000000000000000000000000000000000ffffff0777c71f00000000000000000000000000000000000000000000000000ffffff0701c01800000000000000000000000000000000000000000000000000ffffff00700007
  | 1, 6 => 0xfffffffffe000700000000000000000000000000000000000000000000000000fffffff801ff0000000000000000000000000000000000000000000000000000fffffff8000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc01901dc00ad00000000000000000000000000000000000000000000000000003aa600013450000000000000000000000000000000000000000000000000000012770001043d0000000000000000000000000000000000000000000000000000122600010410000000000000000000000000000000000000000000000000000000730000797f00000000000000000000000000000000000000000000000000000000fbbafbeb000000000000000000000000000000000000000000000000000000005b32cb2b000000000000000000000000000000000000000000000000000000005a228b02
  | 0, 1 => 0x80510150002d0000000000000000000000000000000000000000000000000007c13b04cc00940000000000000000000000000000000000000000000000000007412a048c00900000000000000000000000000000000000000000000000000005c11900cc008400000000000000000000000000000000000000000000000000050100019800a90000000000000000000000000000000000000000000000000002c03b044400140000000000000000000000000000000000000000000000000002402a059c00b90000000000000000000000000000000000000000000000000002402a04040010
  | 0, 2 => 0x7817305d800bd0000000000000000000000000000000000000000000000000007c17b05dc00bd00000000000000000000000000000000000000000000000000070162059800b90000000000000000000000000000000000000000000000000007c17b05dc00bd0000000000000000000000000000000000000000000000000005815101d800ad00000000000000000000000000000000000000000000000000050140019800a90000000000000000000000000000000000000000000000000002c07b0554003d0000000000000000000000000000000000000000000000000002006205100039
  | 0, 3 => 0x42102246018010000000000000000000000000000000000000000000000000004a522e4e0786100000000000000000000000000000000000000000000000000018c61d18660f06000000000000000000000000000000000000000000000000000000005a228b02000000000000000000000000000000000000000000000000000501004b9a82a90000000000000000000000000000000000000000000000000018c61d5a668f060000000000000000000000000000000000000000000000000018c61d18660f060000000000000000000000000000000000000000000000000007c17b05dc00bd
  | 0, 4 => 0xa52980a08830c0000000000000000000000000000000000000000000000000005ad63f5e678f160000000000000000000000000000000000000000000000000052943356618916000000000000000000000000000000000000000000000000004a522e4e078610000000000000000000000000000000000000000000000000004a522e4e078610000000000000000000000000000000000000000000000000004a522e04050410000000000000000000000000000000000000000000000000004812044a038600000000000000000000000000000000000000000000000000004a522e4e078610
  | 0, 5 => 0xa769aaa48c30d000000000000000000000000000000000000000000000000000a5e999a0cc30c400000000000000000000000000000000000000000000000000a52980fbbafbeb00000000000000000000000000000000000000000000000000a52980faaabbc200000000000000000000000000000000000000000000000000a52980eb9ab2e900000000000000000000000000000000000000000000000000a52980ea8ab2c000000000000000000000000000000000000000000000000000a52980b8aa3bc200000000000000000000000000000000000000000000000000a52980a19830e9
  | 0, 6 => 0x5294735771c93f000000000000000000000000000000000000000000000000004210624711c039000000000000000000000000000000000000000000000000001084511170492f000000000000000000000000000000000000000000000000000000400110402900000000000000000000000000000000000000000000000000ef7baeee8fb6d000000000000000000000000000000000000000000000000000ef7baeee8fb6d000000000000000000000000000000000000000000000000000bdef9db8ee3fc600000000000000000000000000000000000000000000000000bdef9db8ee3fc6
  | 0, 7 => 0x5ad67f04450414000000000000000000000000000000000000000000000000005a16665f33cf3b000000000000000000000000000000000000000000000000005a16665e23cf12000000000000000000000000000000000000000000000000005896555b73cf2f000000000000000000000000000000000000000000000000005896555a63cf060000000000000000000000000000000000000000000000000058965511714d2f000000000000000000000000000000000000000000000000005816445b33cf2b000000000000000000000000000000000000000000000000005816045a23cf02
  | 0, 8 => 0x5ad67f5f77cf3f000000000000000000000000000000000000000000000000005ad67f5f77cf3f000000000000000000000000000000000000000000000000005ad67f5e67cf16000000000000000000000000000000000000000000000000005ad67f5e67cf16000000000000000000000000000000000000000000000000005ad67f4755c43d000000000000000000000000000000000000000000000000005ad67f15754d3f000000000000000000000000000000000000000000000000005ad67f14654d16000000000000000000000000000000000000000000000000005ad67f0555443d
  | 0, 9 => 0xb02c80b020794200000000000000000000000000000000000000000000000000b5add1b1f879ef00000000000000000000000000000000000000000000000000a529c0fbbafbeb00000000000000000000000000000000000000000000000000a529c0a19870e9000000000000000000000000000000000000000000000000005ad67f5f77cf3f000000000000000000000000000000000000000000000000005ad67f04450414000000000000000000000000000000000000000000000000005ad67f5f77cf3f0000000000000000000000000000000000000000000000000058d61d5a67cf06
  | 0, 10 => 0xb5add1b1f879ef00000000000000000000000000000000000000000000000000b5add1b060794600000000000000000000000000000000000000000000000000b5add1a1d870ed00000000000000000000000000000000000000000000000000b5add11170492f00000000000000000000000000000000000000000000000000b5add10040000400000000000000000000000000000000000000000000000000b52dc0b1b879eb00000000000000000000000000000000000000000000000000b0acd1b170796f00000000000000000000000000000000000000000000000000b26caab4247952
  | 0, 11 => 0xffffffffffffff00000000000000000000000000000000000000000000000000ffffffa5dd74fd00000000000000000000000000000000000000000000000000fd3fc4fbbbffeb00000000000000000000000000000000000000000000000000e739e2e799f0f900000000000000000000000000000000000000000000000000e739e2a59970f900000000000000000000000000000000000000000000000000b5add1b1f879ef00000000000000000000000000000000000000000000000000bdefddb9fe7fef00000000000000000000000000000000000000000000000000b7adf3b5f879ff
  | 0, 12 => 0xffffffe7ddf4fd00000000000000000000000000000000000000000000000000ffffffb5fd7dff00000000000000000000000000000000000000000000000000ffffff0445041400000000000000000000000000000000000000000000000000ff3fe6ffbbfffb00000000000000000000000000000000000000000000000000fdbfd5fbfbffef00000000000000000000000000000000000000000000000000fafeffb4657d5600000000000000000000000000000000000000000000000000f83e84fa23ff4200000000000000000000000000000000000000000000000000f7bdf3f7f9f9ff
  | 0, 13 => 0xe739e2a59970f900000000000000000000000000000000000000000000000000e739e24711c03900000000000000000000000000000000000000000000000000e739e20401001000000000000000000000000000000000000000000000000000e539c0e399f0e900000000000000000000000000000000000000000000000000e238e2e711f07900000000000000000000000000000000000000000000000000e03880e201f04000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffffe67ff56
  | 0, 14 => 0xff3fe6ffbbfffb00000000000000000000000000000000000000000000000000fdbfd5fbfbffef00000000000000000000000000000000000000000000000000f83e84fa23ff4200000000000000000000000000000000000000000000000000e739e2e799f0f900000000000000000000000000000000000000000000000000ef7beeef9ff6f900000000000000000000000000000000000000000000000000ef3be6ef9bf6f900000000000000000000000000000000000000000000000000e739e2e799f0f900000000000000000000000000000000000000000000000000e739e2e601f050
  | 0, 15 => 0xf83e84fa23ff4200000000000000000000000000000000000000000000000000f83e840001040000000000000000000000000000000000000000000000000000f80400fa22cb0200000000000000000000000000000000000000000000000000f7bdf3f7f9f9ff00000000000000000000000000000000000000000000000000f7bdf3b5f979ff00000000000000000000000000000000000000000000000000f5bdd1f3f9f9ef00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffff04450414
  | 1, 0 => 0xf8bed5fb73ff6f00000000000000000000000000000000000000000000000000f8bed511714d2f00000000000000000000000000000000000000000000000000f83ec4fb33ff6b00000000000000000000000000000000000000000000000000fd3f84faabffc200000000000000000000000000000000000000000000000000fa7eaefe27ff5200000000000000000000000000000000000000000000000000fa7eaefe27ff5200000000000000000000000000000000000000000000000000fa3ea6fe23ff5200000000000000000000000000000000000000000000000000f8fe9dfa67ff46
  | 1, 1 => 0xfdbfd5b1f97def00000000000000000000000000000000000000000000000000fdbfd5fbfbffef00000000000000000000000000000000000000000000000000fd3fc4fbbbffeb00000000000000000000000000000000000000000000000000fafeffff77ff7f00000000000000000000000000000000000000000000000000fafefffe67ff5600000000000000000000000000000000000000000000000000fafeff0445041400000000000000000000000000000000000000000000000000fabef7ff73ff7f00000000000000000000000000000000000000000000000000fa3ee6ff33ff7b
  | 1, 2 => 0xffc159fffe82ad00000000000000000000000000000000000000000000000000ffc108fffe828000000000000000000000000000000000000000000000000000ff3fe6ffbbfffb00000000000000000000000000000000000000000000000000ff3fe6fe23ff5200000000000000000000000000000000000000000000000000ff3fe6ffbbfffb00000000000000000000000000000000000000000000000000fdbfd5fbfbffef00000000000000000000000000000000000000000000000000fdbfd5fbfbffef00000000000000000000000000000000000000000000000000fdbfd5fa63ff46
  | 1, 3 => 0xfffdfbfffffbff00000000000000000000000000000000000000000000000000ffedd9fffefbef00000000000000000000000000000000000000000000000000ffed88fffefbc200000000000000000000000000000000000000000000000000ffd75dffffcfaf00000000000000000000000000000000000000000000000000ffc559fffecbaf00000000000000000000000000000000000000000000000000ffc5590444000400000000000000000000000000000000000000000000000000ffc148fffec2a900000000000000000000000000000000000000000000000000ffc16afffe82b9
  | 1, 4 => 0xffffffa4cd34d400000000000000000000000000000000000000000000000000ffffff4e47861400000000000000000000000000000000000000000000000000ffffff0445041400000000000000000000000000000000000000000000000000ffffddffffffef00000000000000000000000000000000000000000000000000ffffddffffcfaf00000000000000000000000000000000000000000000000000ffffddfe67ff4600000000000000000000000000000000000000000000000000ffff8cffff868000000000000000000000000000000000000000000000000000fffdeafffffbfb
  | 1, 5 => 0xffffffe7ddf4fd00000000000000000000000000000000000000000000000000ffffffe7ddf4fd00000000000000000000000000000000000000000000000000ffffffb5fd7dff00000000000000000000000000000000000000000000000000ffffffb4657d5600000000000000000000000000000000000000000000000000ffffffa5dd74fd00000000000000000000000000000000000000000000000000ffffff5f77cf3f00000000000000000000000000000000000000000000000000ffffff4755c43d00000000000000000000000000000000000000000000000000ffffff15754d3f
  | 1, 6 => 0xffffffffffcfbf00000000000000000000000000000000000000000000000000fffffffe67ff5600000000000000000000000000000000000000000000000000fffffffe67cf16
  | _, _ => 0
def CN : Nat → Nat
  | 5 => 34
  | 6 => 847
  | 7 => 3909
  | 8 => 1131
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9e117c6f5707479e4cfddd7e460028ada48d724cc9b9994c8d4b2bac05feb30bd833101b0a678aaa9b28ea5a72fc05092d5f19f7edafcda79d94494797ff95b779a61b971a3faaf66f76a2e61e8177e5e2d8aab51957ea847d546194583902142b779a33f3928963b8a31e72d9e4af026616c0c1ed15b3111a580bc0ccac8820bb2141d01e32a94
  | 6, 0 => 0x159bedf91594fa3815753090152e636e14ec82a2142a685512f8fd5912bd91641234695d11f45ea9119dfe10105e20a00fe749af0fb3ce380fa22a3f0f2f0b0d0f0731ff0eb903040eacf8d30ea800b80dd90e0a0cd8a22a0cabde0a0c688e8a0c0203ab0bcfb3fa0ba9c0d30b9ee8c90a55e5540a4bb82b0a4512b309f6f25b09209d2308f80c7408f317a50864c5e5083700040816387807d530e907c0ce650769bd8b06fd040306e4336306c6a67e06113ead05ca702104e4143604ae044e04a0f63a04955e2204773d4504531181034b623b02abcd31024ac1e40229104301e6efe701bf661901a379540187c21a015ae24a013f199600a9e323003a4c0c
  | 6, 1 => 0x27b3f5412798ce9c27974bea2796dd782779c54f276567d42705880d26d3ff3726b0cd0826acc7fc24dafe9024d87e4324cafef72471048524473c8b23e92d1223d349e922d2ddb12241f0f821fafc8d21cb818821842d4821565edb213959d12136e0982123972e20d6910f20821cd420292edb1fe96a8a1fc65dff1faf1a8b1eee31191ed1d2411ea01a821e99800b1da1b3481d808c4e1d5eaa5a1d53ac7e1d2dba9a1d0eaafb1cd4a8b61c3316401c1c04861c0aecba1b544ecf1b2d98af1a0f2ada19d5fa5019a85610199bdf9d18ed7b1918d861fb18c474871878a82818341b07181877cf17673d2016ec765a16771b721658de3315ff7b3e15a66114
  | 6, 2 => 0x3b1f6b2f3ac40ac73aae994a3aa972973a7cf2fd394da4cf393cca5b38b24b93387c1086381f795b376135eb36ca85a836bd7d743681559c3660102c36509f343624cf5735d5916435c3f55a35ba1c74353a12a934fd6c3934a0e7ff349242153470a2a9338e8f453373e50532e5408e32b8d14432b38ed832a1ec9d3216d0dc31ae08453068066e304fb12d3037cd412fd39b2d2f00448c2ee7ef4b2ec193482df95cb22cce811c2bb71c412b8b68b52b87ab452b6d71132b0771612b02b3882aef1c202aab037f2aa0d5aa2a71da71295345ca292f8a3b2909654c2903a6a428f6389328d4b1a928ce93e328abb43f28a4a83e285200532823668027e8de4d
  | 6, 3 => 0x506c7ad05068b8e25051343a4fe6daa94fd937b04f9f11514f2c58374edbe69c4ec77b2a4eb1559f4ea7f7e44e8eee9e4d74a6104d68c9ec4c47cba14c30865f4b2ad4a84aae3b9e49ae9520495e49e248d5c85748a3888748558c39482c6f6447bc70ef47b4abff46b56b7346a2d17045ce0d594594043e4539d01c451f7c0844ef9f3c44b7429b4454025044171c5a4394911f43866c4243686f9d434ac03242e3962042b779a3429d7e9142653ea041f5f6e141da886c419ccc2f413a622b4117aec040f350523fd62b0b3fc0c4623f8ea66a3f7ccd563f70a2013e5c078c3e4dc2393e25cfd03d6a3aa23d513e8d3cb53f9e3c9d75a23c21f90f3b6273ae
  | 6, 4 => 0x67c32d2c67a7b8ad67586dc6673859b666b1e27a66786f8a664bc80c65e76cd5654a77cb64f3896864773a6d63f5006b63df1d3863d77c0f63d5284b63669d95632407c2628b88cd6232c142621486a5606bbcf75fde0ddb5f9775545f6139d15ee4680f5ee2e8775e5e08d45e2f68925e2c2c165d26770c5cdb9ab35cd50f7c5ca704605c37cc705b64bc775b599cb35aa8a6b959fee08459d395c7596b204c5947eaa35911550f58ea89d758bd656158a33027585d079157fd812d57530f605604e61855ea38c6557e497c550eec0554d39d77546ec5c453fe4a8053a1ba575384a2f65336ed475318541d52c30a03529a8d7a527bcb8051f22ed451a43559
  | 6, 5 => 0x79f5c05b794c7867790afb3a78d8799177f8ccb0773cf56a76a0c94a76835e3b765bdd327603c96a75ce6c6f75ccbebc75b7ea5c7562807375413da6751113a074b13c7574a4af0a73fc356673bc665273721cde736b95f473509ce1734bd994730a5f69729c0386728726c9723b692c722eeeb671e302fa71dfcdf671c6cf5171c50e4771c4c2dd71acb963710c53997096e6407052604d704d5e5870126baa6fc1ea236fb51d416fa4e6c26f7ca6206f5367a06ebd3e386e3e0d1c6d6fc82a6d33441d6c61f74d6c3d1b7e6bbdd1626bb3a4396ae507fa6adec8c96ababa2c6a8772f96a63eb3f6a1762946a14489069f9213969d0a4b068eb1e2568c9e863
  | 6, 6 => 0x8aa8452b8a81f0ca8a690cfd8a2d572e8a2bb58a89f753ec89e8323288a82a54888e15948807379287b930c8877986378744a6f8863c3b688619545785e13e5585b09275858b93b385732cb6856a1d3084ff1a8d84a0e5f7842ebc3f8421f27884129c4083dac87583cf7b1483c8f6ab83b0b2bb83a8ca1483a77c6482abe74281ea4e4f81c1d1c681bd8a2f8192775780739fc78052da2a800e00007fe9047c7f8ad48b7f5dd4da7f3b22337ee807d27e21fdaa7de599fd7da4ff0f7d969eb77d5745f97ce8aa237ccf28647cacac927c79d4cd7c1b13117c0eaaa97bd8ca277bbe5e307babef657ba3862e7b2b17a17b18592e7afb0e987af349b47a85129f
  | 6, 7 => 0x9db654639c6e65dd9c3f74bd9c3531c39bc8c1a79b8f302a9b7186cd9b6efae09b30cebe9b09f1a29ae200239a61810198b09efd98a7ce34985e9e28983c3eaf97ac0d10979d49b79754bc61974e77c897400c52973b754396ce6dfd96a0d51a9683d5239635435396217c0e961b2dc2953e538494ab739f9460a02c9451f83e93e6fabf939a9e61938b50d1937ec314936e4bc793364abb931077ad92c480a291d2873e919f4e7b90d496ca8ffd54578ff4ff9a8fd6a53e8f8a74238f7a66348f3083418ed7bdc88de2bc138da754a78d051dcd8cadb9f48c9dac058c884c0b8c7d69638c76bee98c3d14208c245afe8bbab4578b2ffeea8b1537598b13f088
  | 6, 8 => 0xaed98fb5adb55fc5ad83e4eaacbe008faca46863ac1f1206abb5ffdaab7070afab432c0aaadf1d68aad9d199aad5a17faab6ba85aa07d0ffa9aa32d3a86e6f9fa7ea61f3a7d49c08a78c41cfa728c91ea71ac3e8a6b168fea69f125aa6877d59a64b9defa5e385d9a5ab77aea58e3db8a58d967ca577f55da53677e3a5019823a47ac71da454196aa3d33f6da372506ba36ee3c0a36442dba3481cd9a3090f84a2cebd7fa275c8f5a26cae21a19e0ceea12301bea115e99aa099576aa05b43e5a02b0ac5a009a75ba00718b5a00263899fde992f9f7d99be9ec11d629ea57bd69e762ea49e65c6a69e392f6b9e1b11719e04e86b9dec93dc9de751349dd30348
  | 6, 9 => 0xc25236d1c24f89c6c219efd3c153d67dc0c03103c0a23cfdc090198ac08f3ba3c042fab5bf9904febf5a1d3cbf26af94bf0ef053bee5feedbe9f76adbe4be64fbdb35f5bbd3c5e53bd199d0fbce455b5bc9c5c20bbc46abcbb933bd8bb404d62badc45f7ba9aadedba654efcb9f162e5b9cdf4ddb9570d75b951f526b946f1ecb8e76ab4b857bf9db72f59aeb6841c7bb65bc4eeb5b3ec57b589f494b561eb82b4a0528fb47d0ebfb477d606b442e547b43e635bb4265ed9b403ddb3b4009ee4b3a60999b39a081ab36d65c4b33890adb3183d29b3088cf5b28f436bb254f826b1e7fe1eb1b6803cb156ba20b06c372ab05bd67eb0142bd9af9ababeaf6c5424
  | 6, 10 => 0xd3a256d3d39bcc59d38dc881d35f1248d343e014d3268a54d2fa81f2d2c39f73d27d900ad1e6bba1d1d5502ed16b37a1d130b02cd1243cfbd01b55a8d019acf1cf108ca9cd786ec8cd47ff8dcd357c88cce44abcccd45e46cc64bb85cc074e3dcbf4ab20cb1c4c97ca79097eca711833ca5bf32ac9f040a6c9d9d3b5c9d915bfc91b2316c8bcd3fdc83f9268c7ed84edc77f38fbc73bf63ec6f7691dc674b7c7c65eb022c65482f9c5d6acb5c5d0441dc5b994ecc5368674c52c43f5c500c105c4cf7f70c4cbd5a4c4c317e4c4b0bd76c4ac0c84c468d159c43ecf6ec42e642ac3a8e1f9c35a3d98c324ece7c31fb4e4c2edb66bc2c28bdbc2be0aa1c28c44a4
  | 6, 11 => 0xe919e04ae8d9024ce875e316e85d85b9e8308ab6e82c56a1e8001871e7f88e08e77599a9e75069d0e6f71c21e6dc6319e6c31cd4e6ac68dce64f26d8e5eb22e6e5a63f37e558a9d0e513ed4ae389f5f5e2e5aa5ce276b9c4e25263cde246f27ae1b7fd66e131b184e0cf114be0c5505ee00870dbdff65054df415612defb1b57defb0a41de41cfb7ddb15ddedcf76641dceb7cd1dc1f9140dae966f3dab625c4da86f4d1da6e9c28da030d53d9c77036d99fa97ad999e11fd935837ed9352887d87e11d6d7705c43d71e8632d71df03fd6af2d85d69430a8d692287bd6390a5ed59092c8d52010f3d4e034e8d4c11ffbd4679a65d46518b5d4413610d3b847d9
  | 6, 12 => 0xfac52187fa746a52fa401789fa3c2988fa15f795fa101145f9f2f97cf9acd0faf97c665cf96feb04f8d12158f8a2993bf884b2daf8657b08f8611daff82197f8f8001501f7e9aa22f75e5177f7340c83f6ce675af6bf844df67fbf05f5c4434bf5b66492f575c6d4f55da781f55b56cdf4e77514f4b2df37f4af0255f4663356f4437d94f37a90b1f2f399def2da6a70f2ce90d0f2c0e4b5f2b41125f2b20efff2a6f15cf12eaeaff0fce731f0f9ec74f0d5c0b0f0ac986df0873a4cefc6eccdeed701e8ee997921eddd9179ed97fce3ed694d21ed1cfa4bed185681ecea329eecb2d44fec164c1eebc26cddeb7a34c6eb4b126de9c35924e9a0a67de9967954
  | 6, 13 => 0xffae0e75ff939cefff280d64fee84937feaa7cc3feaa28bffe53dfb0fdaf8bdcfd4ecf59fd34eb3efd1d4291fc7a83edfb755acefb30cdadfafe5227
  | 7, 0 => 0x454d64a044683c40442bd8604427d3b03fe743403f1b95203eb258003d8385d03abb2f00389d21f03833f260355cd580341d11b0330c81203254bac03087e0402e9d44b02c4227202c1685702b1437202a27623029f514b0295a270028de01e02895eae02885a130285087d026d0a5f026249d202588a4e0242a22d0233af15020b934d01eac28901e3cad001cde88101ca161a01bc533301b2233d01abdea40191869801866a3601794b5f016ba7c501652a32015b5c1c01551783014ecf68012a58400124c53e011daf4c011182d800f9b8fb00f5a3d200d76e02008dd7250082d9db007dbb7a005b006f00481fea003e83f90031a7ea002d875e000db973
  | 7, 1 => 0x7ca96c507b1fadf07a3436a07a19af207962ead0790b29f078c6002078179cf077a422d074eba940733e6820725e95907249aa007238551071cbf990715437d0711d49e0709752007073daf06fd040306fb5c5206e5daf306e4ef6406c7dfaf06bb49ae069167b00681af1906735b220665520c065964650651b5d5064cb8090644c9230641c565062e761d06291d8306148c15060f596e0609e28605e9221005a9e53f0594ac96058ce34a057ed236057c0b7a05687e89055f0adf0551a3750535f29d052aa495051a6ec905169eb00511b0660509fa1f04e5cfa504e553f804df8b0c04dbb86404d32ad8049f4c59048faf4c0479bbe10472ece004608888
  | 7, 2 => 0xcd896110cd88bf40cd4b54f0c97cf590c6f23470c6d8e9c0c687b0e0c36bb900c0dba2d0c0bf6ea0bb7fee20ba9c0d30ba0f9160b985bbe0b7f14bf0b5334f40b2c8ce60b23fcd60b09f3650af23e1b0ae892150ae653d70acf09dd0ac986c50abf97180abbeb7f0ab8b2690aad79ad0a91fce20a8482510a7a55280a6426b20a4613430a3d884a0a2640790a230aa60a0664f209ea0c3209d9969709d1727609bd51ef09a18f540989c7c3097c0ec4097689a80941c54b0938c975091999780912ffeb08f0123c08c7c03908bab8a208b0816608a5e43f0899ab5308683c450856ca260844bf83081c74db081be46608163878080f596907f70b8707ed8a32
  | 7, 3 => 0x109bbfbb108ef5b9104ef361103c2e54102d8cd3101fadf410105d9b1004221f0fec104b0fb1a7760fa2165a0f9aa5fd0f8899180f7ac0e10f799f850f77871a0f622c520f3d84400f2c4f190f1c66040f1bfb200f1a8f2b0f16fff20efa46790eef2d5f0ee2d2210edf18670ed86b730ed3950c0ed019dd0ec4f4730ebfb63b0ea800b80e9765830e974d5b0e90cf7c0e7e15130e7db3450e5d92a50e39d93f0e2c4ae30e1f184a0e19c3470e05ccb20df99e410df435510df1ea5d0dc23f740db9c7830da6941f0da46fb90d9cbe430d9a92370d86001e0d7f85ab0d570f570d50aa5b0d49c4170d433aaf0d40e0e10d37f59a0d3586890d2d197c0cec37f8
  | 7, 4 => 0x1575dcf91561a43a155ed0bb155b5329154b39521539a404153802db1517feab14ee289d14e2d7e014db292014cc203914c15aa414c0d43c149eed9d1461a25714446e3c143a35731436a4701421b37a13fa3b7913ea83c213d1e22213b5055813aad82f13a8dfe013967e2f139302bf136dc904133c08ef13346ed1132f4ac71320e8dc1317dd2b12ddb43412c3605312bb814412baa67712b8ab4112aabf8d12a8595d12557e88124d6d631234695d1233466a122261f812123e38120d1dd3120061e011eac26e11c1f92a11bd50f411af78a8119557c61187183a117804a41167b40d1161181a115e1032115b67ca11408e9a1137d80a10e1c50f10d89c48
  | 7, 5 => 0x196672e11922d7aa1921f28d191911e118f811bf18eed24c18e3fb0a18c40ebb18bf975f1882b169186bcef31862a4c9185955ec184be9d7183afea71830634d181c7acd181c0a6c1813153418129d1b17e4d13d17ddd95917d9c21d17d64a9117c5c22e17bba65117b7e34f17b0da9817a3f1f5176876511729918f1724625217135e9f1706ecff16e456e116dfb77416d21d8816c55e4716bd508a16b3ccba16b01e541695814b168bc85d167fda5b1673385e164042a2162baad5161648bc1612f341161181741606af7f1606144c1600b46f15f4eac915f3a7e415e9498b15cb6ef015cb380d15c4f37415badb7e15b3f79d15af65f11596d48d1586c002
  | 7, 6 => 0x1ca81a3a1ca3f4021ca0b1831c96ea491c84fb571c5a42401c53915b1c32bad41c2d96211c193f401c0c1b4b1c0aecba1bf211d21bd1fa481bcc3d7d1bc210541bbaa2fd1bb1776b1baf8e761b9d622f1b9935371b8caa3a1b8548e61b7eaebf1b78d4bc1b55df541b504a801b4761491b42406d1b3ea0591b3080b11b18cedd1afecaa01afb53ac1ae9b4a21add53df1ad749601ac819931ac6e6c71ac6cf551abc9d471ab658ae1a9329761a8e01df1a888b681a7fa1b81a7d07661a6a04de1a63b4731a548add1a4dc7a41a39c2a21a24e8581a21fbf41a1f1cf01a04d97919fd5caf19f37e0719c7c79119a917ce198e7f10198916cb1980bc2919774199
  | 7, 7 => 0x21018c4320f7486e20e249a720cdfb2c20b8602f2089ff20208879802087ace42064873a2062e284205b0a2a204a7220203e86e92020518f2014c6441fecb1011fe29d3b1fd652f71fd3c25f1fb72b911fad31dc1fa565611fa432931fa23c8a1f989b041f8f063d1f59336e1f58faaf1f4cfea11f3387171f15ac8f1f09477c1f06995a1ee07af31ed55caf1eafff3f1ea4ddda1e7148da1e5ad6651e5a4bef1e56e02b1e0ecd901e01d3221dfd840b1df73f721de886c51de177831dbe4d991db574801db2e3391daeb8c11d948ff71d85da9b1d83b5c31d826c881d7215931d6105a71d160c6b1d1067761d06d2eb1cfd2fc91ccf54311cc101ab1caa389b
  | 7, 8 => 0x2752ae75272630b12710b40c2707a0fd26f168c926c8686826beaf6f26ae43ee26ad1191267fe1b7265b0505263faf6d2639a0bd26396ad4260fca68260a164f2609324125d992dc25bd2022259fb2c92593b5cf25928460258d7136258a599a25685a9d2568133f255c4db225494af5250f2540250aba5724f9d1c424e504de24467ae92400515d23e6582623e6546623cff39623bb3be323aa74da239942892394d141238781a42385b34523853347233e5198232c6add22c96b3022c4f10a22b0699f22afbece229eb02f229030a42289ec0b226e2d53225a2cd4225998972225318021eaa96f21d8db4721c636b8213f9045213bddeb213819c92123972e
  | 7, 9 => 0x2b6d71132b69948c2b3360e82b26d94b2b2253022b1903882b15732c2b08f8cc2af8e8dd2ae913f02a9588c32a892cd02a7c1a122a76fe042a6f28832a5617002a541ffe2a5335872a2ab54a2a2aa3142a14d0f72a147f2229b291b729af2b642993998d2989cbc0297c99f82964176b29428e4b2934275729319d852927328029259dd72920d9a4291385ac28e3ecc328e1d56328df87aa28d3f68428bc54b328b1318528a4634428768e57287085f9286658d0286028b1285f6112285f1665284514cc2842e26228222a1a280f867727f9aa2127d2573727c3516e27c1256227bb223c27a685a5279f070c2781b97327778c4a275d28bc275b976e275958f2
  | 7, 10 => 0x2f636c812f48cad42f37b6b72f2cdf472f2c65032f1d2f5b2f1abea52f0a93ca2efbd9642eedfa852ede35262ede098d2ecd9b512ec68d272eb937762e9c408b2e9b5e9e2e9987ce2e8108342e4975d52e3b996a2e38cc412e28d5a52df741622de6358a2dcb18752da94f942da6f7032d93a3d72d7d41f82d76786e2d70ced82d5ab92f2d52d1502d4fca342d4518622d3ea4312d3e70562d19df392d076f792d06d0c22cfe0cfa2cdf3e6c2cd4f0ce2cc1eb942c97836b2c86b1b52c7dc05e2c7afb6d2c58dac22c5846462c4642572c42325c2c40d19a2c2937292c2026e82baf6f8f2bae16fd2ba406a72b87620c2b81faf52b811d732b79d3f12b77b970
  | 7, 11 => 0x336a01d2335d81953351133033496ad533273ff6330bca3f330a8e3532f5877132ecdd7e32e16b8932cae7bc32a1bcd53294f0e0326bf53f3257760d3252e2e03242e2d33234763e3228b42331f7299431f6c6cd31f5eab331b1ab2931959d4e318b16ac318125c63176335b31752de7315d27863156fc5331472fc231470cdc31389c993122199e312099a030ffeb6a30eb45fe30de567830dba21430d5282030ba24d830aaca7930a485e0308db847308c4b32306f6ccb306cb522303f34b8303037e9302ca7773014f875301052cd2fd793112fc6445a2fc5bf282fbf35272fbdf3d12fb10f502fa88bf32f8f1ff32f86b33f2f7a8db12f726b272f67316b
  | 7, 12 => 0x37a858a7379db3ff379a88913778a28c376ecd62375091353702e44236e2575236cb597836c744ae36b521a2369e286b369b169636994512369202bf3678c0eb3669c03b366946d036648703364691d83644f7dd3615bd783609387935fe022a35f2a55735f0e23f35e921d135d89aaa359f67e7358ad894358833f83579865d357321f8357193a6356512d0350fe1ad34d2fbb734b7456634a771a7349995fb34926031347c735e3470a2a93466ebee345ddff5345154f5344f47aa34487e123442a8cf3434573834171dd834064f6c33f5890233df688433da662c33d93c6b33ce134333b5489033a2828e33a0067c339be83033864f1f3380f3e4337f0a06
  | 7, 13 => 0x3b9f7aeb3b945c8c3b5dab7f3b5624293b4bea9a3b40a23f3b3e76333b3668933b34c0e23b1004203b08dcd23b05d6f73acf9b4b3ac89c1c3a9f5d673a93e9c13a8e04dd3a8512d93a73bcfc3a67daad3a4df0a53a3b596f3a2d6c623a03d4b139ff1f0a39e1752a39b5e92239a3fedd397e2a6e3977520139731d653965a1543956e3ad390ed69f38facf2638f51e0738eec90038ed9e2f38eb527838e1a69e38d186c938c8629238c6876638c5f53938bbb16438a80b9738a302cf38962217388c7611388896403884a1d7385c30bb385323fb38385a61382f747e382eb67e381fcf1438115693380d7bfe3803b6ee37ea8af437d8b58137d7b0aa37d59bc6
  | 7, 14 => 0x3f2afc363f227ddf3f15457d3f147cd73f086e6d3ef9b7083ee746153ea0e9bc3e8cd15e3e791ea93e67418b3e6664c13e49633b3e444aad3e3a3ac43e38dfb93e277fff3e247c763e0edde43e0acfe73e0954d53de1cf0e3dd8da4c3dd170cf3db4e4813daf73bc3da8061b3d8a3cae3d820b7b3d727f8e3d64e4c33d5c32c83d2c7c353d2ac1fc3d2562093d254e653d1f3f593d1dd8183d19a7083d12016d3cfeefc53cfaa5163cedc83e3ceb95653ce846ce3ce1683c3cd396533cc696da3cb64d0f3ca990693ca34bd03c9e2a753c82fc633c7064943c5957193c35f2033c27f8ae3c26260f3bfbaba33bf779883bf4c1aa3bcc8c933bc2c63b3bbf524e
  | 7, 15 => 0x4336d2af4325dcc443110caa430c7f9b4305883642fbf37742f2e46442c90b1142b779a342b29e2042ae7c51429e731942975d6f4291ffc94270b5be426014b6425327d74250d609424d728e42408308421139454210e2ff420d2e5641d22c9a41b8ea3b418c5819417fec1d4170bcbe416de72c413206594110f4a84110da9d40ffdf7440d32ec340bbc12740af69b240af336a40a60e37406f21e9405e8a73405c8f3d405c6ec84052419f4049cb82403af74d402fc56c4025a2a03ffe8f0c3fed8a9b3fe000373fdba9f43fd72a663fd62b933fb404613fb101cf3f8bb6273f8aca813f864a983f8398af3f74539f3f732d3d3f6aee9b3f4622693f2cd218
  | 7, 16 => 0x47b1a80947a3d523479e5b614795ee6d47946ea94776826447703dcb476a5be947515094471a8c31471718c447017e834700cb0e46ed067a46df279b46cefcc046c7c63546c6bba646b112e24687df0646769a76466dcded4667f2b7466764c546260195460fb2ef45f5a3ba45f126ed45cb4f1b45b5018345a7f598457c91c3457c8acd457a615d456daacd44fe769744f2dd0b44ee3ad244e5077444beee7044b59cfc449785304493ef31447ee81e445ca64c4458f2e5441e848e441caf3c440fd5ef4408d56743f5039043ee98d043eb0c0643c7d69843c1fcc943a9f8484397d140439406ca438b1b294365b3a943555fb0434c7993434bdc18433cb82e
  | 7, 17 => 0x4b8c97694b83bc6a4b81ba084b77d19c4b7415004b6231954b5e75fd4b50406a4b2e44754b2478044b226b904b21fba14b17e2734b17d9624aee81944aee73794aeba8ec4acde2064ac64d7b4abd1d0b4ab9f0674ab62a164a8291714a44957f4a3ff2504a3f5f3c4a39d0ac49e8ddff49dada4749d9fcdb49d9a14a49c3e2a949bb2fc349b6983f497e1ccf4978f86a49787d014975de44497253c14954e85b4943f32c493ccd6c493c341049148db04910933d490584c94901a2e248f6d72e48f4f2fe48eb454548e6246948852d5748739a03485a11cb4854372b4850b4284834c8654828dac04827cfeb47f8fbc847e43cbf47d7f35a47d1bb1b47b76ea3
  | 7, 18 => 0x4fbdd0064fb50f3e4faafd564f9d2f8d4f9d1e774f54e6cc4f49dd644f29237a4f19bfb24f08c8964f0494734efdd5bd4ee8d8584ed5e3f64ec280834ebf1f584ea817a54e9d19034e9a87094e8d54f14e7855394e3cd4e24e3a3a904e2566f84e18a5394e086b364dd542384dd3ad484dc9c7c04dc27b5b4db8aa404db0fe984dace24a4d977a104d86bbea4d64ac924d5b0f8d4d3c580d4d2ff4d14d2f3d364d1a0f054d159afc4d11c68b4cfd734b4cf6f0224ce115d74cd5ea514cb917f04c8a818c4c77c2484c70a3534c6ebdd84c6700e74c51dc5f4c4c79c44c2571154c1e35cd4c1326ad4c0122844bf088724bd15be94bb8d2fa4bacc54f4ba1260e
  | 7, 19 => 0x54198a3e5416d04b53ec72ba53e2c57853e18f1b53cbf68653ca920853c0149953b2be7253ad163d5395ea58537bdfdd536bdc28536b8d0a5354fc3553466db8533fb48d53181bf853155c2b52f9af2252f2e65052e8c50e52d0b5be52ce9ec252a7682352a2b541528d48c35281620b5253af2952534f94524f45c5524a216051ed228251dd55d151bb2a0f51b5c51351b101cb51973e375184d1d45168b71b5160844351501bab5136a9a3512a0a4a510a33e250f1eca350ef354250eca9cc50e2359450b19406509f5416507c4096506b190f5065979f50490acd50451321504166c15026e13a500139404fff2dd54ffcc3574ff820184fc71f074fc559f7
  | 7, 20 => 0x57685cd7576751eb5757d2e1575675b3574adb40574ab38e5744b4ce5727b7f4571462ac57122890570b63865707fb675702a7c256ff19ed56f13b0e56e6f7eb56d5962956aaafbf56a9429456a791e35693d117568d8c7e567c7f51565f733c5659605e5649c7f256425f31563d80fa562fa21b561504715612b1205604e61855f9c36e55eb37fb55e6c3f255bf057b55914c4d557cb7545530a86c55067f9c54fdc76d54fd3cee54f6927154f251df54de0ffe54d5ab8054c1de1054ba7ac554b88b5354b5735e54b47b9854b25c7054acafc4548e6dd8548d14555488605d5476a8055474abff546df95f5467b4c65459014c54324e155427678854216960
  | 7, 21 => 0x5b24d81f5b1f7a795b1a5c6a5b023f875afb09185aecd9575aea31985aadae925aa5f5965a9f5dfd5a9c6dcb5a97dc395a9469955a859b925a8322685a822ac15a7707165a353b1759fcbebe59f684b259e9114a59e5b39359d5a23b59c84b7059aeef8f59a3041859a0c2fc599d398e5999c0685996f4f559952f0b598cb1c559737dfd596e2a09594a0591593c2d6b5936765a593250225931d5e859254669591e47e6590d716858e6c54658c55e5b58bb889f58b5610058a9df5058817b3f5875705b58739c6058514614583d5a59582291a25817addf58171906580e3478580cae795808a35357ce35d15795fc8d578d26c0578add84578012d0576f03e7
  | 7, 22 => 0x601579706008d5905fd04d605fc559925fa8e5035f871fd25f7a3b815f6139d15f4d90645f4ce3e85f4c3dc55f492eb65f35ba935f26c7b65f2474775f20e9805f18482b5f147ca25ef408b65ee4680f5edef5275edbff035ed985675ed6a3f15ecd913b5ea8e5c25e9456d05e75f8765e5e95475e56e6485e394d3c5e1bc49c5dfe16575ddb6fc75ddab89c5daed4655d9307065d8bf1475d5fdc975d464d8d5d0eae245cde0cce5cb746015c9b90375c9649305c91de815c8bac4c5c7a05f25c7754db5c5ccb105c5858275c3b8dfc5c33c1815c1f443a5c0bbbc75c098ff55bf13ab45bccb9a15ba3354b5ba1deb45b9324c35b8c3f8e5b47f7025b34bf74
  | 7, 23 => 0x64bb002464b153c164aa6b4464a20483646b28aa64497e5c643ac4066433ac9f641dd98b641ca4e7640f62e363fb6a7f63a6a9d3637c7ea66338a4a86332600f6330b2ce6320cbf763020dca62da882162da87e162c7c6f4629458e8628e144f627050f9626ebd82626898c062623a35625d8697624ac82b62381e256232c14262261eff62256876621bcd566202e0dd61d0c2e561ca400861b8723761a9824361a45f8b61874d90617d2067616fe8b461411f5c613fcc2c613f4bb661381f97610c35a8610913c86108511860f47f6c60f0e1ec60e8d6d560afae3b60ad45a2607f1ebe60774438604fd85a6049964d604693fd6043727f60205a02601d48af
  | 7, 24 => 0x682efe61682a0095681a57ac6816246d681155c7680f7993680dfb0f680cb64d680bbea968090f896807b6766805cfb767ffd2a667c1bd0867ad21da679eba3167852479677d84d8677701556776f07867757f6167619883675e8687673f974f6724067667133b29671066ce67044c4c66fd841f66fc748866ef807f66e9390a66e762fa66e4732066c97e4e66c9726066a873e6669e5573667c476366730cef6669bb8d6644c8f8663dd1146639b9d86636f84f662ac0886625b9e96623177d65e76cd565dc3e5d65d6d88f65b3f9f765ac519f658f4356656927956566e4ba65381a02653315e46532bf6465291588650bdfd764f3030064ec195f64c52366
  | 7, 25 => 0x6ccaab146cbe8b686c95954b6c8c37936c79ed6a6c66f60c6c64553c6c5bf97a6c4b6e046c41d5016c3d1b7e6c2229556c10db6a6c0eb07c6c0389056bf58d8b6be5d2566bd47dc36bcccd376bc222886bba30316bab48676b9d976b6b67104f6b3457826b302ff16aca076f6ac5c8b56ac0b2616ababa2c6ab1a0db6aa75b3f6aa508c56a9bc7236a91b37d6a6a7ad66a41bcfc6a344b406a2e06a76a13aebb6a0e8a566a08291469dcc40d69db469269cd7e5369c0add469b0c44b69b08c9069ac572569889bc16933ccb269250df3692183276909bb466909578d68fa082568ee71a568c3ac2e68ade545689b99036899ba5d687b8c976854735f684a9053
  | 7, 26 => 0x70d8df6c70cc75eb70bb677e70b68b1c70a579f8709738ae708901987066c393705b5d9f703b7bb4701d07ab70141989700050ab6ff70bd36fe598a66fb9b8376fb3739e6f83cc6c6f567eab6f4ebd9a6f4c3cf56f43e1be6f25a2b96f1873fa6f13e0ff6f0f44366edf5c5a6ed8ef9b6ecfcc7c6ec7a3626e6a31206e170dd66e16b7eb6e14bdc76def4db26de93f766de0ebc56dd08b0e6dcc76296dbfabf96db7a3286db3cd8b6dafa0f16dab2ce86d9d833c6d964c5c6d7e78d66d76e7956d5b0d956d5129f76d483b2f6d35546a6d32e2006d2a833e6d18b8176d1675326d0792ab6d04869a6cfdbf986cfb7a1c6cf9e7a76cd6ca796ccc398e6ccc2d28
  | 7, 27 => 0x7512fdf774f8ca7a74dfd97274ae2b34749998787495e96f74888ef07485a1e974741554746a0e0a74481341741d17dd73fa28f273f993ba73f739d473d3559173be3a8b73bcfd3f73a75c7d739a99807394bd34736647aa7356ae4b734eaa0d73437dc27317072172ff2f9d72f1b40272e941157295730272956c1c7288949c7281f925727f14f372739f54726a4e0172464c2172301b0f71ffefc671ff99de71f636e971e12dcc71d3d74b71ca317b71c8678771c52b6a71b7c8f271b731cf718d4b85718aa31d717f4ee07179360f716e5da9716cc1f97158096d7145678c712881977110615a710997a57108872f7101499370ff386970f943ac70e34a06
  | 7, 28 => 0x78bb1eaa7893519d78849c947877b0537872d026785ca3c678299fcd781b6dbd7819d3857812897277fee41c77e509f577dc326977d135d077bc93a177ae3ab077abf41377abcbfa779b0ad3778f984b778424c2777d854677728e4a7744f9e7773c94b1771f39f876f9d20c76f0de3376f096c376e7e0e176df94a676d6e32176d07db476cdff5876c6508b76bcdc5b76b871ac76a582cf769ee490769e1cc8768e81ea76863e3b76607b8d765ba64376549099764e5f6176489781763c4513762f5b717613d46a7605ae2175d8724475d32c7d75ce6c6f75c4639e758c523f75576ffc75571bf07554e38675516084753f33837539d26975249840751ff38c
  | 7, 29 => 0x7cb3fec07cb1fb967ca8786f7c88cd607c79c7f27c6bc2767c69c65e7c6664907c65e62a7c4c7c107c4bfba17c4260817c40fcff7c3646c57c1abb197c170b2e7c1140187c08287b7ba3c0797b86605a7b6f42bf7b665f577b4332737b40cbea7b37240e7b334ca57b1ff01f7b0400947aface357aea77727ae6a9707abeb30b7aa157477a9933267a8ef3507a0875a37a079aa479fea81579f7001d79f05dc079e85dd379e5550479df051879d6180279cce61979c219c979bfc59f79be6a9879b70aa979ad660279a30aba79952bdb79737713797234ad796deb3979684f62795cf9c57931a7f0792903cc7911f99d78fcd1a578ee01cb78e9916b78e4358b
  | 7, 30 => 0x80aa07e3808528c4808226668078778b8069eaef806266ad805eb71980381ef18033f0907fe1a60d7fdefe227fdec0a27fd8d7587fd11f437f8c014d7f82bf8b7f78c21c7f65878f7f64ffd37f6323277f54e5c77f4f5e1f7f48d8727f4590c97f355d777f31a4837f2c02b87f2587b17f2524007f1a1c937f1811177f172bf77f0084677eeb3f2f7eeb32617eddc2a37edbceae7ed513f37ed1cb467ec0d6097ead80c27e9f2c737e79e8eb7e704a887e6cc6297e31a93f7e22428f7e1a8a567e105c797df703d67de29e817dc60fd37dc594b27db173387da51d3c7da0a7537d7d57bc7d5fc8b57d4bf7b77d44009e7d304f3a7d21058e7cf889057cea112d
  | 7, 31 => 0x85c39cf285644eea855ab552854276918527bd3a8519787e85184ada8512e7e385076fbb84f4febe84e9742a849e475c848db22b847e77b18475b53384594c5e8450d9fa8433dbed8422cac983fe99eb83f8d5db83e740ff83e4146483cbf72b83c7f1fb83c0be0983b0d4c883aaf51783981efe83814402837e681f8362909783621177833df90383223ce883183f7e82de711782c92c1882c8532e82b3ae8082a1ab69827963fa82763972826d2b1b826a3ebd82585f9482435da3821853fe81f6d6c281dd85f481baf17c81b76e8e81b4ace381ac24b1818c305a817be6a2814662f3812adf778121dfbc80efe8f880b3c20480b2da9b80b2a53b80ab0b5c
  | 7, 32 => 0x89312aef890be79e89061e6888ede02888e50a9488e36b1588ceb15588cd013b88b00c9588a4fc21889d4862888f7ea4887ddfc2887991848867576c884d6a8e8846fbcd88416ce58826fc39881af3898816e9498809f96f87fff5c087f2d3ba87ef605987ec230287e93a0d87e75edb87e088dd87de9c8a87be078687a8492f879a68ae878be23f8786f1f787842931876ece5a8759f0be8752d38b874f9269873313b2871ec9f886fcb5f186fc6e9386f5686186d3f20a86c3fb2e86be95e986bb6894868cb4248681b5e9867fa4cb8679f841867726a18672012f8663aea9865cbae8863b65ee8625e7dd861a00e98610ca43860c78ef85f6241e85c3b149
  | 7, 33 => 0x8d9c69668d84078c8d5ebf6f8d2a75548d1b84e68cfcdae98cfa91f68cf7a7878cf6c9f18cd916648cd766ed8caed4eb8ca442688ca14df68c73f3678c66e23c8c47b39e8c436b5e8c3d0db98c3998428bf5595f8ba51dad8ba5148f8b7e195e8b4fe1e38b337f768b31c58e8b27f4e18b1fd6d78b0efab98b0cdb878b080e6a8adfa09e8ac398938ac24ab88aa701598aa44b2d8aa3b04f8a7994f88a59424c8a553e488a4dce858a4b88898a4b2c568a2ec80d8a1fecb88a01f36a89fab42489efee9189ef6b9089ecd54589dfb4b989ddcb6f89d9702089cd809189ba9fdf89b9a4c589a3f71c8983ce31897b30d98974814d894ebb5e894068d8893fe42c
  | 7, 34 => 0x931be89e92d649fa92cbdd1a92bdfe3b92bb0e5892904ad8927fc7e7926de0ed9249c75b92409e49922ccdbb921c7d4491ed9b5991b63940919a80f89196ca6a9176ae5f916bee65916407a0915bff5891503a30913e5b3c912821e49117715e90f610e690e225fa90c0894f90809c62906837b89061f6a59049058a90373399902de32290104b5a90061e31900537138feff2ee8fee4cee8fc3c7a68fa972eb8f980bea8f7b76b18f74f0a98f5f73c98f5f11de8f4a89288f052a2c8ee425888ed973b68eba28b68eac49d78e92684e8e8c53638e63fa418e5d90ed8e52fbf68e3f5deb8e2302ba8e1426838e13a1f68e0cfa578dc1abf58dbe23998dacf6f4
  | 7, 35 => 0x97cc960797aa9cac97a75f8e97a53cfb97a4a4a197a3eae797a00225979895179791a64097885ff9977b024e9775269297708ba5976491d09756cee99736bddf9705f6f797012b8496f60d7996d93d1e96c4ed5d969aeb72969645529661aced964c30c0963e51e1963ca10f963b320c9630ff5196255115960bb76c960a5d0495fc862995daf82895d8122595d4c56f95b3875295ad99909595a4cf9566b56d9559a6ff955651fa954bc9dd953d24269520bde994e56e8494de200194d5b22894c7ea7294aba5ca94a83048947012d394302b6c942a4f209419634b93f91dd793f38d2a93e5c51a939a9e6193602c46935371a99329f8a29322c346931c4d07
  | 7, 36 => 0x9c7d90139c625b659c3531c39c32deb99c068d939bde01b99bd78ad69bd198379bc7f7b09bbebdb69b90a4c19b9060219b5bed5b9b58bf3b9b56a6c89b43dac29b3e803a9b34b1219b258fe99af33c919af310349aec1f2b9aca79e39ab78fed9aabbbef9a88f9d89a8554239a804b5b9a3dde069a2202919a20d1659a1f18269a1b41719a18a8839a07c6999a07492d99f80ac699ef520099be6db899bbf50899997187997632ef997374ef994bb72b994b9d089933b443992cedf8992721c299265abf991dc570990e529298f4208d98e2892c98bfc7629848d5ba98468f5c98386cf6982e64fb9823da6497f3060497e2d59297d874bc97d8066397ce2acb
  | 7, 37 => 0xa049bbb5a041465da02ef21ba0219339a0178350a010db989ff394c19fd4013c9fce48649fc0bc2f9fada3039f9ea33e9f6868319f6676b19f5ea4e59f4a44a19f307a4a9f281e6a9f2620f29f22e88e9f1c706f9f0c76639efebd529ef41ebc9ed1e5489ec9ae489ec6bdbf9ec0d7899ebfb44d9eb2336c9e93ebe99e91ae509e7c08299e5f4b7a9e5adc459e519fea9e50c7249e4b2ef19e418da49e3285c99e0a09409debfd949de5cf519dcf861c9da9d51f9d9a91c89d99351f9d964b909d9006f79d45ceeb9d3bb9e79d0504429cfa7ec49cf2a1969ce7c5ba9ce36bc99ce0c3739cd8b9f79cd4fd939cd2d1879ccbd8b19cbb54e09caba4cf9c9a324b
  | 7, 38 => 0xa39ec2eea3913837a38922d9a3744415a34d458fa34b2fb8a34731dba32cb193a31eb728a2efe0c0a2d87223a2cd8bc3a2a97873a2a6f9a5a29e4ecda29245d0a284be75a284b47ea27771aca275c8f5a26ac20ea26534afa2501c7ba2487bd3a246f090a2377ba9a22b6a16a212b62da20ecd8ca1f7dfcba1f0ea91a1e69cf3a195b11ca18a8e87a1860290a181a08ea174c228a170cb80a16ca8ada16ae806a16a86e7a1537f86a1521c33a1483727a13c87fba10215e0a0fec4d5a0f04834a0dcb925a0d05094a0c4a17fa0c208bfa0bf578aa0aab22aa09db9cca09b5bdda0908dfca08609cca076800ea06f7c80a06b55ada05ab451a0569a1ba0566735
  | 7, 39 => 0xa81c3a5aa80d8a65a7fc18f5a7fbc882a7e0c10da7b45be4a7966e15a7853e24a76c99dea765d18da748d152a746ec86a735b75fa70ef21ea6c282b6a6c134b9a6bc62c7a69d5214a68eae9aa68d7cf8a687385fa66fb308a65ef21ea65dd945a6491c9ba63f2c4fa625d427a61dcadfa6193286a604ff35a5fe72d7a5fb7157a5f12d82a5ed4e39a5ed1e7ba5d3bbe5a5cf7206a5b66d6ea5b36a13a5a4ac89a5a3fa7da592a0a9a577d75ba57519cca56b5b41a53aae23a533b563a528621ea5141b3ba509d3d0a508355ea4f38927a4eede4aa4eb786ea4b188daa499e38aa4961296a494c22fa48fe6aca4647cd9a4033c3aa3ea76e2a3e19170a3bc67f7
  | 7, 40 => 0xab79c6cbab7678f2ab7659faab75f941ab676f4fab671e17ab583dfdab55c58dab555734ab4b23f1ab2a5122ab227451ab214571ab213bb8aafef900aae9b6bbaac40ebdaab7c5e9aab1140caa99e01daa93f772aa904610aa8b3282aa801c35aa732844aa2cb15caa1f6e87aa07d0ffaa00aaa3a9fdc82ea9f3d131a9d71b5da9c7f3e0a9c3b08aa99ee458a98efbbea97aa236a97a0c43a9681578a9679bafa95dfcd0a959581ca956412ea943d136a90a0fe2a8f6772ea8e5934da8e24e8ca8cb32a4a8b61457a8b24ba4a8a73885a89eb231a89d0c9ca89bce41a884f245a88166b8a85b16faa85b062fa845c21aa840633ca836f519a827e4dca8249059
  | 7, 41 => 0xafa8260bafa30b23af9cc68aaf9abc18af70889eaf647c31af63fae1af5d1618af4aa714af1123ebaf05cc12aeef6ae1aedf1679aec7458daec1fd5faeb6623cae7b45deae75712bae6872d8ae61e220ae1e846dae1bf85dae1abeb8ae11518cae0f7c92ae064aa9adf352c3addfe763add493a1adcdd0feadc4cdcead9c65faad9b63cfad8b610ead86bf71ad6b0c80ad6104f6ad4121b9ad4120a3ad3bbe89ad096b8bacfcf411acf3c449acba04cfacb5a4bdaca9b064aca416afaca06ab9ac9944f7ac8a86ebac71715eac5fd9fdac59c64aac41cfbeabdf356cabdc18a3abd053b4abc6268babbd86cdabbbdd0babb5d1f0ab9f69a8ab8bcb77ab89854e
  | 7, 42 => 0xb413f1b2b40478deb3ff36d3b3f39d47b3e7728fb3c40b43b3881705b3823d02b379f728b35c5b78b322ff62b3216c62b31e2f22b2fd0e45b2fa3a99b2bb8be6b2ad64c6b2a97617b29393d7b28d5826b285abbdb27cd581b2794cefb2648cdfb250cd45b23ecad5b2238cf2b2227074b21e5031b2172c53b2109beab1ff7463b1fba0bfb1f9f2f3b1dfebd2b1d1766ab1ce22c6b1bbd0a8b1981dabb191d7e7b18c7b6cb1797961b16fdb27b1522b5ab127beafb0ed6350b0e1dcffb0de38b8b0dde46bb0c620e4b09debbbb077cf95b06a21d7b06379a0b062d898b0433de6b035a87eb028f5a0b0231954b01a1d6eb017b28fb017831cb0114f0aafaab267
  | 7, 43 => 0xb7ef6c85b7c093d7b7b92ec7b7ae1533b7a9ba99b793d28db7892a55b780ea30b75d88c1b75432adb751909cb72f93ffb7186549b71329c5b71001a0b6f964b2b6dcaf1eb691c424b67647cbb66e795fb64ecbd7b62a6f1cb6251136b6124999b60f96a1b601f9d2b5e82352b5bed785b5b29b6bb5a0fe76b59dad4ab593ef12b59006feb58b0cf8b57d5dacb57d39f3b55daf2bb55ab486b5546fedb5446adbb5417191b51ce2f2b512b256b5103b31b4fc8e64b4c9e3e0b4c2adf4b4bad623b4b838bfb4b7aa29b4abe74eb4aa19c9b4a1ec86b47be621b45f4c90b44d8ebab44008a2b43f5990b43ded38b435aab5b432738eb4309820b42966f3b41b0a9d
  | 7, 44 => 0xbc042ef7bbcf1011bba66d37bb75fc4ebb727797bb69340dbb6820b3bb47f828bb47b9debb22dcfdbb184a9abb13bee6bb0f98aebb0e1deabb07d951baf70c47bae9d770bae8aadfbae1c4e0badd43f2bad4da24bac49c6dbab9a1bdbaa3d292baa1ccbcba701036ba49421eba45dd7fba45b6caba40b91ab9fe2647b9c577d5b9bbecabb9af61aeb9a146b8b99d8907b998fee0b9885577b95f4ed5b93b8651b9387f1db93206deb921fd5ab9218214b91d4ce9b90d8a13b90b816bb902fcc4b8f9e3e0b8f2d93bb8e8ac12b8d9465db8c9f8fbb8c4a2e5b88c0434b889a36bb87ee534b871b7fdb84d5911b81e2e8ab810844bb8025b3bb7f92244b7efb67d
  | 7, 45 => 0xc0144dd9c00da4a7bfd1f35bbfb8773abfb4dd66bf83682fbf7d00d2bf79164fbf62c138bf6247b9bf5cc181bf4d1b86bf3ee1b3bf3102d4bf239619bf0ef053bf0b557cbeffe354befa2055bef0b2a0becf96e5bec33186bec0a575be907f01be70a23bbe51f704be51e5eebe4ba155be4769d9be430903be3add0dbe2639d5be18d688be129a87be110a0dbe0ade22bde1cfb5bde0f6a6bddd5bacbdd47fdbbdbf8e3dbdb42f56bd93d6eabd7258e7bd70c0e6bd6a8f7fbd386403bd367e88bd2fc437bd2fb554bd209ae2bd1c3529bd199d0fbcc91ac8bcb9a3e3bcb7912bbc7e8f37bc7af72fbc6f3652bc62e41ebc5bcfc9bc544fa2bc28c4e9bc248a96
  | 7, 46 => 0xc3ad2618c396a4e7c38b1211c38acab3c3848ffbc37daca1c3651e39c3432490c337f1aac3347db3c3117bbbc310f424c2fcbfd2c2f38d46c2ed32f6c2e5ae67c2dde247c2d42780c2c56a8ec2b84f8ac2afde01c2add679c2a091e1c2932210c28877b3c285e459c27c9d50c27c2edfc27af562c278c27bc266f667c25c674ac2472df4c2341d90c1f8fe15c1f2ab0ac1eeb825c1ebf1e0c1dbd993c1dbbeefc1cde121c1ad95ecc1a3757dc19d30e4c1980f89c1947749c16d7fb1c154e976c148abb5c10e3d6bc1041042c0f590b7c0e08b57c0d8bcdac0b02379c08f374dc088640ac0705a57c0618581c05fc100c05a58eec031db64c0216780c01695c8
  | 7, 47 => 0xc72863d7c71b0c31c71007f0c70b1e59c6d2c7e1c6d04b8cc6c77138c6bc9380c6b11a16c6a95673c6a389f1c694f353c682e025c667cc40c63e6ab8c637c9f1c626c6e8c60bc3b5c5f22483c5dc651bc5d6acb5c5d3e588c5b1003bc59d6c30c59c2c97c5899ec0c572feb0c54fca04c54b438ac548e825c5460474c543b096c5368674c52f7576c510d9fac510d7bfc4ef24d3c4e635f6c4cfc905c4ccfffcc4bb9dfec4ba52fcc4b7d0adc4b48854c4af3ca9c4a9e119c4a50f80c48fe98ec46ac8f7c453a13bc44957bbc4410a46c42d7db4c416706bc41566b1c3f915e2c3e38b32c3e2d77bc3e02969c3d681efc3c26a3dc3b4db41c3b34d4ec3aeb668
  | 7, 48 => 0xcbb88f1ecbb8063dcba4f72bcb8dd51ccb770fcacb7281a8cb711f61cb67cfd6cb46a5f8cb2f7209cb20c46ecb13f67bcb12c9eccb099803cae6a019cac3eaf2cac2eddbcabd39b3cabb86a9ca4b1c80ca0e29ffc9fddb4fc9f99698c9f4ae78c9ee7b2ec9ecc21fc9c359b5c9bdabcac9a3b4fac99f0594c996b3b6c98dd445c96f57afc95c2910c941834dc937b716c934441dc9331585c90a98fcc904d60fc8fa8ac4c8c1bbacc8b1cc46c8a7967dc89b91e3c8924c88c88fa312c885719dc86c0ca2c85e0905c82cddd4c8205f4fc7fe034ec7fb6ba2c7d9cf9cc7d402f1c7d22c68c7b65101c7b46166c7ac8334c7914283c75da4c0c73369bbc730d938
  | 7, 49 => 0xcfcc1781cfb854c2cfaaeb5dcf989a2ecf84fccdcf7d9acacf60d9dccf2c74c4cf25c9ebcf1f3ed4cf102a8ccf0dfd72cf010deccf000eafcefdaf14cef6002fceddfab4cedb421eced0acf4cecedcb5ceb06fbbce96c38ece822931ce6a884ece5c094bce40adbdce3dbbbece1f1d8dce1ee8e6cdfa4a85cde52a59cde202f0cdda9258cdd6b28fcdd3764dcdd2d617cdcd35ebcda6e723cd9e28f2cd97e459cd6ae6ebcd5eabeecd4f96bbcd3bc669ccf052c5ccca3424ccbe85adccba3bdccc9fe01acc9b4d7fcc8aecc0cc6e82bfcc6d1337cc639849cc4ce26fcc396419cc32689bcc260ed1cc1d4d7bcc1a159bcc147145cc0fb7b2cbedcfe9cbb9f257
  | 7, 50 => 0xd4424857d438da3ed41d6596d40d78c1d4077324d3dd3852d3d2caa2d3b6fe4ed3a84f1fd3a13996d3958842d33b7be2d32d9d03d31c94afd3152e0bd2fa81f2d2d16c5ed2cc6b2ad2c6073ad2b422bed2a62dd6d2a065eed29df2f9d295064fd29482abd28d9f00d2849381d282c284d277a55ad27142f3d26e2c13d26b44f3d260d13fd25e91a6d2440c1fd2370a95d231461dd21f33e1d1efb8f3d1c001f7d18b6727d1816a5dd17bf5cfd178bf73d173caa4d1145570d10d254ad0e64a54d0c5752fd0c08da1d0bd03c8d0afe803d0ad1508d0a6a70fd0858a5cd07aaddad06e9653d0418164d0381ec4d0347204d028b587d010ef66cfdbde9ecfccadac
  | 7, 51 => 0xd85aabdfd84ec3c0d84ccd00d845f1ead838eecfd832781cd8198d9fd80862e0d803eed7d7e2f6add7dd3f1fd7984276d7970f9bd786c099d7799b21d76d9a26d7440674d7322c12d7272a2ed7168563d711d6b3d70a1d9bd701e0ccd6f3fc90d6f04683d6ea9846d6d35949d6b7f5e6d6b25132d6af2d85d6adc8bdd6acef47d68cba18d68b73c0d67aeb44d65e76fed6165ffad613fb65d6073c10d5e44738d5d7037dd5ce88c2d5cc9499d5bfd6fdd5b16e61d5a0d46dd58884a1d57db6c6d568b144d5583fe0d53d3f77d520c64ed50a8d0fd4a6dde8d4938e6ad47b248cd47790a3d46d133fd46c70aad4674c45d459f8ffd449ac7fd445852fd4430beb
  | 7, 52 => 0xdd040b83dcbf3510dcbe56d5dca8607fdc9f55a6dc891c35dc7f26aadc530e5fdc35b29bdc2c6374dbf42843dbd11a6cdbbd8db7dbb099e3db9b701bdb95112edb93cc5bdb8afdaddb84b914db83fe16db6f1befdb6940c7db5cb9b6db4f7d39db4f33a9db3a67f6db33563adb317bc8db23cb92db0ef07cdb041fb0dafb4fdbdae9e1fadae951bddac0e1e9daa10b17da82fa9fda650bedda60bae0da5018b2da4ab022da1e6317da1cea69d9eccea3d9c2325fd9b71400d9a72e9ad9891486d9680625d9612da7d9597615d931e8a7d9288e6bd8fa85f9d8dd8449d8cf7726d8c89669d8c348e9d8b0bc51d88d7dfad87f9952d865f783d86386c7d85d0165
  | 7, 53 => 0xe0d18bdae0bfe9fbe0ba14e3e0b9173ae09c6b8ce0932adae0930e9de07b344ee07590cae0626e26e05cd451e04e0661e044180fe041dc16dffa78b3dfe045a4dfd9a991dfd44c62dfcf6011dfc3ff5bdfbe5f1cdfafa89bdf9f56b3df9cb02edf7206c2df397890df33ac1cdf204264dee29a6adee02152dede789bdec9dac1dec1b6bddeb3b729de91474cde90f3a7de7f46b1de74f913de5e1fafde4eb049de41358fde385deade312a05de23d5bfde1fa90dde0e2346de0187fcde01046cde001dcaddf8e307ddd7a141ddd55853ddbf0999ddb81569ddb7dd18ddaa279ddd9eb6bddd9de376dd864c18dd5f40b6dd5eacb4dd4db3aadd420304dd10e9e9
  | 7, 54 => 0xe55c4d4fe55550d5e54af070e501ca94e4f3f667e4ebedc6e4e88dfde4de93f4e4d154f8e4d08bc8e4aa967ae491a641e4842702e45a7bffe451171fe43a6889e43892b1e436037de4279e13e420a62fe4088f04e3ef42d0e3dac42fe3cc7821e3c6ad28e3a5ddcee3840ba4e38241c1e34effc2e33cbb01e3212e0be31a7a5ae315947fe30e0cd1e2ff2848e2f6af66e2ee6b60e2e47feae2d81aade2aab60ae298b8f8e28cec1ae28853e8e280ec37e267227de25b26f3e230c8c7e22b4d5de21681bae1fe325ee1ee1201e1ccafbce1b6be3ee1a5ffcbe1808a81e1760161e159e427e152e27ee1489438e1283faae1151f08e0f77e7be0efeadae0e3b973
  | 7, 55 => 0xe9bbe516e9b18936e9ab449de97bba2fe96ff558e9674be0e9488dbae93d2869e93a90d6e926a1dae9145f57e90ba51fe8f0997ae8e680b2e8ac2f7ae86e0dd1e86c8ff0e8674cf3e8623c33e8529c71e849f352e82d725ee80aa186e8047120e8027d18e7f96942e7e9c17be7e6faa8e7c700b7e7b0d071e786527ae78349bee775de2ae7677190e75d0324e75069d0e73f702ce73672d5e71855a4e6debce7e6d0b57ee695e825e69515eae6577fd9e6547106e65393cae648521fe6364adde63575f3e6226647e6220d7fe62182ece61291b4e6118099e5eea4cee5e351dce5dbe277e5d45f7de5cbe3a1e5b7261de5b44ac5e5b2ddf1e5830406e56291e8
  | 7, 56 => 0xedb06ad3ed7d44f8ed5c23caed56b179ed243597ed215bcfed143cc0ecee993feccef605eccb4656ecc10942ecbde3deecbba0bdecb4322becb00c65eca5df3cec90ead9ec8449e5ec6b46deec677269ec56a60cec357fdcec2b22aaec297df4ec17d5dfec06b14dec00923bebf03b1eebd7fcb0ebca1dd1ebc28ee5ebb0b335eba5c6a6eb85b3b1eb813fa8eb7efbd0eb7dc701eb6724bbeb5ee70eeb57e6efeb4ee785eb182985eafba6c3eaf5c476eae366f4ead62371eac92227eabec0cdeab0d069ea81aee3ea769aafea6cc730ea63c2d5ea5b7527ea58eba1ea472a57ea398d01ea37e44aea378291e9f83c15e9f18597e9d711dae9cfba14e9cf7cc3
  | 7, 57 => 0xf2903170f2854adff27c6d93f2572628f249a559f20f2a2ef20d4857f1ed8e22f1e2cc0df1d45c2af1d1b3b6f1cfcdb1f1c9ec54f1a91aa5f19e9751f1820790f1591fd0f153019ff1510a14f146644df13c5a6af12c673ef0c52c6af0b082cdf0a96dc2f0577b70f0556ec8f052953bf03d9387f02a6079f0297054f029213cf01ca677f0187b65f0158209f0010e1beffdcf4ceff44d67eff3c368efeb934aefb37741efaf60deef5b4d9fef321432ef2e15f7ef2741ecef04ed08eee47c56eec40f0ceeb4af79eea98865ee9ef80aee8dd083ee884f13ee65afa3ee4f0bb0ee4998aeee20b3eaee1e2c58ee1ad78cee02495bedfb3d90edf06ad2edb44362
  | 7, 58 => 0xf683528bf681b3f2f6535463f650f9aaf639d07af6281cb5f6260c95f622c21ff61da697f5facc8df5f55e8df5e5463cf5d2c480f5c486c0f5c3fe68f5c1f3eaf5ab4c3ff595af1af59108abf58f108cf58d3b0df58b144bf5855b21f582e6acf58182cff57a4822f568a6a7f52ab2dbf5277aadf51c5a82f512f24df4fad81af4f9312af4dff160f4d74db7f4c89bddf4b352cff4a925a6f4a631d0f49f240af49b46c7f4973bc4f4594256f44d45f4f437cf40f41361cef3b27adff389ecdef377c984f3716462f3487822f341502cf334359ff33384e5f31ff462f31ba3c8f2f60a51f2f3ae00f2d492adf2d35972f2b97b7df2b20efff2a62c7df2976373
  | 7, 59 => 0xfad9fd75fab495f5faae1c57faa1c779fa909a7ffa7d76fdfa728806fa6ba27bfa510104fa209713fa101145fa0234daf9f2f97cf9f024c4f9efe375f9daeab0f9d9be86f9d3a84ef9b835b8f9b39baef9afb2a4f9a7b435f996d7d9f9824cb5f96feb04f9414bd9f92406b2f908e400f8ff31bdf8f03dcbf8ed2165f8eb2a3df8e992e3f8d5ce41f8bf6874f8a43307f87cadc2f86c0c02f85b44fef84bd9ccf82f3da8f808cdccf80299a1f7f914b1f7efd299f7e041b5f7db9c7ff7d9ceb5f79aba4bf7963571f77446d5f76beb4ef74c3499f743fdf9f74120e2f7396181f737c7bbf73028dcf71746d7f6d3c780f6af2fc8f6adfee5f69357a9f68b5da2
  | 7, 60 => 0xffc6e326ff9fd7dbff98826cff91be5cff77da54ff55b127ff4c58d9ff3e3073ff231777ff04b4d7fecffd16febe0ea5feb8db38feaa7cc3fe89ee6dfe88ed5bfe84086cfe811e1cfe78c91efe3b2b67fe2b8d04fe133845fdbf008bfdb4d362fd904c97fd8e693afd6ded4dfd634e2cfd4ce9b4fd40c7e7fd1e6eeafd16c02afd0a6dbffcfeb677fcfcf1aefcf048affcbce5a3fcaa882bfca60f23fc86bf18fc82018efc78f6f8fc5d5b9cfc50f767fc4a1fedfc1ff410fc19af77fc0c146cfbf187ccfbefb591fbe50f25fbe1c5f5fb89f1edfb7005dbfb6f260ffb4036c7fb19fc8afb195303fb192d73fb12ce0dfb07d043fb03a34bfaf30073faec6079
  | 7, 61 => 0xfff37a59ffde5bbbffd9f33bffd3f4e3ffcf0a7c
  | 8, 0 => 0x102d8cd30fc22fb60f8898390f79f41c0f3badb20efa46790edd17080e57c7a70dfb96ef0df078900db675560d9cbe430d9a92370d61f2fb0d4d98860cea20e10cc7aa850cb3009d0c167f100bd753a90bb2ffb10b989d440ae892150ab7b9ae0ab0afbb0aa9dacf0a71f9560a172c490878675807d82e3c07bd347d07af559e0754ea1506ecbabd06c7654b06b07a0306556796065223ce064612c705ad2f3405a3eb0a059e8b1703f1b95203e36454036df1500360127103476202033a727c02e9d44b02d5abde0296f5790291d00a024a740d023f103c023c952e0233af1501a603fb0198251c0188fb4b0129b75500f5a3d20086a50c0064991500273479
  | 8, 1 => 0x1e08e1531d989e101d73f5661d29fe0a1d094b741c53b96d1c1ffead1bea35011be841c11bde45011b78d4bc1b70b1901b61a0cd1b52f3321b325a461b2d157f1a90e4691a45ab1d1a4058c31a2bfa9c1a0ece701a0dc40d19f08aad19e360491979f4171922d7aa1900f42918e3fb0a183e8305181aa94117d7cb9517d07b00174ef90f16b50ee91606144c15ff8a4715f022ce1581f8c81561a43a1528ba3c141a4f1c1415063f14121a0c13b5da6d136d10ac135211a2131bfefa1317dd2b130748e512b8ab4112b8884a12ae5da3129997eb12798028124e26351232479711ed84b711eb7ccf11d748061187183a11761aa81134c93410d1aa9610c280c5
  | 8, 2 => 0x2a5175e429e942c4292df8a1291abe562889888f2882e2b2284db2db2838c79a2775450f2774c4602752ae752727707326e36c2426d2458e26d0c80326aa53c326a4b5bf264ea121262d41fb261c309d25d7fbe125bece64259eb530258a6ea4255ffecb2509c4b824cb7b2924a7e76c2485a934246554a62429651523fe6fae23afce9223a7fde6233e51982310763b23038dd422daf26b22c7351322c1b3a3225c733222543c1c223682592219ec0a21e9d24d21a5f96821a1d2672179389d20e970f520df43cc2081cc612064873a204aaf2d2046aaad203cd04e2014c6441fb72b911f608b651f3d31db1ebb13731eb3facb1e8eec381e739d441e3d0e22
  | 8, 3 => 0x3a305add39fad635396f572d3950034038ad846e3899ed18387c221637dd7e8037a1ed1c378f31e8375fd1e83732d33a3724f45b36e4026d36b6da9236ad51603678c0eb363c57f4361b1af435d89aaa359aee6d3594c0ac358e7c13355e29ce3518dab134746a9f34744a7f342cdee933d93c6b339be830330961a63294bf40326a06213264f194317141fd315024ba31381b073129ad3f30ccd1eb3055c0a62fc976f62fa1c82a2f1362052eedfa852ee51d392edbd6b52ea0b9112e9e70832e9c408b2daad2e42d90db782d770a592d6df75a2cf085992ca821632c9946a22bdd94e82bcf9a012b81626d2b698d6c2b0f56702a7c85282a6bdfc02a5e00e1
  | 8, 4 => 0x48f889f848f0bd7d48ebd2aa484e6acf475141bb472e33c146e1bded4696c818465e79d54609964845f6b58445c07cca457c5ed144d9dfff43cee64d43b425714365b3a943555fb0433f660a432891ef4309ffd842b779a342815d8a425327d74223bdb94215deda41d9fb7841d622d341a8390641a4b5d6413ca69640db2d8b40455b7a4025ca0a3f8b9abe3f49363a3ee6de3d3e9c5ebb3e5fa5093e1c8eb63dff89d03df1aaf13dc32c533d8620523d6d0b963d0124c93cedcf813cd7d7c23c9dc2fe3c8fe41f3c52b0633c3d49423c39fd5e3bf3e2703bd0b7833bc2d8a43b5624293b23954e3afd7b253acd3e823a8b9b213a8b1a653a861c993a67daad
  | 8, 5 => 0x53169294530ec13f52f2fea452e996fb52de426a52acbe7d52943af5528ca242523dc211520a3fab51efbb6051e81d5151bf3f2b51ab7a2351a4e007516924ff514f645451099cc651007c3a50a706e84fb2394c4f9b055d4f943bc44f717d1d4f624ff44f490be64ed5e3f64ec7de7a4ec05ebd4e9d19034e79bd534e7327324e1db72a4e0e9fc94e00c0ea4de27c5e4dd111674d2b306b4d1acf0f4d17706a4d0476064cfd734b4cd8ba054ca60af44c4c79c44c173de94c1326ad4bff26be4bf147df4bc969994bb8974e4bb13b214b7591cb4b62f61f4b40518f4afc5e1e4ac0774d4a6707154a5928364a3f78dc499cfa0a499b08ca49148db048fa38cc
  | 8, 6 => 0x63353df46292bf226284e0436240ab8761f427ee6129ea2960c016456001a2b65f5d13a95f2a63495eebace45edafec85ec6f1c75ec2fe405ebcebc25e90082e5e1657ce5e06e6065debf6475d9647d45d93d62e5d7bf2db5d6275f45d3a46645d23bf8f5d1e66bc5ca9ea895c0095e65bff541c5bdfea355b2acd595b0171135af03eb05a73054d5a7078f85a437adf59f223e559e9c31b59e5330159d66aa05992adb0596bf2065923c1c65905159658a5f17758905d13581fb8f65806ebe257c3519856fffaeb56e9ce2f56dbe56f56abec62568ff7f1567ee6cd56240dff55bb43f755ab6c46558b8750552722ed54ed1c7553b7a8b55342fdb7531915d1
  | 8, 7 => 0x73227b8e72e03d9b72b28339727daf3d72739f54721cd83371be65bd710f96de70cdf07470c4152b70946692706753917005f1236fa6c90d6f6c29a26f69601f6f3b46226ebe77696eba99336e9f1e276e38e6f66e1ad9ba6ddedbb86db8095f6d2657c06ce170276bed6d236bcf90f36b89f08a6b7c11ab6b6909ce6b58c0516b46b4d16b1be3666aa2ab606a7ff6686a5eea176a510b386a4fc62d6a4f22086a2a46cf6a0139de69f5d2f969c031bf69b2eaed692e70ee68ff5c7d68b561d0688d1b55683fb3fc67f1c0d367044c4c668c47706659a12a6635754264ffcc4e64e30e6464cf00c5645092fc6449b75d640159026379a676633af01163363511
  | 8, 8 => 0x81b633a5806266ad8029ed027fe35f827fc0036d7fbd20fa7f97da8d7f27d8097f1797dc7ecd8d627ebbf6017e8559377dfd47397dd5c4a57db1e1917db173387d776c2f7d356db97d33ff317d303bbe7cd372a07c439fcf7c0721267bc86ac17ae97d0f7ac854af7ab597257ab2c9087a2bfc5d79e15a2879c9043d79a4d76c798a90b27952d274794717d67946d3e3791d9b41791304537900675a78f04d3478493a7f77d135d07770373f7733bc5376fcab1e76f0de3376f0916b76eecc3f76ec02b076db0b2e76bdf4b976b015da766385db764692e675a74bbc7540089874f2245d749b9886745a681c73f60c3a73a4532b73a1eeb77341d2fd7333c42e
  | 8, 9 => 0x8e35cdb08e27eed18e2374cd8e21c9a38e0d834f8dce939b8dbfa66d8d92f6958d7f04bb8d6bb4b28d5eaaf98d1e3ac28ce77a638c8386ea8c1a6ee88bc68b508bbc73f08b8fda438b44c8168b3e939c8b308e208aef68758a8bfac78a4b2c048a18c2888a0d10dd89beef4c897643b68968a0cb89605ac288edfe0d886bb2a587ec230287ca80ca877c8a9f877910e2876b32038708035286bb6894868cb424867726a18651842c8635a6fc862851b98562e87285520fcd85210b03851cbe16850f030e84e9742a8492c7cd83f048fb83c5bc52838341f483833bd7834a6d9383233d8083223ce8830766bf82d3eb99828511a48276397282739f208241b059
  | 8, 10 => 0x99ed5e8799bbfbc99985b807996c23f4992c679098d839699882e2ec98553ede984899db981b7e9297a5128c974e731797251c989721f5ed9713ecb196e3fc3596ac2a859690ba6e9680ac86967182b5965531e6963c456d9603a49895fe78aa955a08989502be169497281e94331b659409b1f093f42b8d9396353d93527dd59351acbb934043b892ef453392b08ece92a6c201929a9c84928df768928cbda5927d83849272b1cc926d751e9262028d925c0be492278ab591b98d12917fb21d91426eab913b5e9f91015b8b9074f28c906d26119037c66b9011f582900c69668fe9ad8f8f7fd14d8f78512d8f6680978f46f2108ebf00228eb06ba68e494135
  | 8, 11 => 0xab681b8eaabfa2cbaa950ad3aa75a9a3aa3f12b1aa2867c5aa21bb6da9cb11c2a98e4816a98c5b5da95dfcd0a94c6287a909e4c1a8e78fc4a8d9852aa8d69abba80d4bfda8098f40a77ce252a71939e5a70b5b06a6395456a62fa927a5e4c2a9a5cabbeaa5103ec2a4dede88a36baaf7a35f8a0fa309310ca302d5f5a2f4f716a1c6431fa16c4690a141bf77a0c045e2a0b26703a07b3991a02ef21ba00d2aa29ffd08839f9262399eab30d29e6bbe4b9e14ab229de9f1209da1794d9d61744b9d42bc1d9d3508f49d2006f69ce015509c48de239c36144f9c1021289bfcd7929bfb21989b71391a9b56a6c89b1dd7b09ab47d5a9ab0be7a9a81c9ca9a36658d
  | 8, 12 => 0xbcb2dff7bc545819bc18011abc008a33bab08b31baa8a17cba9e7ab4ba708858ba477786ba45dd7fba2399e2ba1f06b4b9782853b959c3c0b85c2f59b837fe7bb7a3f583b6edc245b69fded2b67d321ab67cc233b65f3e8fb644e080b59a84ddb559ed2fb4e46fecb3feb3cab354b256b315333eb2f03ccbb2dc7687b272f2abb2572353b2313513b2306866b22e7c90b20ffb62b18cc501b12375bdb0f51e5bb0ed6350b0ec7e1fb07bc511b0480e0db01ae1b0b00d02d1afebec7daf01b67aaef43dc2aee65ee3aebd223cae8d3699ae5c9576adab993dada32de2ad6e1b08ad6b0c80ad1a90a7acac34b6ac3ab49dac296414ac23afedabe5308aab94b348
  | 8, 13 => 0xca5eb5a5ca35eab9c9e24337c9d88a90c9d46458c9c8daa4c9a019fdc8e779a6c8df6e8fc876c3bec7ad77bcc7a9b843c7a3ca76c7554d2ec7466283c707ac1ec6f762cbc6ea46f2c6b603d4c689fa79c61b5c10c5e58a67c5d3e588c5c226a0c59d6c30c577bfccc5690328c52f7576c4eae2e7c4d4624bc4ac2c82c483e9fec398766ec37f968dc34f33b5c31b6fd9c30bd3fac278c27bc23de552c21dcfbbc1c5a5bec16463c6c150c440c110cb7dc1043454c07ccfeebf46884bbf4172fabf01fb40bef5700abef1afedbee065e9beb2f988be4f311bbe3418b4be2639d5be1fe45dbe107ab6bde1cfb5bddd5bacbd3f82f8bd2744b8bcf5d0c6bcc8e334
  | 8, 14 => 0xd9b9b7a8d9ab6bc3d988b69cd96359b3d958a3e4d90de9d2d8f62b1fd8dd76c6d89de169d8653959d86400d8d863d13ed7d8277ed7c2c847d7c0c947d7661623d6fe6644d69e993fd6890d25d64007d5d62ad27fd5d7c256d5d13c99d58853add56748abd4fb6d4fd4e47617d43f7d82d3fa20bfd3b34341d3a21f4ed38eac86d355d4ffd2da325bd27a66b2d1d3f658d1b38e6dd17f337bd1786b89d0e5095fd0dd3a20d0ab600ed0a7e5c1d051c79bd0317033cfe713d2cfca0951cf9551ebcf84bc20cf6e15b1ceecb93fceeb1ad8cecb96dfce6b8b90ce412b29cdfcbe79cd5fbf4fcc0fb7b2cc0d7bc5cc0b8b0bcbfcbae9cb26fa2bcb191b4ccae6d7d7
  | 8, 15 => 0xe812cbdfe7a75556e795c008e73c37a0e7283c3de7199440e606f433e5d4dd4ce5c6ac76e5b5122de575a6eae5179d48e49194eae48a3599e4763a0be4625a30e45c7de4e4402e8ee3ed24d8e33582dbe32cc12de2f7dbbfe2f6cc76e2e94854e2e453e9e1fe325ee1e7aed7e1c2a466e1b94d76e0f3695fe0d9cf49e0d27efae088d44de07b344ee044fe41dfdba1afdfb32b5bdf91a28ddf7fbf91df71e0b2df6d0221df41afa0dec9aaa0dec49712de7f8515de1b0bb2de0efbc2ddfd151addd7f9c9dd547ea2dd1bb31cdd0995b1dc7f26aadc240579dbeeb34ddb6f1befda8fa153da7890dfda52a0c6da26b2c9da0af02ed9ed2281d9eccea3d9e7a089
  | 8, 16 => 0xf637ead7f62c0f9af5a8ee32f5596f20f5210d0ef50771aef39bac49f34c8d5af32a1730f30eb1d1f2e571d9f27c6d93f22186e7f20a7ebff1c1f496f171c893f15afe71f14d1f92f11d8484f0f10dbef0c5c7cbf0c2900ff05fc8f2f05def26efeaeca8efdfd1c7efdef6d4ef7de2e4ef4adc1aef0e3eb4eef3064deeab662cee6bbfe2ee22ff53ee1e2c58ee185818edf5513bede8c63eede64ad6ed74eae1ed5ae6a4ed5612f6ecfe0775eca193e2ec848404ebc28ee5ebb77889eb7a065aeb3fcd10eaf7dac4eabec0cdea9e47f9ea782c38ea72c195ea555bf2ea39f55dea04555ae9d3bc26e9b38944e9599105e8f19d4fe8b54ab1e86f0f45e862cb83
  | 8, 17 => 0xffcceadcffabe638ffa13466ff5a28feff3df527ff3992a2fefb8721fef2bd64fed37441fe809189fe12eeb4fdf560cffd875a02fd797b23fceb370cfce2758bfcb0a9dbfc7cb7dbfbefb591fbe5e7c4fb7259a6fb113ac2fabc44b5faa130d0fa6ea56dfa4dc81bf9d3a84ef9824cb5f9092d95f9091127f8b72109f80ff336f7fbcecdf7e68aa8f7c476a1f7c42f43f772bfb1f76d67adf762f14af734b506f6e94291f6657479f646c3bf
  | 9, 0 => 0xf33b5fd0b6be7634a6563cc3a1f16def8ab84b5d5fbac6fd5e22a75455df5df85059633d4f8c57c242b779a31e7359ed1142fa41
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x760162048040000000000061067601610440400000000000000e000000190d2057601610440400000000000000f00000000000100000000006107000000000000f76016314c44007601621484400000000000000e000000000000e00000000021077541a21484400000000090d205000004350c2007541a104404007541a314c44000000000002107000000590d2050000000000000000000008111200000000061070000000000011000000000e1077541a204804000000000006107000000000000e000000000a107654c531100400
  | 5, 1 => 0x6107000000000000f
  | 6, 0 => 0xa10400000000000110001201802300000000190020000000000021040018032500300001940384130000006544c4300000000000000c00000059002000000e10440300001885150030000195211003000000000002104000000000000f00000000000030000000000008000000000000900000000061060000654402300000001044020000180315003000000000002101000000000610100000000061040000000000006001452108030000000000841020000000006106000000000001100000000021040000000000007
  | 6, 1 => 0xa104000000000a101000000000a101000000380a20000000000061010001a520413000000e104403000000000000007000005448420000000000c1101000000000000f00000000021030000000000008000000000a1030000e214843000000000012101000000000a1030000000002101000000000000e00016314c43000000a544023000000000006101000000480a200000000000a107000000000210100000000000110019504884300000000000001100000000c1101000000000000800000000061040000003806200
  | 6, 2 => 0x12101000000010d1050000000000007000000000a10500006521053000000000000012000000000000a000000000001100000000061050000000000009000000000a1040000000000011000000000001100012510813000000000006102000000000e10500000000061070000000012101000000000001100000000000120000000006104000000000210300000000851010000e5108130000180544c43000000000002103000000000000e00000000061070000000000004000000000000900000000841020000000002101
  | 6, 3 => 0x6540c130000000000c1101000000000000700000000061030001210440300000000000000700000304c0200000000001210100000000021030000000006106000000000000e0019403841300000000000000f00000510c1200000000000000700000000c4100000024350c3000000e520413000000000006107000000000000e0000000002102000004004020000006544023000018953006300000000000000a00016029003000000000006103000000000e1030000004806200000000000000f000000000a1010018031500300
  | 6, 4 => 0xe544023000000000006107000000000000e000c531100300000000000e1020000000000007000000000000e000000000610700000000021060001a314c4300000000000610200000000021040000000006101001800480e30000000000000070000000000008000000000000e00000000021050000000002101000162148430000000000121020000000002101000000000a105000000000210100000001001030000000000011000000000a10300000038062000000002802200000000000610200000000021030000000100103
  | 6, 5 => 0xe000000000a1010000e21484300000000000000e000000000000100000000061020014d530063000000e5408130000000038062000000000000003000000000610600000000000120000e0280630000002524c0300000000000000f0001a51081300000004350c200000000000a104000000480a2000000000006107000000000610200000515002040001601900300000000000000700180059003000001210440300000000000610400000000000110000000002105000000008510100000000000110000000006105
  | 6, 6 => 0x210200006540c130000006324c83000000654041300000000000a10100000000000110001252041300000000004010000000000000110000000000000000024350c300000000000610600000000021030000000006107000000000e1020000000006107000000001210200000000000040000e5204130000000000021070000a01900300000000000a101000000000000e000000000210500000000000110000000002101000000001210400000000021060000000000011000002048020000000018022000018d54040300
  | 6, 7 => 0x18021484300000000010d105000000000e103001512148430000000000000110000000006107000000000a106000000008510100000000061070000e54402300001952110030000000000021050018c504843000000000002101001885150030000002214843000000000100103000000000a10100194038813000000a54484300000000000a1040000000012102000000000a101000000000610600195028c03000000000000011000000000210600000000000020018d54080300000000000a106000000010d105000000000a106
  | 6, 8 => 0x50000000006101000000000e10200000000121010000010440200000000000000f000004350c200000000000210600000000021010000000006106000000000610200000000851010000000084102000000000000f000000000001200012028063000014d5310030000000000061070001621484300000000000a101000000000000f000000000a1010019050406300000000000000800002524c0300000000000000e00188534413000000e009003000000242508300001515400630000000000000020001601900300
  | 6, 9 => 0xd0000000006104000000000000e000000000a1030019403881300000000000a10300000000000110000e5440230000016104403000000053081200000000000001000002314c4300000000000a1010000000000003000000000a1040000021484200000000000000f00000000021020000e5210530000000000061020001252041300000000000e103000000008510100002520413000001a54484300000000000210500000000021010000a304c03000000000000011000000000000e0000654484300000000000a105
  | 6, 10 => 0x2103000000000000e00006304c0300000000000000e00000001001030000000006105000000000a1010000000000010000000000a10500000000021010000000006101000000000000a0000000000011001885150030000000000021050018021484300000000000210600000000021020000051081200000000000a103000000000000f0014521080300000000000610300000524c02000001203802300000000000000f00000000021020000000006104000000390020000000425082000000000012101000000000e105
  | 6, 11 => 0x61030000000000008000000000a1050000000000012000000000001100002214843000000000000011000000000a10300000000000000000000000010000025304130000000000061030018505881300000000000000f0000000002106000000000000f00000000c11010000620480300000000000a106000000000a10100000000000080000000084102000000000000e0000a018023000000000000008000000000610100180544843000000000006103000000000a101000000000210100000000021050000000012101
  | 6, 12 => 0xa101000000000000e000000480e200000000000000a000000000e1060000000000008000000000a106000000000000f000000000a104000000000000900000000061030000000002103000000000a103000000000000200000000000090000000000008000000000a103000000000e10200000000000080000000006103000000000000700000000000120000000000007000000000000600000000000080000000000010000000000a10700000314c420000000000c1101000000000210700151214843000000040500200
  | 6, 13 => 0xa1070000002806200000000010010300000000061030000000006101000000000000800000000000030000e5404130000000000061030018841500300000000000001000000000061060000620480300000000000610100000000021010000000002101000064350c300000000000a104000000000000e000000000000a0001a54402300000000000a101000000000610100149520063000018d520403000000000084102000000000e105000000000210200000000c1101000000000610200000000021060000000085101
  | 6, 14 => 0x210500000520412000000000006106000000000a10100000000061030000000000011000000000a10400000000121010000a1044030000000000061030000000006103000000000000e000000000610100000000061060018054484300000161044030000000000061010000000002107000000000e102000000008510100000000021010000000000012000000000000f000000000610500000000021010000054081200000000000000f000000000000e00000000000120000000084102000000000000f00000000c1101
  | 6, 15 => 0x3802200001802148430000000000061070000050012200000000000610700016104403000000000002104000000000a101000000010d105000000000000a000000000e102000000000000f0019531100300000000000000e00006524c030000000000000030000000002101000000000a1040000000000007000000000a10700000000841020000000000010000000000e102000000010d10500000000021020001603900300000000000001000000000121010000000000005000000000210100000000061040000000012101
  | 6, 16 => 0x64350c300000000000210300000000061030000000002101000000000a10700180544c9300000000000610300000000c1101000000000a1070000054402200000000000a10700000000061070000e029003000018d52040300000000000a10100000000061040000000000011000000000210400149520063000000000002101000000000a10100000000021060000252105300001905040630000000000000070000000006104000000000000a000000000e1050000000000011000000010d1050000a1044030000188058c0300
  | 6, 17 => 0xa000000000000a00000000000050000000006104000000000610200000000c11010000000000011000000000e107000000000a107000000000000a000000000000e000000480e200000000000000e0000053041200000000000000700000000c11010000000000010000000000000e0000000006104000000000001200000000c11010000000100103000000000000b00000009002000000e540c130000002544c43000000e54041300001885140e3000000000006101000000000610700000000121010000000000009
  | 6, 18 => 0x120380a300000000010d10500185540c03000000000000011001800480a3000019531100300000000000001200006524c03000000e0190030000000000000050000642508300000000000000e00188515003000000000012101000000000610600000000021010000000012104000000280620000000000021010001603900300000000000000a000000000000100000000000120000a314c4300000000000a101000000000000800000000021010000000006105000000000a107000000000610300006530813000000000000008
  | 6, 19 => 0xf000000000610700000000021040000000002103000000000610500000000000080019521100300000000000e1050000000006104000000000610600000000061070000000000003000c1400c03000000000000002000000000210100000048022000000000000007000000000610700000544c420000000000000070000a544023000000252105300000000000a1060000000006104000000000a10100000000061030000000000007000000000a1030000000000011000000000a103000000000000e0000000002101
  | 6, 20 => 0x610700184534813000000000002107000000000000f000000000000f000000000a101000000000001000000000021020000000100103000000000001100002540c13000000000105104000000000210300002540413000000640500300000000000000a0000000002106000000000000b000000000e10000000000061060000000000005000000000610200000000021010000a53041300000000000e10200000000021010000000000011001940188130000000000061010000000000012000000000000f00000000c1101
  | 6, 21 => 0x6103000000000a101000000000000f001800480a3000000000006101000000000a103000005210520000016009003000000000012101000000000e105000000000000f0000000000010000000000001100000001001030000000006105000065440230000000000061060018d05841300000000000a1030000000006102000000000210700000000061030001203806300000000000610600000000061020000241504300000000008510100000000021020014150006300000004350c20000000000021020018004806300
  | 6, 22 => 0x210700006520413000000a009003000001a521053000000000000008000000000610100000000021060000000000011000000000a1060000000002103000000000210500000000021010000a54402300000000000000b0000000006101000000000001100000000000080000000002102000000000610600006540813000000054402200000000000000200189530063000000e204803000001620480300000000000000f0000e028023000000000100103000000000000400000000061020000000006104000000000000a
  | 6, 23 => 0x21010000e2048030000000000000070000e018023000001620480300000000000000f00000000000110000000000007000000000a101000c951081300000000010c1000018004806300000000000e102000000000e1020000000002106000000000000e00000000061020000000012100000000000210100000000c1101000000000000800002324c83000000041504200000000000a105000000000a1010000a53041300000000000000f00000000061030000000006102000000000001000000000000090000000000010
  | 6, 24 => 0xa544c430000000000021010000000100103000000000210100000001001040000000002105000000000a1030004140040300000000000000800006009003000000000006103000000000a1060000a544023000000000084102000000000000800016009003000000000000012000000000a101000000000a106000000000000f00000000061010000654402300000000001210100000000021070000000002101000000380a2000000000000002000000000000a0000000012101001885150030000000001001030000000000011
  | 6, 25 => 0x2101000000000000f000000000000f0000000000006000000000000f00000540c12000000e524c030000000324c8200000000000a1070000054041200000000000000f000000000a1010000000006101001854208430000000000061020000000000012000000010d105000000000000a00000000000110000000002106000000000000f000000000210600000000000120000000006105001854208430000012028023000000000000008000000000a1010000002900200000000000610100006530413000000000100103
  | 6, 26 => 0x18d0588130000000038062000000000006107000000000000e00145511003000000000000011000000000e103000000000000e000000000610400180544c53000000000006101000000000000a0000e5108130000180544c43000000254484300
  | 7, 0 => 0x12101000000000a10100000000000060000002841200000000000000e00000029002000000000084102000000000e10200000000000040000000000002000000000000200000000000030000000000006000000088420000000038022000000002802200000000000000400000009092000000000000007000000000000200000018c920000000505042000000004841200000000000000a0000000000004000005408120000000000000020000000000011000000000000400000000121010000000006101000004350c200
  | 7, 1 => 0x70000000000001000000180220000000000061020000000000008000005250020000000000000070000000000004000005110120000000000000090000000000011000000000210000000000000040000000000008000000000000100000000000030000053105200000000000000700000304c0200000000000000900000000000050000000006107000000000a10000000000000120000002900200000000000210100000000000010000000000002000000010c100000004150020000000000000120000053100200
  | 7, 2 => 0x54041200000000000610500000000021030000003802200000005440220000000000000010000000000003000000000a10300000000c1101000005010d2000000032484200000000000e100000000190420000000000000030000000000001000000000000e0000000840200000000000210100000544c420000000000811000000054484200000000000610700000000841020000000006101000000000e1020000000000008000000000000200000000000020000000000006000000000000800000000000050000002802200
  | 7, 3 => 0x610600000540c1200000000000a1010000052041200000000000000200000000061030000000000003000000380a200000000000000300000324c82000000000000012000000000000200000028842000000000000004000000000210500000000000010000054041200000000000a101000000000210100000059002000000000002105000000000000300000540c120000000415002000000052406200000000000000600000324c8200000000000000f000000000000a000000000000800000000021040000004802200
  | 7, 4 => 0x6000000000000700000009002000000000006103000000000a10000000415042000000000006106000000000e1020000000000006000000000000100000000021030000000000005000000000000600000530412000000000000002000000380a200000000000610200000000000040000000002100000000000000a00000000000060000000000007000000000000f00000000000070000000000003000000000a1030000000006106000000000a1050000000000007000000290020000000000000040000000012103
  | 7, 5 => 0x100000324c820000000540412000000000000004000000000610600000038062000000000000001000000000a1010000000002104000000000000e00000000000020000000006104000000000a1030000000006100000000000000a00000104402000000000000005000000000000600000000000110000054402200000000000000100000534022000000000000003000000190c2000000000000001000000000000900000018022000000051500200000000000a103000000000000f000000000000a
  | 7, 6 => 0x3000000000000300000000061060000000012100000000000210000000019092000000000000006000000000000800000000000030000000006104000000000210400000038c12000000000000006000000000e1050000000006102000000380a200000000480620000000530412000000000000005000005200220000000058c82000000000000003000000180220000000018c820000000028c82000000000012104000000000610200000520c520000000540c12000000003806200000000000000f0000004841200
  | 7, 7 => 0x21010000021484200000000000000f000005001220000000000c4100000000000000600000000000050000051500200000000000001000000000000120000000006105000000000a1010000000000007000000000210300000000000050000000000001000000000a104000005340a20000000000021020000000000000000000000210400000000000040000000000006000000090020000000000021000000000000005000000000000900000511092000000000000002000000480e2000000000000001000000000a101
  | 7, 8 => 0x3000005440220000000000061010000000000001000000380620000000058c52000000054006200000000000000e00000000021050000000000002000000000000500000544842000000000000005000000000a1000000000000006000000000a1000000000006104000000290020000000000121000000003802200000000000000a00000515082000000052402200000000000000e000000000000700000000000010000000000001000005340a2000000000000001000000000000300000000000010000000000000
  | 7, 9 => 0x8000000000a100000000000000f000000000000600000018412000000001900200000000000001000000324c82000000000105104000000000a105000000000210700000018022000000000000006000000480220000000059002000000000000004000005150820000000000000010000000000007000000000a10100000000061010000021484200000000590020000000000000010000000002101000000000a1050000000000007000000000000a000000000000300000000000060000000000007000000000000a
  | 7, 10 => 0x540c12000000000002102000000000000a0000000000002000000001210100000000000050000000000005000000000000600000324c82000000000006100000000000001100000535082000000054041200000000000a1040000000000001000000000a105000000000610000000000000060000001900200000000000e1000000000000002000000000000f000000000a101000000000000600000000021010000000084102000000000e10200000000000010000000000008000000000a101000000000000f0000000000011
  | 7, 11 => 0x5300620000000540c1200000000000000400000000000040000053504200000000000000900000540402000000000002105000000000000300000000000010000000000001000000000210100000204802000000000000001000000000000100000000000060000053440200000000000000400000000021040000000000008000000000000100000018022000000000002105000000000000900000008c4200000000000000000000048022000000000000005000000000e105000000000000e0000000100100000000000e102
  | 7, 12 => 0x38062000000052105200000000001210300000039002000000000000011000000380620000000000000080000000000001000000000000a000000000000600000000000110000000000003000000000000600000001001040000003900200000000000e10000000000021050000042508200000000480a200000000000210200000059002000000000000008000000000000100000000000010000000006102000000000610100000000061010000000002102000000000000e0000000006101000000480a2000000000000008
  | 7, 13 => 0x6000000000e102000005140a20000000038062000000000000008000000000a10200000544c420000000000000070000000000006000000000000700000000000080000000000007000000010010300000500062000000000000001000000000610300000535002000000000000000000000000a105000000001210000000000061050000001900200000005348420000000535002000000000006100000000000000a000000000a102000000000000e000000000000400000524c020000000000000100000000006105
  | 7, 14 => 0x90000000000007000000000210600000544022000000000002102000000000001100000000021030000000000002000000000000500000530412000000000006103000002108020000000038802000000000000004000000000000f000000000000100000000000060000000000005000000000210300000000000080000004802200000000000610000000514802000000000002102000000000a103000000000000e000000000a10300000039002000000000000010000005008520000000510812000000000084102
  | 7, 15 => 0x70000000000001000000000000500000018c820000000544c4200000005010d20000000000000100000040040200000005000a20000000514022000000021484200000000000000f000000000a103000000000610200000504c8200000000000000f00000000000110000054484200000000480a2000000052440200000000000a104000000380a2000000000000003000000000610400000000000020000000000005000000000000300000000000020000000006105000000000000200000000061030000054484200
  | 7, 16 => 0x20000005900200000000000000f000000000a10100000019002000000000000004000000000000a0000001900200000000000210500000000000070000000012101000000000000700000524c020000000038022000000010440200000000000610400000009002000000000000001000000000000a000003248420000000038c92000000000002106000000000000300000000000010000000000006000000480220000000000000070000003881200000000380620000000304c020000000000000050000000000007
  | 7, 17 => 0x530812000000000006105000000000a1030000000000000000000090d200000004008020000000048022000000053508200000000000610700000000000100000000002101000000000000a0000000002102000005200e20000000000121010000000002102000005110d200000000000a1000000000000011000000000610000000028842000000000000011000000380a200000005440620000000000061070000001900200000005448420000000000000030000000006101000000000000100000504062000000000000009
  | 7, 18 => 0x3840200000000000610100000000000050000000006100000000000000f000000000000200000000000070000000000005000000000000f000000000a10400000029002000000000002103000000000001100000000061050000000000006000004350c2000000001908200000000000000200000028c02000000000000011000005204120000000534022000000000006101000000000a103000000388420000000000021070000000012101000000000000100000000021010000000000002000000000000400000510c9200
  | 7, 19 => 0x60000000000001000000000a107000000000000600000530062000000000000005000000000001000000405002000000000000006000000000a1050000000000004000004350c20000000001001030000000000002000000000610500000038c5200000000000a103000004150420000000000000070000000000008000000000000800000000000070000001802200000000480a2000000000006105000000190c20000000058c5200000005340a2000000000002104000001044020000000000000020000053484200
  | 7, 20 => 0x2101000000000000f000000000610000000000021010000000000005000000000a1050000000085101000005150020000000000000070000004806200000000000a102000000000a1030000000000011000000000210000000000021020000000000007000000000e1050000000000004000000000a10100000000000080000000000001000005340a200000000000000800000000000060000000000000000000000000b00000000000010000021484200000005340a20000000038852000000000000000000000000000a
  | 7, 21 => 0xa10200000000c410000000544842000000000006105000000000000100000000061020000000000001000000000001200000000c4100000000001210000000104402000000000000003000000000610200000000000040000000000007000005108120000000048c12000000000002101000000000000a000000000000100000028022000000000000003000000000001100000000000100000000000010000000480620000000000000010000000000007000000000a1000000000000005000000000000e0000000002101
  | 7, 22 => 0x6101000005010520000000544c4200000000008410200000000061050000000006103000000000610100000000000080000000000001000004208420000000039082000000000006103000002110020000000314c4200000000000000300000000000110000000012101000000380a2000000000000010000000000210600000000061020000000000003000000000000e000000000000000000058c52000000005880200000000000a1050000000000008000005040a20000000000000020000000000002000000000a104
  | 7, 23 => 0x80000000000008000000480620000000000061010000031500200000000000000e000000000a102000000000000e000000000000600000000000040000000000001000000480e200000000000000e0000000000004000005000e2000000004802200000000000210500000521052000000000000008000005000e200000004004020000000000000030000000000008000000000610400000000c4100000000000000400000520412000000020480200000000000000800000000000050000000000006000005000e200
  | 7, 24 => 0xe000000000e102000000000000200000000000030000000000009000000001210100000304c020000000000c110100000514c0200000000000000100000000000020000000006101000005108120000000000061050000000000003000000000a101000000000000100000028c4200000000380a20000000000411000000000000008000000000000f00000304c020000000530852000000000000008000000000000f00000000000010000000006101000005040a200000000000000100000000000030000053081200
  | 7, 25 => 0xf0000000000004000000000a10000000000000030000000000001000000290d200000000000000500000000021010000000000000000005140a2000000003884200000000000000700000000000070000052105200000002104020000000540c120000000530062000000000002102000001044020000000028022000000000012101000000090520000000000000060000000000007000000000000000000000021020000054402200000005404120000000028062000000000000000000000000a1000000002802200
  | 7, 26 => 0x6100000000000001200000000000050000000085101000000000000300000000000090000000000005000000000a10200000000000000000000000003000000000a1010000000000005000000000000e0000000002102000000000001200000000000110000000002101000005348420000000039002000000000002105000000000000e000000010010400000028c5200000000000e102000000000a101000005110920000000000000070000000000001000000000a104000000000000700000000000020000000000009
  | 7, 27 => 0x18c02000000004806200000000480620000000544c02000000000000005000000000210100000000061030000000012101000000000000500000028c0200000000000a105000000280620000000000000070000051081200000005200e2000000000000007000000000610300000009052000000000000006000005140e2000000054402200000000000610100000304c02000000000000004000000000000500000000021030000000000001000005140a2000000000000007000000000e10000000000000050000000000001
  | 7, 28 => 0x4806200000000000000a000002048020000000000000050000000000006000000188120000000000000010000000000003000000000000f0000054081200000000000610100000000000120000002900200000000000000f0000000000004000000000000900000501052000000000000007000000000a107000000000210100000000000090000000000004000000000000a000005408120000000000000080000000006101000000000610700000001051040000000000007000000280220000000000000060000000000002
  | 7, 29 => 0x610400000214842000000053402200000000000000e000005340220000000000000030000000000004000000000210600000048802000000000000001000000000000e00000000061050000000000006000000000210600000000021020000054041200000000010d1000000000000009000000000000e0000000000008000000000000300000000000040000000100104000000000610300000000000110000000000002000000000000900000000000100000000000004000000000000900000000000040000000000012
  | 7, 30 => 0x2000000000000f0000000006105000005308120000000000000010000000000005000000000000f0000000000009000005400620000000000000030000000006103000000000000e000000480a200000000000000f000000000e102000000290020000000000000040000000000008000005110120000000000061050000000006104000000380a2000000002806200000000000001000000540062000000021100200000000000001000000000000070000000000002000000000210500000000121010000000000006
  | 7, 31 => 0x2105000000000610500000304c0200000005110d200000000280620000000000000030000000000011000004350020000000000000000000000002102000000000000500000435002000000000000011000000000000e00000304c0200000000000000e00000525042000000000000001000000000e1050000000012103000000000000100000540c12000000000002100000000000000700000018022000000041504200000000000000400000540412000000000002102000000000000700000000061000000000000002
  | 7, 32 => 0x5010520000000000000030000000000003000000000000800000000061070000000000006000000000000a0000000000006000000390020000000000000030000000000002000000000000700000510c920000000000021010000052041200000000000a107000000280220000000304c020000000000000020000000100100000000000000a000000000000e000000480220000000038062000000000000001000000190420000000000000070000005900200000005100a20000000400c020000000314c4200000005200e200
  | 7, 33 => 0x18c4200000000000a105000000000000a00000000000020000003806200000002108020000000038802000000000002104000000000000600000535002000000000006101000005210520000000204802000000000000008000000000000e0000000000006000000588020000000000021010000000000010000000000610200000524c020000000000000110000000000011000005340a200000000000e1020000000002101000005210520000000415042000000000105104000000390020000000028022000000050012200
  | 7, 34 => 0x484020000000314c4200000000000a10100000000000060000000002103000005000620000000204802000000000000008000000000001100000000000040000000000004000000480a20000000405002000000000006100000000000000900000018022000000000000005000000000000e00000000061040000002900200000000000000100000000021030000000000005000000488420000000000061020000000000003000005150c2000000051081200000000000210100000514c820000000000000020000000006101
  | 7, 35 => 0xa101000000000210200000000c11010000000000004000000000a10500000000021010000004802200000000380a20000000000000090000000012101000000000000e0000000000003000000008410200000000061000000000006100000000010110000000048c5200000000190d20000000000000000000000000009000000000000e0000054402200000000000210500000000000090000000000006000002048020000000001001040000000000001000000000000b000004150420000000000000080000001802200
  | 7, 36 => 0x610100000000000060000000000005000000000000700000000061040000000006105000000380a2000000000000007000000000a10100000000000030000000000003000005440620000000000000010000000006104000004350020000000500122000000000000001000000000e1050000000002103000000000e1050000000000008000000000000300000058c92000000000000002000005204120000000544c8200000000000e10000000000851010000051500200000000000000200000018c52000000000000007
  | 7, 37 => 0x1881200000000380a200000000000000800000000000060000000000007000000000000500000018022000000000000008000005210d2000000000000003000000000001100000059002000000000002102000005408120000000001051040000000000007000000000000a0000054484200000000380220000000018c02000000000000003000000000210400000038022000000050105200000000000e1000000000006104000000000000f00000000000060000000000001000005040a20000000000021010000000000002
  | 7, 38 => 0x100000000061040000000105100000000000a100000000000000300000000000030000005884200000000000000700000104402000000000000002000000000000500000000000060000000000001000000000a1000000000040100000000004010000000000061040000000000002000000000a102000000000000800000000021010000001900200000000480e20000000000000010000040080200000000000001100000514c0200000000000a1020000000012104000000000610400000000000060000020480200
  | 7, 39 => 0x500000000000060000000000008000000000000600000000061030000000000005000005140a200000000000610700000000021020000000000008000000284020000000019002000000000000007000000000000c0000000000002000000000000e00000000000060000000000008000000000a103000005440220000000000000060000000000002000000000e100000000000210400000000000000000002806200000000000000100000314c4200000000000a101000000000210200000000000010000000000002
  | 7, 40 => 0x100000000000010000000100103000000000000800000544c4200000000000a1050000000000008000000000001100000000000080000000000008000000000210100000104402000000000012101000000000e105000005000e20000000000000070000000000006000000000000900000514022000000000000000000000480a200000000000a103000000010c1000000000000004000000008510100000000021010000000000007000000000a1070000000000007000000000210500000501092000000002900200
  | 7, 41 => 0xf000000000000a00000000000040000001802200000000010010300000048842000000000000012000000000a10000000028c120000000000000120000000900200000000000000f00000000000090000000000003000000000000600000314c420000000000021050000054484200000000000000100000000000060000021484200000000388520000000314c42000000000000007000004150420000000540c120000000000000010000000100103000000000e1020000000000006000005100e2000000000000002
  | 7, 42 => 0x6102000000000000300000540c1200000005150c20000000000000110000000002102000000000e105000000180220000000520c5200000000280620000000324c82000000000006101000000000000300000000121010000054041200000000000000800000000000010000000000007000000000000400000000000010000000000010000000000e102000000000000f0000000000006000004350c2000000020480200000000000000500000000121010000001802200000000000000200000000000030000000000002
  | 7, 43 => 0x1000000000000e000000000000e00000540812000000000000005000000000000000000000000030000000000009000000000000100000000000080000000000003000000000000a0000000002101000000088020000000000061070000000100103000000000210200000544842000000000006104000005448420000000000000050000000000003000000000000600000000000090000000000008000000010510400000204802000000000084102000000000a102000000000e10200000009002000000052105200
  | 7, 44 => 0x121040000000000001000000000a10300000540c120000000000000100000000000001000005400620000000000021040000054041200000000000a100000000000610700000000000010000000000012000000480620000000524c0200000000480e2000000042508200000000000000300000000000020000000002104000000280220000000000000010000053402200000000008510100000000000090000000000011000000000000200000001001000000000000005000000000000e000000000a1010000000002101
  | 7, 45 => 0xa1010000002806200000000000210400000000000100000000000001000000000000200000000000070000000000001000000000610300000000000030000000000003000005100e200000000000000300000000000010000000100104000000000000400000008c920000000000000020000000006107000000000000500000000000020000000006104000000000000100000000000070000003806200000000000000b00000000121010000000000003000000000000a000000000210200000000021030000000000008
  | 7, 46 => 0x52041200000000000000800000028022000000000002102000000190020000000000c11000000000000001000000010010300000524022000000000000003000000000610300000000000000000000000007000000000210100000000000030000000000001000000000a1010000000000002000000000a105000000000000400000000000010000000000001000000000000e00000038062000000000000011000000000000f0000000006103000000480a200000000000000400000000000050000000000009000000380a200
  | 7, 47 => 0x400000500c520000000000000080000000000008000000000000f00000008842000000000000001000000000a1070000053500200000000000610200000000000010000000000003000000000000f0000000006102000000188420000000038062000000000000003000000480a2000000001909200000000000210300000324c82000000000000012000003248420000000038c9200000000000000100000000000060000000000003000005340620000000000c1101000000000000600000000021050000000000006
  | 7, 48 => 0xe00000008c520000000000000000000000000006000004350c200000000000a106000000000000500000000000040000000000002000000000000a0000002806200000000000a1050000005900200000000000000300000028c4200000000000000100000000000060000000006107000000000e1020000000840200000000000001000000000000020000000000006000000000a102000000000000e0000000006100000000000210400000000000070000000000008000000000210000000434842000000000000006
  | 7, 49 => 0x610400000048062000000000000011000000000000200000324842000000000885200000000000000a00000000000010000000006103000000000a102000000000000600000048802000000054484200000000000210700000000000070000001900200000000000000a000001044020000000000000080000000000003000004350c20000000000000060000000000004000000010d100000000000a1050000001840200000000390420000000059012000000000000004000000000a10100000000000030000000000010
  | 7, 50 => 0x6100000000590020000000018c120000000000000090000042508200000000000000a0000000000006000000001210100000000000020000000000001000000000000900000000021020000000000002000005148020000000000000090000000002103000000000000900000400c02000000000000001000000000000300000520412000000000000001000000000210500000000061050000002900200000000000a1050000000000005000000000a101000000000a102000000000210100000058842000000010440200
  | 7, 51 => 0x12000000000001000000000000050000000000011000000000000900000000000010000000006101000000000000900000500852000000003802200000005108120000000000121010000000000011000000000a10300000019002000000000002104000000480a2000000000000001000000000000600000000000050000000002102000000000000800000000000070000000006103000000000000100000028412000000000000005000005040a200000005001220000000524c0200000000000000a000000000e102
  | 7, 52 => 0x210600000000061010000000000001000000000610400000000841020000010440200000000000000f0000000000005000000000000300000324c82000000000012101000000001210300000544c4200000000000000700000000000050000054041200000000000000100000000000120000052006200000000000a1040000000908200000000000000100000000000030000000000001000000000000700000514c0200000000000000a000004350c2000000000000003000000000001100000000000080000000000004
  | 7, 53 => 0x7000000000610000000000000020000002901200000000280220000000000000080000000000007000000000001200000000061000000021484200000000000000a000000000000200000000000020000000006104000000000000f0000000000004000000000a1040000000000006000005204120000000000000000000000000007000000000000000000000841020000000000002000000380220000000000121030000000000007000000000a10000000048022000000000000011000000000000700000540c1200
  | 7, 54 => 0xe102000000000000300000540852000000000000007000000000a103000000000a1010000000002102000000000000100000001001030000000006102000000000000500000000000060000053081200000005000e200000005140220000000000000010000000000002000000000000600000000061020000053480200000005448420000000000000010000000006103000000000000100000000000020000002900200000000000610200000214842000000054402200000000000000000000000061040000000006100
  | 7, 55 => 0x900200000000000000900000000000070000000000001000000000a1020000052101200000000010010300000000061050000000000001000000000a1020000000000009000000000000a000000000000700000000000010000000000006000005440220000000324c8200000000000000a00000544022000000003806200000000000a103000000001210000000000000020000053402200000000088420000000520c1200000000000000100000000851010000000012101000005308120000000000000050000051500200
  | 7, 56 => 0xa1030000003900200000000000000f000000000001200000000061070000042508200000000000000200000048062000000021484200000000090d2000000003802200000000090d200000000000001100000000c91000000000084102000000000210200000000000030000010440200000000000210000000000000050000054484200000000000000100000000021060000000000002000000000000600000000000010000000000001000000290d200000000000a101000000000610200000000021030000000000012
  | 7, 57 => 0x1000000530412000000000100104000000000000a000000380220000000524c0200000005010d20000000530812000000000000002000000280620000000000000070000000900200000000000000200000534812000000032100200000000000000100000104402000000000002100000000390020000000524c020000000000c11010000000000008000004250820000000028412000000053402200000000000000300000544842000000000002100000000000000500000000000010000003841200000004350c200
  | 7, 58 => 0x5440620000000000000020000000000002000000010010300000000000050000000000001000000000a101000000000610400000000000040000010440200000005108120000000000000100000000002101000000000000f000000000000600000000000060000000006105000000000000400000018c42000000004806200000000000a103000000380220000000000121030000000000007000000000000100000000021070000000000002000005108120000000000000060000052406200000000000a1000000000006102
  | 7, 59 => 0x210200000000000120000000000011000000000000f000000000210100000019002000000000000008000000000000f0000000100104000005100e200000000000000f000000280220000000000061050000003884200000000000a100000000000610200000000061020000000000003000000000000400000000061020000005900200000000000000f00000000000110000000000007000000000001100000000000020000054402200000000590020000000000000030000000000010000000000a1020000000006100
  | 7, 60 => 0x200000000061010000000000005000000000000900000000021050000000000002000002148420000000000021060000001841200000000000000a0000000000001000000000a1060000000000005000005440220000000510c120000000000c51000000000000001000000000210400000524c0200000000000a101000000000000100000504c42000000000000009000000000610700000000401000000000000003000000000000300000530412000000000000007000000390020000000425082000000000040100
  | 7, 61 => 0x3000000000000900000000061020000000100100000002148420000000504062000000053081200000000000610300000000000050000000002101000000000000f0000000000006000000000000f000000000000e00000000061030000000000001000000000001000000534062000000051081200000000480620000000000061030000000006102000000000001100000000851000000000000002000000090020000000000000030000000000006000005140a2000000000000004000000000e1000000000002102
  | 7, 62 => 0x60000050006200000000010c1000000000084105000000000000100000000000090000000000005000000000a1000000000000008000000000001100000524c4200000000000000200000000000090000000000011000000090020000000029012000000053081200000000000000200000000841020000000000012000000000e10200000000000060000000000002000005204020000000000000020000000006101000000000001200000001001030000000000002000000480a20000000000061060000000012101
  | 7, 63 => 0x610300000039002000000000000005000000000a10300000000000080000000000008000000000000300000000061070000021100200000000010010300000520412000000020480200000000190020000000000000010000002905200000000000a104000000000a1020000001901200000000180220000000008802000000000000006000000000000f0000000000011000000010010300000048062000000010440200000000000210400000000000030000000000003000000000000900000521052000000053484200
  | 7, 64 => 0x8000000584020000000000000110000000000009000000000000a0000040500200000000000000800000000000020000054402200000000000e100000000000a10700000039002000000000000007000004250820000000514802000000000000005000005050820000000540c9200000000000a104000000000000900000000000060000051002200000000000000400000000000040000000000001000005448420000000524c0200000000000000800000511092000000000000001000000000a1000000053041200
  | 7, 65 => 0x12101000000000a1010000000002105000005140220000000029052000000000000006000000190d20000000314c4200000000008510100000204802000000000000005000000000210000000000c51000000000000006000000010010300000000000070000000000012000000000a103000004050020000000000000010000000006102000004150420000000314c42000000053484200000000000a10100000540c5200000000010010000000000061020000000002102000000280220000000524c02000000051081200
  | 7, 66 => 0x800000000000050000001841200000000000210000000304c020000000000000010000000084100000000000610000000000000050000000006103000005200620000000324c82000000000000006000000000000100000000061040000000002103000005340620000000000000050000000002106000004208420000000510c92000000003908200000000008510100000000121030000000000004000000000210300000000061070000000100103000000000000300000500852000000051081200000000000000a
  | 7, 67 => 0x400000000121010000000000011000000000000100000000021070000005900200000000000000400000210802000000000000003000000000610100000048022000000000000001000000000a1060000000000008000002048020000000000061000000000000004000000280220000000000000010000000000008000000000000500000544c420000000039002000000052105200000000000000100000321002000000000000000000000000e1050000000006104000000000000500000000000080000000002103
  | 7, 68 => 0xa1010000000000011000005340620000000001001000000000100100000005010d200000000000000f0000004802200000000000610000000000061010000000000004000000480e20000000000021000000000000002000000000a101000000000e100000000000a10100000000021060000000002105000000480e20000000000000050000000006102000004050020000000314c420000000000021030000000000011000000000000100000535002000000000000010000000000000300000000000020000040500200
  | 7, 69 => 0x88520000000415042000000000000010000000000210200000500c92000000000000002000000000000800000000000040000000000006000000000000200000000000060000000000008000000000610600000000000070000000002106000000000a1050000000000003000000000e10200000000021050000000000003000000000001000000000021000000000000003000000280220000000000021070000000000003000000000000100000000000050000000000003000000000e1020000000012104000000000000a
  | 7, 70 => 0x210300000000000080000000000005000000001210100000000000080000000000003000000190120000000000021030000000000007000000010010000000000000080000000000012000000000000a000000480e20000000000000010000000000007000000000000f000000000000700000000021010000000000011000000480620000000000121040000000000003000000000000500000000000020000000000007000005204120000000520c12000000000105104000000000a10400000000000040000000000005
  | 7, 71 => 0x70000000000001000000000000000000000000080000054406200000000000000f00000000000110000000000001000000000000e0000040500200000000010c100000000484120000000000000040000000000009000000280620000000000000090000005884200000005200e200000000480220000000000000020000000000002000000000000100000314c4200000000000000700000000000030000000000006000000000000400000000000020000000006100000000000210200000000000090000053041200
  | 7, 72 => 0x20000054081200000000480220000000000000100000051081200000000000000f000000480a2000000000000000000000000001100000000000090000000006100000005140a200000005408120000000000000030000000000001000005010d20000000000021060000000084103000000000000100000028c1200000000000a1050000000006103000000000000f0000000006102000000000000500000314c4200000000280620000000019052000000054081200000000000a10300000000061010000000006102
  | 7, 73 => 0xa1030000001905200000005001220000000000000040000000000006000000000001200000000000110000000000001000000000000f000000000610300000048022000000000012103000000180220000000520c5200000005304120000000001001030000000000002000000008010000000510c120000000001001030000000002105000005200620000000000000040000000000004000000000000a00000000061010000000006102000000000000e00000000000030000000000004000000000a1010000000012101
  | 7, 74 => 0xa000000000610200000000000100000000000003000000000000200000000021040000000000001000000000a10100000000000120000000012103000000000210500000000000010000002806200000000000000100000000000080000000000007000000000a10700000008c020000000000000010000000006101000000380a20000000000061000000000006100000000000000200000000000040000000000003000000000a10100000000000030000004884200000000000000a0000002802200000000380a200
  | 7, 75 => 0x90000050006200000005240620000000000061060000000006102000000000e100000000000000200000000000040000000000002000000180220000000000121000000054081200000000000610000000000c910000000000000010000000002103000000000000300000000000000000000000001000000000000600000008c9200000000584020000000000021040000000085101000000000000100000000000090000000000001000000480e2000000000000004000000388120000000000000010000000000007
  | 7, 76 => 0x70000000000005000005210520000000000000040000000000007000000000000400000000000060000000000005000000000a104000000000001100000520062000000000006105000005204120000000520c1200000005204020000000000000070000000000010000000000000600000000000020000000002107000000000a1040000000000003000000000610100000000000020000000000002000000000a101000000000000100000520412000000000000005000004050020000000000000030000000002101
  | 7, 77 => 0x90420000000000000050000000006103000000000000100000038022000000000006102000000000000800000000021070000000000004000000000000100000000000010000000000001000001044020000000544c42000000000000009000000000a105000000000000500000000401000000000000005000005440220000000000000080000000012101000000000e1050000000000002000000000000700000000000010000000000003000000000a102000005000e2000000000000002000000000e1020000000000003
  | 7, 78 => 0x51402200000000000a101000000280620000000000000080000000000004000000280620000000000021030000000000007000000010010300000000000070000000000003000000000210100000029002000000054402200000000000000600000039042000000000006105000000000000500000000000060000000100103000000001210400000000000010000000000007000000380a2000000000000012000000180220000000000061020000000002105000000000000f000000000610000000000000030000000100100
  | 7, 79 => 0xe1020000051500200000000000000c00000000000050000054402200000000001210000000000000070000002806200000000008410200000000000080000000000004000000000000700000000021020000000000002000005204120000000000000020000000000001000000000000400000000000080000000000007000000000a1070000000000001000000000000a000000000000e0000000000006000000000210600000000000020000000000003000000000000500000400c020000000000000030000050109200
  | 7, 80 => 0x20000000002104000000000610100000000061040000000000006000005408120000000520c1200000000000000200000544c4200000000000001200000000000070000000006100000005001220000000000000020000002880200000000090c200000000000000400000000000040000000000004000000000000500000000061030000000000012000000000000200000000121010000052105200000000000a1010000000000003000000000210300000514c8200000000010010300000000000050000000000006
  | 7, 81 => 0x8c82000000000100100000002148420000000534022000000021484200000005200e20000000038022000000000006103000000000210100000000000020000000100103000000000a104000000000000100000000000080000000000003000000000e100000000000000e00000001001030000003806200000000000e10000000540c12000000000002106000000380220000000000000010000041504200000000000000f00000324c820000000530412000000000000001000000000000600000540412000000050012200
  | 7, 82 => 0x20000000000005000000000000a00000029002000000000006102000000000610300000038c5200000000480620000000534062000000000000002000000000a100000000000210600000000000040000000000008000000000a1030000000909200000000000a103000005350420000000018c1200000000000610500000000000010000000002104000000000000900000000000030000000000001000000000000800000000000050000000000009000000000000f000000000210100000000000010000000000001
  | 7, 83 => 0x110000000000004000000000a10400000000121010000000000011000000000001000000000000010000050012200000005440220000000535002000000052041200000000000a104000000000000f000000000e105000000000000300000521052000000000000003000000000a10400000000000100000000000001000000000000100000000000060000002802200000000000000400000039002000000050406200000000000e102000000000000000000000000020000000006104000000000210500000510c9200
  | 7, 84 => 0x5000000390020000000000000050000042508200000000000000900000058402000000000000011000000000a101000000000a1040000000002105000000000000e0000003881200000000000000a0000051100200000005000620000000038022000000041504200000000000610200000520412000000003806200000005350420000000520c1200000000000a10200000000000050000000006107000000180220000000000021040000000006104000005440220000000038062000000000000004000000000000a
  | 7, 85 => 0x2840200000005200e200000000000000400000001001040000000000006000005350020000000535002000000001900200000000000210100000009002000000052406200000000000000300000000000050000000000010000000000000500000524c020000000000000010000002884200000000000a103000000000210100000514c0200000000000000400000000000020000000000002000000000000700000000000010000053081200000000000000a000000000000300000311002000000000000006000000000a101
  | 7, 86 => 0x610200000415042000000000100100000000000610100000000000080000000000007000000000000600000028c520000000000000060000000000005000000000000f000000390020000000000000070000000000004000000380620000000000000070000000002100000000000000100000000061040000000000007000000000610300000000c01000000000002101000000000000400000000021000000000000011000005108120000000000021000000000000000000000000610200000009002000000000002101
  | 7, 87 => 0x520062000000000100104000000000000900000000000010000053041200000005340620000000000021030000005900200000000000610400000000000010000000000003000000000000600000000061030000000000007000000000000e000000000a10300000530412000000000000009000000000e10500000000000080000000000006000005010d200000000000000300000315002000000000006105000000000000400000000000060000000002101000000000000000000000000060000054402200000000000000e
  | 7, 88 => 0x2105000000090020000000000000070000000000004000000000a102000000000000f0000000000007000000000210500000500122000000021484200000000000000f00000038022000000000000001000004350c2000000000000006000000000000a000000000000200000400c02000000001900200000000000000300000000000040000000884200000000000000800000000000030000000000002000000000000800000500852000000000000001000000000a103000000000000200000000061050000000084102
  | 7, 89 => 0x12000000000000100000000021000000000000001000000190020000000000000020000000000008000000001210100000001001040000000000004000000010c100000000000000800000000061020000000084102000000000e102000000000000500000000000030000000000009000000000000100000000000080000000104100000000000000500000038022000000000000009000000380a2000000000000002000000000001100000534412000000000000003000005350820000000000000090000000000003
  | 7, 90 => 0x6104000000000001100000028062000000000006102000005048420000000544022000000053040200000000000a101000005350020000000000000110000001900200000004350c2000000000000001000000001210100000000021030000000000005000000480a20000000530412000000000000006000000000210100000544c4200000000000a10100000000061040000000000011000000000000100000544842000000000000001000000188020000000000000040000000006102000000000a1010000000002103
  | 7, 91 => 0x300000000000040000000000002000000000000e00000000000020000000000007000000000000800000544022000000000000007000000380220000000544842000000000002101000000000000600000000841020000000006104000000000000100000000000070000000006103000000000210200000008c82000000000000006000000000e102000000000000400000534802000000000000008000000000000e0000000000007000000000a107000001044020000000000021020000000000003000000480e200
  | 7, 92 => 0x7000000000000700000000000010000000900200000000000000100000000000060000000000009000004350c200000000000001200000000061040000002884200000000380a200000000180220000000000061030000000000007000000001210400000000000010000000000001000000000000f00000018c92000000000000009000000000000100000000000010000054402200000000000a107000000000a10400000000c010500000000000060000000000006000000188120000000000061030000000006103
  | 7, 93 => 0x2100000000000000800000000021070000000900200000000000a10300000510812000000003900200000000000000f000000000000400000000000090000000000003000000000000800000000000040000000000006000000000000800000000000050000000002105000000000a1010000000000001000005448420000000000c8100000000000000800000214842000000000000005000000000000e000004050020000000000000110000000012103000005348020000000058c4200000000000000f0000000000008
  | 7, 94 => 0x1000000480a200000000000e10200000515002000000000002101000000290d20000000000021070000003884200000000290d20000000000000010000000006103000000000000f00000000000030000021040200000000000000f000000000000300000000000080000000000001000000000000900000000000020000053081200000000000001100000000061050000002806200000000000000800000048022000000000006102000000010910000000000021000000000006101000000000000800000000c1101
  | 7, 95 => 0x7000000000000400000000061040000053041200000000380a2000000000006100000000000e1000000000000002000000000000700000000000010000000000000000000000000000000000121010000000908200000000000000100000000000040000001884200000000000a1000000000006104000000000000f0000000000001000000480e200000000000e10200000544802000000040500200000005000e2000000053041200000000000000500000000061000000000002105000000000000400000514c8200
  | 7, 96 => 0x21010000000012101000000010010400000000000070000000006106000000390020000000425082000000000000004000000000210100000018c52000000000000002000000384020000000540c120000000530812000000000000003000004250820000000000851010000000000005000000000000f000000000000500000000000010000054041200000000000000e0000000000001000000380a20000000000021050000003806200000000090c2000000001840200000000000000800000000000090000000006102
  | 7, 97 => 0x61020000000012104000000000210000000000061030000051081200000000000210000000000000030000000000001000000480620000000000121000000004802200000000000a1020000003900200000005040620000000000061050000000002101000000000000e000000000000200000544c4200000000000000100000000121010000000000000000000000000500000524c020000000544c42000000001885200000000000a10400000000000000000000000003000000000610700000000000040000053504200
  | 7, 98 => 0x4350c20000000048c5200000000000000900000524062000000000000001000000000000900000211002000000003900200000000000001100000001001030000000002105000000000a1050000000002102000000000000000000000000100000000000007000000000a102000000000000800000000000110000000000007000000000000100000000061040000000000006000000000e100000005348020000000038c1200000000000000500000000000070000053500200000001050020000000048022000000000000001
  | 7, 99 => 0x60000000002104000000000000400000001001000000000012104000000000a10400000420842000000000000005000000000a1040000000000001000000190820000000000021050000000002103000005140a2000000000000009000005200620000000000000090000000000003000000000000700000000000070000000002103000000000000600000000000010000000000005000000000000a0000000000010000000000210100000038062000000000000006000000000210200000500062000000000000001
  | 7, 100 => 0xe1000000002880200000000000000f000000000000100000000000090000000000005000000000e1000000000000002000000000a1040000000000007000000000000500000400402000000004802200000000000a1020000000000003000000000000500000000000080000000000008000000000000500000000000020000004806200000000000000700000019002000000000000001000000001210100000544c4200000000000e10200000001051040000000000009000005100e20000000510812000000052006200
  | 7, 101 => 0x200000000000040000000002103000000000000100000000000080000000006102000000000000a0000000000006000000000000f0000000000009000000000000100000000000030000000000002000000000000200000500c52000000052105200000000000000e00000510c1200000000000000800000000021010000000000005000000000000a000000000e10200000000121010000000100104000000000a10400000000000040000002806200000000000e1000000000100103000000000000f0000000000000
  | 7, 102 => 0x1051040000000002101000000000610100000540c120000000000000060000021040200000000000000600000000000090000000000005000000000000800000001001030000000000003000000000000e00000000000050000005900200000000000000900000324c8200000000480620000000000000090000001884200000000010010000000000000010000000105104000000000000a000005408120000000000c410000000000061010000000000007000005110d200000000000000200000000000010000000000004
  | 7, 103 => 0xa1030000000100104000000000a106000000000000e000000190d200000000480e20000000000061020000000006101000000000a103000000000610000000510c9200000000000000600000000c41000000000000001000000000210000000214842000000053508200000000000210100000000000070000000000000000000000000100000000000030000000006103000000000000a0000001900200000000000001100000000000060000000000001000000000a103000005440220000000000061030000000000001
  | 7, 104 => 0x210100000000000040000000100100000000000000f000000000000600000314c4200000000000000500000038062000000000000011000000000210700000544c4200000005308020000000008c0200000000480220000000000000070000000006100000000000a103000000000210300000000000120000000000007000000280220000000530812000000000000007000005210d200000000000000700000000000070000000002103000000000000300000500c92000000000006102000000190d2000000000000004
  | 7, 105 => 0x2000000000000600000000121010000000000001000000000a103000000000210500000524c0200000000000e100000000000e10500000000000030000000002103000000000000a000000010010300000530812000000052041200000000000000600000534802000000000000004000000000a104000000000000700000059002000000000000010000000000000a000000380620000000048022000000000000011000000000000100000000000050000000000010000000000610700000000000120000000006103
  | 7, 106 => 0x524c020000000000000030000000006102000000000001100000000021020000000002103000000000000100000000000040000000000001000000000a103000000000000f00000405002000000002806200000000000a10100000000000010000000000008000000390020000000000021040000042508200000000000e105000000000a10000000510812000000000000003000000000000c00000000000030000000108100000000000000900000520062000000000012101000005240220000000000061010000000000006
  | 7, 107 => 0x200000544842000000000000001000000000610500000521052000000000000001000005204120000000534852000000000000008000000000000a000000000a101000000000000200000510812000000003841200000000000a106000000000000500000510c120000000000061040000052105200000000000a105000000000000e0000054402200000000000000200000058842000000000000009000000000000300000000021000000000000002000000010c1000000000000005000005440220000000314c4200
  | 7, 108 => 0x21070000000006101000000000000f000000000000100000000000020000000000004000000000000600000000000050000000012101000005000e200000000000610700000000000050000000000002000000008510100000000000090000000000006000000000e102000005210520000000000000020000003802200000000090420000000501052000000000000003000000000a10100000000000020000000000001000000000210500000028022000000000000001000000480e2000000000000005000000000e102
  | 7, 109 => 0x480e2000000000000011000005100e20000000000000010000000000001000000000000300000000021040000000105104000000000000100000524c02000000000002102000000000610200000000000010000000000007000005440220000000000000010000000000002000005001220000000000000010000001900200000003110020000000000000010000051500200000000000000f000000000a1030000000006104000005440220000000000021000000000000004000000000000a00000000000010000000000005
  | 7, 110 => 0x4000000000000100000000121000000000000004000000180220000000000000100000000000007000000000000200000000000050000000000009000000000000700000000021020000000100103000000000000f0000000000010000000000610100000000000010000052105200000000390020000000500c92000000000000004000000000000a00000000000040000000000006000000188020000000008c4200000000000610100000038022000000000000010000000000000500000000000060000004884200
  | 7, 111 => 0x28062000000000084102000000000e102000000000e102000000000000f0000000000003000005001220000000048402000000000002100000005140a20000000000000010000000000008000000090d200000000000000300000000000010000043484200000000000000600000000000120000000000000000000000000400000048062000000000000004000000000000e0000021484200000000000000100000000061040000000002101000000000000300000000061030000000002104000000000a1060000000080106
  | 7, 112 => 0x28c020000000000021010000000006103000000000000200000000021040000000105104000000000000100000000000080000000000011000000000000600000000000100000000000008000000000610500000524062000000000002103000005404120000000001001000000000002102000005440220000000000061000000000000002000000000001100000000121040000000000001000000000000a0000000000011000000000000f000000000210100000001001030000054402200000005210520000000008c5200
  | 7, 113 => 0x200000000000020000000000004000000000000100000038062000000020480200000005100e2000000000109100000000001210000000000000100000000000000000000000000100000048c1200000000000a10400000008c02000000001802200000004250820000000000061000000000000007000000000000e000000384120000000000000040000000002104000005140220000000000000010000000000002000000000000200000000000030000000006103000000000610600000530062000000054081200
  | 7, 114 => 0x610300000500c5200000005408120000000304c0200000005210520000000415042000000000000003000000000000500000000000040000000000001000000000000000000314c4200000000000000200000415042000000000002104000000000000200000000000090000004806200000000000000f0000000000001000000000000100000009002000000052105200000000000000900000000000110000002806200000005304120000000000021040000000000008000000000e1000000000000008000000000000f
  | 7, 115 => 0x5110920000000000121000000052100200000004348420000000304c02000000000000011000000000000600000000401000000000002107000000000a103000000000000e0000000000011000000000001100000000000050000000900200000000000000500000000000110000000000010000000180220000000000000020000000006100000000000e100000000000a1020000000000003000000000000500000000000070000053440200000000000000400000520c520000000000061020000000000005000000000a101
  | 7, 116 => 0x188520000000000000020000000000009000005440220000000001001030000000000011000000000000a000000000a106000000000610200000000000050000000000007000000000a106000004350c200000000000a103000005440220000000000061010000000006106000000000000f00000000000060000000006105000004350020000000000000020000000000011000000000610000000000000070000000006105000005204120000000000061070000000000009000000000000100000000000040000000000001
  | 7, 117 => 0x610200000000000110000000000004000000000000300000000000110000000000001000000000000000000000000060000000000000000000000000200000019002000000000000004000005210d200000000480e200000000000a1020000000000001000000000a104000000000a10200000304c0200000000000000e00000000000030000000000012000000010010400000500c920000000544842000000041504200000000000000100000000000120000000000009000000000000700000000000000000000000008
  | 7, 118 => 0x100103000000000000f000000000000100000000000050000000000003000000000a101000000000000600000000121010000000000003000000000000100000000061020000052101200000000000001000000000000020000000000004000000000610300000000000030000000002102000000000210400000000000050000000000008000000000610300000515082000000052041200000000000000300000028022000000000000005000000000000e00000000000030000040500200000000000000f0000000002101
  | 7, 119 => 0x210700000048022000000000000002000000000000400000018842000000000000006000000000000a00000000000110000052402200000000000000400000540c120000000028022000000000000003000000000000a0000000000000000000000e10200000028c82000000030500200000000380a20000000000021010000000000012000000000000f000000000000a00000544c420000000540412000000054041200000000000a10100000000000060000000000009000000000a1060000000000004000000380a200
  | 7, 120 => 0x5000000000210400000000000010000003802200000000000000500000000000080000000000004000000000000800000000000110000000000007000000000000f000000000000300000000000060000000084102000000000e10200000314c4200000000000000f000005444020000000048062000000054402200000000000000f000000000000700000500122000000000000003000000000a106000000000000500000534402000000000000010000000000e100000000000610600000000000010000000000003
  | 7, 121 => 0x1100000000021030000010440200000000000000700000000021010000041504200000000000e102000000380a20000000018c0200000000000000100000038022000000000000004000000000610400000000000020000000000004000000280620000000000000000000000002101000000000000600000000000010000002802200000000000000200000000000030000000000008000000000000700000000000050000004806200000000000000a0000000000000000000000000a00000000061010000000002107
  | 7, 122 => 0x9002000000000000000000000000000400000500122000000000000006
  | 8, 0 => 0x1000000000c910000000000000020000000000012000000000000200000000c4100000000000000400000000121000000000000011000000008110000000000000040000000085100000000000000600000000000020000000000005000000000000300000000000030000000104100000000000000700000000411000000000000003000000010510000000000000060000000000002000000000000f0000000000007000000000000500000000000020000000000001000000000000700000000000040000000012100
  | 8, 1 => 0x300000000411000000000012100000000008110000000000801000000000000001000000010d100000000000000700000000c01000000000012100000000000000300000000000010000000000003000000000a100000000000000100000000000030000000000009000000010d1000000000000004000000010910000000000000000000000000004000000000000100000000c410000000000c81000000000012100000000000000a0000000000004000000000000100000000000010000000000008000000000000e
  | 8, 2 => 0x70000000000001000000000e100000000000000400000001041000000000000005000000000a100000000000000400000000000070000000002100000000000000400000000c0100000000000000000000000000070000000000010000000000000500000000000020000000000002000000008110000000000000030000000000002000000000000300000000c1100000000000000400000000000050000000081100000000000001200000000000040000000000003000000000000400000000000070000000000005
  | 8, 3 => 0xc510000000000000070000000000000000000010d10000000000000040000000000004000000000210000000000000040000000000002000000000000900000000061000000000000007000000000000000000000021000000000000006000000000000a0000000000002000000000000300000000000010000000000004000000010410000000000c4100000000000e100000000010d10000000001011000000000000001000000000000e0000000000002000000008110000000000c01000000000000002000000000000f
  | 8, 4 => 0x11000000000e10000000000000040000000109100000000000a100000000000e1000000000000001000000010010000000001041000000000000004000000000a100000000008110000000000c810000000000021000000000000002000000000000500000000c010000000000061000000000081100000000000000400000000000100000000105100000000000000e000000000000100000000000040000000000001000000000000400000000000020000000000001000000000000300000001041000000000000006
  | 8, 5 => 0x1001000000000002100000000000e1000000000006100000000000a10000000000c0100000000000610000000000000030000000109100000000000210000000000000010000000000001000000010c10000000000c910000000000000010000000101100000000000000700000000c810000000000000020000000000007000000010010000000000000080000000108100000000000610000000000000070000000000006000000010010000000000000020000000000005000000000000700000000000010000000100100
  | 8, 6 => 0xa000000000a100000000000e10000000000000070000000000004000000000e100000000000a10000000000c1100000000008510000000000000030000000000007000000001210000000000000020000000104100000000000610000000000c51000000000000001000000000000200000000000010000000105100000000004010000000000000010000000000005000000000000600000000c810000000000000020000000002100000000000a1000000000000001000000000000900000000000030000000000002
  | 8, 7 => 0x10000000100100000000004010000000000000010000000000004000000000a1000000000006100000000010910000000000841000000000000000000000000000700000000000060000000000002000000000610000000000c81000000000006100000000000000200000000000010000000000007000000000000200000000000060000000084100000000000e1000000000109100000000000000300000000000120000000000003000000010010000000000000030000000000001000000000e1000000000100100
  | 8, 8 => 0x4000000000000500000000000040000000000001000000000610000000000000020000000100100000000010c10000000000000060000000000002000000000000300000000c11000000000000001000000000000000000000c1100000000010810000000000c41000000000012100000000010810000000000000010000000085100000000000000200000000c4100000000001210000000000000050000000000008000000008410000000000000060000000000011000000000000400000000121000000000000003
  | 8, 9 => 0x4000000000a10000000000000070000000002100000000000000100000000411000000000000005000000010910000000000000050000000000009000000000e1000000000000001000000000210000000000c910000000000000040000000000003000000000000200000000000040000000000000000000000000000000000000090000000000000000000010c100000000000000400000000c41000000000012100000000000000100000000000010000000041100000000000000400000001081000000000041100
  | 8, 10 => 0x9000000000000300000000000060000000000002000000008510000000000000050000000000000000000008110000000000000030000000000005000000000000400000000c510000000000000040000000006100000000000000500000000c41000000000012100000000010d10000000000801000000000000003000000004010000000000000010000000000002000000010d100000000000000700000000c4100000000001210000000000000100000000000003000000000001200000000000070000000012100
  | 8, 11 => 0x800000000000060000000000004000000010c100000000000000200000000021000000000000003000000000000e000000000000100000000c9100000000000000400000000000030000000012100000000000000200000001081000000000000003000000010d10000000000411000000000000003000000000000300000000000110000000002100000000000000f000000004110000000000000060000000000005000000000000100000001001000000000000004000000000000500000000000010000000000002
  | 8, 12 => 0x40000000000002000000000000800000000000020000000000005000000000000f000000000000300000000c5100000000010d10000000000c51000000000000008000000008410000000000401000000000101100000000000000300000000000090000000101100000000000000200000001001000000000000009000000000000400000001011000000000002100000000001210000000000000020000000000008000000000000100000000000020000000081100000000000000700000000411000000000000001
  | 8, 13 => 0x100000000000003000000000000600000001001000000000000000000000000000100000000000020000000000002000000010510000000001001000000000000007000000000000300000001011000000000000000000000000000200000001051000000000101100000000000e1000000000006100000000000000600000000000010000000000004000000000a100000000000000600000000000040000000041100000000000000300000000c110000000000000090000000000007000000010d1000000000085100
  | 8, 14 => 0x100000000000030000000000002000000000a10000000000000030000000000006000000000000300000001051000000000000002000000000000100000000000030000000080100000000000a1000000000000008000000000a1000000000081100000000000000000000000000010000000101100000000000000100000000121000000000101100000000008410000000000c010000000001051000000000000004000000008110000000000000060000000000001000000000610000000000000080000000000003
  | 8, 15 => 0xc810000000000000050000000000001000000000000600000000000020000000002100000000000000600000000000020000000000006000000010110000000000000090000000000004000000000a100000000000000700000000c1100000000000000900000000000010000000105100000000000000300000000c110000000000000010000000000003000000000000400000000021000000000105100000000000000200000000000010000000000000000000000000f000000000000700000000000010000000104100
  | 8, 16 => 0x600000001051000000000000002000000010c10000000000811000000000000002000000000a1000000000000008000000000a10000000000000010000000000005000000004010000000000c41000000000002100000000008010000000000121000000000000002000000000000100000000000080000000000007000000010010000000000000000000000000002000000000e10000000000c1100000000000a1000000000109100000000000000f00000000000050000000040100000000000000100000000c8100
  | 8, 17 => 0x500000000000010000000000004000000000000400000000c0100000000000000200000000121000000000000001000000000610000000000c110000000000000050000000000006000000000610000000000c11000000000000003000000000000100000000c010000000000c110000000000000070000000006100000000000000400000000000080000000041100000000000001100000000000010000000100100000000000000700000000061000000000000005000000000a1000000000000002000000000e100
  | 8, 18 => 0x200000000000030000000000007000000000000f0000000000007000000000000400000000000010000000000002000000000000100000000000060000000000004000000010d100000000001210000000000000060000000000001000000010c10000000000000040000000000001000000000210000000000c9100000000000210000000000061000000000000002000000000000200000000c9100000000000000200000000c0100000000000e10000000000021000000000000004000000000e100000000000000a
  | 8, 19 => 0xc410000000000121000000000000006000000010810000000001041000000000100100000000000000500000000000030000000000007000000000000200000000061000000000000006000000008510000000000000010000000085100000000000610000000000c5100000000000610000000001001000000000000001000000010010000000000c5100000000004010000000000000020000000002100000000000e100000000004010000000000c9100000000000a100000000010410000000000000060000000000005
  | 8, 20 => 0xc9100000000004110000000001011000000000000011000000000000300000000c41000000000081100000000001210000000000000030000000000003000000008510000000001091000000000002100000000000000200000000c9100000000000000400000000c510000000000c810000000000000020000000000004000000000a10000000000c010000000000401000000000080100000000000000400000000061000000000000001000000010c1000000000000002000000008010000000000000020000000000007
  | 8, 21 => 0x40100000000010510000000000c510000000000000040000000000000000000000000300000000841000000000040100000000000000200000000841000000000041100000000008410000000000000060000000000006000000000000300000000000010000000000002000000010410000000000000040000000000005000000000a10000000000000020000000000001000000000000300000000000040000000000003000000000000500000000000010000000000004000000000210000000000000080000000100100
  | 8, 22 => 0x10d1000000000108100000000000000700000000000030000000000006000000000e1000000000000004000000000000300000000000040000000109100000000000000800000000c8100000000000000200000000000030000000084100000000010d100000000000000500000000000010000000000001000000000000400000000851000000000000003000000000000200000000000010000000000007000000000000f000000000000100000000c51000000000000001000000008510000000000000050000000000001
  | 8, 23 => 0x4000000010d100000000010d100000000000000200000000000000000000101100000000000000300000000c110000000000000010000000000011000000000000300000001001000000000000003000000000000100000000000040000000080100000000004110000000000801000000000084100000000000000600000000000020000000000002000000010d100000000008410000000000000010000000000001000000000a10000000000000010000000000003000000001210000000000c41000000000012100
  | 8, 24 => 0x400000000000030000000000004000000010d100000000000000200000000000070000000000001000000010510000000000000020000000000006000000000a1000000000000004000000000000600000000000020000000000003000000000000400000000000030000000000006000000000000300000001011000000000080100000000000e1000000000000001000000010c10000000000000070000000000003000000000e10000000000000080000000108100000000000000e00000000000000000000000001
  | 8, 25 => 0x10000000000001000000000a100000000001210000000000000010000000000009000000010c10000000000000020000000000001000000000000100000000000040000000000006000000000000f000000010810000000000061000000000080100000000000000e0000000000002000000008010000000001091000000000100100000000000000e0000000000002000000008110000000001051000000000000007000000000001000000000000020000000000005000000000000700000000000040000000000001
  | 8, 26 => 0x6000000000000e000000000000100000000000020000000000003000000000000f00000000c01000000000000003000000000000400000000c0100000000001210000000000c1100000000000a100000000000000500000000000030000000002100000000010110000000000021000000000000000000000000001100000000c910000000000000030000000000006000000000000300000000000040000000000001000000000000300000000000050000000000001000000000000a0000000000000
  | 8, 27 => 0x20000000000003000000000000600000000000020000000000002000000000000200000000000030000000000001000000000000200000001041000000000100100000000010410000000000c01000000000085100000000008510000000000000040000000000002000000000e1000000000000002000000000e10000000000c5100000000000a100000000000000600000001051000000000000005000000000000000000000c110000000000000070000000040100000000000000200000000000080000000000009
  | 8, 28 => 0xc9100000000000000500000000841000000000000001000000000000600000000c01000000000109100000000000a10000000000000010000000109100000000000610000000000c8100000000000000e00000000c01000000000012100000000000610000000000c81000000000000001000000000000e0000000000008000000000000400000000000030000000012100000000010410000000000000060000000000001000000000000500000000000030000000006100000000000000300000000000020000000000006
  | 8, 29 => 0x10000000000002000000000000100000000000010000000000001000000000000200000000411000000000000002000000000000500000000000100000000000002000000000000200000001041000000000000004000000000000400000000000070000000109100000000000000200000000000030000000104100000000000210000000000c810000000000c110000000000c9100000000000000f0000000000007000000000000100000000000050000000006100000000000000400000000811000000000000001
  | 8, 30 => 0x4010000000000000040000000084100000000000210000000000c8100000000000e10000000000c41000000000012100000000000000100000001091000000000000006000000000e100000000008510000000000c810000000001081000000000000004000000000001100000000c5100000000010c100000000000210000000000000030000000040100000000000000300000000000020000000002100000000000000600000000000020000000000006000000000000100000000c910000000000000030000000000011
  | 8, 31 => 0x30000000041100000000010010000000000801000000000002100000000000000200000000000010000000000002000000000000300000001001000000000000004000000000e100000000000e100000000004110000000000000020000000006100000000000000400000000c4100000000000a100000000008010000000000000010000000000001000000000000a0000000000006000000008510000000000000050000000000004000000000000300000000c5100000000000000600000001091000000000081100
  | 8, 32 => 0x7000000000000f000000000000300000000841000000000000005000000010010000000000000020000000000005000000000e100000000000000200000000841000000000000002000000010c1000000000000003000000010c100000000000000900000001081000000000002100000000000000100000000000020000000000006000000010810000000000c9100000000000210000000000061000000000000007000000008410000000000000020000000000000000000000000100000000000000000000100100
  | 8, 33 => 0xe00000001001000000000000009000000000000200000000000040000000000008000000000e100000000008510000000000c810000000000000040000000100100000000000000200000000c5100000000010c100000000000e100000000000000300000000000100000000000007000000000a10000000000401000000000108100000000000e10000000000c91000000000000003000000000000e00000000000000000000000003000000000000200000000000040000000000011000000000e100000000010d100
  | 8, 34 => 0x300000000c410000000000121000000000000002000000000000f000000000001200000000c01000000000000005000000010c10000000001011000000000000005000000000000500000001081000000000080100000000010c10000000000000010000000000005000000000000700000001081000000000000001000000000000800000000000000000000000000000000000000700000001001000000000105100000000000000400000000000070000000006100000000000001000000000000010000000000003
  | 8, 35 => 0x10000000000000000000000000100000000121000000000000004000000000000600000000c51000000000000003000000008010000000000841000000000000003
  | 9, 0 => 0x0
  | _, _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_62_1 roots_62_1 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_59_4 roots_59_4 7 s ws hint
  | 5 => checkCutEntry dom_31_32 roots_31_32 7 s ws hint
  | 6 => checkCutEntry dom_23_32 roots_23_32 6 s ws hint
  | 7 => checkCutEntry dom_27_4 roots_27_4 6 s ws hint
  | 8 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 9 => checkCutEntry dom_61_2 roots_61_2 6 s ws hint
  | 10 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 11 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 12 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 13 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 14 => checkCutEntry dom_29_2 roots_29_2 5 s ws hint
  | 15 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 16 => checkCutEntry dom_54_1 roots_54_1 5 s ws hint
  | 17 => checkCutEntry dom_60_1 roots_60_1 5 s ws hint
  | 18 => checkCutEntry dom_58_1 roots_58_1 5 s ws hint
  | _ => false
theorem cutE (s : Nat) (ws : List Nat) (hint : Nat) (hc : checkCutByIdx s ws hint = true) : ¬ RunD dom_63 (goal_63 &&& dom_63) s ws := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58_1 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := []
def Z := ccZ dom_63 goal_63 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 179 8 10 CN CH CV 13 checkCutByIdx symsG
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : span (Z 4) 1 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : span (Z 5) 15 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : span (Z 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : span (Z 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : span (Z 6) 16 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : span (Z 6) 16 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : span (Z 6) 16 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : span (Z 6) 16 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : span (Z 6) 16 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : span (Z 6) 16 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : span (Z 6) 16 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : span (Z 6) 9 144 = true := by decide +kernel
private theorem z6 : span (Z 6) 153 0 = true := (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z6_0 z6_16) (ccSpanAdd z6_32 z6_48)) (ccSpanAdd (ccSpanAdd z6_64 z6_80) (ccSpanAdd z6_96 z6_112))) (ccSpanAdd z6_128 z6_144) :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : span (Z 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : span (Z 7) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : span (Z 7) 16 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : span (Z 7) 16 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : span (Z 7) 16 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : span (Z 7) 16 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : span (Z 7) 16 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : span (Z 7) 16 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : span (Z 7) 16 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : span (Z 7) 16 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : span (Z 7) 16 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : span (Z 7) 16 176 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : span (Z 7) 16 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : span (Z 7) 16 208 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : span (Z 7) 16 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : span (Z 7) 16 240 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : span (Z 7) 16 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : span (Z 7) 16 272 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : span (Z 7) 16 288 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : span (Z 7) 16 304 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : span (Z 7) 16 320 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : span (Z 7) 16 336 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : span (Z 7) 16 352 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : span (Z 7) 16 368 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : span (Z 7) 16 384 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : span (Z 7) 16 400 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : span (Z 7) 16 416 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : span (Z 7) 16 432 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : span (Z 7) 16 448 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : span (Z 7) 16 464 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : span (Z 7) 16 480 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : span (Z 7) 3 496 = true := by decide +kernel
private theorem z7 : span (Z 7) 499 0 = true := (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z7_0 z7_16) (ccSpanAdd z7_32 z7_48)) (ccSpanAdd (ccSpanAdd z7_64 z7_80) (ccSpanAdd z7_96 z7_112))) (ccSpanAdd (ccSpanAdd (ccSpanAdd z7_128 z7_144) (ccSpanAdd z7_160 z7_176)) (ccSpanAdd (ccSpanAdd z7_192 z7_208) (ccSpanAdd z7_224 z7_240)))) (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z7_256 z7_272) (ccSpanAdd z7_288 z7_304)) (ccSpanAdd (ccSpanAdd z7_320 z7_336) (ccSpanAdd z7_352 z7_368))) (ccSpanAdd (ccSpanAdd (ccSpanAdd z7_384 z7_400) (ccSpanAdd z7_416 z7_432)) (ccSpanAdd (ccSpanAdd z7_448 z7_464) (ccSpanAdd z7_480 z7_496)))) :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : span (Z 8) 16 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : span (Z 8) 16 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : span (Z 8) 16 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : span (Z 8) 16 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : span (Z 8) 16 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : span (Z 8) 16 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : span (Z 8) 16 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : span (Z 8) 16 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : span (Z 8) 16 176 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : span (Z 8) 16 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : span (Z 8) 16 208 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : span (Z 8) 16 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : span (Z 8) 16 240 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : span (Z 8) 7 256 = true := by decide +kernel
private theorem z8 : span (Z 8) 263 0 = true := (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd (ccSpanAdd z8_0 z8_16) (ccSpanAdd z8_32 z8_48)) (ccSpanAdd (ccSpanAdd z8_64 z8_80) (ccSpanAdd z8_96 z8_112))) (ccSpanAdd (ccSpanAdd (ccSpanAdd z8_128 z8_144) (ccSpanAdd z8_160 z8_176)) (ccSpanAdd (ccSpanAdd z8_192 z8_208) (ccSpanAdd z8_224 z8_240)))) z8_256 :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : span (Z 9) 16 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : span (Z 9) 15 16 = true := by decide +kernel
private theorem z9 : span (Z 9) 31 0 = true := (ccSpanAdd z9_0 z9_16 :)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : span (Z 10) 1 0 = true := by decide +kernel
theorem checked : ∀ s, s ≤ 10 → span (Z s) (NN s) 0 = true := by
  intro s hs; interval_cases s
  exacts [rfl, rfl, rfl, rfl, z4, z5, z6, z7, z8, z9, z10]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOK : span (ccRoot dom_63 goal_63 roots_63 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 179 8 10 CN CH CV 13 checkCutByIdx symsG) 6 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 :=
  ccLower dom_63 goal_63 roots_63 11 pairsG mpG pool6G NN HT dictB (ccAt dictP1B) (ccAt dictP2B) stateB stateW 179 8 10 CN CH CV 13 checkCutByIdx symsG 5 6 (by decide +kernel) cutE checked rfl rfl rootOK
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 11]⟩], 16⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

theorem wit_sz : wit.size ≤ 11 := by decide

set_option maxRecDepth 40000 in
theorem wit_ev : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by decide +kernel

set_option maxRecDepth 40000 in
theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.L_meta_87947_aux

theorem PEqualNP.Outside.L_meta_87947 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  exact ⟨PEqualNP.Outside.L_meta_87947_aux.wit, PEqualNP.Outside.L_meta_87947_aux.wit_mono, le_trans PEqualNP.Outside.L_meta_87947_aux.wit_sz (PEqualNP.Outside.L_meta_87947_aux.lower s hs), PEqualNP.Outside.L_meta_87947_aux.wit_ev⟩
