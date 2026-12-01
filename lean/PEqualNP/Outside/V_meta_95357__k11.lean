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

namespace PEqualNP.Outside.V_meta_95357__k11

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
def goal_63 : Nat := 0x11135557555757571157555755575757
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (25, 9), (41, 9), (11, 10), (13, 12), (15, 14), (19, 17), (21, 17), (25, 17), (19, 18), (21, 20), (23, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (35, 33), (37, 33), (41, 33), (35, 34), (37, 36), (39, 38), (41, 40), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (51, 49), (53, 49), (57, 49), (51, 50), (58, 50), (114, 50), (53, 52), (55, 54), (62, 54), (118, 54), (57, 56), (58, 56), (61, 60), (62, 60), (67, 65), (69, 65), (67, 66), (69, 68), (71, 70), (75, 73), (77, 73), (89, 73), (105, 73), (75, 74), (77, 76), (79, 78), (83, 81), (85, 81), (89, 81), (83, 82), (114, 82), (85, 84), (87, 86), (118, 86), (89, 88), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (99, 97), (101, 97), (105, 97), (99, 98), (114, 98), (101, 100), (103, 102), (118, 102), (105, 104), (107, 106), (122, 106), (109, 108), (111, 110), (126, 110), (114, 112), (115, 113), (117, 113), (121, 113), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 25, 41, 11, 13, 15, 19, 21, 25, 19, 21, 23, 25, 27, 58, 29, 31, 62, 35, 37, 41, 35, 37, 39, 41, 43, 58, 45, 47, 62, 51, 53, 57, 51, 58, 114, 53, 55, 62, 118, 57, 58, 61, 62, 67, 69, 67, 69, 71, 75, 77, 89, 105, 75, 77, 79, 83, 85, 89, 83, 114, 85, 87, 118, 89, 91, 122, 93, 95, 126, 99, 101, 105, 99, 114, 101, 103, 118, 105, 107, 122, 109, 111, 126, 114, 115, 117, 121, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 9, 9, 10, 12, 14, 17, 17, 17, 18, 20, 22, 24, 26, 26, 28, 30, 30, 33, 33, 33, 34, 36, 38, 40, 42, 42, 44, 46, 46, 49, 49, 49, 50, 50, 50, 52, 54, 54, 54, 56, 56, 60, 60, 65, 65, 66, 68, 70, 73, 73, 73, 73, 74, 76, 78, 81, 81, 81, 82, 82, 84, 86, 86, 88, 90, 90, 92, 94, 94, 97, 97, 97, 98, 98, 100, 102, 102, 104, 106, 106, 108, 110, 110, 112, 113, 113, 113, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 138
  | 6 => 1033
  | 7 => 2687
  | 8 => 1176
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xee16ba06cf796f1dcc3b048ca7aa72459e0103508ba63786822ced8674cd955a71f871103b9a7ffc33fbf8c21b31f273058c424e
  | 5, 0, 0 => 0x53baee6a51f8a5374fb667ed4f198ca14df131374ddd145e4d7037294d3af3a44976b1ea446d0fbf3fdb999a3ed620b73e1618f23ab2f3c53a0f3c693a0adf8d38e38ffd369015f03575e34c350f041a34f03dfd30f26e323032b5142fb8244c2dd12c082cd2661b2938497928883d1f287a7e532861fa6127ecaa4d24fa89ba2392895520e9b5e51eeb42561ec02aa61df84b271d774b1b1bb12d551b16bef11a61067e19d712b019a68aab188c752416a12e58169f63dc160d02b7151070491450b72b12f0f433122cd7d3119b24ef0fbc8b0d0e42c7710d0ee12c0c0aac640b9dcf2f0a3ba1840a2e8ae70790842905162b9f042559b603125a580034433f
  | 5, 0, 1 => 0xddbdf70edcdb09b2d831604cd7f628fad5f968b1d428ce53d30c7daecf90a722c9c7e0d9c7e33dd3c3ef62bbc3a305adc181d612c0a1062bc061709ebff15358bebaac85b928c1afb72a4e20b49205b2b36c3e75b058682daf989e83abd425f1ab2f3a3ca50fe162a372ba61a16957e69d36d78298b007c99681aa7c962dbc69913170d7873f9d8286dc4cbc86cf67618664f63c84c11db2840dc17480d0e6ed7f84ef987ddd15b77c67f8ec7a9fac937695811a762fe0cc7328bb2d68bf10bd67a77e556615ba3465a7e68f635b8836614d3e875edd9cdf5c8877325c6fcb2a5c4decaf5b3986ee583bcee25831bee156373bfe56231f2555a9b96a5485829a
  | 5, 0, 2 => 0xfdf514c7fa25a113f83cd2dff54ef556f260c988f2244fe8e7b9dbc9e7513f52df010462deac50ad
  | 6, 0, 0 => 0xaed16d30ad09c580a75611d0a65083e0a5f152509f5f5c509df987e095d2047095ac963095574c7092a3471090edcd609046d2f08f20a0408cced6f08b6b8ca087e0afa07ed67c207dc6e7407b0b37607a8e39e0761c7d6076036e8074ec3a106e3aac206dd91c006a37f9406a23ca106a0ff8e05d6adca05baae0105a84f39056c45ae0566d0a70556b7c205505012053e3375053c4f10049c3e5e049be40503e69a6e03cbeea403cb922d03ca7709038eeb7b02a51c21028cd16401eae68901b72f2001a5cb9c01701dfe013e744e0137ba80010f6a000103242400fc6f4600c8d9d800996020008ee26d0089e05e0070ae03005d4d3e0004647f0003d0ce
  | 6, 0, 1 => 0x15f5904f15eca9dc15d4daef15ac41c215a4fc21155d63bb1541c0d8151e455315107049150c11ac14fc1e3014da677014ce8d7814c8b8c514ac179c14882eae146c17c914547fd71450b72b1446959a143c3a9113da6f9d13bbbb111332285712dbf3e112dbde9d127c5060126f16ac11968961114eb38f10f8b34e10a7124d105b6044103b91ac10358f4b101389a10fe535ca0fb613d70fb1e68e0f872fe30f6cb3cd0ee124230eda32100ed2c9400ec736260ec7081d0ebdb97d0eb3b5af0e6410df0e4ac0220db6d90b0d8a770d0d7ea5910cb8122e0cb7355b0ca30e800c9c75490c3b77f20c1369380c0aac640be8b9030b667b4e0b37be530b1d1c82
  | 6, 0, 2 => 0x225fd2c4223e1a3c21ddfb2021b5b496218d6334217922bf21181716210f8510210c680720c873ee207de1ee2075b29f2040bcec1ff825791fd414d11fa03fed1f673a741f2c6e461e8c95861e44c6091e30a9301e10fbee1e0840a81dd1235e1dcce4721d3febac1d2072371d0997ab1cd7d65f1c7646d91c5747e41c52abec1c3f4b271c207a641c01512e1bcefe8f1b53c06c1b403e861b21fea81af043c81a86c8931a50b5821a24bd991a24647f1a2448f219fd0ddd19d08b0019cbb6a219a86c0519a7732a1992add9196948131919f04218dcc10d18bcb9dc1896c53d186abe791837d7271781999417612e421721cbce168f8c321652737316482084
  | 6, 0, 3 => 0x2f1426402de2d5e32da129b02d695fcc2cc451122c41bdbe2bfbfe2b2bf5878a2be7396b2be22e422bdef8092bc3ddda2bbd1f672bb916dc2b93e4772b2109b82acca0f32ac4a6dc2ababf5f2ab4c7292a37d9c62a252eab29bd3ff8299e9ebd28f67fcf28cd063d286c0a3e281f8390281d75db2805851327f58b4527822ac12774a4e82760880f274956e52705787726ea490e260d746425d69a5325c7edae25a47e28256ddcb3255ec6a92498b6b3249488d3245e465324318d41242d40cb2429e2af241c414b240b580f24055a9b23f88e2b23e267af23be6c5d23af3a32237dd313236ede79232436842312f32c22efd97322a7aa5d2290ebff2270db62
  | 6, 0, 4 => 0x3ba8e3493b4c2e533adeee5a3ab6856b3aa7362e3aa5b1813a4b1c843a3a02873a28b0c73a0a030338ec197438e1b9bc38e07acb38d3115e38a5e32c38739d96382a3d38381deefa3813e82637f7b6e337dea4c637c738bb37816df83774581b376b3fce3747687c3706d11a36f972b836a63b0d3686eae934ecfe4634bebef63484a3e03440007333e8b3043355174d3328b3bc3325c5b9331514c03300ca2632eae2ed3299cfec32612b67320d8ac231f44e3231f3f7c031a13f6f318e3fab31871a8b3182bf003181b1fc315acce23144fadf3139701f30eb21b1306f66eb303089592ff8e0872fa3f2922f6f3eaa2f5c59532f358ef42f2941502f15bfea
  | 6, 0, 5 => 0x4615a61f460c589345c4c5e745576c7045415a574514f92d44926470441c698c43db9363435b08e84356a2d14324f921431353ae42c578284298d133425732d64243d211420856a741a0f543418d947e413107ba412e45d341268592411bb1c7408ca704407686bc406c7cdb404a51da40323861402badc3400194c73ffa068f3fc9335b3fba5ca33f9618de3f734b813f4f07bc3f4740893f0376983ef9c31f3eed0a713ee6625a3ed78bf93ebe1d1e3eb343543ea8579c3e79f3473e6533a43e2dc7093e0c8e993e023f293dcf9b583dc57d773d86207e3d6f611d3d20f0163cfb4f903ce7eecb3cc7491f3ca425103c8e725b3c39abe73c2b86b73bb21016
  | 6, 0, 6 => 0x51986b61513ae2af513a3baf50cefc2f50b94e1350b5f98d509c669050573360504bbbe05001f35a4ff51c004fc198204f92dada4ed362d84ecec7354ebf408f4eb6cb814e8f40ce4e4c3e3a4e3afbaa4e2611204de860b44ddf61054db549e44d6d9e944d6c6d844d4bd39f4d24b3264cd937ed4cbf48864c47e8434c3c881b4c1917934ba1dc834b5870a34b178cdd4b05d8164ad26b944a9d3d9d49cbb0ed49c30c0949bdd2c14980beb6491b23854914ac1748dab2f64888c174486728c8483be32247bbe89347b08a3b47951283476d5155474ae1dc4743259f473fcde64714afd046ae9edc4683f7d4467935c846792315466a3a0b465ea6d64632c531
  | 6, 0, 7 => 0x5f7267d25f303ad95f15db1c5ed738265ecc5c125e559f905e4491635e255a365e1804c15dea54905d7f2b6e5d7277585d6e14a85d40a66f5d38b3b15c99bb545c655ee25c44743d5c1891ed5becec845b8b53c55b7c89715b7816c75b2979205b20e06d5ad27e5b5a9b89ab5a4d88ac59e83a5759bb4be95908413058544fe95832723857c721b2577ea9bc5745cbac5718178656ea301256ab0aed56aac94256924901567b3aba565506e056209c2b561c00705617476f55cdc57a55b34026559fdf615591de665514b28454d82c6e54d422d8549d7455547a0052547384bc53f995e753b7269353797f5253748969528c7394525405a2521f965f51cbafd2
  | 6, 0, 8 => 0x6b9b6c416b6602226acb03d76acad2da6ac7f1466a95e26b6a8439406a83bc4f6a8281a66a6546dc6a56590d6a22935f69a3c9d96955b60f69470ce2692f23e268de6e2268a1466f67eabfce67dfdc5e678ebccc67821bda676d447967574280672a9ec3668851c5667b0da66671f0096619eaf864c574af64978de76478c4056476443563f805046373e8076345902e6339cd3a631ff75b631d9def62f6adb962c774ba62bdaa746299b9b8626f6e28623a82cf623242b461de28ea619aceec616aa2b36137d668613226d1611f2a6060e43bc160d6df2060b99ef760864c57607bd972605e4998601678505fff45035fb428b85f9498755f8bd6735f89d477
  | 6, 0, 9 => 0x7c98f7a87c7e25b67c20ba6b7c20875a7be01b067b75aea67b1593757af7d9057aee57de7a9fac937a4f40c37a469ebc7a268f4c79d6d8d578af981078a228927872ed4e786a9f4977f4296f77c78da277af2dc6774ce33176cff557760a4e1675d90e9e75d2df82755f003975458b247536e88c74d8adef73f7fdb273ed457373eaea357383c0767323fa547323547772c9c716728cc72b7212bbce7205583d71aedad5710c8a9170cdfa8b70a96b64708927df6fd0b6326fbbc38e6f5687526eec68ab6e4bc8ed6e07367e6de241d76dbea4106d9eecb06d7347f76d3f62c96d1f548c6c74e0366c74dfd46c72acbb6c65d9786c56dd8b6bd719e96bc03081
  | 6, 0, 10 => 0x8b9dc1778b9574038b80904d8b5c8e788b5043e18adea2b98ac5c1018abf8bb08a4e9de58a38c8e789e2680e89a6a213894425e0892160b28901527588fb34a388acb45287fcf75c8719983586f3ee6b86dd45d5869f02e2865ad1018631b99b85b701a585a7315d859e80ef859dc4ec859772768588788a858411b1851ea9278435cd8a839f515d839be53e837732bd833e97ed8332fa89831b798c827481ca825c310c825662718208fbbc81e0dfee81a3a22a80c6601e80ab8b3e8085ab4e8065ebc1803b5c1f8033a3c08022bc3e801967527f3421957f33cc4a7f278e177e1f2dfa7df54f297dc892537db8e7607da4374d7d8b95eb7d848dfc7cd366c2
  | 6, 0, 11 => 0x9d82b9319d4f90cf9cac22da9c520ef29b52e7fe9b09b6c59b0549c39b02bf309a740b6899b1a5b99975e30199726d28996d93d49929f6dc98f4036698a52bfc98914e15983e2036981c202c97a55e06977265c99717cfb7971462b096e8136b9664abf6962ab2d595bc84a195aba51e955b0e3c9509860894e2c4bb94d8ab01949195f99489a14093f2c81c9388a9f492b38fe49224fad391fd9e8591dba0d391d56ae491c783fa915d5b5f9127890d9125634090e7512f90acb40690455ba1904075398fff2af68f9eb33a8f5146798f0e41578edf78578e6d88368e62b3108e41c39b8e3df72b8de48bb68dbb09b18d65ac698d5694cf8d1609688bb2979c
  | 6, 0, 12 => 0xae9ee8c4ade407ebadbd992ead176ceaacfd1538acd4ab21ac59bcceabe984b2aba869a8aba7f660ab937f92aabf85e5aa7e0994aa73eea1aa46e07daa234146aa1b69dbaa0e15bca9bb4d46a9b603a7a9a9f619a99320ffa947aa52a8f80751a8b0aa94a87b2893a84f6e8da707f231a6b9dab8a6a17ae6a694c451a689f4eea66cc1e8a666d981a61758d0a5763476a5656a66a54456cda53ec937a537ae23a52fd19aa517f828a4eabe06a4b4290ca4738453a3a26d35a375a8e1a2d94ccda2a35b0ba2514448a23cceeaa213b784a1c3849ba1b877efa17fc2d5a1778252a1013677a0e1dff3a05a3ac69fc840979f9345d09f8f718f9f814f469f0e28f8
  | 6, 0, 13 => 0xc379ae02c2e5728ec2cf96a2c2b55f32c282cbe0c182c961c1562821c0b67a83c08ceb20c074b089c02e277dc0225603c019ed21bfc9d16dbf08760bbeff8c81be5c3c25bda58284bd76700cbd43c67dbc490230bb9bffb4bb7698cdbb46e4bcbb339f03bb3241b6bb03a080ba8d88d5ba7ff0b6ba6f546bba1a5068ba10b7aaba027736b9c9a688b9239935b8c5c606b8b1bbb0b80df114b742ced3b738962bb6e747acb675d264b6260e04b60e3584b59d61b7b59ae6e2b57650f2b56e8b94b54d9c46b5431fffb4201e1fb320ae24b246a9dfb20cb0beb1acbf08b18d3c62b17a50d4b0ae2831aff695ffafe9b997afe8b681af883859aeff1a87ae9f0dd9
  | 6, 0, 14 => 0xd4edc112d4b1eca9d46ca76dd43d6355d42922e0d3c83dccd3b3b143d3929b24d371cb2bd3670601d2fc8509d2ef4d83d2d7ffb7d28941b1d15f42e4d0ecb34bcfd3aa40cf613a90ce679906ce6674cacde9f655cdd91605cd6f3a4bccfc0229cccffd2eccaa2467cc929d09cc5c2a99cc0d4e80cbeec185cbd3892ecbcbb780cba3f23acb9afa98caff5cb0ca881d47ca450081ca4336eaca183ddcc9f04df6c9eff1eac9d659b5c919381dc8c5ae85c8ab8d4ec89ec1f1c85ff7e8c85264e3c83ccda8c7b01fddc7a4295fc763e27cc74e80d2c6e4c781c62eae4cc5a4334cc57d0387c51d2837c4ebe2dec4e3e61dc410a1acc3e2034ec3db63b6c38cef83
  | 6, 0, 15 => 0xf927e75cf8b1c576f88b8c52f8403f1ff7dbe282f7cca854f70616bef6f511e6f68d18c3f63cde83f48241a9f3ba15abf2ba35aff24618fff1a1573ceede82f2ee67fb91ee56d42decc563c5ec99fceaec4fb479ebab6b62eae2d1eae97ca344e84a1fdee779ba25e698b749e58e2015e52a9002e4e90f7be441f5d1e436b5bfe3d141a6e354e604e2f3cbdbe2d39e71e1770886e1002418e087f8dfe04c99b7df1289e8de975d1bde4e2628de376932dd45e973dc66058edc5e4136dbfc017cdbd8a5ebda108830d920160ad91de7b7d8a043c0d81be0e2d7fd1acfd7e11a7dd794f336d779c3cdd7143f9fd6bfa997d6907d5ed635ed07d61f20ccd5e4751f
  | 6, 1, 0 => 0xff4000bffee82ae9fdf6cb61fdf514c7fddf7456fb53bc2afafa208cfa6c4f97fa2ce40a
  | 7, 0, 0 => 0x3aeea2803795a8b03694cd9035a080d0359b85e034af3ac0323bb1c030f403e03021c5c02ff5f0a02f2e5a702e34d7202dea85902ce635c0299fee5027c1df10264d59c0257f9dd024fc06902478c9202446d4b0243dcea022ee2260223e08701f1963101e00abc01db503201d1408401caf61d01c1884b01bc4a9b01b72f2001b675e801b1e5be0178fef60175ebd101701dfe01646b8e015fef16013e744e0138e5f2011913a200ff02cd00fd8d8600e4d9e300debcd000d75d2200d3ae1a00ce04c900bd656600bb65c600a17991009b8b56007b55dd0070ae0300662eb7005d4d3e003ee728003b398200387e4a0028856f00171ba6000b9d55000824a4
  | 7, 0, 1 => 0x8abd9940881444908782df608727d0108584857083ad86f081ff3f0080c236708031fda08026e7907ea3d2307d8aee307cc72ea07c7f29b07b13626079b3dfc078f0a5507323861072c00f80726b1fd07127abc06962928068a6f8f0673235f066d1b6606685fa70643cb7c0640bd29063b55da0618301e05f8b60605f76e9c05ca810f057cbf8d05587b9c054225050538fdac0519ba520518939704f2ca5304d7499804ca426904bfa8d604b08ed704a951e104a1934b04a0ea1f049be4050497b599048a510904798b400466a52d043e3310043d9df0043906d20437f90204305e1b042fd0d7042227a4040c085f04045cbd0404264703f1019c03b8394f
  | 7, 0, 2 => 0xcef17ff0cee44270ce1a5560cd0c0180cc8be1b0cb2137e0cb087a10ca9396a0ca4fe2a0c9a94340c9866010c8d5ea00c89973d0c686c530c34b1690c2304560c001aae0be49f180be3d3750bd42e0d0bc68be40bba9fbc0bb7bd820b776b710b5a8bf40b55e3dd0b3b31250b32832c0b32001c0b3006800b2ed41b0b249b730af830900acaabcf0aca06e90ab0ff5e0a91e79f0a70b5b20a6da3950a5b91ee0a540c100a3b5ebe0a1243610a09dd9f09f74a3609f398df09e973ab09db6f3a09b9f1710995adac098de679095fce4b09542806093fe137093d5b4c09348f1709340f9d092e10960902c46d08f9e94408f5a1c108b98e2308b6b8ca08b5eb53
  | 7, 0, 3 => 0x105c9b9c1055bc9410410722103259ff102e546b10229d66102065cb101389a1100c19820fe9adb00fd2e58c0fcb5f110fbe87600fb1e68e0fa29c8e0f6d102b0f6c7fca0f5237900f4d57f10f30933f0ee3d1130ed2c9400ecc73980eafa8a90ea73b880ea371b90ea049260e9b16a50e9181df0e75d7760e728ce30e6ec0080e66f3c10e66dfe20e5e280d0e3ebb8f0e2da6860e27aee60e23302a0e1fc0ee0e176fba0e0e6da40e06f6230e0655b00df9407c0dccd5560db631110d996e7d0d8c4f170d7a93830d6935b80d67c6e30d636fc20d59f99e0d5912690d4ee4620d3be02d0d2e7a0f0d1fecd50d0a96380d03a7b90cfad0030cf9e71a0cf6b08c
  | 7, 0, 4 => 0x14ec802414cd416f14a6be8b148c8e451462620b1426bcb0141456fa1403be81140228a713fa64a513f9ef7f13e2cbd613bbc91f13ba0b5313ae673013ad187413a9d33813a8aa1613997cb113766ac41328523c132158e6131e6728131a8efa130cbf6f12fb318712f0e26712eb92e312bcb81a12b6c07912adceb812aafcf212aac7a812aa87131281c88612666c991263ee7c1263be29126375f1123ac6d11234e2331204cd011200406b11dbb87311d1f4c111c44f9911c385a111aea4e511aa38351191dc8a1180b8ce116275541159a9e711425b0a112fcbc5112d944e1113a0c810fcbdf810a8cdd2108e649b108d3ed1108be9c6108a44cb10649320
  | 7, 0, 5 => 0x18aea3fc18a6d3ff187d36d01868a2b51860e0a81858a960185776fb184d3e53184baafe1841d446183b31c81829aecc18209732180f7d6517fd208c17d4e01817c160be17b4448417b39aa617b2ad6817af65b717aeda7a179346c317823450177ff953177d0ac01754d0eb17530f09174f8de21743270117337bac171fdddd171d7f3e1719df091712ebce1710de041702d01616ccca9a16c26f5316b3fe7716a6f07a168c5be0167ec341167df42f166b28a3165a21d61658a13e164359d51636e30d161bb6351612e01d15df245e15cd318a15aefa6815ac41c215a047671590f3631554c808153e12e5152e758d1511bbd3150b32fe150608ea14edea05
  | 7, 0, 6 => 0x1c7a3d9b1c7962841c71d5df1c65a39c1c609a5b1c5cfbcd1c48472b1c4501441c284b3b1c16fe731c079e571be13a191bdaa6871bda6b451bcf6bba1bbeed931bae8ddb1babc87f1b828a541b80a8e21b784a611b531d1c1b4f7de21b478f7e1b20a1f41b1ce7181b141c921b1232001ad66f131ac92b251ac2115d1ab645621a8aac631a826be91a7376031a70fd4e1a6a47df1a63e4ca1a5e883e1a571cef1a4232d91a3f1e651a3bc1f019e48a4419bb3f6919b4e20e19b20e3519a27f94196c94f6195c98b7195a6308195826441941ad961928bd8e191bf2cd19198c8f18fab43918fa9b8718e9bb4e18e344ad18d6b49518d1479c18cae14f18c10d2c
  | 7, 0, 7 => 0x213cf9da21364e8b212a52b120f3f03920d489c520b907f820b6562720acdf17208010f8207dad93207763d5207374eb206a00442064e18f20586fc020541be7202c7f1720299f13202030f92019dc4c20162f661ffca9791fe65aa61fd89ed01fcf98391fcdfe811fba6b841fa4c5051f878d0f1f7986731f6d543c1f47e64d1f3feebe1f298c791f209f391ec0a6421e9fd30c1e7bfcce1e72bbbd1e355e391e32b8021e298a7b1df615351de09c221dd8ded41dd1d1701dadd4f31dac05561d9f68711d8919801d7c04fb1d780f1a1d5afcdf1d4fa62f1d491c551d288abd1d15704c1d0f7dec1ca157a41c9f8dd51c9ecf051c88be131c83777a1c7d893f
  | 7, 0, 8 => 0x25a39d082585566125512350254f9e26254e307a253d9777253bc82b252108192513f9cf25119f8e251168362502c39124f76e7f24e5740624dfbb9024deb22a24dd2d9d24d2579724ca571424b603c6249add732499017d249488d3246eb055246e7dc32462153e245e46532458fcf1244cb1732404236723d540492390ce0823552f28232523bf230485482304279b22f618f622e847f522e4fcc622e0086622d7b9b922bd16792279142a225fd2c4225a89622251ed7a2241ff3321faee1121f24f4421e8687d21d96c8521cf616b21cf572321b6faab218d6334218ca3ca21874324217e1ab42167e42e215ebd762155f847214f5f90214ef426213f5c44
  | 7, 0, 9 => 0x29547d38292f43d9292eb9992924a776291e07b229113d5a290b0b882907e5bb28ff12bf28eaf00928df2d9328cddb8a28b4c70b289fcd39289df1f1288b3753287465dd286bd3a32869c89a284ac86f283e5e33283b6f11282f8c6d28152828280d7b2127dd027327cfb1eb27cb72f227c5d15e27c47c6227c0819f27b8ba6d27b66ca82799607e279742b52776e6292774a4e82760880f2759695a2758d8d7273dc4e4273a183a271ea1b9271d2f0e2713dc052711c7b52705787727002f1526ffd18b26cf475026b14ecc26ac04d226a159aa26845f8c267ea53d2658d1762655aa192647e523263b6bdb2632f29d2617dc3725f4414a25cf76df25cc8023
  | 7, 0, 10 => 0x2e10aa512e029d422de1f68b2dc45c2b2db744a32db729522db2ea662d9250812d8c361e2d58954d2d40b58d2cf0dcaf2ce26eb52cddb6242cd2feba2c7baf6f2c68919e2c6108a42c4533ac2c3cc4df2c34fdac2c0fe7452c07e62a2bfd3cf02bd1416d2ba8f3092ba1164e2ba100772b9771b52b8a58cc2b82072d2b5a052c2b52f0c72b4c539c2acd7eee2acca0f32abe128e2ab6fe622ab33a9a2a9e50842a9c716a2a7ff15a2a6295152a55243d2a3e51502a3cd3ef2a368a1d2a22e4d02a12e38129f5980329ebfd9329e69dfb29db3e6529d1741b29c6d03c29ba4bbc29b9609229aa419429a659e729a28ce8299dcf02298a6a5d2979be4029633072
  | 7, 0, 11 => 0x32a842f532a81115329ceceb3298eff1329789a53290b69532845c1732737c7e326a44f93260c12a32593c193236d82232324874322f2b0d322b7f16321bc3223217cc1432021afc31dbdac431b4e2f8319720a3318a271b315f6b4c312ae2243129cc2030cc6ab630c93f5d309422b1306da3c3304a467e3048e94030445ff4301811b5300110d12ff849d92ff0378c2fbe785b2fbbba552f9db16a2f9a34962f8cc4202f8786002f6d3efb2f5637e52f4468212f358ef42f209a7b2f141f022f0ea03b2efe702e2efe587f2efd782c2ee3f7032eca93c82ec8a0682eb0607e2e7e0f592e7cb4e02e78ef082e77b6172e70e9cc2e45ec652e2fe4822e193810
  | 7, 0, 12 => 0x366bb66d3668c7d4364fa253364b3af73636e0e9361da9043602dd9935f521aa35d85b4835d7e60d35cb83a535c8701935bdd04e35b3396635b1807f358f815c356d4bf13554e5eb3541eddc3512e0e334ecfe4634ea8c0e34e90eb734da0b7c34c3788834b2559d34ad1c55349661a234925bdb3482cfa6345f34b9345c54bd345b0e783431a1eb34103b7a3410033933e1256f33d94d2033c9fc8a33c6c52d33b5095b33b3277033ad422833a35ea733a1a896339fadd9338b60ff337f1a6d33793a4333738c2d33707d7c335e80883356725c333bd341333bc3663336ced433350cf2331944f332fcca0632eebe5532d88de232cb354332c5fc2132ae0719
  | 7, 0, 13 => 0x3af06d1f3ae7c2093ae465943ad751213abfbfe83a8158883a5b5bb73a51b5ae3a4516a13a3dde6b3a3a02873a1c5fb039d48c0239c6f51039c6448539a88b00399ad94739946ed6399467f73981203d397a255d3975c4bf3971d86e396ea47f3950b6483930890a392f8342392828b83925dfd03910b15f390ea2f938f1ea3138eba10038e8933b38df253f38be6a6838b255a2389d9cdd388c3c5938717c47385ce8283859f18b382746a9381efde53815426837e9c12337e03f5d37d08e5637cb31de37c8818137c7eb6437bca47037a8cde7377e33953779554d3765f48837652ac337557781372ea2f6371d1ba936f340a136d3879436c9607c366e7bd9
  | 7, 0, 14 => 0x404048da402c9b764015e48f4012fe9f3fc99a603fb22db03f9618de3f90cf7c3f8aff433f8a0b473f7886e93f6edbde3f6949e63f24be133f16f6983edebf983ed3eaf83e44e54c3e4151623e33eb633e1346fd3deccb693dd2a2b93d72e95e3d6401a03d5c48ea3d5153623d40b4953d3e3b8c3d3979033d25563c3d2464c73d215a2d3d1f3b463d028ddb3d02118e3cf925de3ceebaac3ce635983ce2d9233ccd2a673cc75b173caf241f3ca8f9b63ca36b0c3ca0d41b3c9843493c9839b63c87c94c3c5c31f43c5961be3c4bfe2d3c43fdee3c2fa1c13c0587bd3bfb14223bdea7623bba3cc83ba8c9543ba058f73b958d1e3b8966333b65bf6d3b1279f8
  | 7, 0, 15 => 0x4535669c451edff24500059b44f9d99c44f0620a44ef9def44b0d99744ac8b8644a45d89448f5adc448012b744789291445b1d9f4447ec0444311b5a442e11654420be42441c143e4419466044104d25440730004405d4a943d5252f43c68f8f43b1afd443635ce6435f83c9434045544313fea74302a05c42f641e642ecd44042c7482c42bc6c9642bb5fc442b1453942524756424cb38a42443cfe42414e6b4217249842157f074212c5904207611a42026fa741d3a033419fddd8418b31784186b2fe417b129f4167bd754156bfa2414c1668413f398c413809c14110d54c4104752f40c8d49d40ae1274408a17e3408602324077a3a34043a54f4040a004
  | 7, 1, 0 => 0x4a38fc284a34b6de4a2409dd4a19d4aa49ff757049f83eb749ed68b349ce883c49c4464149ae776e49ad08624974fe2049707ee34967673749531c05494e07dc4937ae3c4933daf749287c7c4922ac1d48f09d1a48e001f148d8b36f48d64f0f48d2da9848baf19d48a96ec5489b587d488e624d486e7502486281cb484d52954848e62a4824090f47f1e52e47df826b47c5d2b247bfdc524795e72d478f44bb478e9ee3477a588e477130b6476344604758ab6d4754a8764714afd04709d40346ea113846e90c5146ba8dd846a9090c46a2c83d469ce4ee466bf5cd463ff1e246231d1f46082fec45daafaf45991ff645848ad14566eb2d45635d79455cb5e0
  | 7, 1, 1 => 0x4ff148494fe54bc44fdfc54f4f6ef46b4f6b58cf4f65de7e4f2a7bb84f1ff44f4f0b50c14ef93d824ee8d4214ed6eecc4ec8fed54e8fbe3d4e6de0814e34d9c24e18e9524e15ea814e0209bf4dedd1b24dd1ccb64dca58484db9a85b4daea5124d742ad14d6dc5674d5df0444d21b5f84d1687354d01d26f4ce3e6f74ce05e214cb08bbc4cab3d464c8255984c6bcf134c4fa1ac4c4d60f34c40bd604c3118b64c2c44674c1ee4c44bffb3bb4bf8d18f4bd7d3a24bc4f5494b8a0da94b7e19254b5c39ff4b4c21f84b3d951d4b3be9dd4b324e864afdaa424af5363c4aac91b14aaa9e514a9a338e4a9233bc4a83e2094a6ce8914a63ec7c4a526f0b4a39f392
  | 7, 1, 2 => 0x547c00d754633d5b54563793543f8c7753fa9a1453e6c53e53df4a4e53ca126d53bc09c153a3713e539c562a539479a15393cb5b5390bd08538ca0ca538acbd0537a3fdf537489695352bcc453513be15344d366533ea00453393e8e5333a639532e0c4552fb816b52f1fcf252db737152aa930252a23a7f529d6c165269a39e525c27f051e52d0d51e2d0a951da50e8518157ca5178c509515d7df151545c85513df4d45114d8be51090e1c5106db5b5105e32850ea390e50cb608150b50ed350b498e55080f0665080721750785f8b50536dd050334d515020d2a6501de071501acb265019d60e500e4b5b500c7d10500204e350000bd64ff51c3d4ff51c00
  | 7, 1, 3 => 0x5aaadeab5a7de6695a63bba35a0c89d759f2041059a7e59159774dcf5977250c596828ee5954e747594ce622593993dc59363c6359242dec58d2c33d58c4d70c58b7954658b11c2b58960a7e588568f5586a790858668b7c58654814585c352b58562f6a584a4dca5848306f58400ca65832b3a8581aabae5813d57c57f91c7657edd39857d8e42b57d2635857c4df3957bd5d8a57ab91cd57a199f657a1731c5763d8fe572cf43d57154df056ed68fd56c6637d56aac94256912169568226165676aabc55f215c155d4dbaa55b37a35559ebd0455960ad5555c2346554cabef554a462e55159a01550e8a7f54f96c5854e11d6c54d1be8c54cb86cd54b45059
  | 7, 1, 4 => 0x603d1b886031b5c660277d3a5ff0ac115fe92de95fc60ef65f82c0685f21f4a05f1bcb2e5f12d0385f0e538b5f0078f15eff33d75efe6fb05ef59d765ef315605ee2325d5edc8f075ed210545ebc0a915eb758015ea666355e9df9d05e9c31065e8c388d5e5ef7d65e5b3e065e58ad555e4491635e21f0ca5e10fc4b5df3249e5dbd18f05db2a1955daf11995d6a423b5d5468a15d0205625cf806285cf4a1d15cf072775cc9a8b55cbe73555cbd100a5cbc7fa95c90105d5c68f0bc5c2e08f25c23e8b55c2246c35bd7a6d75bd4258f5baa8d305ba09d375b9d301d5b8c06cf5b6c09305b5da5b45b418c325b0f39995b06bbfc5addf1855ac2251a5ac119ef
  | 7, 1, 5 => 0x65527ccc65496520652ce923650eaa0d650d3d8664fbc91364e1e69264d3b1e764bab158649c8eb0646ffe5064585b8b644e7f006438724d642796f464245b6963ff8ee963f0f8ce63dd361263b2f357638a29f06377e51663709ccc6367c2ca6359e8dd6345902e633aa9566325e11762f6adb962ebd1ec62e170cc62a41d0162a16126628d38836284c6266279ea4c62788fa5625de8a8625085176249b47e6247e47a62201ccc61f5dca061e32e4c61b7ba8461ace8d5619f1d64618da4276185d592617d8cf9617b1ddf613950fe61176485610f3d2960e7610a60db5cdc60db0296608bc57060717d99607158c5606412ea6060b675605c29816041696f
  | 7, 1, 6 => 0x6ba86e846b8941b86b8911bb6b6b1fdc6b569eee6b5535556b431bc96b3b6e906b3256186b179f0a6b1553676b08b0e66af0a5d06aaafcbe6aa5a3da6a2eeea26a1c7cc16a1915576a16d7ab69c0fe0769b636be699f3f40699b36706998470a6996e9bd692f23e268ba92c0687ef86f68534712684bd80e6840eb61682ffe44682f5edc682e4e8f68257c55681e21e76811aa4567ee7ee567c6ef9467a53099676842af676517c66740b5dc6731aa2167144c6f66f55a3266d2435466c163ce66b10c6b6691ad756678bd6d666b59dc664a88446632d3fc661bf17b6617e87c65fe031165f77b0365e463d565c3c9f065a776da659d3e32655d1ada65585c6c
  | 7, 1, 7 => 0x70c1052870bbe35870b2ccd070b1189b709817067088b29e7064efe07064942c70607ee5705dfec0705b176b6ffadb086ff5f3686fd261a56fbad0286fac10566fa3e6806f91e3286f8fec576f7e54136f75c9446f72baf16f14c4686ef6b8df6edca3a96eb25c516ea52efb6e9f5f6f6e9313e86e8cf9b96e86e64b6e8200936e5c04b96e5074246e3d37956e346bde6df66c186dbc4ed16db6b2af6d7e5ddf6d6a0c4f6d53a8e46d53484d6d50201a6d45a4446d1f548c6d0ee5e26d0724756cf845506cf4c4e46cf33d366cd0a0e86ccb6a5e6cc1d6d06cc18cb96c8f3b946c7296146c3f564a6c36fde06c154b3a6bfcaaae6bdffae16bdb18136bba7bce
  | 7, 1, 8 => 0x769ec028767ce675766efd5b766af356764b9b037631e303760cc74a760bc1ca75e1c3d175de675c75c75c7975b7b812757656b2755f069a755d7b007554f0a97554bede75458b2475427e2e753dc2cd75062bd574cbed6074c85e6474c6e608747f68f174729c5174336f74742a2e58742551ad7407869773fca99773fb495873eb2c9273e3502373cb02f873bb79b273b12aa3738d8fb673759cd97350c1ca7341d948733df1b873261b59731f76be730ef22672f5e0d972da743672cbf9c272c636a272afc430723f4bef7230cb5171e9c1d271e05e3171ccf4dd719997a2718bb264715cca5b712831c97121032f7107c2a570f462a470ecf81270cc3421
  | 7, 1, 9 => 0x7d50aa0a7d38b4017d1b0b717d12c4267ccaea677c9b73f57c9426e17c699c7c7c3da4af7c25a7057c2127907c14acd47bfbfe7a7bd838b07bd008707bc8392b7b8f27157b60aa307b5070337b25d5367b0ecc6e7b03f2897af140b67af0bbcd7acfb3b27acca1967abd142d7a97bb3a7a8e9cd97a715a857a590b287a459a0e79fd8aeb79e6b5d179e27f0779be8ad379b8917d798f52ba797f66a17921ccb87916f6cc78e77194789e7d92789226d97840cd6f7822b44c78217bf077f8983d77d2b3ad77c1357177a1a7137796e1dd777b0eac776fcc0d776a4909776954f277405f8777103555770db95876ef722076ca98f576c0e9ea76bd459076b82a39
  | 7, 1, 10 => 0x82f6975a82f292db82e432bb82e34ac582d14f7482ca5cbe82ba307682a4c4a482999ce18299624182949747828dcae78273ab5e825abb568249048d823405e8821836a581f7432b81f5a32981de602981c0082981ba0af481a59d39818974c3817f3c1b8170901a815565148143f48a8119fc698117f68b80f90b0e80f4d52a80e5bf2c80ca18b280bf45bb80b6ef5d80b5b88180a71b3480961872806322778015f6537ff8cf9c7fd51d3d7fc57c687faca0867f8bf2677f596e317f3727907f306f0f7ee720827ed0c9da7ec95df67e89efdf7e559e597e1a4d157e17669e7e15ff107e1320637e021ab57df4729f7daa277f7d8b95eb7d84bfa27d55d22f
  | 7, 1, 11 => 0x88894d10883eda6387f07c5387e21aac87d4037987bd15fc87b0a97487acf52a87a50d34878a6c6d87828fbe877fa4c98761c88b8735c6d3872769c087221c8c86c60da986b8e4c18685d534868088e98675dfaf8661d308865ad1018641a2728631b99b8617b3ff85f208c485edb4d385e1c08985c0961885a472b38592e91f858b64df858ad3af857a44f38568a649856354fc85350a84852bdd5984fe9ba284ec43c9849a2284848386a18460f6588456ec778431956d8419407084104c78840d25eb8407696583f2c5f383f1cd8a83e8341a83e34cfa83be7bb883947590837442f6835b43f2834aef6883397758832d69ca83186ff8831694b08303331e
  | 7, 1, 12 => 0x8e64f2758dd8f93a8dcda5bc8dba15c08db00d5b8d91afd28d8ff87b8d8952218d7d54958d7931c88d7781b08d65ac698d5a05058d42ddd28d18d3598d0b2d9b8d05739c8cfd40e38ce41f108caa1c7b8ca9bd398ca421d58c9cc6dd8c7786348c6de0fb8c5bbcf98c12d5988c0989848bf0800b8bc48ae68ba6582f8b9a798e8b938d358b5c8e788b4dec0a8b2f70718b1698f38af4c1158af0f7878af093568ac2e93d8abf38428ab4017f8a90b4748a815d588a6ef7a28a63a5648a60a9838a3d4df28a25138c8a0b10228a08899889ef249a89c416d589ab0437898742fa897b9bac897523b689321e03892edb8a88f058d688b0ef8e88ab584d888b7b6f
  | 7, 1, 13 => 0x94f469c594ea2db994d8486494ca586d94a54d3b948038179436335a9435982093f2c81c93d0360993c0d5bb939c8b9d93828174935f50c99332d106931ce76c930515f392d3808792a2e7d3929a28229268da60925327899236add6922c865a9229484492256b46921d8ebd9219d22491ffc9d991743169917422e1916774899158549b9136433b9133a81e911ec42b9106a26490fcda1890f68fd490d92eda90af83a8906d81f3906366049054b3fa902c09309026f7b7901b5e958ffa3a118fe1bb6d8fc709f08fa642a08f9c33908f716c878f68c0cf8f62c56f8f5c0add8f4a15e68f4853248f2ba2318f29e97f8f02257a8f0174a78eda0d078ec356df
  | 7, 1, 14 => 0x9a26007199e5b63299cb6c0599c8d4ec99bb887e99b83516999dafc2999d60d2999216a0996cccef995700de9950d5f3994af2ee993b84b59923bb4e99204e4e991da12498efc83098e50b4498c29c0a98a14b66988be9bc987fe7f69877143e9874c2ae983e203698312fa0983032e9982db18c98162aac97dbaa8097d1a2e497ad430897a8cf7e977f89469742a819973c49e6971ab2449710db7f96ff58f696e7e98296a3c0ca968b32739689eb86967ca59d9676e3309664abf6965f73b9963b09119634a6e9962ab2d5961ffb69961a681c96035e7b95ff2fd295de622c95bc6abd95b0974095aecf79959a8f669582dafd9569146a95543dcb950a7f22
  | 7, 1, 15 => 0xa0f5b37ba0e6ad51a0de20fea0ce66eca0a61e8ea09183f6a07c5a42a06e1c51a063afe4a00de36fa00d58569fdea4159fc7eb7c9fa6be359f4819769f46302e9f4563bd9f39ebfe9f2a81a59f2587849f0f67b39efa6de19ef8bf359ef6cc5d9eee88b89ea394dd9e9e07699e6fc8d09e5042839e2caad79e1c05469dfd24bf9dfa760e9df466679db419929da8dc649d9be5549d69d5ed9d6576ff9d5c7cef9d41aa449cfbfa529cfb26b19ce453229cafd2e69c5f4bfe9c4be7d49c37d6a39c35276e9be296649b303b489b0ab2bf9b0549c39afea4f19ad49fae9ac91e6b9aa53e359a96cbbc9a7d5a6f9a6b50229a6a28029a54752c9a43fca79a39ee34
  | 7, 2, 0 => 0xa7723af0a76ba6e0a75c89b6a7488dc1a70a66f7a7080d8ba707f231a6f27b9aa6b872c2a6b763aba6b081e2a6a4e726a6964d4aa694ae24a672b25da65dc440a622e897a61d3907a60ada00a5f94bd1a5e36d76a5872204a5688da3a5303e2ca52918f7a5234e38a50999fca501d289a4cb8ceea4b8f01ca486e68aa486b769a474abada460516ea4308bf6a426534ea41496e2a40a1ae1a3e62ff6a3cffb2aa3c6aa9ba3a06406a36b9bd3a32b9489a31c4f02a3035efaa2f4e6f4a2f2ffb1a2c7655ea29cabcea288a405a26286d2a2321867a230c005a227dfbfa20fc9d2a1d23178a1c3849ba17e4f08a14c212ca1347780a13113e1a10ddb42a1066305
  | 7, 2, 1 => 0xaf0b0d34aeb7e761ae80af76ae805207ae6e2bebae66c00fae43e544ae2fa827ae2513dcae0d600fadede015ad5d3dd1ad5620caad4cd2f0ad160ed5acc9dee2ac9fe067ac5b7368ac4f7fdcac3b2906ac357f72ac278da7ac027770abd6f648aba8d072ab9e97caab6e59a5ab48307bab179b46ab150e5faacf6e46aa9bfc44aa76efaeaa766299aa642d2faa51c148aa4e1b35aa3183a0aa25925aaa168c30aa0c86e3a9ea0fd3a9c7575ea9c69597a9c59051a9b44cefa9959151a9800632a97bd0f0a8fd37a1a8d7c720a8a20eada8918c11a889e67ca8861fbea865b9a0a84a87a9a8331011a8215c26a81ffed9a80614eda7ee2214a7cde648a7a01264
  | 7, 2, 2 => 0xb955b6b2b94bd3d6b94774e8b93e7ad8b9335735b92ffac0b920d056b8dd91f8b82cbfaeb7eb4bbdb7925925b7691536b7254cbfb61416adb5f33314b5d3f0e6b5a72f68b5994a71b58ea87ab57f5ebbb5603e00b53514f0b5024c37b4f78cb3b4d2edd0b4a0b907b481de0fb46de7a5b3e3850fb3cdeab0b3a71e2fb37b3b19b345261cb313ac58b2e51593b29b4f09b25ea9ecb2363889b21591b6b1dc71abb1c06015b1bed1a2b1ba6f99b1a9c81cb1a20788b18a2d4fb11aa89ab10d209db109c428b0cff143b0c28e66b0ac5656b06f4d7ab05f61b3affcbac6afe9b997afd7792eafd4c605afbd70a3af99a0a2af85dbddaf49c628af470f5aaf0cdbad
  | 7, 2, 3 => 0xc116e003c0ec0a8cc0d9562ac0a9409dc06f784cc06599fdc052f646c04ab8afc049159dc016d686bfe154c2bfd5d804bfa8a884bfa1363dbf7b3213bf3bb63bbf38ba77bf186c74bee3f5f8bee2fcc2bee041a8bed95dfbbed4fd9abecbf260bebb5747be93d396be8e2de0be7ea9b7be65828dbe310e58be276b92be02ccafbdc28569bdb4df12bd7f39bcbd7a070abd78ed33bd45cc2abd1f001bbd0ecababd019e76bce860eebcbacba5bc99dbdabc16c0efbc13fe31bb3752cdbb3241b6bb2b205abafda935baba0c2ebaa01ff9ba836228ba6f546bba5adb25ba433d15ba314c63ba027736b9e9bf4cb9be5685b9a11dd9b99f2c59b997e18ab97614f3
  | 7, 2, 4 => 0xc92ec362c919c990c917ee48c8f80cbec8e9be9fc8cf7735c8c5ae85c88f247fc88ac2ecc83d7151c811ee8ac80d140cc7efa1c9c7b2cb8ac7ae6948c786218cc77f7023c74d8acac71b5601c6cf6680c6ba0a2ec691adf2c6859db4c668dc4bc63cda27c60ba4dac5c54483c5abfb66c5a03da2c59bffbac5405490c5328a2ec50ea984c5099e05c495fadac47389fac45a3856c44bd675c43a7b5ac3afe431c350af36c3496254c33e879fc33e64bcc338dc2bc32d60ccc3221652c31e9131c31e3be6c30b2a76c2b55f32c2b42f0ac23fe016c23efe47c21e24a0c1f1e5f6c1d99248c1bea019c19fa9ccc185ff9ec16203c8c15a8e8dc15a6490c1224b9f
  | 7, 2, 5 => 0xd3ef5c65d39e5626d362f120d34b131fd346c2d4d32763f6d31a0065d315d400d3105dc0d2d1607ed2aca99ad29e2075d27bdd38d26903b9d25441e1d2481c07d23370f0d21eab98d1dbef04d1d38680d18c7863d1818286d162fed2d141cd69d141046bd101c4a6d0c442d5d0b25d60d0b059c7d0993c39d07d69a9cfddcac6cfce0279cfcd344dcfa97c9dcefb9a1ccedbda45ced02866cea9fb4cce73964cce6d042dce3df04ecd6ded3accfca683ccebc211ccbe652bcc81e281cc806eeecc065d57cbf42479cbac8da7cb474ececb443362cb2d36f1caa75b4dca1809e8ca030f2ac9a9074ec9a2f1d9c99b4214c988f08bc96f0e2dc94f99c7c94bfe59
  | 7, 2, 6 => 0xde975d1bde8d4354dd5cdcc4dd45e973dd417021dd2c1a2fdd282433dcac7a05dca9da2ddc6945a2dc5e4136dc528d09dc31f180dc2cb698dbf56012dbf2eb09dbe460eddbdfbbc4db6fbfdbdb566887db51d932db4d9a8edb4036fddb28f919dab0fc18daa50fc7da92ddb1da7fb20cda7dd4f7da60a632da31a385da2117ded9f4777ad9f421b4d9e4ca98d987ba0dd97f4771d94ae4b8d8f3f5a4d8a043c0d87bd9c3d86c44abd7dc2cbfd7daa089d7b37ebfd789467ed76bda10d716332dd6821de2d627f2c2d60f6a6fd5ceef0ed5bc0c56d5975e23d5240358d511f8a9d507dff3d501ed9bd4c6cc32d4721c6bd4677748d461d566d45c4471d40fbbd6
  | 7, 2, 7 => 0xea51491dea1c1e4ae9eeddf4e9c80433e9c1d351e9a0ca81e95fde9de9544612e8e614f5e8dfed49e8d52da2e8bf0af1e89e0566e8626cd7e84560a7e7e7ddafe74661c3e7436b07e71aa12de673bb2de65c5eeae5fa07d1e5c7a61be5c2e0f9e58e2015e57ae65be54b354ee52dfc42e51c2d9ee4ebd5e3e46f13c8e42e046fe4057a92e3ef11f5e3793f7ee366d097e34733b7e32f88b3e31da3e4e3083a21e2b16469e27d9ce7e1e54d20e1ca715ee1bbc094e1af69a2e1a57e09e17a93e9e165d21de12e0f7ae10a3683e0fffe89e0cae1c9e03c6d60e03c363fe01f2dfddfa9a2e6df9eba6adf4fc9b8df1aa219dedec603debfe766deb6c1abde9a1d2d
  | 7, 2, 8 => 0xf5bc8497f577abfef564909ff4b87cc3f4a3c2c0f449e93bf40ed26bf3fe2488f3f3b6c3f370b0aef35e222af333686af3270696f2fb88fdf2b3b758f2897d75f27f04a0f26682cef25ccd00f1ed40a6f1bbb53ef14f85fdf14aa534f117e931f0d04f16f0c27a58f0a089aef0541a54efeb696bef92d944ef6c985bef5ed051ef536b2dee9aa52dee92e5a9ee769d0eee5ddb21ede183d5edb58469ed9465b5ed7d909bed6fc009ed5de34eed46d28eed407bb2ed3ffdcced23cb52ed17eb5becea0340ecdac7b7ecc9dbabeca640beec96300dec5f6792ec5ae7b3ec4469d2ec353305ebd5e80cebbfc8afeb4eee03eb4bdb72eae48884eaaf5929ea92c919
  | 7, 2, 9 => 0xffe49886ffe45596ff659195ff5dc947ff592837ff53cf48ff4000bfff315458ff2931a0ff222d2efebd21d0fe5d207cfe59c407fe2f296afe092acbfdd41e34fd91678bfd6a6ecefd038caefcebcddafc86c703fc5b0d13fc176758fbcee146fbcd67cefb88b390fb84492dfb80b853fb5d5feefb4b76e6fb3ddff4fb31c7a1fb18f2ddfacf74dbfab098a7fa96db16fa93bc11fa604200fa3e9f04fa08ab8ef9eef410f9b9d424f9aec97af987d153f96a801df9293515f9181a49f9087936f89033d4f8492017f842dc32f827b410f7fc1e88f73f5afdf72ac186f70b1dc0f6cbd0cff6b73021f68d18c3f622cf18f5f9ba8af5f22a52f5d61f9d
  | 8, 0, 0 => 0x911ff3a08de546608cef73c085109eb0811858f07e5fa2607d5c2b707b677c3075c2f200715c43206e4981806d083ad06c9779006bad77106820fe70635c33f05f76e9c05ae0c3d05949169057cbf8d054da46405434a310528621e0517e1d804deb48f04854f56043e3310040f32a304089e2d0403650b03d09c0d034d20c8033246f00324a0300322261e02ee469b02eb63fe02eafacf02dea85902dc1db702dbca0502d61c5902b7f01402b76b2102aea2cb0299fee5028db085024b3ee402478c92023b976d021acad801e9c04b0178fef60169a9580168904c013fe02d01262ca10102141d010095d300bef9f4009b8b56007db7c5003ac6fa002aaa10
  | 8, 0, 1 => 0x13a0d198138b3b28137ace4f1337430a1308435312ba980212a926da12a75c8f129425101263ee7c1259c16a12461aeb1241de191201114911cee91011b8143711aa38351118420910f80bf110ddd07410b6c3b510473bb810150ca10fb9a0a80faad39c0f3a1b830f12632b0ee8ab340e6d54710e6952f40e2ab6fd0e26378b0e15cce70df9407c0df5bf9b0defaaa20dc6d3e20dac600d0d9a9c3a0d6c942c0d4184630cfef5ca0cea37a50cbd555c0ca9396a0c98ed460c76df7b0c2c66f30c2c436e0c17499c0be3d3750b9c28ab0b776b710b3b31250aca06e90a9ce4ac0a18d60d0a12436109dccee009c6793a09adfdc109a3ae72096ffb3d0943fbe0
  | 8, 0, 2 => 0x1d84fac61d7f10dd1d5b13751d488e701d1a782a1cbc9ba11ca9a8741c2ed5a11c1ed3891bdaa6871ba532061b77c9541a96b1321a884bb01a826be91a3bc1f01a1c5a4919ff83a319ae5d4c19a4387a196775a7193058b319198c8f1914432d18cbd48c187d36d01847c24f1803737217d51b6317c160be1788c5c2176e6ab4175cf48f1756166a17530f0917444dc0173899c31723181816facd5c16fa5eb716f7e39616d0c7c7167ec34116630cd11660efb01650ed9516494ec0161e799215fd9d4c152d660a151583ee1512e0b614dc55b614ba1d86149220bd1462620b145b1eb61454950b14527a061442d34b1437ccfe14124b1013ff84d813a97467
  | 8, 0, 3 => 0x27f6251c27cfb1eb27bf0f6227ad0268275b3af827346c0e26f352d826e0c83a26ddaade26dcfbae26d430e326cf475026b18b552695b284268ec42c268a3f53266450a3260b0c3025daae3625d95e232581b7d72566382625209cf524ee3e6824bc570d24bb817424b48fda248e050d23daea9423874926234f163d2332ccc822f7c21b229c3a76227d3e7f2251ed7a21da44e021b2ed8b218ac360215a702d213f5c44213e20f3211f5f672112e16020f043e820e04d4820d5110a20bd085a207ecaf0207763d5206a0044205c46b320132d7f200e37031ffca9791fda8b651fcfff6f1fc764931fc006cb1ee029911e6933a71e477a791dc932111dbc920e
  | 8, 0, 4 => 0x310e7b6530c93f5d30716f72306da3c3305b635a304a467e300e1d212ff4185e2fcb1e0d2fa162ab2f7cd0692f4004792f16a1f32f0286ff2ee2db502edfcd5f2eca93c82ec17cb72ea8a5392e9ca0882e897d552e823b4c2e7e0f592e63d5782e58124f2e57ff2a2e3b84402e23dc022dab697d2d8c361e2d51a29f2d4190ea2d0e1cb22cc5843f2cba46602c7ef51c2c2ded032c2816df2c0fe7452b9b85722b856b992b75fe822b6e7f0e2b5903602b2f19e32ada5f492ad939f02ab0bce82a8a4f0c2a83b6552a5a9d562a4b418a2a102c272a0824ed29f582fb29a28ce82986f80a2936cdda291e07b22901db47286e4080285348c62800646c27f63607
  | 8, 0, 5 => 0x3d95fb063d7edbad3d72e95e3d67accb3d627ab43d569eb93ce2d9233cb6ae303cb21f853ca36b0c3c8a0aae3c23007c3bbeb4ae3ba7d3433b88ba6b3b58b66c3ae465943ac692033a43c70639e74fa339a63f4c398d5dc5397a255d39788309393aaea738c590c538c11ae538b6ac54386cd658385d31a03830d7d7380fac3e37a8cde7379a84e03787f12e37609ddc3733e5df36ff42a136c71d3636b848f536ac83c13661bad83614e8793603ece335de5a3d358be7ea358636633560d2583519f87c3519541b34c6292334acde0b34990fd0349661a2348e95213437cdec342186b833f51d4733dfe6ae32a9eced329d74303228d78d31a17bd4319e1f5f
  | 8, 0, 6 => 0x47b12b9a479f402d478e9ee3477438174758ab6d4709d4034701a65346a2c83d4692599346705dcf466c4cf545e9e9de45c2cc4b459ed94e45991ff64543ec8d4535669c4500059b44ee938d44e3d93044982e39448f5adc445b1d9f443546af44221c404407300044014fab43b8e5d243a065bf42d68683428c7a27425fffc64252fb2d424d096d4236ed79422ed46441bf669b41bf1107413d9bd44131cd7940ae1274408e069840653eee406497264050d222404048da403dd541400b2bce3fdd6ba73f8a0b473f5d48273f4c0e493f4306ce3f282ecd3e936cda3e91b05b3e90b1373e7f8e113e7f8c7d3e7e385f3e5da76b3e0e62413ddc8ade3dd90faf
  | 8, 0, 7 => 0x53d64c3c53ca126d53bbbf2d53ae5b9c53a22b01539c562a5393cb5b5390bd08535e873a5332842b532ddfd552a92718524ad7fd521b2eb2520e5e7a520c64d851da50e851d8e42651b7968351b744f2518c4d5351849b6350e66f3450d7cfa250caf33550aa01c8504c646e50334d51502a7bd14ff91ba44f7ce81c4f3491e24f336b684ed92e994ecc7fa64eca08084ec8fed54eb7cd2b4e5b254e4e34d9c24e1706314e0a7b6e4ddaf9584d801d484d171dca4cc8f7374cb6355f4c02649e4be28b314b324e864a1f2c404a04bea349b2ad8e498a43ab497de28c49707ee349676737490ead1848fc490548d8b36f488cf5824883cb304860f30547fd5239
  | 8, 0, 8 => 0x6274577c6213b42e620eef2061c3525a61bc410c61ab997c60d091766086997c607158c5606359fc6013d87c6012f0585fd1c9f85fc1b7965f7121b65f6cf9f05f5111195f43d1925f21f4a05df79d905dbe5c975d3064315ce6e8405cbd100a5cbc7fa95c9d16c95c62630a5c5e82495b7ab6dc5b38b1d45b1deb485b1067085b039c385aa870b95a72af205a40a70d5a3b9e4f59c6caaa597c434d596058fb595374a55949aab4593c9b3d59242dec58f02ed758b268835848306f584337b1581aabae57ab91cd565d03ca55b59862559648d2557f4892556b286a55613e35555c2346547c00d75467422554609cf0542862ec5414825253f1aa2753e6db4c
  | 8, 0, 9 => 0x6e6e5f766e6a60f66e6579ef6e28c0ec6dfeae696daf3c5c6d30e6326d28e9ad6d1fff4e6ca0bed16c70d3df6c4e04186bfdc3fe6bdb18136ba86e846b9bcefb6b76d8196b435b7c6b080a386afb50c16aed829d6ac494926aaafcbe6aa1af526a5034856a3c525c6a249a8e6998470a695025cc69136428690996a968f2c18f687ef86f6869f7c6682e4e8f682dcdeb68109c106805c5e067f8009067dabcfa676a082a6752edc8672df7586714f0996691ad756678bd6d65c67a1165a776da659eaf62659d3e326586b6a365800aac65146ca16507b92064a37794644a5e96643cc6b4642b574f63f0206f638ea1d6636b69c76334808f6329d2d06284c626
  | 8, 0, 10 => 0x7b1b52c47afdccfd7ae274e07ad2fa3b7a9d06c57a4e2f5b79f6311179b8917d799fc68079820197796c4c64793ff37e7916198278ef4fb678dd7b4e77f3ebc277d3b634779f78f777628da677612f26775cb4c5774b8b3576c0e9ea7698c15a765cbcf276406ec375eff8c975d572f4759509b1755e413675381dd4750cb53a74fd0247749a4dcb73999f3e7385e1e17384a432737be3b073781e19731f76be72ce669f72804eb4725ba5407215bdff71ee5dac717cc01d7164b0b8712ee14f70ecdcf270b744b6708ba8a47082cca77027347b7005765c6f858f716f655f4e6f46507a6f3c570e6ee9ecc96eaed2e46ea3d7556e9f5f6f6e9b13026e8cf9b9
  | 8, 0, 11 => 0x85deff3c85530208852bdd59851eac40851c18d9851b6eaf84cd344b84920acf844f428083d1bea183cb91db83be7bb88377a8a98341a3de832d69ca831cfb2083186ff8831694b0830f96398306542582cf51f182acae5f828dcae782279613821e90a481e855ba81c1873f81be514081bad524818177b28179351a812dc2748119fc6980fc28d880787b698077360a803be6737ff4d7ec7fae19de7f71c1cd7f6632907f460a747f167e787ee720827e1105d67de4e8ee7dbb6c6a7d919a2f7d84f1d57d3f3b3f7d3b6d777d19c6537cfb20fb7cf5e2417cabc28f7ca8da047c6a26ef7c4c8e167c498c377c1d0ec77b9e54b17b8b841f7b60aa307b30fad6
  | 8, 0, 12 => 0x94f14af794e1456594ca586d9490bc239476451593fa54f093f2c81c93b5b41d935998129327de5c9306496c9237a047923333f092328f1190f0a43990af83a8904ca6759001bf398ff94e328fcb96ca8fc82acd8fbbf3538f62c56f8f1fb07a8e0535d48dd2ce8e8d523e618ccedadb8ca421d58ca3ec308c93b32b8c8084b78c6889448c64ca908c57ad0f8bf7f5398ba8622b8b98d8898b5f07068b4666368b35ccd18aefed258ac2e93d8a90b4748a7f8ede8a77d89a89e7bdd7899a64fa8947257c892666e88901fd3788f058d688894d1088646b3988266fdd8743458e86e0b18286d51860869bb7eb868088e98675dfaf865b96c08613027c85e721cd
  | 8, 0, 13 => 0xa841bf25a7cde648a797c631a75c89b6a6a4e726a68edafca663d216a3f1eaf8a3c6aa9ba366ef7ea363f292a2d8cdcda29cabcea276a829a234e0a6a2267fc0a20ec490a1e3bac7a1b09ccfa1a21f11a18c4428a17c1074a153821da0e658b4a051e8ad9f7d9ce59f679da79f23bd389f1f736b9eca601c9eb3c21b9e96d8a89d69d5ed9d6576ff9d5c7cef9cdca2629bc353c79b62c8209afea4f19a273e379a00492899f2436699d608cd99bd18c5999d60d29940737d98ebd23298e1998a98c4b36b98a979c0988be9bc980558699803a61a97ecdbc797a1696a976d82089702ad6d96f2c95b96eb215296e5f10796a4298495de622c95de163295d3cb0f
  | 8, 0, 14 => 0xb7b256f2b7983f19b777bc68b7691536b6b3652cb684263fb65ccb50b6093c20b5d2263fb5c71c57b57f5ebbb551f4f9b512b262b50ec0e9b49ff7cbb45e57c1b3fd06b7b372a881b35c780eb32158e6b2e4ab56b2b31539b2a1668cb266b1ccb1cf5d5cb1b5c8f8b109c428b0e5306fb0ce8b8fb0c3434eb0518e1db0251a08b010836eafd4c605afa484a7af611268af558f78af0d63e7af0be1c3ae50468ead8cfd08ad21c9d7ad160ed5ad0d6e34acec7bcaacbe482dac93d171ac5b7368aba9146aab8d2616aad90e69aa894ff6aa6f049baa6c6f07aa3e35e8aa366535aa25925aa9aaa0dba957277fa8fb831da8f7ad22a8d8a5a5a8918c11a8539c17
  | 8, 0, 15 => 0xcc806eeecc75eb0bcb7950a0ca45e220c9ff203cc94bfe59c922bd84c903c7c0c875cf5ac80d140cc7f1dfa1c7e10007c74d8acac72fb739c6d16af3c6cf6680c5e1b2c7c5e1a83fc5a244b0c4fc7cbdc4f1de3ac49b8b14c45a3856c4359a00c414ef5dc3e33f38c330b7d0c30c6accc2de70d9c2c53a79c2b55f32c28ceee7c26536bec2629171c1ebfaebc18cddb7c1160341c0f598e4c0c81df8bf09e731bee26431bed99bc4be319d8abe074495be02ccafbdd50fccbdcf4275bc8c56edbc482150bb907fc8bb6bac35baff3c3bbaba0c2ebaa01ff9ba6f546bba4f3b00ba14993bb9c81901b9c75bb9b9c5c453b95d1008b92ffac0b87d00eab81625ac
  | 8, 1, 0 => 0xe58624aae56085c5e4ec1d14e4de3da4e44e1f80e3f42963e35caca2e23ab21fe0f45e4ce07d88fddf4fc9b8de206a28dd3a4f2ddd1b87dcdbd5e769db28f919db26e1ccdae9c892dac44a84dab0648dda92ddb1d9fbae88d9f421b4d9e9427ed9a7aceed93226f5d86e54d6d7c7d879d786fb39d74533b6d733b366d6e13a24d6c6766bd6821de2d61a6d80d58bc289d5240358d5210a12d4721c6bd431282ad3f49867d38dc7e9d38d4efad34db8ebd32eff1bd323b9eed2a6088ad27bdd38d27764b4d1d38680d141cd69d121be80d0c442d5d0ae3145d07d69a9d05f9618cfddcac6cf11871ece97f99ace430049cdf635b5cd1814d2cd0609a4cc870785
  | 8, 1, 1 => 0xf8569dd9f79e93aef79e3913f789ddc8f73f5afdf6cf852ff6cbd0cff6c728f1f6a54c35f5f9ba8af5e68b79f5d61f9df58b264df505fe05f3a9d662f323236ff2e5e2f7f29b8a09f2952b09f2856649f1510f57f140b158f0a6a2ddefef8ad4ef588117ef2d43f7ef10fd04eeaaf501eeaa3e3bee5ddb21ee54f5afee3a3cc0ede47b51ed5de34eed255372ed17eb5bed1325c0ed03bc69ecc9dbabec96300dec745618ec5f6792ec446603ec419401ec3d5de6ebaadef3eb1ce68deb042c7feaf38507ead76f67eabfac5feaad708eeaa2e25ee9f78481e9ac6b64e95dada5e91e72fee8ac3efee7742531e7552bd5e7504907e6dcb133e627e009e58e2015
  | 8, 1, 2 => 0xffd6274cffcc1d6bffc4ca46ff659195fe5d207cfe59c407fdbc9e2dfd8d6799fd87f4e4fc9059b1fc1e5062fb516f64fb3ddff4fb36feecfb21d17afb156c09fad3862cfa91e622fa13c1d8f9885157f969a393f966e7f0f916f87af8680b64
  | 9, 0, 0 => 0xfe59c407e7504907e3f42963d9f421b4d7c7d879d32eff1bd27bdd38d121be80d07d69a9d05f9618cf11871eca45e220c49b8b14c0c81df8be074495bc8c56edbaff3c3bafd4c605ad21c9d7ac93d171a8539c179702ad6d95d3cb0f93f2c81c8ac2e93d7b8b841f77d3b6347082cca76d1fff4e5c62630a5b7ab6dc597c434d4ec8fed546a2c83d4692599344ee938d448f5adc3e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c291e07b21756166a1241de1911aa38350715c4320403650b
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffaaaaaaaa0000000000000000ffffffff000000000000000000000000ffffff00ffffff000000000000000000fffff0f0fffff0f00000000000000000ffff0000ffff00000000000000000000ffff0000000000000000000000000000ffccffccffccffcc0000000000000000ff00ff00ff00ff000000000000000000fcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f00000000000000000eeeeeeeeeeeeeeee0000000000000000ecececececececec0000000000000000cccccccccccccccc0000000000000000cccc0000cccc00000000000000000000aaaaaaaaaaaaaaaa0000000000000000777777777777777700000000000000005f5f5f5f5f5f5f5f000000000000000055ff55ff55ff55ff00000000000000005555ffff5555ffff000000000000000055555555555555550000000000000000555555550000000000000000000000004444444444444444000000000000000033ff33ff33ff33ff0000000000000000333333333333333300000000000000000fff0fff0fff0fff00000000000000000f0f0f0f0f0f0f0f000000000000000000ffffff00ffffff000000000000000000ff00ff00ff00ff000000000000000000ff000000ff0000000000000000000000cc00cc00cc00cc00000000000000000055005500550055000000000000000000000000ffffffff
  | 0, 1 => 0xffffffffff000000ffffffffff000000ff000000ff00ff00ff00ff00ff00000000ffffffffffffffffffffffff00000000ffffffff55555555ffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff00550055ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ff00ff0000000000ffffff0000000000ffffff0000000000ffff0000ffff0000ffff000000000000ffff000000000000ffff000000000000ffccffcc00000000ffccffcc00000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000eeeeeeee00000000eeeeeeee00000000aaaaaaaa00000000aaaaaaaa00000000777777770000000077777777000000005f5f5f5f000000005f5f5f5f000000005555ffff000000005555ffff0000000055555555ffffffffffffffff000000005555555555555555555555550000000055555555000000005555555500000000333333330000000033333333000000000f0f0f0fffffffffffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ffffffffffffffffff0000000000ff00ff0000000000ff00ff000000000000ffffffffffffffffffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffff00000000000000000000ffffffffcccccccc
  | 0, 2 => 0x330033ffffffff00330033ffffffff0033003300ff00ff00ff00ff00ff00ff0033003300330033ffffffffffffffff003300330033003300ff00ff00ff00ff0033003300330033007700770077007700330033003300330033003300330033001300130013001300ff00ff00ff00ff000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f000300030003000300ff00ff00ff00ff0000ffffffffffffffffffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff5555ffff0000ffff5555ffff0000ffff00ffffff0000ffff00ffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000ffff0000aaaa0000ffff0000aaaa0000ffff000000000000ffff000000000000ffcc0000ffcc0000ff000000ff000000ff000000ff000000ff000000ff000000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa00005f5f00005f5f00005f5f00005f5f0000333300003333ffffffffffffffff00000f0f00000f0f00000f0f00000f0f000000ffffffffff00ff00ffffffffff
  | 0, 3 => 0x303030303030303575757575757575703030303030303030f0f0f0f0f0f0f0f030303030303030303030303030303030202020202020202020202020202020200ffffff00ffffff00ffffff00ffffff00ff55ff00ff55ff00ff55ff00ff55ff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff000000000000000000ff00ffff00ff0000ff00ffff00ff0000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00aa00aa00ff00ff00aa00aa00ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000aa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00770077007700770077007700770077005f005f005f005f005f005f005f005f00550055005500550055005500550055005500550055005500000000000000000033ffff0033ffff00ffffff00ffffff00330033ffffffff00ff00ffffffffff
  | 0, 4 => 0x1111ffff1111ffff1111ffff1111ffff11111111ffffffff11111111ffffffff1111111111111111ffffffffffffffff11111111111111115555555555555555111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000ff00ff00ff00ff00ff00ff00ff00ff00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00000f0f00000f0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0707070707070707070707070707070705050505050505050505050505050505030f030f030f030f030f030f030f030f03030f0f03030f0f03030f0f03030f0f0303030303030303ffffffffffffffff
  | 0, 5 => 0x33ff33ff33ff33ff000000000000000033cc33cc33cc33cc33cc33cc33cc33cc3333ffff3333ffffffffffffffffffff3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33333333ffffffff33333333ffffffff333333337777777733333333777777773333333333333333ffffffffffffffff3333333333333333cccccccccccccccc33333333333333337777777777777777333333333333333333ff33ff33ff33ff333333333333333333773377337733773333333333333333333333333333333333333333333333330000000000000000333333332222222233333333222222223333333300000000ffffffff0000000033333333000000003333333300000000333300003333000033330000333300003300330033003300ff00ff00ff00ff003300330033003300330033003300330030f030f030f030f030f030f030f030f030303030f0f0f0f030303030f0f0f0f03030303030303030fcfcfcfcfcfcfcfc3030303030303030f0f0f0f0f0f0f0f03030303030303030303030303030303022222222222222222222222222222222202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1313131313131313ffffffffffffffff13131313131313135f5f5f5f5f5f5f5f1313131313131313131313131313131311ff11ff11ff11ff11ff11ff11ff11ff
  | 0, 6 => 0x666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0a0a0a0a0a0a0a0a5f5f5f5f5f5f5f5f00000000000000005f5f5f5f000000005f5f5f5f000000005f5f00005f5f00005f5f00005f5f00005f005f005f005f005f005f005f005f005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5757575757575757575757575757575755ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff000000000000000055aa55aa55aa55aa55aa55aa55aa55aa55555555ffffffff55555555ffffffff55555555ffffffff000000000000000055555555aaaaaaaa55555555aaaaaaaa5555555555555555ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa555555555555555555555555555555555555555555555555550055005500550055555555555555550000000000000000555555550000000055555555000000005555555500000000000000000000000055550000ffff000055550000ffff00005555000055550000555500005555000055005500550055005500550055005500505050505050505050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c44444444444444444444444444444444444444444444444400000000000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff
  | 0, 7 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0f5f5f5f5f5f5f5f5a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ececececececececa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000999999999999999999999999999999998f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88ff88ff88ff88ff88ff88ff88ff88ff8888ffff8888ffff8888ffff8888ffff8888888888888888ffffffffffffffff8888888888888888cccccccccccccccc88888888888888888888888888888888888888888888888800000000000000008888888800000000888888880000000088008800880088008800880088008800808080808080808080808080808080807777777777777777777777777777777777777777777777770000000000000000777700007777000077770000777700007700770077007700770077007700770070707070707070707070707070707070
  | 0, 8 => 0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa00000000ffffffffffffffffaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aa000000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55aa00aa00aa00aa00ffffffffffffffffaa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
  | 0, 9 => 0xcc00cc00cc00cc00ffffffffffffffffcc00cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbffffffffffffffffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0afafafafafafafafafafafafafafafafaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaff0000000000000000aaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888
  | 0, 10 => 0xcccccccccccc00000000000000000000cccccccccc88cc88cccccccccc88cc88cccccccccc88cc88cc88cc88cc88cc88cccccccccc00cc00cc00cc00cc00cc00cccccccccc00cc000000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c00000000000000000cccccccc88888888cccccccc88888888cccccccc88888888cc88cc8888888888cccccccc888888888888888888888888cccccccc888888880000000000000000cccccccc33333333cccccccc33333333cccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc00000000cccccccc00000000cccccccc00000000cc00cc0000000000cccccccc000000008888888800000000cccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cc00cc00cc00cc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cc888888cc888888cccc888888888888cccc888888888888cccc0000ffff0000cccc0000ffff0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cc000000cc000000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000cccc0000000000000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 11 => 0xccffccffccffccff00ff00ff00ff00ffccffccffccffccff0000000000000000ccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccffff0000000000000000ccccffff00000000ccccffff00000000ccccfcfcccccfcfcccccfcfcccccfcfcccccddddccccddddccccddddccccddddccccccccffffffffccccccccffffffffccccccccfcfcfcfcccccccccfcfcfcfcccccccccccccccccffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccc88888888cccccccccccccccccccccccc00000000cccccccccccccccccccc0000cccc0000cccccccccccccccccc88cc88cc88cc88cccccccccccccccccc88cc8888888888cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000cccccccccccccccccc000000cc000000ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8800880088008800cccccccccccccccc8080808080808080cccccccccccccccc3333333333333333cccccccccccccccc0000cccc0000cccccccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000
  | 0, 12 => 0xececececa0a0a0a0ececececa0a0a0a0ececececa0a0a0a0a0a0a0a0a0a0a0a0ecececec00000000ecececec00000000ecececec000000000000000000000000ececccccececccccececccccececccccececa8a8ececa8a8ececa8a8ececa8a8ececa0a0ececa0a0ececa0a0ececa0a0ecec0000ecec0000ecec0000ecec0000eccceccceccceccceccceccceccceccceca0eca0eca0eca0eca0eca0eca0eca0ec00ec00ec00ec00ec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdddddddddddddddddddddddddddddddddddddddddddddddd0000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf8a8a8a8a8a8a8a8acfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0303030303030303cfcfcfcfcfcfcfcf0000000000000000cfcfcfcf00000000cfcfcfcf00000000cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cfcf0000cfcf0000cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00cf00cf00cf00cf00cf00cf00cf00cececececececececececececececececececececececece0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff
  | 0, 13 => 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaeeeeaaaa0000000000000000eeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeaaaa00000000eeeeaaaa00000000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeaa0000eeaa0000eeee0000eeee0000ee000000ee000000eeee0000eeee0000aaaa0000aaaa0000eeee0000eeee00000000000000000000eeeceeeceeeceeecee00ee00ee00ee00eeecececeeecececeeecececeeecececeecceecceecceecceecceecceecceecceecceecceecceeccee00ee00ee00ee00eecceecceecceeccaa00aa00aa00aa00eecceecceecceecc0000000000000000eecceecccccccccceecceecccccccccceecceecc00000000eecceecc00000000eecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee00ee00ee00ee00ee00ee00ee00ee00ee00aa00ee00aa00ee00aa00ee00aa00ececfcfcececfcfcececfcfcececfcfcececececfcfcfcfcececececfcfcfcfcecececececececececececececececececececececececececa8eca8eca8eca8ecececececececececa0eca0eca0eca0ececececececececec00ec00ec00ec00ececececececececccccccccccccccccececececececececa8a8a8a8a8a8a8a8ececececececececa0a0a0a0a0a0a0a0ecececececececec0000000000000000ececececccccccccececececcccccccc
  | 0, 14 => 0xf0f03030f0f03030f0f03030f0f03030f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0000000f0000000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0a0f0a0f0a0f0a0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f000f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f030f030f030f030f030f030f030f030f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000fffffffffffffffff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeee00ee00ee00ee00eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000eeaaeeaa00000000eeeeeeee000000000000000000000000eeeecccceeeecccceeeecccceeeecccceeeecccceeeeccccaaaa0000aaaa0000eeeecccceeeecccc0000000000000000
  | 0, 15 => 0xf0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f030303030f0f0f0f030303030f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f000f00000000000f0f0f0f0000000000000000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0
  | 1, 0 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0faf0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaafaaafaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5a0a0a0a0a0a0a0a0f5f5f5f5f5f5f5f50000000000000000f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0ff0000000000000000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fffff0f0fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 1, 1 => 0xfcfcfcfcfcfcfcfc3030303030303030fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0fcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcf0fcf0f0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8fcfcfcfc00000000fcfcfcfc00000000fcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0a8a8a0a0a8a8a0a0fcfcf0f0fcfcf0f00000000000000000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcececfcfcececfcfcccccfcfccccc0000000000000000fcfca8a8fcfca8a8a8a8a8a8a8a8a8a8fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc00000000000000000000fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecf0a0f0a0f0a0f0a0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccf000f000f000f000fcccfcccfcccfccc0000000000000000fca8fca8fca8fca8fca8fca8fca8fca8
  | 1, 2 => 0xff00ff0000000000ffffffffffffffffff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00fa00ff00fa00ff00fa00ff00fa00ff00f000ff00f000ff00f000ff00f000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff00aa00ff000000ff00aa00aa00aa00ff00aa00aa00aa00ff003300ff003300ff003300ff003300ff000f00ff000f00ff000f00ff000f00ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefeaaaaaaaaaaaaaaaafefefefefefefefe0000000000000000fefefefe00000000fefefefe00000000fe00fe00fe00fe00fe00fe00fe00fe00fdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcfcfcfcfcfcfcfcf8fcf8fcf8fcf8fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcfcfcfcfcfcfcfcfca8fca8fca8fca8fcfcfcfcfcfcfcfcfc00fc00fc00fc00fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcececececececececfcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfca0a0a0a0a0a0a0a0
  | 1, 3 => 0xff00ffffff00ffffff00ffffff00ffffff00ffccff00ffccff00ffccff00ffccff00ff00ffffffffff00ff00ffffffffff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ffccffccff00ff00ffccffccff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa000000ff00ff00aa000000ff00ff0000ff00ffff00ff0000ff00ff
  | 1, 4 => 0xffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ffa0ffa0ffa0a0a0ffa0ffa0ffa0a0a0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ffa0ff00ffa0ff00ffa0ff00ffa0ff00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff00ff00ff88ff88ff00ff00ff88ff88ff00ff00ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ff55ff55ff55ff550000000000000000ff55ff55ff00ff00ff00ff00ff00ff00ff55ff5500000000ff55ff5500000000ff55ff5500000000ff00ff0000000000ff55ff00ff55ff00ff00ff00ff00ff00ff550000ff550000ff550000ff550000ff550000ff550000ff000000ff000000ff44ff44ff44ff44ff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff33ff33ff33ff33ff33ff33ff33ff33ff30ff30ff30ff30ff30ff30ff30ff30ff11ff11ff11ff11ff11ff11ff11ff11ff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffffffffffffffffff
  | 1, 5 => 0xffccffccff00ff000000000000000000ffccffccccccccccff00ff0000000000ffccffcc00000000ffccffcc00000000ffccffcc00000000ff88ff8800000000ffccffcc00000000ff00ff0000000000ffccffcc000000000000000000000000ffccffc0ffccffc0ff00ff00ff00ff00ffccff88ffccff88ff88ff88ff88ff88ffccff88ffccff88ff00ff00ff00ff00ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff88ff00ff88ff00ffccff00ffccff00ff00ff00ff00ff00ffccff00ff00ff00ff00ff00ff00ff00ffccff0000000000ff00ff0000000000ffcceeccffcceeccff00aa00ff00aa00ffccccccffccccccffccccccffccccccffccccccffcccccc0000000000000000ffccaa88ffccaa88ff00aa00ff00aa00ffccaa88ffcc0000ff00aa00ff000000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ff880000ff880000ffcc0000ffcc0000ff000000ff000000ffcc0000ffcc00000000000000000000ffcc0000ff000000ffcc0000ff000000ffcc0000ff000000ff000000ff000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffaaffaaffaaffaaffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000
  | 1, 6 => 0xffeeffee00000000ffaaffaa00000000ffee0000ffee0000ffee0000ffee0000ffee0000ffee0000ffaa0000ffaa0000ffee0000ffee0000ff000000ff000000ffecffecffecffecffecffecffecffecffecffecffecffecffa8ffa8ffa8ffa8ffecffecffecffecffa0ffa0ffa0ffa0ffecffecffecffecff00ff00ff00ff00ffecffecffecffec0000000000000000ffecffecff00ff00ff00ff00ff00ff00ffecffeca0a0a0a0ffa0ffa0a0a0a0a0ffecffec00000000ffecffec00000000ffecffec00000000ff00ff0000000000ffeca0a0ffeca0a0ffeca0a0ffeca0a0ffeca0a0ffeca0a0ffa0a0a0ffa0a0a0ffec0000ffec0000ff000000ff000000ffddffddffddffddff00ff00ff00ff00ffccffccffccffccffccffccffccffccffccffccffccffccff88ff88ff88ff88ffccffccffccffccff88ff00ff88ff00ffccffccffccffccff80ff80ff80ff80ffccffccffccffccff00ff00ffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffccccccccccccccccccffccffccffccffccaa88aa88aa88aa88ffccffccffccffcc0000000000000000ffccffccffccff00ff00ff00ff00ff00ffccffccffccccccff00ff00ff000000ffccffccffcc0000ff00ff00ff000000ffccffccff88ff88ff00ff00ff00ff00ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00
  | 1, 7 => 0xfffcfffc00000000ff00ff0000000000fffcff00fffcff00ff00ff00ff00ff00fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffcf0f0fff0f0f0fff0f0f0fffc0000fffc0000fffc0000fffc0000fffc0000fffc0000fff00000fff00000fffc0000fffc0000ff000000ff000000fffafffafffafffafffafffafffafffafff5fff5fff5fff5ff00ff00ff00ff00fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffa0ffa0ffa0ffa0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0fff0f0f0fff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00fff0fcf0fff0fcf0fff0fcf0fff0fcf0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffaaffaaffaaffaaffeeffeeffeeffeeff00ff00ff00ff00ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffeeffeeffeeffee0000000000000000
  | 1, 8 => 0xffff0000ffaa0000ffaa0000ffaa0000ffff0000ffaa0000ff000000ff000000ffff0000ff000000ffff0000ff000000ffff0000ff000000ffaa0000ff000000ffff0000ff000000ff000000ff000000ffff0000ff0000000000000000000000ffff0000fafa0000ffff0000fafa0000ffff0000f0f000000000000000000000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000ff000000aa000000ffff0000aaaa00000000000000000000ffff000033330000ffff000033330000ffff00000f0f0000ffff00000f0f0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff000000000000ff00000000000000ffff000000000000aaaa000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfff0fff0fff0fff0fffcfffcfffcfffcffa8ffa8ffa8ffa8fffcfffcfffcfffcff00ff00ff00ff00fffcfffcfffcfffc0000000000000000fffcfffcfff0fff0ff00ff00ff00ff00fffcfffcffccffccff00ff00ff00ff00fffcfffcff00ff00ff00ff00ff00ff00fffcfffcfcfcfcfcfffcfffcfcfcfcfcfffcfffcf0f0f0f0fffcfffcf0f0f0f0fffcfffcf0f0f0f0fff0fff0f0f0f0f0fffcfffc00000000fffcfffc00000000fffcfffc00000000fff0fff000000000
  | 1, 9 => 0xffff0f0fffff0f0f0000000000000000ffff00ffffff00ffffff00ffffff00ffffff0033ffff0033ffff00ffffff00ffffff0000ffffffffffff0000ffffffffffff0000ffffffff0000000000000000ffff0000ffffccccffff0000ffffccccffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000fff00000fff00000ffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ffaa0000aaaa0000ffff0000ffff0000ffa00000ffa00000ffff0000ffff0000ff880000ff880000ffff0000ffff0000ff330000ff330000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ff000000aa000000ffff0000ffff0000ff00000000000000ffff0000ffff0000f0000000f0000000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cc000000cc000000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000a0a00000a0a00000ffff0000ffff00000000000000000000ffff0000fff00000ff000000ff000000ffff0000ffcc0000ffff0000ff000000ffff0000ffcc0000ff000000ff000000ffff0000ffaa0000ffff0000ffaa0000
  | 1, 10 => 0xffffaaaaffffa0a0ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffffaa00ffff0000ffffaaaaffff0000aaaaaaaa00000000ffffaaaaffff00000000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaa00000000ffffaaaa00000000ffffaaaa00000000ffaaaaaa00000000ffffaaaa00000000aaaaaaaa00000000ffffaaaa000000000000000000000000ffffaa00ffffaa00aa00aa00aa00aa00ffffaa0000000000ffffaa0000000000ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffa0a0a0ffa0a0a0ffffa0a0ffffa0a0ff00a000ff00a000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffffa0a0ffffa0a00000000000000000ffffa000ffffa000ffffa000ffffa000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff8800ffff8800ffff8800ffff8800ffff5555ffff5555ffff5555ffff5555ffff5555ffff55550000000000000000ffff3333ffff33333333333333333333ffff3333ffff33330000000000000000ffff333300000000ffff333300000000ffff0f0fffff0f0fffff0f0fffff0f0f
  | 1, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0fff0f0f0fff0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000fffff0f0ffff00000000000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f00000000000000000fffff0f000000000fffff0f000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeee00000000ffffeeee00000000ffffececffffececffffececffffececffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccffccccccffccccccffffccccffffccccccccccccccccccccffffccccffffccccaaaa8888aaaa8888ffffccccffffcccc0000000000000000ffffccccffff00000000000000000000ffffccccccccccccffffccccccccccccffffcccccccccccc0000000000000000ffffcccc000000000000000000000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00cc00cc00cc00cc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c00000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaffaaaaaaffaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000
  | 1, 12 => 0xffffffff000000008888888800000000ffffffff000000003333333300000000ffffffff000000000000ffff00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0ff00ff00ff00ff00fffffff0fffffff00000000000000000fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffccffffffccffffffccffffff00ffffff00ffffffcc00000000ffffffcc00000000ffffffcc00000000ffffff0000000000ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffaaffaaffaaffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ffaaff00ffaaff00ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ffffff00ff00ff000000000000000000ffffff0000000000ffffff0000000000ffffff0000000000ffaaff0000000000ffffff0000000000ff00ff0000000000ffffff00000000000000000000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfc0000000000000000fffffafafffffafaaaaaaaaaaaaaaaaafffffafafffffafa0000000000000000
  | 1, 13 => 0xffffffff00330033ffffffff00ff00ffffffffff00330033ffffffff00330033ffffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000000000000000ffffffff0000f0f0ffffffff0000f0f0ffffffff0000ccccffffffff0000ccccffffffff00005555ffffffff00005555ffffffff000000ffffffffff000000ffffffffff00000000ffffffffffffffffffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ffccffcc00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ffaaff0000000000ffffffff00000000ffa0ffa000000000ffffffff00000000ff33ff3300000000ffffffff00000000ff00ffff00000000ffffffff00000000ff00ff0000000000ffffffff00000000ff00aa0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000eeeeeeee00000000ffffffff00000000eeaaeeaa00000000ffffffff00000000ee00ee0000000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000aa00aa0000000000ffffffff00000000a0a0a0a000000000
  | 1, 14 => 0xffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00aa00aa00aa00aa00ffffffffaa00aa000000000000000000ffffffffaa000000ffffffffaa000000ffffffffa8a8a8a8ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffffa0a0a0a0ffa0ffa0a0a0a0a0ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffffa0a0a0a00000000000000000ffffffffa0a00000ffffffffa0a00000ffffffffa000a000ffffffffa000a000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff88888888ff88ff8888888888ffffffff88888888ff00ff0088008800ffffffff888888888888888888888888ffffffff888888880000000000000000ffffffff88880000ffffffff88880000ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff555555550000000000000000ffffffff33333333ffffffff33333333ffffffff333333330000000000000000ffffffff33330000ffffffff33330000ffffffff30303030ffffffff30303030ffffffff11111111ffffffff11111111ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0000000000000000ffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff0000000000000000ffffffff00aa00aaffffffff00aa00aa
  | 1, 15 => 0xfffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0ff00ff00f000f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000fffffffff000f000f000f000f000f000fffffffff000f0000000000000000000ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeee0000000000000000ffffffffecececec0000000000000000ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccffccffccccccccccffffffffccccccccff00ff00cc00cc00ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcc00cc000000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffaaaa0000ffaaff00aaaa0000ffffffffaaaa0000ff00ff00aa000000ffffffffaaaa00000000000000000000
  | 2, 0 => 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ff00ff00ff00ff00ffffffffffffff000000000000000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f00000000000000000ffffffffffffccccffffffffffffccccffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffaaaa0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffff000000ffffffffffff0000ffffff00ffff0000ffffffffffff0000ffff0000ffff0000ffffffffffff0000ff00ff00ff000000ffffffffffff0000aaaaaaaaaaaa0000ffffffffffff00000000000000000000ffffffffffccffccff00ff00ff00ff00ffffffffffccffcc0000000000000000ffffffffffaaffaaff00ff00ff00ff00ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffffaaffaa0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ffaaffaaff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff00aaaaaaaaaa00aa00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000ffffffffff000000ff000000ff000000ffffffffff0000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 1 => 0xffffffffffffffff3333ffff3333ffffffffffffffffffff3333333333333333ffffffffffffffff3333333300000000ffffffffffffffff3300330033003300ffffffffffffffff3030303030303030ffffffffffffffff2222222222222222ffffffffffffffff1313131313131313ffffffffffffffff1111111111111111ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f000f000f000f00ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0303030303030303ffffffffffffffff00ff00ff00ff00ffffffffffffffffff00aa00aa00aa00aaffffffffffffffff0033003300330033ffffffffffffffff0000ffffffffffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000ffff00000000ffffffffffffffff0000ff000000ff00ffffffffffffffff0000f0f00000f0f0ffffffffffffffff0000555500005555ffffffffffffffff00000000ffffffffffffffffffffffff00000000ffff0000ffffffffffffffff00000000ff00ff00ffffffffffffffff00000000f0f0f0f0ffffffffffffffff00000000ccccccccffffffffffffffff00000000aaaaaaaaffffffffffffffff0000000033333333ffffffffffffffff000000000f0f0f0fffffffffffffffff0000000000ff00ffffffffffffffffff000000000000ffffffffffffffffffff0000000000000000
  | 2, 2 => 0xffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcc88cc88cc88cc88ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffcc000000cc000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc000c000c000c000ffffffffffffffffbbbbbbbbbbbbbbbbffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaa0a0a0a0ffffffffffffffffaaaaaaaa88888888ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaaa00aaaaaa00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000ffffffffffffffffaaa0aaa0aaa0aaa0ffffffffffffffffaa88aa88aa88aa88ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaa00aa0000000000ffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a000000000ffffffffffffffffa000a000a000a000ffffffffffffffff8888888888888888ffffffffffffffff8888888800000000ffffffffffffffff8800880088008800ffffffffffffffff8080808080808080ffffffffffffffff5555555555555555ffffffffffffffff5500550055005500
  | 2, 3 => 0xffffffffffffffffffaaffaaffaaffaaffffffffffffffffffaaffaaff00ff00ffffffffffffffffffaaffaaaaaaaaaaffffffffffffffffffaaffaa00000000ffffffffffffffffffa0ffa0ffa0ffa0ffffffffffffffffff88ff88ff88ff88ffffffffffffffffff33ff33ff33ff33ffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff000000ffffffffffffffffff00ff00cc00cc00ffffffffffffffffff00ff00aa00aa00ffffffffffffffffff00ff0000000000ffffffffffffffffff00f000ff00f000ffffffffffffffffff00aa00ff00aa00ffffffffffffffffff000000ff000000ffffffffffffffffff00000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffc00fc00fc00fc00fffffffffffffffffafafafafafafafafffffffffffffffffaaafaaafaaafaaafffffffffffffffffa00fa00fa00fa00fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f00000f0f00000fffffffffffffffff0a0f0a0f0a0f0a0fffffffffffffffff000f000f000f000fffffffffffffffff0000000f0000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffeeaaeeaaeeaaeeaaffffffffffffffffee00ee00ee00ee00ffffffffffffffffececececececececffffffffffffffffec00ec00ec00ec00
  | 2, 4 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffcc
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ddffffffffff0000000000003ddffff9001000000000000003ddffc4ffffe00000000000003ddff32fffcda0000000000003ddf900fff0800000000000003ddf9009000000000000000003d9dfedfedff50000000000003d14fc4fc4fe000000000000039dbfbbfbbe7f00000000000031c2e32e32c5a0000000000003ddffffffffff00000000000039dbfbbfbbe7f0000000000002999da9da9a350000000000002999900da900000000000000014cf6ff6fffff0000000000003d56b56b565ca0000000000002d1d9cd9cd3a500000000000029db93b93b01f0000000000002910fff900f7f00000000000029109009000000000000000002910900900000000000000000291090090000000000000000014cf27f27f5df00000000000014462562565ca0000000000000cdf1ff1ff3bf0000000000000c1d1cd1cd3a500000000000000cb6ff03bf7f00000000000000cb03b03b01f00000000000000cb00003b0000000000000000089029029015000000000000000000000000000000000000000000006ffeff
  | 0, 1 => 0x6b6dbfbfc00003b6ffeff00006b000007c0cb03b03b01f0000006dbfbffddffffffffff0000006dbfbfe910900fffeff0000006dbfbfc0cb03b6ffeff0000006dbfbfc0000006ffeff0000006dbfbfc0000006ffeff0000006dbfbfc0000006c4ee00000006dbfb800000006ffee00000006dbc203ddf900fff0800000006dbc2000000006ff0800000006d37bd40000006edef50000006c13b800000006c4ee0000000618b168000000632c5a0000006dbfbfc0000006ffeff0000006dbfbfc0000006ffeff00000024993280000002564ca0000000c34a940000000cd2a500000000039fc000000000e7f0000000000003ddffffffffff0000000000002910900900000000000000000000000000000000000024993280000002564ca0000000c34a97ddffffffffff0000000c34a940000000cd2a500000001ac07fddffffffffff00000001ac07c00000003b01f00000000039ffddffffffffff00000000039fc000000000e7f0000000000003ddffffffffff0000000000003ddfffffff1800000000000003ddffffda9b35
  | 0, 2 => 0x500226dbfbfc0420126ffeff05002201ac07c0cb03b03b01f050022008802bddffffffffff05002200880280cb03b03b01f050022008802804201201200a050022008802804201201200a00000000000000cb03b03b01f00c0190c74a940290090cd2a500c01900640140eb03b03b01f00c019006401402900900900500000000000000cb03b03b01f001b6f6dbffffddffffffffff001b6f6dbfffc0006ff6fffff001b6f6dbc6000006ff6ff180001b6f0003dfc0006ff000f7f001b6f01afdfc0006ff03bf7f001b6f0003dffddffffffffff001b6f0003dffddf900fff080001b6f0003dfc0cb6ff03bf7f001b6f0003dfc0006ff000f7f001b6f0003dfc000000000000001b6f0003dfc0006ff000f7f001b6f00004000006ff000100001b4d0003dd40006c4000f60001b040003d800006c4000f6000124900028d6999da9da9a3500124900028d40004a9000a35001b6f0003dfc0006ff000f7f00030d0000c940000cd000325000926000152bddffffffffff00030d0000c940000cd00032500006b6dbfbfc0cb03b6ffeff
  | 0, 3 => 0x1201040410602d149449441801201040410600c1d1cd1cd3a5120104041060040404404418012010404106004040440441800ddbff03efdfc2eb6ff03bf7f0dc0fb03ec07c2eb03b03b01f0dc0fb6fffbfc2eb03b6ffeff0dc0fb6fffbfc2200000000000dc0fb6e53b802eb03b6c4ee00dc0fb03ef9fc2eb03b03be7f0dc0fb03ec07fffffffffffff0dc0fb03ec07ff34fc4fc4fe00dc0fb03ec07c2eb03b03b01f0dc0fb03ec07c2eb03b03b01f0dc0fb03ec07c2200000000000dc0fb03ec0002eb03b03b0000dc0fb03ec07c2eb03b03b01f0dc09003ec0002eb00003b0000dc09003ec0002200000000000d00e2638b1682c2032632c5a0d00e203880682c203203201a0dc0fb03ec07c2eb03b03b01f08c0d903640542a902902901508c0d9036405422000000000005806b01ac07c0cb03b03b01f05806b01ac07c0cb03b03b01f0d40b202c802826201201200a08c099026401422900900900508409002400002200000000000840900240000220000000000051b6f008bdfc0cb6ff03bf7f0500226dbfbfc0cb03b6ffeff
  | 0, 4 => 0x1b6f0003dfc0006ff000f7f0000006dbfbfc0000006ffeff0000000000003ddffffffffff000000000000291090090000000000000000000000000000003fc7ff1ffcefceff1ff1ff3bf3fc7ff1ffcefc2200000000003f07e61f98ee8ed61f61f63ba3ac79d1e74e94e3d1cd1cd3a532df7f1c77ffcc3d7ff1cdfff32dc721c77368c3d7321cdcda32c71d1c74e94c3d1cd1cd3a532c71d7dffffcc3d1cd7fffff32c71d1c74e97dfffffffffff32c71d1c74e971e2e32e32c5a32c71d1c74e96d3d9cd9cd3a532c71d1c74e94c3d1cd1cd3a532c71d1c74e9442d0cd0cd3a532c71d1c74e9402000000000032c71d1c74e94c3d1cd1cd3a532c4101c74200c3d1001cd08032870d1c34e94c1d1cd1cd3a53207041c10e83d14fc4fc4fe03207041c10e80c141c41c43a032c71d1c74e94c3d1cd1cd3a520c619186489483918918922512830d0c34e9440d0cd0cd3a53245141450600c34144144180204410104000083010010000012c11d047461442d04d04d18512030d0410e944040cd0443a51201040410603ddffffffffff
  | 0, 5 => 0x5fc9ff27fd77c2200000000005ac9dd27757556ad26d26d5d5571b6f249bfffddffffffffff571b6f249bffd4466ff256fff571249249aad54464a9256ab55709266dbfffd4462566fffff57092624997294462562565ca570926249972bddffffffffff570926249972a999da9da9a35570926249972bd56b56b565ca57092624997294cf27f27f5df57092624997294462562565ca57092624997294462562565ca570926249972800000000000057092624997294462562565ca5709260000403ddffff900100570926000040144625600010057000024982014460002560805209042411703d14fc4fc4fe052090424117014042442445c04d08e223891692c223223245a450822618b169042212632c5a450822208912b9dbfbbfbbe7f450822208912b1c2e32e32c5a450822208912904221221244a57092624997294462562565ca450822208912904221221244a32c71d1c74e94c3d1cd1cd3a51201040410603ddffffffffff1201040410602d1d9cd9cd3a512010404106004040440441800dc0fb03ec07c2eb03b03b01f
  | 0, 6 => 0xff6db6b6d972bf76b56b565cabae79d9e74e96f3d9cd9cd3a5bae79d9e74e9462d0cd0cd3a5bae79d9e74e94220000000000bae79d9240402f3d9cd900100bae4909e74202f3d9009cd080b227049c10e82d149c49c43a09aa38d8e34e9670d8cd8cd3a5ba65949650602f34944944180ade4fb93ec07ebfb93b93b01fade4fb93ec07c220000000000a5a46b91ac07e9db93b93b01fa86490ffffbfeb30900fffeffa86490ffffbfc220000000000a86490ffffbfeb30900fffeffa864909240003ffffffffffffa8649092400016ef6ff6fffffa864909240002b30900900000a864909240002b30900900000a864909240000220000000000a864909240002b30900900000a864909240000220000000000a86490fffc202b30900fff080a864909240002b30900900000a0240090000029109009000008820808200002300800800000a8e6999a64896b39989989225a864909240002b30900900000a86490924000022000000000077cf3f3cfdfbdc7f3df3df7ef65ce3b38ed9bd87b39b39b66f5fc9ff27fd77d6ef27f27f5df
  | 0, 7 => 0x655c7271cb1698f2732732c5a4dd8fb63ef17d2eb63b63bc5f4d18e2638b1692c2632632c5a451b6f618bdfd0c26ff632f7f451862618b1690c2632632c5a451862618b1690c2632632c5a451862618b16bddffffffffff451862618b16b9d2f32f32c5a451862618b16b1c2e32e32c5a451862618b16b9dbfbbfbbe7f451862618b1690c2632632c5a451862618b16800000000000045186200000010c263200000045000061880010c20006320004018006003101000600600c4000924949268d40894a94a9a3532d75d5d76ed4cbd5ed5edbb512934d4d36ed448d4ed4edbb50dd2fb4bee8fc2eb4bb4bba3f009b6f4927dfc0896ff4a9f7f00924949268d7ddffffffffff00924949268d6999da9da9a3500924949268d40894a94a9a3500924949268d400000000000000924900000000894a90000000012004802880000480480a200010404102040080420420810ff6db6b6d972bf76b56b565caff6db6b6d9728220000000000ff6490b6d8203f76900b56080f22d04b411703d14b44b445c0cd28a2a28912b342a12a1244a
  | 0, 8 => 0x579b6f6dbfffe910900900000579b6f6dbfffc000000000000579b6f6dbc6014cf6ff6ff180579b6f6c13f814cf6ff6c4fe0579b6f618b5694cf6ff632d5a579b6f4926cd54cf6ff4a9b35579b6f00004014cf6ff000100579b6f0000403ddffffffffff579b6f00004014cf6ff000100579b6f00004000000000000005780006dbfbfd4cf0006ffeff5780006dbc203ddf900fff0805780006dbc2014cf0006ff0805780006dbc2014040006c40805780006dbc20000000000000057800000000014cf000000000579b6f6dbfffd4cf6ff6fffff571b666d9bfe94c66f66f6ffa5718626d9b3694c66326f6cda529b4d6d37fd548d6ed6edff5529b4d6d37fd54046c46c4fe05a5b946e53f816246c46c4fe0521b046c13f83ddffffffffff521b046c13f83d14fc4fc4fe0521b046c13f814046c46c4fe0521b046c13f800000000000005200006c102014040006c4080459a6b69af9ff9dbfbbfbbe7f459a6b69af9fd0cb6bb6bbe7f459a6b69af9fd0c2632632c5a45986269af1690cb6326bbc5a451a62698b9e90c26b26b2e7a
  | 0, 9 => 0xa03600d802883ddffffffffffa03600d802882999da9da9a35a03600d802882910d80d80a20a03600d802880000000000000a02400d800002910900d8000088b2c9cb268d6389ca9ca9a359a31c4c712642784c64c649908830c0c302042380c20c208108830c0c3020402000000000008830c08200002380c20800000803000c002002100c00c00800579b6f6dbffffddffffffffff579b6f6dbfffd4cf6ff6fffff571966659b7694c6676676dda451862618b1690c2632632c5a77df7f7dffffdcff7ff7fffff5fdbff6fffffd6ef6ff6fffff5fdbff6fffffd6ef6ff6fffff5fdbff6fffffc220000000000579b6f6dbfffd4cf6ff6fffff579b6f6dbffffddffffffffff579b6f6dbfffd4cf6ff6fffff579b6f6dbffffddffffffffff579b6f6dbffffddffffffffff579b6f6dbffffddffffffffff579b6f6dbfffd4cf6ff6fffff579b6f6dbfffd4cf6ff6fffff579b6f6dbfffd4cf6ff000100579b6f6dbfffd4cf0006ff080579b6f6dbfffd4046c46c4fe0579b6f6dbfffd0c2632632c5a579b6f6dbfffc0894a94a9a35
  | 0, 10 => 0xa8f6d9db64000220000000000a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8f6d9da42882b30d80d80a20a8f6d9da42880220000000000a8f6d9db668d6bb9da9da9a35a8f6d9d342040220000000000a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8f6d9db668d42a94a94a9a35a8f6d9db668d4220000000000a8f6d9b6d932abb9da9b564caa8f6d99a64896bb9da9989225a8f6d99240002bb9da9900000a8f6d99240002b30d80900000a8f6d992400002a94a9000000a8f6d99240000220000000000a8f690db66882bb9d80da9a20a8f690db66882b30d80d80a20a8f4d0db66042bb9d20da9810a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8e490fffc202bb9900fff080a8e490db64002bb9900da9000a8e490db64002b30900d80000a8e490db64000220000000000a8e4909240002bb9900900000a8e4909240000220000000000a836c0db028c2b90da0da0a30a0b649d9268d6999da9da9a35a53622d88a8aa952d92d92a2a
  | 0, 11 => 0xadf6fbdbee8fc2eb03b03b01fadf6fbdbee8fc220000000000a8ffffdb67dfebb9fffda9f7fa8ffffdb67dfc2206ff000f7fa8ffffdb67dfc220000000000a8ffff9240402bb9fff900100a8fefbdb679febb9fbbda9e7fa8f6d9db668d6bb9da9da9a35a8f6d9ffffbfebb9da9fffeffa8f6d9fbef9febb9da9fbbe7fa8f6d9db668d7ffffffffffffa8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9900000a8f6d9db668d6bb9900da9000a8f6d9db668d6bb9da9da9a35a8f6d9db668d6bb9da9da9a35a8f6d9db668d6b30d80d80a20a8f6d9db668d6b30d80900000a8f6d9db668d6b30900d80000a8f6d9db668d63a0c20c20810a8f6d9db668d6320c00c00800a8f6d9db668d42a94a94a9a35a8f6d9db668d42a94a9000000a8f6d9db668d4220480480a20a8f6d9db668d42a0420420810a8f6d9db668d56662562565caa8f6d9db668d42204a9000a35a8f6d9db668d42200004a9a35a8f6d9db668d4220000000000a8f6d9db668d6bb9da9da9a35a8f6d9db64002bb9da9da9000
  | 0, 12 => 0xedfefbf3cb16bbfbfbbf32c5aedfefbf3cb1692e2632632c5aedfefb9240003bfbfbb900000edfefb9240000220000000000edf6d9fbee8d7bfbda9fbba35edfefbfbef9ffbfbfbbfbbe7fedfcf2fbef16bbfbf32fbbc5aede490fbec003bfb900fbb000e8fed9fb679d7bb9fa9fa9e75e53e62f98b9eb9d2fb2fb2e7ae03e00f803983910f80f80e60dfbbefefbffff7cfeffefffffcd38e2e38b16b3c2e32e32c5acd38e2e38b1692c2632632c5acd38e2e38b16b3c2e32e32c5ac53862e18b16b1c2e32e32c5abaf7dddf76ed6fbddeddedbb5a8f6d9db668d6bb9da9da9a35a8f6d9db668d4220000000000baf7dddf76ed6fbddeddedbb5baf7dddf76ed46ad4ed4edbb5baf7dddf76ed4e3d1cd1cd3a5baf7dddf76ed4624044044180baf7dddf76ed4220000000000baf7dd9240402fbdded900100bae79ddf74e96fbd9cdded3a5bae490df74202fbd900ded080b2f71ddc76e96d3ddcddcdba5b23704dc12e82d14dc4dc4ba0baf7dddf76ed6fbddeddedbb5baf7dddf76ed462d0cd0cd3a5adf6fbdbee8febfbdbbdbba3f
  | 0, 13 => 0xffffffffffffd6ef6ff6fffffffffffffffffc220000000000ffffffffffffd6ef6ff6fffffffffff9240403ffffff900100ffe490fffc203fff900fff080ffe490fffc203fff900fff080ffe490fffc203f34900fc4080ffe490fffc2016ef0006ff080ffe490fffc200220000000000ffffffffffffff34fc4fc4fe0fffefbffffbffffffbbfffefffaffddff77fd7fbdfedfedff5faffddff77fd7f34fc4fc4fe0faffddff77fd56246c46c4fe0faffddff77fd4220000000000faffdddb66cd7fbdfedda9b35faffdd9240403fbdfed900100fae490ff74203fbd900fed080f7bf6ffdbffffddfffffffffff23f04fc13f83d14fc4fc4fe0f23f04fc13f83d14fc4fc4fe0edfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbf2fb2fb2e7aedfefbfbef9ffb30f80f80e60edfefbfbef9febb9da9da9a35edfefbfbef9fd2eb6bb6bbe7fedfefbfbef9fd2e2632632c5aedfefbfbef9fc220000000000edfefbdb668d7bfbfbbda9a35
  | 0, 14 => 0xcd28a2e38912b3c2a12e3244acd238de388c973c28cde32325cd2080e3880033c2800e32000cd2080e388003300800e00000cd2080e388000200000000000cd208082000033c2800800000cd38e2e38b16b3c2e32e32c5acd38e2e38b16b3c2e32e32c5ac838c0e303143380e20e20c50c838c0e303143300e00e00c40c53862e18b16b1c2e32e32c5ac53862e18b1690c2632632c5ac53862e18b16b1c2e32e32c5ac53822e08b12b142e12e12c4ac0f819e067117129e09e09c45c03800e003103ddffffffffffc03800e003103100e00e00c40c03800e003100000000000000c038008000003100e00800000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff34fc4fc4fe0ffffffffffffebb9da9da9a35ffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffffffffffffffffffffffffff9240403ffffff900100ffffff9240403ffffff900100ffffff9240400220000000000fff6d9fffead7fffda9fffab5fff6d9fffead56ef0006ff080fff6d9fffead4220000000000
  | 0, 15 => 0xcd38e2efbfbff3c2e32effeffcd38e2ebaf9ff3c2e32ebbe7fcd38e2e38b16bfdffffffffffcd38e2e38b16bbdbfbbfbbe7fcd38e2e38b16bbd2f32f32c5acd38e2e38b16b3c2e32e32c5acd38e2e38b16b3c2e32e32c5acd38e2e38b16b3c2e32800000cd38e2e38b16b3c2e32e32c5acd38e2e38b16b300e00e00c40cd38e2e38b16b3c2e32e32c5acd38e2e38b16a380c20c20810cd38e2e38b1692c2632632c5acd38e2e38b16924221221244acd38e2e38b168e1d1cd1cd3a5cd38e2e38b168200000000000cd38e2e38b16b3c2e32e32c5acd38e2e3880033c2e32e32000cd38e2e38b16b3c2e32e32c5acd38e2c3020433c2e32c20810cd38e2e38b16b3c2e32e32c5acd38e2e38b16b3c2e32e32c5acd38e2e38b1692c2632632c5acd38e2a28912b3c2e32a1244acd38e282000033c2e32800000cd38e28200003300e00800000cd38e28200000200000000000cd38e2e38b16b3c2e32e32c5acd3880e38b1033c2e00e32c40cd38e2e38b16b3c2e32e32c5acd38e2e38b1692c2632632c5acd38e2e38b16b3c2e32e32c5a
  | 1, 0 => 0xe03e00f803983910f80f80e60dfbbefefbffff7cfeffefffffdfbbefefbffff3c2e32e32c5adfbbefefbfffd6cf6ff6fffffdfbbefefbfffc200000000000dfbbefefbffff7cfeffefffffdfb8e2efbf36b7cfe32effcdadfa080efbc2037cf800eff080df3be6ef9bfeb7c6ef6ef6ffadf38e2ef9b36b7c6e32ef6cdad7bb6fedbffff5cfeffefffffd23b04ec13f83504ec4ec4fe0cdbaebebaf9ff3cbebbebbe7fcdbaebebaf9ff3c2e32e32c5acdb8e2ebaf16b3cbe32ebbc5acd3ae2eb8b9eb3c2eb2eb2e7aed7cf2f3cb16bbf2f32f32c5aed7cf2f3cb16b3e2e32e32c5aed7cf2f3cb1692e2632632c5aed7cf2f3cb168220000000000ed7cf2f3cb16bbf2f32f32c5aed3ce2f38b16bbd2f32f32c5aed7cf2f3cb16bbf2f32f32c5adf39e6e79b76b7c6e76e76ddacd38e2e38b16b3c2e32e32c5acdf8fbe3ef17f3ebe3be3bc5fcdf8fbe3ef17c2eb03b03b01fcdf8fbe3ef17c220000000000cdf8fbe3ef17f3ebe3be3bc5fcd78f2e3cb16b3e2e32e32c5acd3befe38bdff3c2effe32f7fcd38e2e38b16b3c2e32e32c5a
  | 1, 1 => 0xedfefbfbef9fd26221221244aedfefbfbef9fc220000000000edfefbfbef16bbfbfbbfbbc5aedfefbfbef9ffbfbfbbfbbe7fedfefbf3cb16bbfbfbbf32c5aedfefbf3cb16bbf2fb2f32c5aedfefbf3cb16b3e2e32e32c5aedfefbdb668d7bfbfbbda9a35edfefbfbef9ffbfbfbbfbbe7fedfefb9240003bfbfbb900000edfef2fbef9ebbfbfb2fbbe7aedfefbfbef9ffbfbfbbfbbe7fedfcf2fbef16bbfbf32fbbc5aedfcf2fbef16b3e2e32e32c5aedfcf2fbef1692eb6326bbc5aedfcf2fbef168220000000000edfcf2f3cb16bbfbf32f32c5aedfefbfbef9ffbfbfbbfbbe7fedf6d9fbee8d4220000000000edfefbfbef9fd2eb6bb6bbe7fede490fbec003bfb900fbb000ede490fbec000220000000000edbeebfbaf9ffbdbfbbfbbe7fed3ee2fb8b9ebbd2fb2fb2e7aed3ee2fb8b9eb3c2e32e32c5aed3ce2fb8b16bbd2f32fb2c5aedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ff3e2e32e32c5ae8fed9fb679d7bb9fa9fa9e75e8fed9fb679d7320e00e00c40e8fed9fb679d4220000000000e5be6bf9af9ff9dbfbbfbbe7f
  | 1, 2 => 0xf23f049000403ddfffffffffff23f049000403ddffff900100f23f049000403d14fc4900100f23f049000400000000000000f23f04fc13f83d14fc4fc4fe0f23c00fc13303d14f00fc4cc0f23f04fc13f83d14fc4fc4fe0f23f04fc10603d14fc4fc4180f23f04fc13f83d14fc4fc4fe0f22d04fc11703d14b44fc45c0f22704fc10e83d149c4fc43a0f22400fc10203d14900fc4080f22400fc10200000000000000f224009000003d14900900000fffffffffffffffffffffffffffffffffffffd6ef6ff6fffffffffffffffffc220000000000ffffff9240403ffffff900100f23f04fc13f83d14fc4fc4fe0edfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbfbf32fbbc5aedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffbf2fb2fb2e7aedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9ffb30f80f80e60edfefbfbef9ff3ebebbebbe7fedfefbfbef9ff3e2e32e32c5aedfefbfbef9ffbfbfbbfbbe7fedfefbfbef9febb9da9da9a35edfefbfbef9fd2eb6bb6bbe7fedfefbfbef9fd2e2632632c5a
  | 1, 3 => 0xf23f6ffc13fffd14ffffc4ffff23f4dfc13fd7d14fedfc4ff5f23f04fdbffffd14fc4fffffff23f04fd9bfebd14fc4ff6ffaf23f04fd37fd7d14fc4fedff5f23f04fc13f83d14fc4fc4fe0f23f04fc13fffd14fc4fc4ffff23f04fc13f83ddfffffffffff23f04fc13f83ddfffffc4fe0f23f04fc13f83d9dfedfedff5f23f04fc13f83d14fc4fc4fe0f23f04fc13f83d14fc4fc4fe0f23f04fc13f83d14fc4fc4180f23f04fc13f83d14fc4fc4fe0f23f04fc13f83d14fc4900100f23f04fc13f83d14fc4fc4fe0f23f04fc13f83100e00e00c40f23f04fc13f83d14fc4fc4fe0f23f04fc13f82910d80d80a20f23f04fc13f814046c46c4fe0f23f04fc13f800cb03b03b01ff23f04fc13f80000000000000f23f04fc13703d14fc4fc4dc0f23f04fc12e83d14fc4fc4ba0f23f04fc13f83d14fc4fc4fe0f23f04fc10603d14fc4fc4180f23f04f003503d14fc4f00d40f23f04fc13f83d14fc4fc4fe0f23f04d802c83d14fc4d80b20f23f04fc13f83d14fc4fc4fe0f23f04fc10603d14fc4fc4180f23f0491ac47fd14fc493b11f
  | 1, 4 => 0xf7bf6f9000403ddffff900100f7bf04fdbff83ddffc4ffffe0f7bf6ffdbffffddfffffffffff7a400fdbc203ddf900fff080f7bf6ffdbffffddfffffffffff73f66fd9bfebdd6ff6ff6ffaf73f66fd9bfebd14fc4fc4fe0f73f66fd9b76bdd6ff6ff6ddaf73f66f18b56bdd6ff6f32d5af73f04fd9bf83dd6fc4ff6fe0f73c62fd9b36bdd6f32ff6cdaf2bf4dfd37fd7d9dfedfedff5f2bf4dfd37fd7d14fc4fc4fe0f2bf4dfc13f83d9dfedfc4fe0f23f44fd13fc3d94fe4fe4ff0fa7f94fe53f83f34fc4fc4fe0fa7f94fe53f83f34fc4fc4fe0fa7f94fe53f80220000000000fa7f94fe53f83f34fc4fc4fe0fa7f949240403f34fc4900100fa7f949240403f34fc4900100fa7f94fe53f83f34fc4fc4fe0fa6490fe50203f34900fc4080fa6490fe50203f34900fc4080fa7f94fe53f83f34fc4fc4fe0f73f26fc9bfabddfffffffffff73f26fc9bfabd56fd6fd6feaf73f26fc9bfabd56fd6fd6feaf23f04fc13f83d14fc4fc4fe0f2ff1dfc77f97d3dfcdfcdfe5f2e71dfc74e97d3d9cdfcd3a5f23f6ffc13fffddffffffffff
  | 1, 5 => 0xfaffddfe53f80220000000000faffdddb66cd7f34fc4900100faffdd9240403fbdfed900100faffdd9240403fbdfed900100faffdd9240403f34fc4900100faffdd9240400220000000000faffd4ff77fc3f34fc4fc4fe0faffddff77fd7fbdfedfedff5faffddff77fd7f34fc4fc4fe0faff94ff77f83fbdfc4fedfe0faff94ff77f83fbdfc4fedfe0faff94ff77f83f34fc4fc4fe0faff94fe53f83f34fc4fc4fe0faff949240403f34fc4900100faffddff77fd7f34fc4fc4fe0faf6d9ff76ad7fbdda9fedab5faf6d9ff76ad4220000000000faffddff77fd7f34fc4fc4fe0faffddff74603f34fc4fc4180fae490ff74203fbd900fed080fae490ff74203fbd900fed080fae490ff74203f34900fc4080fae490ff74200220000000000fae490fe50203fbd900fc4080fae490fe50203f34900fc4080fa3fc4ff13fc3f94fe4fe4ff0fa3fc4ff13fc3f14fc4fc4fe0f7bf6ffdbffffddfffffffffff7bf6ffdbffffddfffffffffff7bf6ffdbffffd14fc4fc4fe0f7bf6ffdbfffd4cf6ff6ffffff7bf6ffdbfffc000000000000
  | 1, 6 => 0xffffff9240403ffffff900100ffe490fffc203fff900fff080ffe490fffc203fff900fff080ffe490fffc203f34900fc4080fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ff6ff6ffaffffffffffffff34fc4fc4fe0ffffffffffffc220000000000fffffffe53f83f34fc4fc4fe0fffffff3cb56bff6ff6f32d5affffff9240403ffffff900100ffffff9240403f34fc4900100fffcf2ffff36bffff32fffcdafffcf2ffff36bff6f32ff6cdaffe490fffc203f34900fc4080faffddff77fd7f34fc4fc4fe0faffddff77fd7fbdfedfedff5faffddff77fd7fbdfedfedff5faffddff77fd7fbdfc4fedfe0faffddff77fd7fb4fe4fe4ff0faffddff77fd7f34fc4fedff5faffddff77fd7f34fc4fc4fe0faffddff77fd6bb9da9da9a35faffddff77fd56ad6ed6edff5faffddff77fd4220000000000faffddff77f83f34fc4fc4fe0faffddff76ed7f34fc4fc4180faffddff74603f34fc4fc4180faffddff77fd7f34fc4fc4fe0faffddfe53f83fbdfedfc4fe0faffddfe53f83f34fc4fc4fe0
  | 1, 7 => 0xffffff9240403f34fc4900100ffff94fffff83f34fc4fc4fe0fffcf2ffff36bffff32fffcdafffcf2ffff36bff6f32ff6cdaffe490fffc203fff900fff080ffe490fffc203ff6900ff6080ffe490fffc203f34900fc4080ffbfefffbfffffdffffffffffff7ff6ffdbfebf34fc4fc4fe0ff3fe6ff9bfebfd6ff6ff6ffaff3fe6ff9bfebfd6ff6ff6ffaff3fe6ff9bfebf14fc4fc4fe0ff3fe6ff9bfeb3c2e32e32c5aff3fe6ff9bfe8200000000000ff3fe6ff9b76bfd6ff6ff6ddaff3fe6fe13f83fd6ff6fc4fe0ff3fe6fe13f83f14fc4fc4fe0ff3fe6f38b56bfd6ff6f32d5aff3fe6f38b56b3c2e32e32c5aff3fe69200403fd6ff6900100ff3f84ff9bf83fd6fc4ff6fe0ff3f84ff9bf83f14fc4fc4fe0ff3ee2ff9bbebfd6fb2ff6efaff3ce2ff9b36bfd6f32ff6cdaff3ce2ff9b36b3c2e32e32c5aff3ce2f38b16bfd6f32f32c5aff2480ff98203fd6900ff6080ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff34fc4fc4fe0ffffffffffffd6ef6ff6fffffffffffffffffc220000000000
  | 1, 8 => 0xffe490fffc203fff900fff080ffe490fffc203f34900fc4080ffe490fe50203fff900fc4080ffe490fe50203fff900fc4080ffe490fe50203f34900fc4080ffe490fe50200220000000000ffe490fffc203fff900fff080ffe490f3c8000220000000000ffe490db64003fff900da9000ffe490fffc203fff900fff080ffe490fffc203f34900fc4080ffe490fffc200220000000000ffe490b6d8203fff900b56080ffe4909e74203fff9009cd080ffe49092439fffff900900e7fffe4909240003fff900900000ffe4909240003f34900900000ffe49092400016ef000000000ffe4909240000220000000000ffffffffffffffffffffffffffffffffffffffff6ff6ff6ffafffffffffffffffffffffffffffffffffffffff34fc4fc4fe0ffffffffffffc220000000000ffffffffdbfebf34fc4fc4fe0ffffffff77fd7f34fc4fc4fe0fffffffe53f83f34fc4fc4fe0fffffffbefdfffffffffbbf7ffffffff3cb56bfffffff32d5afffffff3cb56bff6ff6f32d5affffff9240403ffffff900100ffffff9240403ff6ff6900100
  | 1, 9 => 0xffe79dfffce94220000000000ffe4fbfffc27ffff93bfff09fffe4b2fffc22bfff93bfff09fffe490ffffbfffff900fffeffffe490ffffbfc220000000000ffe490fffead7fff900fffab5ffe490fffc203ffffffffffffffe490fffc203fff93bfff09fffe490fffc203fff900fff080ffe490fffc203fff900fc4080ffe490fffc203fff900fff080ffe490fffc203ff6900ff6080ffe490fffc203fbd900fed080ffe490fffc203fff900fff080ffe490fffc203fff900fff080ffe490fffc203ff6900ff6080ffe490fffc203fbd900fed080ffe490fffc203f76900fd6080ffe490fffc203f34900fff080ffe490fffc203f34900fc4080ffe490fffc203f34900fc4080ffe490fffc203f34900900000ffe490fffc203320800e00000ffe490fffc202bb9900da9000ffe490fffc202b30900d80000ffe490fffc2016ef0006ff080ffe490fffc2012e2000632000ffe490fffc200220000000000ffe490ffd8203f34900fc4080ffe490ff74203fff900fc4080ffe490ff74203f34900fc4080ffe490fffc203fff900fff080
  | 1, 10 => 0xffffffffff76bfffffffffddafffffffffeed7fffffffffbb5fffffffffc603fffffffff180fffffffffc603ffffc4fff180fffffffffc6016ef6ff000100fffffffffc600220000000000fffffffffffffffffffffffffffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffffc603fffffffff180ffffff9240403ffffff900100ffffff9240403ffffff900100ffffff92404016ef6ff000100ffffff9240400220000000000ffff94fffff816246c46c4fe0ffff949240403ffffc4900100fffefbffffbffffffbbfffefffffcf2ffff36bffff32fffcdafffcf2ffff36bff6f32ff6cdafffcf2ffff36bf34f00fc4cc0fffcf2ffff3692e2632632c5afffcf2ffff368220000000000fffc90ffff303ffff00fffcc0fff6d9fffead7fffda9fffab5fff6d9fffead7fff900fff080fff690fffea83fffd80fffaa0ffe490fffc203fff900fff080ffe490fffc200220000000000ffedb6fffd7296662562565caffedb6fffd728220000000000ffedb69240403fffb56900100ffe79dfffce97fff9cdfff3a5
  | 1, 11 => 0xfffcf2ffff36bffff32fffcdafffcf2ffff36bfff900fff080fffcf2ffff36bff6f32ff6cdafffcf2ffff36b3e2e32e32c5afffcf2ffff3696ef6326ffcdafffcf2ffff368220000000000fffcf2fffc200220000000000fffcf2f3cb16bffff32f32c5afffcf2f3cb168220000000000fffcf29240003ffff32900000fffffffffffffffffffffffffffffff9240403ffffff900100fffefbffffbffffffbbfffefffff6d9fffead7fffda9fffab5fff6d9fffead7fff900fff080fff6d9fffead7fbdda9fedab5fff6d9fffead6bb9da9da9a35fff6d9fffead56ef4a96ffab5fff6d9fffead4220000000000fff6d9fffc200220000000000fff6d9db668d7fffda9da9a35fff6d9db668d4220000000000fff6d99240000220000000000fff690fffea83fffd80fffaa0fff690fffea82b30d80d80a20fff4d0fffe243fffd20fff890fff4d0fffe240220000000000fffffffffffffffffffffffffffffffffffffffff900fff080fffffffffffffffffffffffffffffffffffffd6ef6ff6fffffffffffffffffc220000000000
  | 1, 12 => 0xffffff92404002a94a9000000ffffff9240401666256000100ffffff92404002206ff000100ffffff92404002200006ffeffffffff9240400220000000000fffff6fffffebfffff6fffffafffff6fffffebf34fc4fc4fe0fffff6fffffe8220000000000fffff69240403fffff6900100ffffddfffffd7ffffedfffff5ffffddfffffd7ffffc4ffffe0ffffdd9240403ffffed900100ffffdd9240403ffffc4900100ffffffffffffffffffffffffffffffffffffffffffffffffffffff94fffff83ffffc4ffffe0ffff94fffff83fff900fff080ffff94fffff83ffffc4ffffe0ffff94fffff83f34fc4fc4fe0ffff94fffff80220000000000ffff94fffc603ffffc4fff180ffff94fe53f83ffffc4fc4fe0ffff94fe53f83f34fc4fc4fe0ffff94fe53f80220000000000ffff949240403ffffc4900100ffff949240403ffffc4900100ffff949240403f34fc4900100ffff949240400220000000000fffefbffffbffffffbbfffefffffefbffffbfc220000000000ffffffffffffd6ef6ff6fffffffffffffffffc220000000000
  | 1, 13 => 0xffffff92c842bffffff93b11fffffff92c842bffffff91210affffff9243dffffffff900f7fffffff9243dfc2206ff000f7fffffff9243dfc220000000000ffffff924356bffffff900d5affffff9242cd7ffffff900b35ffffff9240403ffffff900100ffffff924047fffffff90011fffffff9240403ffffffffffffffffff9240403ffffff93b11fffffff9240403ffffff900100ffffff9240403ffffc4900100ffffff9240403ffffff900100ffffff9240403fff900900000ffffff9240403ff6ff6900100ffffff9240403fbdfed900100ffffff9240403ffffff900100ffffff9240403ffffc4900100ffffff9240403ff6ff6900100ffffff9240403f76fd6900100ffffff9240403f34fff900100ffffff9240403f34fc4900100ffffff9240403f34fc4900100ffffff92404033e2e32800000ffffff9240403ffffff900100ffffff9240403ffffff900100ffffff9240403f34fc4900100ffffff92404016ef6ff000100ffffff92404016ef000000000ffffff92404016246c4000100ffffff92404012e2632000000
  | 1, 14 => 0xfffffffe53f83fffffffc4fe0fffffffe53f816246c46c4fe0fffffffe53f80220000000000fffffffe50603fffffffc4180fffffffbefdfffffffffbbf7ffffffff3cb56bfffffff32d5afffffff3cb56bffffff900100fffffff3cb56bff6ff6f32d5afffffff3cb5692e2632632c5afffffff3cb568220000000000fffffff3c8403fffffff32100fffffff243503fffffff00d40ffffffdb66cd7ffffffda9b35ffffffdb66cd7ffffff900100ffffffdb66cd7fbdfedda9b35ffffffdb66cd7f34fc4d80b20ffffffdb66cd42a94a94a9a35ffffffdb66cd4220000000000ffffffdb64403ffffffda9100ffffffd342443ffffffd20910ffffff9240403ffffff900100ffffff9240400220000000000ffffffb6d972bffffffb565caffffffb6d9728220000000000ffffffb6d8603ffffffb56180ffffffb2c952bffffffb1254affffff9240403ffffff900100ffffff9e74e97ffffff9cd3a5ffffff9e74e94220000000000ffffff93ec47fffffff93b11fffffff93ec47c220000000000ffffff93ec47fffffff93b11f
  | 1, 15 => 0xffffffffffffffffffffffffffffffff3cb56bfffffff32d5afffffff3cb56bffffff900100fffffff3cb56bf34fc4f00d40fffffff3cb56b3e2e32e32c5afffffff3cb568220000000000fffffff3c8403fffffff32100fffffff243503fffffff00d40fffffff243503320e00e00c40fffffff243500220000000000ffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffbefdfc220000000000ffffffdb66cd7ffffffda9b35ffffffdb66cd7ffffff900100ffffffdb66cd7fbdfedda9b35ffffffdb66cd7f34fc4d80b20ffffffdb66cd6bb9da9da9a35ffffffdb66cd4220000000000ffffffdb64403ffffffda9100ffffffda42c80220000000000ffffffffffffffffffffffffffffffffffffffffffff900100fffffffffffffffffffffffffffffffffffffff34fc4fc4fe0ffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffffc603fffffffff180fffffffffc603ffffff900100fffffffffc603ffffc4fff180fffffffffc603f34fc4fc4180fffffffffc600220000000000
  | 2, 0 => 0xfffffffffff83ffffffffffe0fffffffffff83f34fc4fc4fe0fffffffffff80220000000000ffffffffff76bfffffffffddaffffffffff768220000000000fffffffffeed7fffffffffbb5fffffffffeed4220000000000fffffffffffffffffffffffffffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffffc603fffffffff180fffffffffc603fffffffc4180fffffffffc603ffffc4fff180fffffffffc603fff900fff080fffffffffc603f34fc4fc4180fffffffffc6016ef6ff6ff180fffffffffc600220000000000ffffffff77fd7f34fc4fc4fe0ffffffff77fd4220000000000ffffffffffffff34fc4fc4fe0ffffffffffffd6ef6ff6fffffffffffffffffc220000000000fffffffe53f83fffffffc4fe0fffffffe53f83ffffff900100fffffffe53f83fffffffc4fe0fffffffe53f83f34fc4fc4fe0fffffffe53f816ef6ff6c4fe0fffffffe53f80220000000000fffffffe50603fffffffc4180fffffffe50603f34900fc4080fffffffe50600220000000000fffffffbefdfffffffffbbf7f
  | 2, 1 => 0xffffffffffffd6666ff256fffffffffffffffd6662562565caffffffffffffd666256000100ffffffffffffd6242442445c0ffffffffffffd26221221244affffffffffffd6662562565caffffffffffffc624044044180ffffffffffffc220000000000ffffffffffffce3d1cd1cd3a5ffffffffffffce341c41c43a0ffffffffffffc62d0cd0cd3a5ffffffffffffc624044044180ffffffffffffc2eb03b03b01fffffffffffffc2eb03b03b01fffffffffffffc26201201200affffffffffffc2206ff6fffffffffffffffffc2206ff000f7fffffffffffffc2206ff000100ffffffffffffc2206c4000f60ffffffffffffc220632000c5affffffffffffc220000000000ffffffffffffc2200006ffeffffffffffffffc2200006ff080ffffffffffffc2200006c4ee0ffffffffffffc220000632c5affffffffffffc2200004a9a35ffffffffffffc2200006ffeffffffffffffffc2200002564caffffffffffffc2200000cd2a5ffffffffffffc22000003b01fffffffffffffc220000000e7fffffffffffffc220000000000
  | 2, 2 => 0xffffffffffffebb9da9da9a35ffffffffffffebb9da9900000ffffffffffffebb9da9da9a35ffffffffffffeb30d80d80a20ffffffffffffeb30900d80000ffffffffffffe3a0c20c20810ffffffffffffe320c00c00800ffffffffffffd6ef6ff6fffffffffffffffffd6ef6ff6fffffffffffffffffd6ef6ff6fffffffffffffffffd6ef6ff6fffffffffffffffffd6ef6ff6ff180ffffffffffffd6ef6ff632d5affffffffffffd6ef6ff4a9b35ffffffffffffd6ef6ff000100ffffffffffffd6ef6c46fffe0ffffffffffffd6ef0006ff080ffffffffffffd6ef000000000ffffffffffffd6e66f66f6ffaffffffffffffd6ad6ed6edff5ffffffffffffd6246c46c4fe0ffffffffffffd6246c4000100ffffffffffffd2eb6bb6bbe7fffffffffffffd2e2632632c5affffffffffffd2e2632000000ffffffffffffd220600600c40ffffffffffffc2a94a94a9a35ffffffffffffc2a94a9000000ffffffffffffc220480480a20ffffffffffffc2a0420420810ffffffffffffeb30900900000ffffffffffffeb30900900000
  | 2, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffc4fe0ffffffffffffffffffffffffffffffffffffffffffff900100fffffffffffffff6ff6ff6ffaffffffffffffffbdfedfedff5ffffffffffffff76fd6fd6feaffffffffffffff34fc4ffffffffffffffffffff34fc4fc4fe0ffffffffffffff34fc4fc4180ffffffffffffff34fc4d80b20ffffffffffffff34fc4fc4fe0ffffffffffffff34fc4900100ffffffffffffff34f00fc4cc0ffffffffffffff34fc4fc4fe0ffffffffffffff34900fc4080ffffffffffffff34900900000fffffffffffffbfbfbbfbbe7ffffffffffffffb30f80f80e60fffffffffffff7efeffeffffffffffffffffff7efeffeffffffffffffffffff724ec4ec4fe0fffffffffffff3e2e32e32c5afffffffffffff3e2800e32000fffffffffffff3e2e32e32c5afffffffffffff320e00e00c40fffffffffffff320800e00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff34fc4fc4fe0fffffffffffffbfbfbbfbbe7ffffffffffffffb30f80f80e60
  | 2, 4 => 0xffffffffffffffffffffff180ffffffffffffffffffffc4fe0fffffffffffffffffffda9b35ffffffffffffffffffffffffffffffffffffffffffff900100fffffffffffffffffc4ffffe0fffffffffffffffff32fffcdafffffffffffffffffffffffffffffffffffffffff900fff080ffffffffffffffff900900000fffffffffffffff6ff6ff6ffaffffffffffffffbdfedfedff5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff0071e30000000000003ffffff0000000000000000003ffffc0ffffe00000000000003fffe30fffc180000000000003fff000fff0000000000000003fff0000000000000000000003fb8fe8fe8ff40000000000003c00fc0fc0fe000000000000033f8fb8fb8e1c00000000000033c0e30e30c1800000000000003bfdafdafbf700000000000003b8da8da8a1400000000000003b8da8da8a1400000000000003b8000da800000000000000000070070071e30000000000003ffffffffffff0000000000003ffffffffffff0000000000003fffffffffe1f0000000000003ff8fffff8fff0000000000003ff8ff8ff8e1c0000000000003ff8ff800000000000000000003b8da8da8a140000000000003fff27f27f5ff0000000000003c472572575eb0000000000000fff1ff1ff3ff0000000000000c3f1cf1cf3e700000000000003fffff03ffff00000000000003ff03f03f01f00000000000003ff00003f00000000000000003b802802801400000000000003f803803801c0000000000000000000ffffff
  | 0, 1 => 0xffffffffc00003fffffff0000ff000007c3ff03f03f01f000000fffffffffffffffffff000000fffffffff8ff8ffffff000000ffffffc3ff03fffffff000000ffffffc3f8038ffffff000000ffffffc000000ffffff000000ffffffc000000fc0fe0000000fffff80000000ffffe0000000fffc003fff000fff000000000fffc000000000fff000000000ff63fd0000000fe8ff4000000fc03f80000000fc0fe0000000e383060000000e30c18000000db7efdc000000dafbf7000000001c78c0000000071e3000000ffffffc000000ffffff000000ffffffc000000ffffff000000ffe3ffc000000ff8fff000000ffe3873ffffffffffff000000ffe3873ff8ff8ff8e1c000000ffe3870000000ff8e1c000000249d7ac0000002575eb0000001c7cf9fffffffffffff0000001c7cf9c0000001cf3e700000003fc07fffffffffffff00000003fc07c00000003f01f0000000003fffffffffffffff0000000003ffc000000000fff0000000000003ffffffffffff0000000000003fffffffff0000000000000003ffffffda8a14
  | 0, 2 => 0xfc027ffffffc047017ffffff0fc02703fc07c3ff03f03f01f0fc027009c02fffffffffffff0fc027009c02c3ff03f03f01f0fc027009c02c3ff03f03f01f0fc027009c02c04701701700b0fc027009c02c3ff03f03f01f03c01f1c7cf9c03f00f1cf3e703c01f007c01c3ff03f03f01f03c01f007c01c03f00f00f00703c007001c00c3ff03f03f01f003ffffffffffffffffffffff003fffffffffc000fffffffff003ffffffc000000ffffff000003fffffe3ffc000fffff8fff003fff03ffffc000fff03ffff003fff0003fffffffffffffff003fff0003ffffff000fff000003fff0003ffc3fffff03ffff003fff0003ffc000fff000fff003fff0003ffc000000000000003fff000078c000fff0001e3003fff0000000000fff000000003fd80003fd0000fc0000fe0003f000003f80000fc0000fe00036d800028503b8da8da8a140036d80002850000da8000a14000007000078c0000070001e3003fff0003ffc000fff000fff00092700017afffffffffffff00071f0000f9c0001cf0003e70000ffffffffc3ff03fffffff
  | 0, 3 => 0x33c107041c78fffffffffffff33c107041c78cc3f1cf1cf3e733c107041c78cc070470471e3038007001c78c0070070071e30fffff03ffffc3fffff03ffff0fffff03ff87c3fffff03fe1f0fc0ffffffffc3ff03fffffff0fc0ffffffffc0000000000000fc0fffc03f803ff03ffc0fe00fc0ff03ffffc3ff03f03ffff0fc0ff03fc07fffffffffffff0fc0ff03fc07fc00fc0fc0fe00fc0ff03fc07c3ff03f03f01f0fc0ff03fc07c0070070070030fc0ff03fc07c0000000000000fc0ff03fc0003ff03f03f0000fc0ff001c00c3ff03f0070030fc00003fc0003ff00003f0000fc00003fc0000000000000000c00e0e3830603c0030e30c180c00e003800603c00300300180380df037c05c3bf02f02f0170000d803600503b80280280140000d80360050000000000000038007001c00c3ff03f03f01f038007001c00c0070070070030fc0ff03fc07c3ff03f03f01f0fc0ff03fc07c3ff03f03f01f0c40f803e00703f803803801c0c40f803e00700000000000000fffff009fffc3fffff03ffff0fc027ffffffc3ff03fffffff
  | 0, 4 => 0xfc7fff2483fffc40fff250ffffc4920fffffffc40250fffffffc49202481023fffffffffffffc49202481023ff8ff8ff8e1cfc49202481023c402502504083fc7ff1ffcffcfff1ff1ff3ff3fc7ff1ffcffc0000000000003c07e01f80fe0fc01f01f03f83fc7ff1ffcffcfff1ff1ff3ff33ffff1c7fffcc3ffff1cffff33f8e01c7f060c3fe301cfc1833ffff1c7fffcc3ffff1cffff33c71fffffffcc3f1cfffffff33c71f1c7cf9fffffffffffff33c71f1c7cf9f3c0e30e30c1833c71f1c7cf9fffffffffffff33c71f1c7cf9cc3f1cf1cf3e733c71f1c7cf9c0070070071e333c71f1c7cf9c00000000000033c71f001c78cc3f1cf0071e333c0001c7c000c3f0001cf0003387071c1cf8cc071c71c73e33007001c00f83c00fc0fc0fe03007001c00f80c001c01c03e003861f187cf9c03f18f18f3e70006181860810038188188204038007001c78c0070070071e333c71f1c7cf9cc3f1cf1cf3e73047181c60810c381c81c820433c11f047c79cc3f04f04f1e733c71f041cf9cc071cf0473e733c107041c78fffffffffffff
  | 0, 5 => 0xffc9ff27fd7fc000000000000f009d827617d3fb82682685f4ffffff249ffffffffffffffffffffff249ffffc47fff257ffffff6d8249e853c47da8257a14ffc927fffffffc47257ffffffffc927fffffffc47257ffffffffc927249d7afffffffffffffffc927249d7ac3b8da8da8a14ffc927249d7afffffffffffffffc927249d7affff27f27f5ffffc927249d7affff27f27f5ffffc927249d7afc472572575ebffc927249d7ac000000000000ffc927001c78fc472570071e3ffc9270000003ffffff000000ffc9270000003c47257000000ffc000249c003c47000257000f009002401783c00fc0fc0fe0f009002401783c002402405e0cc08e023810633c0230230418cc0820e383063040210e30c18cc082020810233f8fb8fb8e1ccc082020810233c0e30e30c18cc08202081023040210210408038007001c78c0070070071e30000000000000000000000000ffcf3f3cfdfbfc7f3df3df7efffc927249d7afffffffffffffffc927249d7afffffffffffffffc927249d7afc472572575ebffc9ff27fd07ffff27f27f41f
  | 0, 6 => 0x3b6dfdb7efdc3bfdafdafbf7fffffffffffffffffffffffffffffffffffffc0070070071e3ffffffffffffc000000000000ffffff0000003ffffff000000ffc000fffc003fff000fff000f03f00fc03f83c00fc0fc0fe0cfb8e7e39f7ef3c7e37e37dfbfffffffffffffffffffffffffffffffffff87ffffffffffe1fffffffffff87c000000000000f3bf07fc1f80fc07fc7fc7e03fc7ff8fffffffff8ff8fffffffc7ff8ffffffc000000000000fc7ff8001c78fff8ff80071e3fc7ff8ffe3873fffffffffffffc7ff8ffe38700070070071e3fc7ff8ffe3873ff8ff8ff8e1cfc7ff8ffe3873c00fc0fc0e00fc7ff8ffe3870000000000000fc7ff80000003ff8ff8000000fc7ff80000000000000000000fc4000fffc003ff8000fff000fc4000ffe0003ff8000ff8000f03f00fc03803c00fc0fc0e00cc38e0e3830633c0e30e30c180036d8db628503b8da8da8a140036d8db628503b8da8da8a140036d8db62850000000000000ffcf3f3cfdfbfc7f3df3df7efcc0e3838e183307839839860cffc9ff27fd7fffff27f27f5ff
  | 0, 7 => 0x3047181c60810c381c81c82040fc0ff03fc07c3ff03f03f01f0c00e003800603c0030030018003fff0003ffc000fff000fff0038e00003060000e30000c18000000e383060000000e30c180000000000003ffffffffffff0000000000003ff8ff8ff8e1c00000000000033c0e30e30c1800000000000003b8da8da8a1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc49202481023c4025025040833c71f1c7cf9cc3f1cf1cf3e7038007001c78c0070070071e30fc0ff03fc07c3ff03f03f01f003fff0003ffc000fff000fff0000000000003ffffffffffff00000000000003b8da8da8a1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffc000000000000ffc000fffc003fff000fff000f03f00fc03f83c00fc0fc0fe0cc38e0e3830633c0e30e30c18
  | 0, 8 => 0x38007001c78fff8ff8ff8e1c038007001c78c000000000000038007001c00000700700700003800700007800070070001e003800700000000070070000000380070000000007007000000038007ffe3870007007ff8e1c0380070000003ffffffffffff03800700000000070070000000380070000000000000000000038000ffffffc007000ffffff038000001c003fff000fff000038000001c000007000007000038000001c000000000000000038000001c000000000000000038000000000000700000000000000000007800000000001e000000000007800000000001e0000000000000000000000000000000000007800000000001e000000000007800000000001e00c40f803e07f03f80380381fc0000000000783ffffffffffff0000000000783c00fc0fc0fe000000000007800000000001e00000000000780000000000000000000000000000000000000000000000000033f8fb8fb8e1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 9 => 0x3600d802803ffffffffffff003600d8028003b8da8da8a14003600d802800000d80d80a00003600d802800000000000000000000d800000000000d800000030c0c302040380c20c2081033f1c7c71e7ccf87c67c679f30030c0c302040380c20c208100030c0c3020400000000000000030c00000000380c20000000003000c002000000c00c00800ffc927249d7afffffffffffffffc927249d7afc472572575ebffc927249d7afc472572575ebcc0820208102304021021040833c71f1c7cf9cc3f1cf1cf3e70fc0ff03fc7fc3ff03f03f1ff0fc0ff03fc7fc0070070071e30fc0ff03fc7fc00000000000003bfff001fffc007fff007fff038007fffffffffffffffffff038007ffffffc007007ffffff038007001c78fffffffffffff038007001c78ffff007fff1e3038007001c78c3bfdafdafbf7038007001c78c3ff03f03f1ff038007001c78c0070070071e3038007001c78c007007000000038007001c78c007000007000038007001c78c0000000001e0038007001c78c000000000000038007001c78c000000000000
  | 0, 10 => 0x36d8db600000000000000000036d8d8028003b8da8d80a000036d8d802800000d80d80a000036d8d802800000d80d80a000036d8d8028000000000000000036d8c3020403b8da8c208100036d8c3020400000000000000036d800000003b8da80000000036d80000000000d800000000036d800000000000000000000036d800000000000000000000036d8249d7ac3b8da82575eb0036d818608103b8da81882040036d800000003b8da80000000036d80000000000d800000000036d800000000000000000000036d80000000000000000000003600db628003b8d80da8a00003600db62800000d80d80a000030c0db620403b8c20da8810000000db600003b8000da8000000000db60000000000d8000000000000000003b8000000000000000fffc0003b8000fff000000000db600003b8000da8000000000db60000000000d80000000000db6000000000000000000000000000003b800000000000000000000000000000000000036c0db02840380da0da0a10003600d802800000d80d80a000ff627d89e82c047d97d97a0b
  | 0, 11 => 0xff6ffdbfe87c3ff03f03f01f0ff6ffdbfe87c000000000000003fffdb63ffc3b8fffda8fff003fffdb63ffc000fff000fff003fffdb63ffc000000000000003fff00000003b8fff000000003ef8db638703b8fb8da8e1c003ff8db638703b8ff8da8e1c0036d8ffffffc3b8da8ffffff0036d8fbe38703b8da8fb8e1c0036d8db62853ffffffffffff0036d8db628503b8da8da8a140036d8db628503b8da80000000036d8db628503b8da80000000036d8db628503b8000da80000036d8db62850000d80d80a000036d8db62850000d800000000036d8db62850000d80d80a000036d8db62850000d800000000036d8db62850000000d800000036d8db62850380c20c208100036d8db62850000c00c008000036d8db628500000000000000036d8db628500000000000000036d8db628500000000000000036d8db628500000000000000036d8db62853c472572575eb0036d8db62850000da8000a140036d8db62850000000da8a140036d8db628500000000000000036d8db600003b8da8da80000036d8db600003b8da8da8000
  | 0, 12 => 0x36d800000003b8da80000000036d800000000000000000000036d800000003b8da80000000036d800000000000000000000036d8db628503b8da8da8a14000000db600003b8000da8000000000db600003b8000da8000000000db600003b8000da80000036d8db628503b8da8da8a14003600d802800000d80d80a00003600d802800000d80d80a0003b0c7c31e7cc387c27c279f30030c0c302040380c20c208100030c0c302040000000000000000000c300000380000c20000003000c002000000c00c00800ffffffffffffffffffffffffffc7ff8ffe3873ff8ff8ff8e1cfc7ff8ffe387000000000000033f7dfdf7efdcfbfdefdefbf733f7dfdf7efdc0070070071e333f7dfdf7efdcc3f1cf1cf3e733f7dfdf7efdcc070470471e333f7dfdf7efdc00000000000033f7df0000000fbfdef00000033c71fdf7cf9cfbf1cfdef3e733c000df7c000fbf000def00033f71fdc7ef9cc3fdcfdcfbe7303700dc02f80c00dc0dc0be003b6dfdb7efdc3bfdafdafbf703b6dfdb7efdc0070070071e30ff6ffdbfe87c3ffdbfdbfa1f
  | 0, 13 => 0x38007db7c78c0070070071e3038007db7c78c000000000000038007001c78c0070070071e303800700000003bf007000000038000db7c0003bf000daf000038000db7c000007000d87000038000db7c000000000d80000038000db7c000007000007000038000db7c0000000000000000036d8db62fd0000d80d80be00036d8db628503b8da8da8a140036d8db62fd03b8da8da8bf40036d8db62fd0000d80d80be00036d8db62fd00000000001e00036d8db62fd00000000000000036d8db628503b8da8da8a140036d800000003b8da8000000000000db600003b8000da800003b607d81ef8c007d87d87be3003600d802f80000d80d80be0000000d800780000000d801e0003ef8db638703b8fb8da8e1c0036d8fbe38703b8da8fb8e1c0036d8db628503b8da8da8a140036d8db62850000d80d80a000036d8db62850000d80d80a000036d8db62850000d80d80a000036d8db628503b8da8da8a140036d8db628500000000000000036d8db628500000000000000036d8db628500000000000000036d8db628503b8da8da8a14
  | 0, 14 => 0xcc0820e3810233c0210e30408cc071fe380f9f3c01cfe303e7cc0000e3800033c0000e30000cc0000e380003000000e00000cc0000e380000000000000000cc000000000033c0000000000c038c0e303043380e20e20c10c038c0e303043000e00e00c00c038c0e303043380e20e20c10c038c0e303043000e00e00c00c03800e003003000e00e00c00c03800e003000000000000000c00000e000003000000e00000cc3820e083023040e10e10c08c3f81fe07f01f03fe0fe0fc07c03800e003003ffffffffffffc03800e003003000e00e00c00c03800e003000000000000000c038000000003000e0000000003b6dfdb7efdc3bfdafdafbf703b6dfdb7efdc007d87d87be303b6dfdb7efdc000d80d80be003b6dfdb7efdc3b8da8da8a1403b6dfdb7efdc0070070071e303b6dfdb7efdc00000000000003b6df001c78c3bfdaf0071e303b6df00000003bfdaf00000003b6df0000000007d8700000003b6df000000000000000000003b6d8db7e8503bfda8dafa1403b6d8db7e85000700000700003b6d8db7e850000000000000
  | 0, 15 => 0xcc38e0fffffff3c0e30ffffffcc38e0fbe38733c0e30fb8e1ccc38e0e383063ffffffffffffcc38e0e3830633f8fb8fb8e1ccc38e0e383063ff8ff8ff8e1ccc38e0e3830633c0e30e30c18cc38e0e3830633c0e30000000cc38e0e3830633c0e30000000cc38e0e383063000e00e00c00cc38e0e383063000e00e00c00cc38e0e383060380c20c20810cc38e0e383060380c20c20810cc38e0e383060000000000000cc38e0e383063040210210408cc38e0e383060c3f1cf1cf3e7cc38e0e383060000000000000cc38e0e3800033c0e30e30000cc38e0e3800033c0e30e30000cc38e0c3020433c0e30c20810cc38e0c3020433c0e30c20810cc38e000000033c0e30000000cc38e00000003000e00000000cc38e00000000000000000000cc38e020810233c0e30210408cc38e000000033c0e30000000cc38e00000003000e00000000cc38e00000000000000000000cc3800e3830033c0e00e30c00cc3800e3830033c0e00e30c00cc0000e3800033c0000e30000cc0000e380000000000000000cc000000000033c0000000000
  | 1, 0 => 0xc03e00f803803000f80f80e00cfb8e7e39f7ef3c7e37e37dfbcfb8e7e39f7ef3c0e30e30c18cfb8e7e39f7ec0070070071e3cfb8e7e39f7ec000000000000cfb8e7001c78f3c7e370071e3cfb8e0e39f0633c7e30e37c18cf8000e39c0033c7000e37000cc38e0e3837e33c0e30e30df8cc38e0e3830633c0e30e30c18c3b807e01f78f007e07e07de3c03800e003783000e00e00de0cc38e0e3830633c0e30e30c18cc38e0e3830633c0e30e30c18cc38e0e3830633c0e30e30c18cc38e0e3830633c0e30e30c18fc7ff8ffe3873ff8ff8ff8e1cfc7ff8ffe38733c0e30e30c18fc7ff8ffe3870000000000000fc7ff8ffe3870000000000000fc7ff8e383063ff8ff8e30c18fc3fe0ff83863fc0ff0ff0e18cc3ef8fbe38733f8fb8fb8e1cfff9e7e79f7effc7e77e77dfbfc79e0e783063fc0e70e70c18cff8ffe3ff07f3ffe3fe3fc1fcff8ffe3ff07c3ff03f03f01fcff8ffe3ff07c000000000000cc38f8e3e30733f8e38e38c1ccc78f8e3e30733f8e38e38c1ccc3fffe383fff3c0fffe30fffcc3ff8e3838733c0ff8e30e1c
  | 1, 1 => 0xcc3ef8fbe3873040210210408cc3ef8fbe3870000000000000cc3ef8fbe30633f8fb8fb8c18cc3ef8e3830633f8fb8e30c18cc3ef8e3830633f8fb8e30c18cc3ef8e3830633c0fb0e30c18cc3ef8e3830633c0e30e30c18cc3ef8db628533f8fb8da8a14cc3ef800000033f8fb8000000cc3ef800000033f8fb8000000cc3ee0fbe38633f8fb0fb8e18cc38e0fbe30633f8e30fb8c18cc38e0fbe30633f8e30fb8c18cc38e0fbe30633c0e30e30c18cc38e0fbe3060000000000000cc38e0fbe3060000000000000cc38e0e3830633f8e30e30c18cc36d8fbe28533f8da8fb8a14cc36d8fbe2850000000000000cc0000fbe0000000000000000cc0000fbe00033f8000fb8000cc0000fbe0000000000000000cc3ee0fb838633c0fb0fb0e18cc3ee0fb838633c0fb0fb0e18cc3ee0fb838633c0e30e30c18cc38e0fb830633c0e30fb0c18c03ed8fb638533b8fa8fa8e14c03ed8fb63853000e00e00c00c03ed8fb638533b8fa8fa8e14c03ed8fb63853000e00e00c00c03ed8fb63850000000000000c03e00f803803000f80f80e00
  | 1, 2 => 0xf03f000000003fffffffffffff03f000000003ffffff000000f03f000000003c00fc0000000f03f000000000000000000000f03800fc03783c00e00fc0de0f03800fc03003c00e00fc0c00f00000fc00783c00000fc01e0f00000fc00003c00000fc0000f000000000783c000000001e0f00900fc01783c00240fc05e0f00700fc00f83c001c0fc03e0f00000fc00003c00000fc0000f00000fc00000000000000000f000000000003c00000000000cfbefffbfffff3fffbffbffffcfbefffbffffc0070070071e3cfbefffbffffc000000000000cfbeff00000033fffbf000000c03e00f803f83000f80f80fe0fc7ff8ffe3873ff8ff8ff8e1ccc3ef8fbe38733f8fb8fb8e1ccc3ef8fbe38733f8e30fb8c18cc3ef8fbe38733c0fb0fb0e18cc3ef8fbe38733c0fb0fb0e18cc3ef8fbe3873000f80f80e00cc3ef8fbe3873000f80f80e00cc3ef8fbe38733c0e30e30c18cc3ef8fbe38733c0e30e30c18cc3ef8fbe38703b8da8da8a14cc3ef8fbe38703b8da8da8a14cc3ef8fbe3870000000000000cc3ef8fbe3870000000000000
  | 1, 3 => 0xf03ffffc03fffc00ffffc0ffff03fd8fc03fd3c00fe8fc0ff4f03f00fffffffc00fc0fffffff03f00ff83fe3c00fc0ff0ff8f03f00ff63fd3c00fc0fe8ff4f03f00ffe3ff3c00fc0ff8ffcf03f00fc03fffc00fc0fc0ffff03f00fc03f83fffffffffffff03f00fc03f83fffffffc0fe0f03f00fc03f83fb8fe8fe8ff4f03f00fc03f83ff8ff8ff8ffcf03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0000f03f00fc03f83c00fc00001e0f03f00fc03f83c00fc0000000f03f00fc03f83c00000fc01e0f03f00fc03f83000e00e00c00f03f00fc03f80000d80d80be0f03f00fc03f80000d80d80a00f03f00fc03f800000000001e0f03f00fc03f803ff03f03f01ff03f00fc03f80000000000000f03f00fc03003c00fc0fc0c00f03f00fc02803c00fc0fc0a00f03f00fc00783c00fc0fc01e0f03f00fc00003c00fc0fc0000f03f00e003003c00fc0e00c00f03f00d802f83c00fc0d80be0f03f00d802803c00fc0d80a00f03f000000783c00fc00001e0f03f000000003c00fc0000000f03f0003fc07fc00fc003f01f
  | 1, 4 => 0xf3bf070000003c07fc7000000f3bf00fc1ff83c07fc0fc7fe0f38007fc1c78fc07007fc71e3f38000fc1c003c07000fc7000f03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0f03f00fc00003c00fc0fc0000f03f000000003c00fc0000000f03f00fc03f83c00fc0fc0fe0f00000fc00003c00000fc0000f03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0fc7ff8ffe3ff3ff8ff8ff8ffcfc7ff8ffe3ff3c00fc0fc0fe0fc7ff8ffe3ff0000000000000fc7ff8fc03f83c00fc0fc0fe0fc7ff80000003ff8ff8000000fc7ff80000003c00fc0000000fc7f00ffe3f83c00fc0fc0fe0fc4000ffe0003ff8000ff8000fc4000ffe0003c00000fc0000f03fd8ff63fd3c00fc0fc0fe0ffff27fc9ffafffffffffffffffff27fc9ffafc47fd7fd7febfc3f20fc83fa3c40fd0fd0fe8fc7f20fc83fa3c40fd0fd0fe8f3ff1ffc7ff9fc3ffcffcffe7f3c71ffc7cf9fc3f1cffcf3e7f03ffffc03fffffffffffffff
  | 1, 5 => 0xf03fd8fc03f80000000000000f03fd8db62853c00fc0000000f03fd80000003fb8fe8000000f03fd80000003c00fc0000000f03fd80000003c00fc0000000f03fd80000000000000000000f03fc0ff63fc3c00fc0fc0fe0f03f00ff63f83c00fc0fc0fe0f03f00ff63f83c00fc0fc0fe0f03f00ff63f83fb8fc0fe8fe0f03f00ff63f83c00fc0fc0fe0f03f00ff63f83c00fc0fc0fe0f03f00fc03f83c00fc0fc0fe0f03f000000003c00fc0000000f036d8ff62fd3c00000fc01e0f036d8ff62853fb8da8fe8a14f036d8ff62850000000000000f00000ff60783c00000fc01e0f00000ff60003c00000fc0000f00000ff60003fb8000fe8000f00000ff60003c00000fc0000f00000ff60003c00000fc0000f00000ff60000000000000000f00000fc00003fb8000fc0000f00000fc00003c00000fc0000f03fc0ff03fc3f80fe0fe0ff0f03fc0ff03fc3c00fc0fc0fe0f3bf07fc1ff8ffffffffffffff3bf07fc1ff8fc07fc7fc7fe3f3bf07fc1ff8fc00fc0fc0fe0f3bf07fc1ff8c0070070071e3f3bf07fc1ff8c000000000000
  | 1, 6 => 0xf3bfdf0000003c07fc7000000f38000ff7c003fbf000fef000f38000ff7c003c07000fc7000f38000ff7c003c00000fc0000f03fd8ff63fd3fb8fe8fe8ff4f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd0000000000000f03fd8fc03f83c00fc0fc0fe0f03fd80000003c00fc0000000f03fd80000003fb8fe8000000f03fd80000003c00fc0000000f00000ff60003fb8000fe8000f00000ff60003c00000fc0000f00000ff60003c00000fc0000fc7ff8ffe3ff3c00fc0fc0fe0f03fd8ff63fd3fb8fe8fe8ff4f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd3c00fc0fe8ff4f03fd8ff63fd3c00fc0fc0fe0f03fd8ff63fd03b8da8da8a14f03fd8ff63fd00000000001e0f03fd8ff63fd0000000000000f03fd8ff63f83c00fc0fc0fe0f03fd8ff62853c00fc0fc0000f03fd8ff60003c00fc0fc0000f03fd8fc03f83c00fc0fc0fe0f03fd8fc03f83fb8fe8fc0fe0f03fd8fc03f83c00fc0fc0fe0
  | 1, 7 => 0xfc3ff80000003c00fc0000000fc3f00ffe3f83c00fc0fc0fe0fc38e0ffe3063ff8e30ff8c18fc38e0ffe3063fc0e30ff0c18fc0000ffe0003ff8000ff8000fc0000ffe0003fc0000ff0000fc0000ffe0003c00000fc0000ffbfe7ff9ffeffc7ff7ff7ffbfc7ff8ffe3ff3c00fc0fc0fe0fc3fe0ff83fe3fc0ff0ff0ff8fc3fe0ff83fe3c00fc0fc0fe0fc3fe0ff83fe3c00fc0fc0fe0fc3fe0ff83fe33c0e30e30c18fc3fe0ff83fe0000000000000fc3fe0ff83063fc0ff0ff0c18fc3fe0fc03f83fc0ff0fc0fe0fc3fe0fc03f83c00fc0fc0fe0fc3fe0e383063fc0ff0e30c18fc3fe0e3830633c0e30e30c18fc3fe00000003fc0ff0000000fc3f00ff83f83fc0fc0ff0fe0fc3f00ff83f83c00fc0fc0fe0fc3ee0ff83863fc0fb0ff0e18fc38e0ff83063fc0e30ff0c18fc38e0ff830633c0e30e30c18fc38e0e383063fc0e30e30c18fc0000ff80003fc0000ff0000f3bfdfff7ffdffbffeffefff7f3bfdfff7ffdfc07fc7fc7fe3f3bfdfff7ffdfc00fc0fc0fe0f3bfdfff7ffdc0070070071e3f3bfdfff7ffdc000000000000
  | 1, 8 => 0xffc000fc1c003c07000fc7000ffc000fc1c003c00000fc0000ffc000fc00003fff000fc0000ffc000fc00003c07000fc0000ffc000fc00003c00000fc0000ffc000fc00000000000000000ffc000e39c003fff000e37000ffc000e380000000000000000ffc000db60003fff000da8000ffc000001c003fff000007000ffc000001c003c00000000000ffc000001c000000000000000ffc000249c003fff000257000ffc0001c7c003fff0001cf000ffc0000003ffffff000000fffffc0000000003fff000000000ffc0000000003c00000000000ffc0000000000007000000000ffc0000000000000000000000fc3ff8ffe3ff3ff8ff8ff8ffcfc3ff8ffe3ff3fc0ff0ff0ff8fc3ff8ffe3ff3c00fc0fc0fe0fc3ff8ffe3ff3c00fc0fc0fe0fc3ff8ffe3ff0000000000000fc3ff8ff83fe3c00fc0fc0fe0fc3ff8ff63fd3c00fc0fc0fe0fc3ff8fc03f83c00fc0fc0fe0fc3ff8fbe3873ff8ff8fb8e1cfc3ff8e383063ff8ff8e30c18fc3ff8e383063fc0ff0e30c18fc3ff80000003ff8ff8000000fc3ff80000003fc0ff0000000
  | 1, 9 => 0xffc71ffffcf9c000000000000ffc0fffffc07ffff03ffff01fffc027fffc02ffff03ffff01fffc000ffffffffff000ffffffffc000ffffffc000000000000ffc000fffe853fff000fffa14ffc000fffc003ffffffffffffffc000fffc003fff03ffff01fffc000fffc003fff000fff000ffc000fffc003fff000fc0000ffc000fffc003fff000007000ffc000fffc003fc0000ff0000ffc000fffc003fb8000fe8000ffc000fffc003c07000fc7000ffc000fffc003c07000007000ffc000fffc003c00000fc0000ffc000fffc003c00000fc0000ffc000fffc003c47000fd7000ffc000fffc003c00000fff000ffc000fffc003c00000fc0000ffc000fffc003c00000000000ffc000fffc003c00000000000ffc000fffc003000000e00000ffc000fffc0003b8000da8000ffc000fffc000000000d80000ffc000fffc000007000007000ffc000fffc000000000000000ffc000fffc000000000000000ffc000ff80003c00000fc0000ffc000ff60003fff000fc0000ffc000ff60003c00000fc0000ffc000fc1c003fff000fc7000
  | 1, 10 => 0xffc007fffc003fff007fff000ffc007fffc003fff007fff000ffc007fffc003fff007fff000ffc007fffc003fff000fff000ffc007fffc000007007000000ffc007fffc000000000000000ffc007001c78ffff0070071e3ffc007001c78c0070070071e3ffc007001c78c000000000000ffc007001c003fff007007000ffc0070000003fff007000000ffc0070000003c07007000000ffc0070000000007007000000ffc0070000000000000000000ffc000fffc7800000000001e0ffc0000000003fff000000000ffc000fffc003fff000fff000ffc000fffc003fff000fff000ffc000fffc003c00000fc0000ffc000fffc003c00000fc0000ffc000fffc000000000000000ffc000fffc000000000000000ffc000fffc003fff000fff000ffc000fffc003fff000fff000ffc000fffc003fff000fff000ffc000fffc003fff000fff000fffff8ffff873fffff8fffe1cfffff8ffff870000000000000ffc927fffd7afc472572575ebffc927fffd7ac000000000000ffc9270000003fff257000000ffc71ffffcf9ffff1cffff3e7
  | 1, 11 => 0xfff8e0ffff063fffe30fffc18fff8e0ffff063fff000fff000fff8e0ffff063fc0e30ff0c18fff8e0ffff0633c0e30e30c18fff8e0ffff060007000007000fff8e0ffff060000000000000fff8e0fffc000000000000000fff8e0e383063fffe30e30c18fff8e0e383060000000000000fff8e00000003fffe30000000fff6dffffefdffffdaffffbf7fff6df0000003fffdaf000000fff6d8fffe853fffda8fffa14fff6d8fffe853fffda8fffa14fff6d8fffe853fff000fff000fff6d8fffe853fb8da8fe8a14fff6d8fffe8503b8da8da8a14fff6d8fffe850007000007000fff6d8fffe850000000000000fff6d8fffc000000000000000fff6d8db62853fffda8da8a14fff6d8db62850000000000000fff6d80000000000000000000fff600fffe803fffd80fffa00fff600fffe800000d80d80a00fff0c0fffe043fffc20fff810fff0c0fffe040000000000000ffc007fffc78ffff007fff1e3ffc007fffc78ffff000fff000ffc007fffc78fc07007fc71e3ffc007fffc78c0070070071e3ffc007fffc78c000000000000
  | 1, 12 => 0xffffff0000000000000000000ffffff0000003c47257000000ffffff0000000000fff000000ffffff0000000000000ffffffffffff0000000000000000000ffffe0fffffe3fffff0fffff8ffffe0fffffe3c00fc0fc0fe0ffffe0fffffe0000000000000ffffe00000003fffff0000000ffffd8fffffd3ffffe8fffff4ffffd8fffffd3ffffc0ffffe0ffffd80000003ffffe8000000ffffd80000003ffffc0000000ffff07fffff8fffffc7ffffe3ffff07fffff8fc07fc7fc7fe3ffff00fffff83ffffc0ffffe0ffff00fffff83fff000fff000ffff00fffff83c07fc0fc7fe0ffff00fffff83c00fc0fc0fe0ffff00fffff80000000000000ffff00fffc003ffffc0fff000ffff00fc03f83ffffc0fc0fe0ffff00fc03f83c00fc0fc0fe0ffff00fc03f80000000000000ffff000000003ffffc0000000ffff000000003c07fc0000000ffff000000003c00fc0000000ffff000000000000000000000fffef8ffff873ffffb8fffe1cfffef8ffff870000000000000fff8e7ffff7ec0070070071e3fff8e7ffff7ec000000000000
  | 1, 13 => 0xffffff009c02fffffff03f01fffffff009c02fffffff01700bffffff0003fffffffff000fffffffff0003ffc000fff000fffffffff0003ffc000000000000ffffff0003063ffffff000c18ffffff0002853ffffff000a14ffffff0003873ffffff000e1cffffff000007fffffff00001fffffff0000003ffffffffffffffffff0000003ffffff03f01fffffff0000003ffffff000000ffffff0000003ffffc0000000ffffff0000003fff007000000ffffff0000003fff000000000ffffff0000003fc0ff0000000ffffff0000003fb8fe8000000ffffff0000003c07fc7000000ffffff0000003c07fc0000000ffffff0000003c00fc0000000ffffff0000003c47fd7000000ffffff0000003c00fff000000ffffff0000003c00fc0000000ffffff0000003c00000000000ffffff00000033c0e30000000ffffff00000003bfdaf000000ffffff0000000007d87000000ffffff0000000000d80000000ffffff0000000007007000000ffffff0000000007000000000ffffff0000000000000000000ffffff0000000000000000000
  | 1, 14 => 0xffffff0000783ffffff0001e0ffffff00007800000000001e0ffffff0000780000000000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003c00fc0000000ffffff0000000000000000000ffffff0000000000000000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffff0000003c00fc0000000ffffff0000003c00fc0000000ffffff0000000000000000000ffffff0000000000000000000ffffff0000003ffffff000000ffffff0000003ffffff000000ffffffffe3873ffffffff8e1cffffffffe3870000000000000ffffff249d7afffffff2575ebffffff249d7ac000000000000ffffff249c003ffffff257000ffffff2081023ffffff210408ffffff2481023ffffff250408ffffff1c7cf9fffffff1cf3e7ffffff1c7cf9c000000000000ffffff03fc07fffffff03f01fffffff03fc07c000000000000ffffff001c00fffffff007003
  | 1, 15 => 0xffffffe39f7efffffffe37dfbffffffe383063ffffffe30c18ffffffe383063ffffff000000ffffffe383063c00fc0e00c00ffffffe3830633c0e30e30c18ffffffe383060000000000000ffffffe380003ffffffe30000ffffffe003003ffffffe00c00ffffffe003003000e00e00c00ffffffe003000000000000000ffffffdb7efdc0070070071e3ffffffdb7efdc000000000000ffffffdb62850000000000000ffffffdb62853ffffffda8a14ffffffdb62853ffffff000000ffffffdb62853fb8fe8da8a14ffffffdb62853c00fc0d80a00ffffffdb628503b8da8da8a14ffffffdb62850000000000000ffffffdb60003ffffffda8000ffffffd802800000000000000ffffff001c78fffffff0071e3ffffff001c78fffffff000000ffffff001c78fc07fc70071e3ffffff001c78fc00fc00001e0ffffff001c78c0070070071e3ffffff001c78c000000000000ffffff001c003ffffff007000ffffff001c003ffffff000000ffffff001c003c07fc0007000ffffff001c003c00fc0000000ffffff001c000000000000000
  | 2, 0 => 0xfffffffffff83ffffffffffe0fffffffffff83c00fc0fc0fe0fffffffffff80000000000000ffffffffff063fffffffffc18ffffffffff060000000000000fffffffffe853fffffffffa14fffffffffe850000000000000fffffffffc78ffffffffff1e3fffffffffc78c0070070071e3fffffffffc78c000000000000fffffffffc003fffffffff000fffffffffc003fffffffc0000fffffffffc003ffffc0fff000fffffffffc003fff000fff000fffffffffc003c00fc0fc0000fffffffffc000007007007000fffffffffc000000000000000ffffffff63fd3c00fc0fc0fe0ffffffff63fd0000000000000fffffffc1ff8fc00fc0fc0fe0fffffffc1ff8c0070070071e3fffffffc1ff8c000000000000fffffffc03f83fffffffc0fe0fffffffc03f83ffffff000000fffffffc03f83c07fc7fc0fe0fffffffc03f83c00fc0fc0fe0fffffffc03f800070070001e0fffffffc03f80000000000000fffffffc00003fffffffc0000fffffffc00003c00000fc0000fffffffc00000000000000000fffffffbe3873fffffffb8e1c
  | 2, 1 => 0xfffffffffffffc47fff257ffffffffffffffffc472572575ebfffffffffffffc47257000000fffffffffffffc002402405e0fffffffffffff040210210408ffffffffffffc0070070071e3fffffffffffffc472572575ebfffffffffffffc40250250408ffffffffffffcc3f1cf1cf3e7ffffffffffffcc001c01c03e0ffffffffffffc0070070071e3ffffffffffffcc070470471e3ffffffffffffc3ff03f03f01fffffffffffffc007007007003ffffffffffffc04701701700bffffffffffffc000fffffffffffffffffffffc000fff000fffffffffffffffc000fff000000ffffffffffffc000fc0000fe0ffffffffffffc000e30000c18ffffffffffffc000ff8000e1cffffffffffffc000000ffffffffffffffffffc000000fff000ffffffffffffc000000fc0fe0ffffffffffffc000000e30c18ffffffffffffc000000da8a14ffffffffffffc0000000071e3ffffffffffffc0000002575ebffffffffffffc0000001cf3e7ffffffffffffc00000003f01fffffffffffffc000000000fffffffffffffffc000000000000
  | 2, 2 => 0xffffffffffffc3b8da8da8a14ffffffffffffc3b8da8000000ffffffffffffc000d80d80a00ffffffffffffc000d80d80a00ffffffffffffc000000d80000ffffffffffffc380c20c20810ffffffffffffc000c00c00800fffffffffffffc472572575ebffffffffffffc007fff007fffffffffffffffc007007ffffffffffffffffffc0070070071e3ffffffffffffc007007007000ffffffffffffc007007000000ffffffffffffc007007000000ffffffffffffc007007000000ffffffffffffc0070000071e0ffffffffffffc007000007000ffffffffffffc007000000000ffffffffffffc0000000001e0ffffffffffffc0000000001e0ffffffffffffc0000000001e0ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000ffffffffffffc000000000000fffffffffffffff8ff8ff8e1cfffffffffffffc00fc0fc0e00
  | 2, 3 => 0xfffffffffffffc07fc7fc7fe3fffffffffffffc07fc7fc0fe0fffffffffffffc07fc70071e3fffffffffffffc07fc7000000fffffffffffffc00fc0fc0fe0fffffffffffffc00fc0fc0fe0fffffffffffffc47fd7fd7febfffffffffffffc00fc0fffffffffffffffffffc00fc0fc0fe0fffffffffffffc00fc0fc0000fffffffffffffc00fc0d80a00fffffffffffffc00fc00001e0fffffffffffffc00fc0000000fffffffffffffc00e00fc0c00fffffffffffffc00000fc01e0fffffffffffffc00000fc0000fffffffffffffc00000000000fffffffffffff3f8fb8fb8e1cfffffffffffff000f80f80e00fffffffffffff3c7e37e37dfbfffffffffffff007e07e07de3fffffffffffff000e00e00de0fffffffffffff3c0e30e30c18fffffffffffff3c0000e30000fffffffffffff000e00e00c00fffffffffffff000e00e00c00fffffffffffff000000e00000ffffffffffffc3bfdafdafbf7ffffffffffffc007d87d87be3ffffffffffffc000d80d80be0ffffffffffffc3b8da8da8a14ffffffffffffc000d80d80a00
  | 2, 4 => 0xffffffffffffffffffffff000ffffffffffffffffffffc0fe0fffffffffffffffffffda8a14fffffffffffffffffff0071e3fffffffffffffffffff000000fffffffffffffffffc0ffffe0ffffffffffffffffe30fffc18ffffffffffffffff007fff1e3ffffffffffffffff000fff000ffffffffffffffff000000000ffffffffffffffc0ff0ff0ff8ffffffffffffffb8fe8fe8ff4
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2e849578b0f4768cdcdb1034576494d42aa42e8c6c92a974768cdcd290f4768cb0d410f4768cdc819b342e8aa892ad5424a6a1682d34768cb0861a8470a494d42544768cdc861a64768cb0819b44
  | 5, 0, 0 => 0x768cdc929a8592a494ba337576bf14ba125768cb178abb42e84957b34d57684953a1b9496a7e8ba0ce516a214fd1256365d15eabb44e8cb0929a85768cdc929a8612aed19612536892d5da3372dc4307aab374e8eb8929a853f4494ba2bd554a7e892974578aad5da274482494dda9fa2e8495c32545
  | 5, 0, 1 => 0x2e8495c2b375d0a5d1c29251ea951492b852e892d2a297424ac6cfd2ec5768cdc819ac2c4aed092a746606a15da3372dc7e887abb424a6a16c2d0566e9d15d925350aed19b9a819cb614fd3b424a5d156a9fa24a5d162310566e9d0929a87b0a9d1d492537692d4929743f4c015529fa2e84952eb1b5
  | 5, 0, 2 => 0x3f4494ba2b24a8a9d196125350f6949297455423d5dabb42e84954d34d57684953a34c350a7e8ba31b19c9755da33719c6a164ab3724aed0d42d653f4494ba393554aed19b92534cb3959ba7424a71125abb46585d0860f5566e494d42d87b4a7e892b851669515da274658338d42b372e8b2492ad55
  | 5, 0, 3 => 0x768cb0929a85b6aed13a31b24a6a159bbb424a6a1602bb42e89d092ad154e8cb01c925350aed13a32c2067315da33720673184abb4658494d42ce5768cdc819b48eeb081c392535095159b9253500e56c2b3724a6a164bda5768cdcb710320eacdc929a84e8b4d4fd17424a99987abb46587e8ba10f5
  | 5, 0, 4 => 0x768cdc819ac38eaed19b92534ab6d492974554aed8129747524957b34e5768cb0929a85ecaed19b97448c43d610274206714ddabb46585d08190753f4494ba2b2554a7e8929740c0aa95da3372dc92c87a97424ac6d2eaee566e0e4929a8592aed19b903398b25492974554ed1772bb424a5d16cb4e5
  | 5, 0, 5 => 0x4e8cb0929a8752a7e892974586c415da33724a6cd25a9747524954d34e5768cdd3a12534eaed196125350a694fd17424ae143dab3724b018d425d5768cdc861a88eeaed19b925350b6559bac9576494d429fa24a5d15daaa5768cb0ba24b21eaed19612520e6a15da27409a494d42bb42e84954ab8d5
  | 5, 0, 6 => 0x768cb039925350a5d15d9251eaaa9492abb2e892d552bb466e338d428f5768cdc928a15b0b080ba125530c415da17424ad317b297424abc588477524a7e8ba2f95feaed19b925350b354fd12563a5d15dabb466e494d405952e8495c288f4a8aed19b925350a3d4fd174576339552bb424aa69981a85
  | 5, 0, 7 => 0x3f4494ba2ac564b080fd26624a5254ba1255e2c423b2bb466e170929a8566e92c929c5612aed19ba4b24a6d95da17424ad314d2bb466e6a087c775768cdc928a1592aed19ba7420672d5da3374e872881ac2066e40cd61c557689d196125142a7e892abb166aa94ba125534eb1a729fa2e8494202545
  | 5, 0, 8 => 0x1da33724a6a16c2bb466e494d42da5768cdc929a8596b08092a6628892d4fd17424aa2d4429252e8aed222aa524a5d125af95feb080ba38724aa5561026624a6a1882b3724a71525ac95
  | 6, 0, 0 => 0xcdcfd17419c9d1d4b000840cdc929584e8bb9800420768cdd3a0ce350c001da3372e84947aac96000ed0929a869c9d23bb0007687e93a32c1d273180042066e9d0fd1741a2c001da12566e5d119ac96000ed0fd1256585d15a300066e5d092bda5351ed8003b466e9d0928b347ec001da1fa2e8cc8929076000ed0fd1254e8cb059b0003f45d092bb44e8c6d8003b466e494ea974592c001da33724a7e859b096
  | 6, 0, 1 => 0xed19b9251429d23bb0007687e93a32c24a5298001fa2e84953331061ac0019b9254e8aecba24b6000ed13a1fa2e84942730007689d0929bb38e92d8003b466e9d092969486c0019b9fa24a5d01cac96000cdcfd1252a4b25f93000840ed026125350a698003b43f4494a3ab46e4c001da3373f4b24929706000cdcba27424a3d5ec3000768cdc399253511dd8003372e84953a03b11ec001da3372e849447a8f6
  | 6, 0, 2 => 0xed0fd17419c13147b0007689d092974344d398003b466e7e8ba1250cec0021033724a5493a3046001081da27424a6b925b00066e5d13a3a919c83d8003b466e7e8ba125366c0019b9744e8aec928f56000cdd3a1252c46a1ed3000768cdc929a8342b618004204e8494dd839496c0021027424aed0a424b60007e8ba12566ee1439b00066e494ba3b4592bb98003374e87e9d19252b0c002103b44e85d0929de6
  | 6, 0, 3 => 0x10819ba743f45d08cb00066e5d1d488f24a41d8003b42e8494fd2e571ac001da17424a9d07ab306000cdc929747688e564b00066e7e892abb2e8b398003b424a7e8ba3095f2c002102743f452c92be46000ed19b87324a5d0d13000768cdcfd0e9398b258001fa2e8ed13a125662c0019ba744968f8929c56000ed19ba7424a6a222b0007687e8ba274224d898003b44e808826125350c001da3373f449459ac96
  | 6, 0, 4 => 0xed0ba1256587e9753000768cdc9297411eb358003373f4495d4974300c0019b9fa24a0e4ba2ca60010819b9254e86a16a30007685d092b2c3f4bad8001254e8ea59b947496c0019b9fa24a5d164bbf6000cdcba2747523d50f3000768cdd3a0cc24a6a180042066e9d0fd1252a8c000003b44e8cb0929a85000ed19b9fa2e049483b00066e7e8929745921818003372e8495d71fa5ecc000fd17424a998113106
  | 6, 0, 5 => 0xcdcfd274768494abb00066e494d42744bae6d80042066e9d0e2925426c002103374e8494d43da6000cdcba274752494f9b0003f45d13a12575ccb18003b42e8495961fa5ecc002103b424a6a14d34e6000ed13a125350cdda5b000768cdcd429a24b1558003b466e9d0929a8346c001da3374e8494ba24160005d092b374e8e1447b00066e7e892a745762cd8003b424a6a19ba74718c002101fa2e8e1c672546
  | 6, 0, 6 => 0xed19b9fa24a9b8b4b0003f45d1963b424a989800000768cdc929a8592a001da1fa2e89d1550ce6001081da274206494ddb0007684953a32c16629d800420768cdc928a1534c001da3372e8494fd2f76000ed13a32c19c5d125b0008405d0929fa4d2c418003b466e9d092970492c001da3372e892c673096000ed0fd17424acdd4530003f45d19b9254e8f858003b43f44953a0b365cc002103b44e85d0928956
  | 6, 0, 7 => 0xed19b8220e6494d430007687e8ba1250f6e3580033724a5d164abb604c0019ba7424a6a1da39b60007e8ba125840e152a300066e7e892ba92e82b18003b424a5d164aaa11ec001da17424abd19bb7c6000000fd17424ac6d2ea800768cdd3a17424a62d8004203f45d092b1d0f2c001da1744e8cb0670f56000cdd3a3b47cc494d43000840ed19b9251fc6a18004203f45d092a660a6c001da274044494d434e6
  | 6, 0, 8 => 0xed19b9254e86a22e3000768cdcfd17419aa418003b43f49d0ba125374c000fd17424ae159ba546000ed0fd1252e8ab1c6b000768cdcba12541ebdd8003b466e9d0928a1044c0019b97424aa69ed4776000ed19ba7424a6a225b0003f45d13a32c0723398003b43f4cb06717459cc0019ba7424ae8ca924b6001081da27466e494cd300066e495d4974496c318004203f45d09283f4a8c000fd1254e85d199ba96
  | 6, 0, 9 => 0x7e8ba3b44e8c6c673000768cdc928b314eb258001fa2e8495c3a54718c001da3372dc4947aace6000ed0fd1252e89515a300066e7e9da27424a5bd8003b466e338ba24b592c001da27466e5d092a316000cdc92a742dc0e525b00066e494e2a4b4e91dd8004207689d0928da350c0019b9fa2e8ed06728d60007e8ba1257689d18e300066e7e9da17419cb018003b466e494b724b59cc000fd17463a97492c556
  | 6, 0, 10 => 0xcdcba1fa24a9d1d6300066e7e89296e072b398003b424a5d19ba44568c0019ba74072494b11a86000ed19ba74206588e630007687e8929740b8aa980033724a5d15d9fa5ecc001da1252e8cdd25afe6000ed19b97419c23d47b000840ed13a1fa24a2ed8003b466e3387a974592c0019b9fa24aed0ba05e6001081da27424a665b930007687e892b2c2e8b258003b43f4494ba33756ac001da1fa4e8cb0598ce6
  | 6, 0, 11 => 0xcdc929744969d1d4b000768cdc92974344b658003b42e84947aa74698c0021027466e494d43e46000ed0fd17424a9d026b000768cdd3a07124a6a18003373f49d0ba1257a2c000fd2747525d092b486000ed19ba742e84943fb000840ed13a125350d218003373f40e467174592c001da27424acdd929a86000ed13a04c24a6a192300066e7e8929744e8ead8003b466e7e8b7125218c001da1252e8aa8fd30b6
  | 6, 0, 12 => 0x7e8ba12562099a3b300024a9d1d4b372e88cd8003374e87e892ba62d2c0021017424ac7447a5d6001081da27424a66da73000768cdcfd174216b8d8003b466e7e8ba0ce0cec001da2743f4495b714760005d13a32c24a3d5ed3000768cdd3a1252526a18003372e8ea53a1253aac001da12509823cba2c960007e8ba12570e951cdb000768cdc929ac2c492d8001fa2e849533310648c002101fa2e899892b166
  | 6, 0, 13 => 0x10819ba7424a0e4d43000840ed19ba742067318004202e84953a2f1620c0019b9fa24a5d1673a96000cdcfd27424a5c1d4b000768cdd3a1c724a6a180042066e9d0e61037b6c001da3374e87e8928b76001081da3374e87e86fb000840ed19b92532cb39800420768cdd3a1741fec001da3373f42cc672c96000ed0fd17424a41d96300066e5d0928f54e8ea58001fa24a5d15eaac8eec000fd1252e8ed15daaa6
  | 6, 0, 14 => 0xcdcfd1252e8aed64b0003f45d19b9254c2e6d8003b43f49d196125296c001da3374e85d1208ce6000cdcba3a924a7e90bb00066e9d092bb47ac6a18003b42e84952a2e871ac0021033724a9d0d43d46000cdcba1254e8ea5773000768cdd3a17424a9018003b424a5d13a2aa5f8c001da3374e85b8929036000ed19ba7419c330d430003f45d092a7466cea58003b42e84959607311ec00210125768998a3a4b6
  | 6, 0, 15 => 0xed19b9743f43397bb000768cdc9296e496bd98003374e8494e2822496c001da07324a6a19bb246000cdd3a3b4746494d43000768cdcfd1252e8b658003b44e8494d432469cc002103374e8338d43da6000cdcba02224aa69ed30007687e8929740b81318004207689d0929986e6c0019b9252e8b247abda6000ed0929742c4a69a730007689d0261253511218003b42e8cb0671fa5ecc000fd17424a9d187c136
  | 6, 1, 0 => 0xed19b9252e891184b0003f4494ba3b466eb0d8001fa2e84959ba74080c0021017470e4947aa546000ed19ba7424a6a0d13000768cdc92c20350b618003b466e6a13a1258fec0013a1fa2e84959aba36000ed13a125142cdd9230007687e892b2c1662b18003b466e5d13a12548ec0019ba74768078929a8600108092b872e892d2a300066e7e8ba1254bb0198004207689d092843350c001da17424a23d2a38d6
  | 6, 1, 1 => 0xed19b9252e89197b3000768cdd3a17424a68d8003b466e494d41a1534c000fd17424a951c3b846000ed0fd1252e8b242430007685d1961fa24aa698003b424acdcfd174572c001da1fa66e494a5ac96000cdcfd17457649483b0007689d19b84f24a6a18003b424a9d0b724b658c001da1fa2e849564b476000ed19b925496c24b730007684953a32c2e89118001fa24a5d164b1082ac0019ba7419c6a1da39b6
  | 6, 1, 2 => 0xed092b2c4965d16730002e8495d4b373f4bad8003b466e494ba24559ac001da33724a6a13a47b6000cdcfd17424a9d16fb000840cdc92974508f1980042066e7e8ba1254c0c001da27424a6a1a74486000ed092b374e8e34d430003f45d092bb44a8e258003b43f4494b72ce658c0019ba743f4494b9ba36000cdcfd1744e845df430007685d092b2c3f41598004207685d092a9a69cc001da3372e833907af76
  | 6, 1, 3 => 0xed19ba7424a286243000768cdc9297444eb258001744e8cb01c9251eac002103374e84943e9876000ed19b9254965b964b00066e495da174496b018001fa24a5d13a2aa072c001da33724a5d1222c96000ed1961251ea5d16730007685d092b2c11e2218003b466e9d0b7125426c001da3370e6494d444860004953a32c0725d125b0008407e892b871669518003b466e9d092974144c0019b9252e892c1cb096
  | 6, 1, 4 => 0xed0fd32c2e84948630003f45d092ba90981cd8001fa2e8999881258aac001da2746585d0929936001081da04c0e6494d430003f4495960392e8b398003b43f45d13a04d19cc002103372e84954bc096000ed092a746582cd25b00024aed13a31b2e892d8003b43f4cdc9297456ec0019bbb42e84947aac06000ed19b9254962cd84b00066e5d092af6768fdd8001fa2e84953a038658c001da2740986a092c556
  | 6, 1, 5 => 0x1081da337206730d6300066e7e8ba3a924a9898001fa2e849596274752c00210337768988929a86000ed210274658494d430007689d0929a80990bd80042066e9d09289e496c001da2746582cc928f56000cdd3a12538a70d25b0002e8ed13a31b24a3d580042066e5d09282e534c001da1fa24a5d15a2aa6000ed19ba7447c494d4300066e9d092bb4350fcd8004203f4494ba2a84bac001da33724a6a0b12c96
  | 6, 1, 6 => 0x7e8ba1254e8c6c1cb000768cdcfd1252e8b3d8003b43f4495960b359cc000fd125768c6cba2ce6000ed19b9252e817047b00066e494fd1744e8bfd80033724a0e4ba24b592c001da27466e494ba22c6001081da27424a2842630007687e8ba32c19c41d8003b43f45d1961251acc0019b9252e89d15da446000ed19b9fa24ab1c9eb0003f4495d497459cab18003373f4494ba039580c001da1fa2e84954a32f6
  | 6, 1, 7 => 0xed19b9253265d164b000768cdcba125206c2580033724aed0ba239580c001da1744e87e892b4d6000ed19b92516692d64b0004e8494e2a4b66ec918003b42e87e892a9a660c0019b9fa24aed059ac06000ed0ba12566eb9dc6b0002e8495ed337648a6980042066e9d01c8ce350c0019b83924a3d4ba2c96000ed13a337658494d43000768cdcb712520e92d8001fa24a9d1d49476e4c000fd1254e8cb01c8b36
  | 6, 1, 8 => 0x1080ba1254cc23d8830007684953a32c2e8631800420768cdd3a1fa1e0c001da33724b080d42c96000ed13a1a869c4962ab0007687e93a1252e01318003b43f45d092a745b8c001da3371664947aac96000ed19b9fa2e849547b00066e7e8ba2c95763398001fa768494ba2c96bac001da2746585d0929036001081da17424aa59a73000768494ba24b612be58001fa24aed13a31b166c000ba1254e8ea42608f6
  | 6, 1, 9 => 0x7e8ba12566ec6d2eb000768cdd3a0a124b1558004204e87e8ba1256acc0019b9fa2e83392ec066001081da3374e86a087b0003f45d1da1254e8c558003373f44941c8b3592c0013a1fa2e8496083106001081da33724a6a14db000840ed13a125350d3d8004207681cc929a869cc0019b9fa24a5d166abc6000ed0fd17424acc839b000768cdc399a824b1558004204e84941c948496c001da27466e514929a86
  | 6, 1, 10 => 0x1081da17424aa69a4b000768cdd3a1742069418003b424a9d196138496c001da1746584947aaf66000ed19b92536892e3bb00066e495da174476c1d8003b466e49525938612c002103b466e494508736000cdc929a87689d239b0004e87e8ba32624ad558001fa2e89d1961256aac002103b466e9d0928c16000ed19b9253509d2333000768cdcba12541ea3d8004207689d0928a169cc001da1256585d125af66
  | 6, 1, 11 => 0x5d092b2c0727e97b30007685d13a12566423d8003372e84953a297736c002103b42e83394d34e6000cdd3a17424a9041cb0003f45d13a32c24ad5180042066e9d1da125352c0019b9254e8ea4ba23a6000ed13a12569cd28d43000768cdc92974318b258003b466e494d42748eec0019b9fa768494ac2c260007e8ba1254e8131d5300066e5d092a9a7b51218003b42e84953a1dc6fac001da33724a40cba2c96
  | 6, 1, 12 => 0x5d092bb46367e97b30003f4cdc92b552e8b258003b466e494b11a8534c000fd125658ed0ba2c16000ed19ba7424a90459b000768cdd3a1251b86a18004204e8494d431082ac001da3373f4494b807360010813a1252a492daeb0008405d026125534f698003b42e84957b32c6fac001da3373f4494ba2cd6000ed13a32c24a73125b0008409d0fd1252930558003b466e92c929cc612c001da3374e8494d40a36
  | 6, 1, 13 => 0xed19b97424a9058530003f45d092b374bb0098003374e840ce63b4736c001da2746585d092a136000ed19ba742d2494d430003f49d19617424a7158003374e8495da1a8338c001da3374e85d0929a26000ed19b92527092d64b00066e495da2742b892d8003373f4494ba274578c000fd274752cdc9294b6000ed19b8ce2e891164b0002e8495da3375e31dd8003b42e8cb0fd125428c001da1256582ccfd2f66
  | 6, 1, 14 => 0xed19ba74018494d4300066e4953a3a92a292d8003b43f45d1649255bac001da3373f45b892a9460007e8ba27465845df530003f45d13a12575c1318001fa2e89d1960ce752c001da1744e8494fbb326000cdcfd125768571673000768cdc929cc496b258004202e8ed19b925530c001da3374e8494d40146000ed13a12537692d923000840ed13a1251f86a18003b466e9d092974302c001da1fa24a5d1553906
  | 6, 1, 15 => 0x1080ba125534f69a7300066e7e8929c52e8b258003373f45d092a8f516c002103374e8494d43cc6000cdcba29a7b44962ab000768cdd3a17424a7c5800420768cdc929a8534c000fd17424aed1962666000ed092a7409a5d125b000768cdcfd17419cb3d800274768cdd86925350c000fd17424aed13a32d6001080ba1254baba18830007687e889974592d918001fa2e8495c3a548eec001da3374e8494b808f6
  | 6, 2, 0 => 0xcdcfd17424a975ef30008409d0929c537692d80033724a7e8ba3b460ac001da32c24a41cba24b6000cdcfd17424b0152eb000768cdcfd16924a6b18003b44e8494d41a1098c0019ba7438a92c92c5560007e8929744e8aed553000768cdcfd125282b258003b42e89d0269251eac000fd12563a5d0b125d6001080fd1252e89a188300066e9d1da3ed24a6a18003b466e494ba213592c001da1253f45d0263096
  | 6, 2, 1 => 0xed19ba7424a2861cb000840ed19ba7424a4e58001fa2e84953a03909ac001da3374e8494111a860007e892bb42e89d190b0007685d13a32c24a2158003b42e8cb07a92520ec001da3373f45d06728f6001080fd17424a9618830007687e89284d2e8b3980042066e494e2873496c002103373f45d0928776001080fd3374cc494ac300066e7e93a1257685758003b424acdcba08f568c001da3373f44954a1706
  | 6, 2, 2 => 0x1080fd17424a961aab000768cdcba0ce41ea3d8003b466e494ba07e592c001da3374e840ce61c76000ed0fd1254e813459b0003f45d092b8d70a95180042066e9d092987496c0019b925592aecba24b6000ed0fd1256584f5673000768cdd3a1252e07dd8001fa2e8cb01c92520ec000fd1744e8ea492b5c6001081da3374e85d06c3000768cdc92974314b258003b424a5d1649fa5f4c002103b466e9d0929b56
  | 6, 2, 3 => 0x7e8ba1254e8cb1dab000768cdc928852e8b258003b466e4949ea4b592c001da33724a5d07aad960010813a12528892e0ab0007687e9960b324a41d8003372e84954d3b47aec001da1256589d0ba22860007e8ba3b463649483b000768cdd3a24124a7318004207689d0ba1255a4c002103b466e5d087a1f60007e8ba274752495aeb00066e5d164abb24a3d580042066e9d081839398c002101fa2e84952eb1d6
  | 6, 2, 4 => 0x1081da27424a130d530002e8495962f6768ff98003b43f4cdc92974598c001da33724a6a0d08736000cdcba1251ea976033000840cdcba125536f6d8003b466e9d0fd17423ec001da3373f4494ba2876000ed0fd17424a1cd9630007689d0929a8342d398003373f45d09290b576c001da3372e84307ac776000ed19b9fa2dc494da3000768cdc929ac38e92d8003b466e338d42748eec0019b9252e892d2ec066
  | 6, 2, 5 => 0x7e8ba27424aed18fb00066e9d092bb435111d8003b43f4494ba2740c2c002103b466e9d08189b6000ed19b9252e88a164b000768cdd3a0ce2e86898003b466e9d0929a887cc0019ba74768494d44516000ed0ba32c24a3d54d30003f45d1da1254e8cad8003373f449564abb166c001da3374e8494509a160007e8ba12570e0892a3000840ed092b37350a598003b466e5d092a0e51ec001da3373f45d0672cd6
  | 6, 2, 6 => 0x7e8ba125736c6d2eb0008409d19bb5524a6a18003b466e9d0928f9350c0019b97424aed2032ee60007e8ba1254e90458830007685d1961fa24a4398003b42e8494269fa5ecc0019b97424aed1fe2f66000ed092a7466e51925b0008407e892a662e85118003b466e9d092974312c001da17424a23d3a32c6000cdcfd1251670192eb000768cdc9297411ec258003b43f4494ba2c969cc001da33724a6a13a2786
  | 6, 2, 7 => 0xed19b9253f45d02ab000768cdcfd17424a9ad8001254e8cb0ba24b752c0019b9250725d1222c96000ed0ba1255ecd3a3bb00066e7e8929745761cd8003b466e7e93a0e9396c0019b9fa2e833947a8b6001081da0b324aa69a730000007e892974576aa94003b466e7e8ba1250e8c001da1fa6585d092a946001081da33719c6a14d300066e495da1fa2e8c198003373f45d092a74516c002102743f45d0928526
  | 6, 2, 8 => 0xed19ba74008494d43000768cdc928b3488b258003373f45d13a125074c001da1fa2e84953a32f6001081da2742266a1b230007685d13a1253eecb18003b42e8495961fa110c001da3374e8088671a860005d13a32c24a3d5d4b000768cdcfd17421f1dd80042066e49459a8478cc0019b9252e892d3a2ff6000ed0fd1256585d15b3000768cdc9297411eb258003b466e494ba1f359ac001da12566e9d0b624b6
  | 6, 2, 9 => 0x7e892a662e8589883000768cdc92974496a3d80033724a5d13a2bb11ec001da3374e8494d444260007e892bb463a5d164b000840cdd3a07d24a7158003b42e84947aa9a660c000ba125768cdd78c766000ed0fd17424acc9363000768494ba1dd592dfd80042066e9d0e2925350c002103b466e494cba9a6000cdcfd1254e8545f830003f44959617459cea58003b424acb0fd17454cc001da3374e840ce623e6
  | 6, 2, 10 => 0x5d092bb43f49d191b0003f45d092b874a8c918001fa2e8ed092a7463cc001da3373f4494d42d86000cdd3a1258406a1ecb000840ed0ba1250c8d398003b466e7e8929740b8c001da3374e8494d44486000ed19ba743f4494b2b0003f4495da174580a9d8003b42e89d1961253c4c001da3372e84947aa8f60007e892a746582cdd4b0007687e8ba2a366441d8001fa2e84953a31b752c0019b9257685d0fd3076
  | 6, 2, 11 => 0xed19b97419c83947b000840ed19b9cc206a6d8003373f45d1d19254c4c000fd17424a9d1d484c6000ed19b9252dc1cd25b0003f45d092b2c4e8e1d8001fa2e89d19b9257c4c001da1fa658494ba1b46000ed19b97424a64964b000768cdd3a1252e88918003b466e9d092962486c001da1fa24a5d02e33d6001081da3374cc494d43000768cdcfd17419ca1d8003b43f45d19607319cc0019b9fa2e84941ca8f6
  | 6, 2, 12 => 0xed0fd17424a9d0dcb000768cdc92974496b358004204e8cdc929bc496c000fd17424a9998840f6000ed19b87324a588d43000768cdcfd1252e816d80042066e9d081bb438cc0019b925350a69da39b60005d092a5d66eba1cdb0003f4494ba2bb66e9518003b466e494f1174592c001da3373f4494b826c6001080fd17424a9998830003f45d092bb44e2cb18003b466e7e8928b351ec001da1fa2e8134929076
  | 6, 2, 13 => 0xcdcfd17419c9d145b000768cdcfd1252e0b35a103b466e9d0fd17424ae002103b466e7e8928be6000ed19b97424a40964b0007685d092b2c3f4bd18003b466e5d0928f559ac0019b83924a6a13a4776000ed19ba7424a284b13000768cdc819cc4e91dd8003b42e84959baea6f8c001da1744e8cb0478ce6000ed19b925350b3a3bb000768cdcfd2a32e041d8003374e87e8ba125738c001da33724a5b8fd30c6
  | 6, 2, 14 => 0xcdd3a03924a5d0d13000840ed19b9250e66a18003b466e494b708f59cc001da33724a6a16dc776001080fd17424ad412a30002e89d1d49fa24ad398004203f45d1331256b2c001da3372e8495092c96000ed0fd1744e8495993000768cdd3a1a824b1558004204e87e8ba11d6b2c002103b466e4946c9a86000cdcfd1252e80e566b0007689d1961fa24a6a18001fa2e849586a5d4a8c000ba1256587e97b3a96
  | 6, 2, 15 => 0xed19ba742065d0e43000768cdcfd125350b258003b466e9d059925344c000fd1252e8b255503960005d092ba966e9d174300066e7e8ba1254e4e8d800420768cdd3a125142c001da3374e82e0929a86000cdd3a3b47f4494d4300066e5d092ba95ecff98003b466e7e8928b359ac001da1254e85d12432c6000ed19b88f19c5d164b000768cdd3a2c624a6a18003374e8494d439b90ec0019ba74768494d442a6
  | 6, 3, 0 => 0x7e892974768b2591300066e494ba2c95769118003b466e7e8ba05c19cc001da3374e8338d44486000ed19b9fa4e8494b83000768cdc92974490b258003b466e5d0670f551ec000fd17424a9d01db2c6000ed19ba7424a6a224b000840ed19b97424a2618003b466e5d0819078eec0019b925496ed0a93096001081da3373f45d08530007687e99b9252e8ac58003b466e338ba24b51ec0019b9fa2e84953a3d06
  | 6, 3, 1 => 0xed0fd17424a0f92a30007687e8ba32c24a9b18004207689d18e925350c000ba1254e8ea4eeb7f6001081da33724a6a14a30008405d092b554e8ba180027424a6a19bb247b4c001da33724a6a17b4776000ed19ba7424a598d43000768cdd3a1030447318003b42e8495961fa40cc000fd1252e85895daaa60010819ba7422e71925b0003f4495da174098b018003b466e9d009925350c001da33724a9d0d44466
  | 6, 3, 2 => 0x7e89297457a951923000768cdcfd17424ac298001fa2e8cb092907752c001da2748eecb0929a86000ed092b2c0e65d125b0007687e8ba32c20ea8d8004203f45d1330ce620c001da3373f433859a8f6000ed19ba742e8494d3300066e495da152496b258004202e8495c3a545d0c001da1fa24acdcba2b46000cdd3a12538a58925b000768cdcfd1252e8b2d800420768cdc929a8522c000fd1747684952c35a6
  | 6, 3, 3 => 0xcdc92a747525d11db0003f449610174576aa980033724a5d1da2c9604c000fd17424acb1353a960007e892b2c4e85d15eb000768cdc92a7416a92d8003b466e7e8929745b0c001da33724a9d0b707d6000ed0ba32c0e64947ab00066e7e8ba1254e8e918001744e8cb1da1253d6c001da3374e85b8929a86000ed19ba743f45d067b0003f44959b9744e8ac98001fa2e8cdc92a7475ac000fd1250980e4ba2c96
  | 6, 3, 4 => 0xed19ba7424a69224300066e7e892abd2e8b25800420768cdc398ce350c001da1fa24acb0398b36000ed0fd1744e8cc8673000768cdd3a0ce3511558003b466e5d1649253b0c001da1fa2e8cb092a906000ed19b9fa24a2d5673000768cdc929a85351ed800420768cdc92864350c002103374e8494e2a4b6000ed19b9252e89117a30003f45d092a7461f0558003b466e9d0929a8872c001da1256587e8ba30c6
  | 6, 3, 5 => 0xed19b9252e87e984b000840ed0929a84a8e418003b466e494ba24b0aac000fd125768cdcba2c56000ed19b9252e868964b00066e9d092a417685498003b466e9d0929c8350c001da27466ed80929a86001081da3374e82846730007684959608f2e8b398001fa2e84941cb8d4a8c001da33724a9d0d41a56000ed0fd1746584943330008409d026125350f698003373f45d092a5d80ec001da3373f4494b705a6
  | 6, 3, 6 => 0x7e8ba33724a965d43000768cdcfd2742e03398003b466e494d426a8eec001da33724a6a2102f46000ed19b9252dc9216730003f45d092b874a91c18003b466e7e93a125168c001da1254e8cb0478b360009d026125350ed1cdb000768cdd3a1253426a18003b466e494ba1a85b0c001da3374e8494ba23f6000ed19b97449643e3bb0003f45d092a74658ed18003b466e494839a88eec000fd17424aea52a3906
  | 6, 3, 7 => 0xed0fd33724a5d15c3000768cdc9285c2e892d8001fa24aed19b974588c001da3373f4494ba2c960007e892974576b25553000768cdcba1254821cd8004204e8494d434e7b4c001da17424a7d97b32c6000ed19b9254e85a925b0007685d092a746647cd8003b43f4494ba2ac568c001da3374e85d0928dd6000ed0ba27465849507b000768cdd3a17424a3e18003b42e89d1961251bcc001da3373f44949eacd6
  | 6, 3, 8 => 0x7e8ba12570a9d12a30002e84953a1fa760cb18003373f49d0ba12574ac001da33724a5d0542c96000ed19b9251bc5d164b00066e495da174476b018003b466e4953a1a85aec0019ba747685d09299e6000ed19b9251ea6a16c30004e87e99b9747686f5800420768cdc81a74368c001da3372e8170928f56000cdcfd17424a6b1d230007685d092b2c39ebd980042066e9d0819cc38ac001da33724a23c59ac96
  | 6, 3, 9 => 0xcdcfd1257685d165300066e4953a3a92a492d8004202e8495332f1620c001da17424acb047af66000ed19ba7424a68a2fb0007684953a32c2e81f58003b42e84959234e534c002101254cc5d125b106000ed19b9252e875985b000768cdc929740fac258003b44e8cb092974350c0019b9fa24a5d13a2bb6000ed19b925350a6a3bb000768cdc92a7439492d8003b466e494ba20f592c0021033724a6b0e2a4b6
  | 6, 3, 10 => 0xcdcfd1252dcb395eb000768cdc92974344a698003b466e494ba2225ecc002103b466e5d1269036000ed092b3728e92d5a30007684953a32c2e829d8003b43f45d1960ce520c002102740980e4929a86000ed19b9252dc92d8630008409d092b37350f558003b466e9d0929cb496c001da3373f44942e0b36000ed19ba742e849448b0008405d1331251eac418003b466e4953a1703e6c002103374e87146724b6
  | 6, 3, 11 => 0xed0ba2746644947ab000840ed19b907350a8d8003b466e496101a8532c001da1fa2e8494268736000ed19b8730e2494d430007687e892b2c2e81698003b42e89d092b323aac001da2746584947a9a86000ed19b9252e89198630008407e892a66166c418003b466e9d0ba12541ac001da27424acc8ba24b6000ed0fd32c2e8494d63000768cdc9287d2e8b258003b466e494ba1a8592c002102743f45d092b116
  | 6, 3, 12 => 0xed19b9251ea6a164b000840ed19b9030e67318003372e89d1d49253d4c001da3374e8494079a86000ed19b9254e85b925b000840cdd3a2bd24a6a18003b466e9d0819cc8aac001da3374e8494d0c616000ed0fd1256645d16730007687e93a1252e0cc98003b466e9d0d41a119cc001da33724a9d0d44606000cdcfd1252e8b25e9b0003f44959b974768acd8003b466e49453974592c001da3373f45d0673096
  | 6, 3, 13 => 0xed19b9253509d16c30007685d0fd1254e8d318003b466e7e89297059cc001da3374e873081c496000ed19ba742e8408e43000840ed19b9fa2e83518003b43f45d19b92555cc001da3374e85c0928f56000ed19ba7424a5c0eab000768cdcfd17419cb258003b466e9d092970496c002103b466e494caadb6000ed19b9fa24a5b96730007687e93a1256642cd8003b466e9d0b1125350c001da337044494d429a6
  | 6, 3, 14 => 0xed0ba12569cd294d3000768cdc92974488a958003b466e494f9974592c001da3374e8478d44556001081da3374e835ce630003f45d13a125664eb98003b466e494ba0f55b0c001da3371ea5d10f2c96000ed0fd1252e8aa9cab0004e8ed19bc0f24a6a18003b466e5d092a4b614c002103b466e9d0929a86000ed19b9251ea5d165b00066e9d0fd16924a7158003b466e5d06720f592c002103b466e40cba1ac6
  | 6, 3, 15 => 0xed19b9fa2dc3396730008407e8ba1250ecc418003b466e5d0928f5612c001da3374e8338b11a86001081da3372e888083b0003f45d092a666211dd8003b466e494b81fa5ecc000fd1744e8cdc92b546000ed19b9252e892d84b000768cdd3a1252e84118003b466e9d0b70ce496c002103b466e7e8929406001081da3372e8494e8b0003f45d092b2c0e6ea58003b466e9d0ba1251ecc001da3374e85d06720d6
  | 6, 4, 0 => 0x1da33724a5d125ac96000ed19b925350a6a243000840ed19b9ac24a6a1800000768cdc929a85b0a001da33724a5d02e2446000ed19ba7424a5d054b000840ed19ba742186a180017424a9d19608f752c001da33724a6a13a2c96
  | 7, 0, 0 => 0x768cdcfd17404441d51bbb466e9d092c552e890de103b466e9d0598f543ceed19ba743f4494660b3766e9d092974496ed1cdbbb43f45d092a74008ce1c003b43f44953a32c166ccdd3a1fa2e8ed092c2570007e8ba1257689d18db4207689d19b97424a645dda1fa2e849596274720e9d0fd17466e495cdbe477689d0fd174226d91b03c207689d0ba12537623de103b44e85d04792569cf0819ba743f4494ac3f27
  | 7, 0, 1 => 0x840ed19b97424a3d47f3bb43f45d0673374e8e35e103b466e5d09287311eeed13a1740444947ab4e7001081da3374e8338d434207689d092b372fa92dd9b9744e8494eabb4736e001da33724a3d4ba2c9666e9d0fd17476849415bbb44e87e99b97424a6fde102743f44959b8b378ef0813a125768cdcb024b7768cdc928220e65d125bb374e87e8ba1257370a9dda3373f45d0928758eeeed0ba1253f4bd19bb247
  | 7, 0, 2 => 0x768cdc92a742e8b1847ba7424acdcba233768e6ddda3372e8496101fa40aeed19ba7424a5d0b124477687e8ba1250989d2383c204e8494263b42e88edd9ba742e849447b9b90eeed19b9252e89d0fd2227768cdcfd1251d25d164bb374e85d092bb411f0a9e102743f45d19b92505aeed13a17466e7e892b7b7768cdd3a1252e892c0bbb372e84953a25d5dce6dd9ba742e8ed1f31251eae0019b9fa2e89d1d48ce6
  | 7, 0, 3 => 0x66e9d0ba125768fe847bbb466e7e8929742c4a69e103374e85d0fd1251b6eed19ba7424a5d125c4b7768cdc929744e858913bbb44e87e8ba125840d1ddda1fa24a2cd9ba74718ecdd3a1743f4495ed3d67768cdd3a1743f44946e3bb44e87e8ba12509f20ddda3372e84946f2748eeeed19b9740441cc928f578409d0fd17424ac420abb374e85d1da1253d6089d9ba742e84947abb4736eed13a1fa2e849425c2f7
  | 7, 0, 4 => 0x768cdc92a742e892e2e3bb466e7e8929740261cde103374e82ccfd1257b4eed19b9fa2e8a5092c557840ed13a1fa24acdca5bbb466e9d09297417023dd9b9fa24ab25da1747e4ecdcfd1254e85d15e82277689d0ba1dd6fe4962abbb42e84953a4773f4cd1d9ba743f45d092800736e9d0fd125768cdcba36a7768cdcba12541e9d23bbbb466e9d2101253e62cdd9b97424aed0fd2f08eeeed13a1fa24a6a19bb247
  | 7, 0, 5 => 0x66e7e8ba1254ba9d2023bb466e9d0fd1252e85a5dda3372e83d53a125896ecdd3a1fa24a549f939b766e9d0ba1253e6ed1d1bb374e87e8ba1257cc0e5cfd1747689d18e9258aaecdd3a17424b155da1f974e87e8ba33724aed2273a743f45d092c1581ec41dda2743f45d19b9258aeeed19b97424abd8e7c667840ed13a17424a788263b373f449459a744bae6ddda3372e84963b9f65ece0019b9fa24a0e4ba2c96
  | 7, 0, 6 => 0x7687e8ba12520e951923b372e84953a2ee768e6de101fa2e8495da31d0e6eed13a1743f44959bb807840ed13a17424a3d46d3bb466e4947aa742e9171dda33724a7e847974592e7e8ba12566ec353a25d766e7e8ba3b424a9d23f3bb466e7e8ba125044421e103b42e8494399dd6feecdcfd17424a0881c8737768cdd3a1748404947bbbb466e7e892a741671e5dda2743f45d0260ce8aaecdd3a1fa2e8495cd8397
  | 7, 0, 7 => 0x768cdcfd0ce2e858964bbb43f4494ba2c966ee41dda3374e85d0671f08d2f081da27424a6a19bb7f766e9d0ba3b43f449629bc20768cdd3a174206879e103b44e85d0fd1251f8f081da1fa2e8130398ce7840cdc929747689d1823c2066e9d0ba1251bc36de103373f45d13a0ce518f081da3374e84947a9327768cdcba12539ebda3bbc2066e9d092bb42e87f9e1017424aed12eb375d0eed19ba742e84946f0dc7
  | 7, 0, 8 => 0x840cdcfd174768988673bb43f45d210274658339dda2743f45d06704c85eeed19b97424a7cd3a47f7768cdcba1258aa9d0fbbc20768cdd3a0b314e339dda3373f4494ba2ce8b8ecdd3a1fa768495f30b3766e9d0928392c45d125bc2066e9d0fd3ea2b045de101fa2e89d092b376a0eed19ba743f45d11f0ce78409d0fd17424ad560ab97424a9d1d4b373f4dfdc003b466e7e8928b3592ccdcfd1740729d092c4b7
  | 7, 0, 9 => 0x7687e8ba12566e06c39bbb43f45d092c776581cddda3374e87e8ba125018ecdd3a1fa1d2731da39b7768cdcfd17424a0113c3bb43f45d19627424a41de103b466e5d07aa7442aeed19b9fa24a088398b37840ed13a125206cdca3bb374e87e9da1252e8559d9ba743f449459bb4736eed13a12566e7e8ba22d78407e892b372e8ed1343b373f44941ca742e9171e101fa2e84953a387098f081da1fa2e84943db907
  | 7, 0, 10 => 0x7689d0fd1250982ce1f3bb466e496102742dc92dd3a1fa2e8495da33761aeed19b9fa24a5d0b70737840ed19ba742e849477bb374e8495da39b2e88e5e103b44e8494ba24b690eed19ba7424b080ba2447840ed092b372e89d174bbb43f45d092b374e8075d9b9fa2e8495da274808ecdd3a03924a3d4ba16277689d0ba1253badfdbd3bb44e849426174496c91dda2743f4130ba125390eed13a1fa2e8495b004c7
  | 7, 0, 11 => 0x840cdd3a1fa24a0a4a93bb44e87e8ba33724b0add9b9fa24aea53a17459ceed19b9fa1669d092c4b7840cdd3a1fa2e849417bc207689d0fd17424a3b1dda3374e8494ba01311ef081da3372e87e892a9a78409d19b9252e892df23c20768cdc929a84e8b39e103b44e87e8671476e4f0813a1fa2e8495acc157768cdc92a742e908113bbb466e4953a0712e892de102743f45d1f21256c8ecdcfd17424aed13a25f7
  | 7, 0, 12 => 0x7689d0fd12566e5d0be3bb44e87e8ba33764c339e103b466e9d0ba1251dcecdd3a1fa2e8495da3cf77689d0ba1251eacdd92bbb43f45d13a337658339d9ba747685d11d9258aaeed19ba7424a2ccb124b7840cdd3a17424a7e9e63bb44e85d0261251eac91e103b44e84959b97430cf080fd1747684959ba587768cdc929743509d23bbbb44e87e99b9252e8705dda3374e87e8ba0ce186f081da3374e85d07aa0f7
  | 7, 0, 13 => 0x66e9d0ba1250440e447bbb466e5d13a07124a3d5dda3374e849494974496f081da3374e85d0929007768cdc929740fa9d23bbc20768cdc92a7427a6a1dda3374e8494c99742c4eed13a1fa24acdcba17b766e5d092bb47369d176bbb466e7e8928b34e9171d9b9fa24aed0ba27457eeed0fd17409849483c77766e9d0fd1252e8ed1f6bbb43f45d092b2c4e89a9e103b44e85d0928f5690f0813a1fa768494ac04c7
  | 7, 0, 14 => 0x840cdc928737685d11dbc202e8495da27463a23ddda3374e82cc928f52c4eed19ba743f4494d444874e8495da152496cdd923800768cdd3a17424a90593a1fa2e8495da337048eed13a1fa2e84959bb4478409d0fd33724aed0b0bc204e85d07ab3724af91e103b466e23cba125528f0819ba7424aed0599e874e87e9da1252e8589aebc2066e9d0fd17424a0c5dda3372e849447af68eeecdcfd1257529d0ba13d7
  | 7, 0, 15 => 0x768cdd3a1741ea49494bbb466e9d0929fa2e90d1e103374e85d0928f37b4f081da2742e8130478ce7840ed0fd17424a1b99f3c204e87e99b97424a6f1dda3372e89d0929d58cee002103374e8494d43da68409d0fd17424a08d883b373f44953a3a92e8589dda3372e9080929f35eae9d0fd1747684959bb1477689d0ba3373c44962ab8007685d092b2c3f4bd99da3374e849610162350eed0fd17424a1cd9bc707
  | 7, 1, 0 => 0x66e9d0fd17424a089da3c20768cdcba1251e2a69dda1fa24a9d196174900eed0fd17424a131354777768cdcfd17419ca423bbc20768cdcba1251bca69dda17424a132101fa5e8f081da3373f45d03190778409d0fd0392e8495a43bb466e9d0929c72e892dd9b9fa24a5d13a2c9576ecdcfd17424a9d1da3c17768cdcfd1258aa5d1373a743f45d092839098c91dda3373f44961016e59cf081da2742e8494f134e7
  | 7, 1, 1 => 0x66e9d0fd1250722ccb13b373f45d092a7475321ddda3374e84941108f166ecdcfd17424b0252ec737840cdd3a1250725d125bc2066e9d0928b33ceff9d9ba7424a6a2103b490eeed0ba12566e9d174470766e7e8ba1257a69d23bbbb466e9d0ba1fa19c831d9ba743f4495da17484ceed19b9fa19d080ba2c97840ed0ba33724a78839bb373f45d092a740e20e5dda33724a5d053a748eef0819ba7424a54925bf27
  | 7, 1, 2 => 0x768cdcfd2742e849570bbb42e84953a1fa66eca5dda2743f45d092b26906f081da3374e849499a4b7840cdcba27424a7541cbbb466e7e8ba07319d155dda2742e84959b81b11ef081da33724a9d0d42db7768cdd3a0ce1985d125bbb466e9d0ba1c724a3d5dda17424a9d23bb2c11eecdd3a1fa2e8ed0673ca78407e8ba12563aed12ebbb466e7e8929072e8b25dda2743f4cdcba14519cf0813a17424ad54fd37f7
  | 7, 1, 3 => 0x7687e892b374e85d0a6bc207689d092b37350dcddda2743f4494260b3648eed0fd17466e4952cc777840cdd3a1740724947abbb44e85d092c553e6131e103b44e8130fd125350eed0fd1254e85d1562a97840cdd3a1fa24a468a93bb466e4953a1742dc23ddda27424a92d1f33728eecdcba1254ba7e97b39b78409d0fd1252e8130bd3b374e87e8ba03924a4a5e103b466e494ba18c306f0819ba7424a3d4a93f27
  | 7, 1, 4 => 0x768cdd3a1253510822fbc204e87e859b3724af91dda3373f4494ba26a592eed19b9fa24a9d0388b37840ed13a1fa3983a5a43b373f45d092c204e80e1c003374e8494d43b4736ced19ba742e9080929fb7768cdcfd2742e8496263b374e87e9da17424afd5e103b44e85d092b37422f081da2743f42cc92b48766e7e8ba1254ba9d2033bb466e9d0ba0ce1983d5dda1fa2e89d092c7f664ecdcfd17424a97604c777
  | 7, 1, 5 => 0x840ed19ba741d273125bb373f45d13a125768e85d9ba742e8495da0f57acecdd3a1fa2e858892bd27840ed19ba742e849503bbb466e9d0929032e8589dda3373f45d0929ac8eeeed19ba743f45d092a50766e9d0fd17424aed005bc2066e5d092a741eaf51e103b466e9d0928b3496ecdcfd1254e8ea4ba45f7768cdc929fa2e89d22cbc20768cdc92a742e8209d9ba743f45d0929c7072eed19ba742e84946f0227
  | 7, 1, 6 => 0x8409d0fd174768495aebb373f45d0673b44e91cdd9ba7424aed1d1974496eed19b9fa24a5d02d4777768cdd3a17419c83d063a743f45d092bb461b049dda17424a23d9ba748e0e9d0fd174768cdc92c1777687e8929745589d23bbbb466e4947a9a84e91dddda3374e85d01112541ef081da3374e8494ba193766e9d0fd17424aed1fa3c20768cdd3a1253aa2cddda17424a9d1961fa3baeed19b97419c9d0fd4667
  | 7, 1, 7 => 0x66e9d0fd3b42b04962abbb44e85d0261251eb121e103b466e9d0599251eaecdd3a1fa2e8338660397768cdcfd1254e85d0013bb424a1ccba24b66ec91dda3373f41ccba125390eed0fd17466e495b0073766e9d092bb43f45d0acbbb43f45d083aa366ec91e103b44e849459b37466eed19b9253f45d13a46d7840cdd3a1252e87e9e33bb466e9d0929622e8631dda1fa2e84959ba7407ceed19ba743f42cc929297
  | 7, 1, 8 => 0x8409d0ba3b424a7ad8b3c204e85d092b373f4ee9dda27424acdcba1fa460e9d0fd17466e495da3a277687e8ba33724ad8439bbb466e7e8928731670f9e103b466e9d0748f5398ecdcfd17424a9d2103a97840ed13a17424a775a73c2066e5d0928394e8bb9dda2742e8495920f569cf0819ba742e83387abda7840ed19b9fa24a1689ebc207689d092974456dfddda1fa2e8951c81258aaf080fd17424acdd3a0377
  | 7, 1, 9 => 0x7689d0929fa2e8cdd153b373f45d092bb44e9019dda3374e87e8929c7166f081da1fa66e494a5a5973f45d092bb44e8cdd953c207689d0ba125116d01d9ba7424aed00f174496eed0ba07324a3d59bb2474e85d1da1253d6cdd923bb466e9d0fd0ce2c517ddda3373f45d0672748eeeed19ba7424a5d04798878409d0fd3b466e494a4bc2066e7e8ba125768a49d9ba742e8ed1d19251eaecdd3a1fa2e8ed1f311e7
  | 7, 1, 10 => 0x66e9d0fd3b424a560aab9fa24a9d0ba2bd66ec91dda17424a9d1961fa902eed13a17424a7e99bb3f7840ed19b97424a2697b3c20768cdc92974350a69dda2743f4494ba3246e2eed19ba742e823c674557840ed13a12566e51d09bbb466e5d09282239ebd9e103b466e7e8ba125506eed19ba743f4730e38e97840cdd3a1fa76849458bc207685d092a74534d39e103373f4ed0929580e6f081da1254e85d19bafd7
  | 7, 1, 11 => 0x3f45d092bb44e8cde0ebc2066e9d0fd0391d2731e103b44e85d19b925400f0819b9254e85d15eb0373f45d092b376489d1c2bb374e85d1da01e24a3d5cfd17424a13039bb4736eed19b9743f4bd092c5573f45d092a74752cdd883c207689d0ba1251ea10de101fa2e89d092b377b8f0813a125350ed19bb107840cdd3a1fa24a0e459bbb466e5d125a7424b1fde103b466e5d081a7420eeed0fd1252e8b259bc837
  | 7, 1, 12 => 0x4e87e99b9256aa5d0b13bb44e84959b84f2e892dd9ba7424a2cc53bb4736f081da1fa66e5d0929ab7840ed19b9740e623c673bb466e494ba1fa5ed171cfd17424aed13a3378deeed19b9744e87e892c6b7840cdc928b37689d1773b374e87e8ba1257460e5e103373f49d092bb42bce9d0fd17424aed02642e7768cdcba27424a7563fbc204e87e8ba33723afa9dda3374e87e8670cc166ecdd3a0ce2e892dda39b7
  | 7, 1, 13 => 0x8409d09284c76854925bbb466e9d0fd1a824b155e103b466e9d0ba0831eaf0813a1fa2e8339884157768cdd3a12527058925bb374e85d0670f5768e6de103374e85d0929037b6f081da1743f44959ba967768cdd3a1252e83d4d13bb466e9d0671742c4911d9b9fa2e8495313b4736f080fd17466e99892bea7768cdcba0f54e84963fb9fa2e84953a32c768e6ddda27424acdca3945496f081da17424a951743907
  | 7, 1, 14 => 0x66e9d0fd1258aa5d1d33bb466e9d0929740fb0d1e103b44e87e99b94b19cf081da2742e8cdc928947768cdc929744889d164bc20768cdd3a17424a40ddda3372e833907a748eeecdcba1254e87e8fb3a97840ed13a1fa24a6a1a73c20768cdd3a12532692dd9ba743f45d09281e072eed19b9fa2e81cc9292e77689d0ba33709e4947abbb424a5d19b9fa3bab25dda3373f45d13a1251aaf0813a1fa2e8cdc929157
  | 7, 1, 15 => 0x840ed19b8733f4494d43b373f45d01ca7424b1fdd9ba743f4495da3a3166ecdcba1257529d0fd2f674e87e892947768e6db939fa24a9d1963b42e8549e102743f45d1da1250a2f081da33724a6a13a2f67768cdcfd1252e8b3a3fbbb466e9d04797424a721dda3374e87e89297487ceed13a17466e495b008f766e9d0fd17476849628bbb466e7e93a1258fe5c1d3a1fa24acdcba3b46d2eed19ba74044494ba1a87
  | 7, 2, 0 => 0x3f45d092bb466e9d208bb374e85d0fd12576911dd9ba743f45d01c8ce736eed0fd1250e62cd9bb24766e7e8ba1258130112ebc20768cdc92a742e8611c003b43f45d092a7409ad0819b9fa2e849439bc078409d0ba12576823d893bb466e9d0929740fa089dda2742e8cdc92b6111eeed19ba743f45d0b48ce7768cdd3a17424a7ce34bbb466e5d092c553e61cddda3374e8494478b387cf081da3374e8494ba18c7
  | 7, 2, 1 => 0x768cdcba08f24a41e3bba742e8495da1fa66ede5e103b42e849447a54720ecdcba1257529d0fd1cf766e9d0fd17424aed0e1bc2066e9d1da1252b023dd3a1fa2e84959b84f072eed19ba742c4494e624b78407e8ba12562c9d12ebc20768cdc929a84e873ddda1fa24a5d13a162554e0019b9254e8ea4ba24b6768494ba24b66e9d1c6bbb466e7e8ba1254e89e1d9b9744e8ea4fd12543cf081da3374e86a092a1e7
  | 7, 2, 2 => 0x4e87e8ba33724b081d93a743f45d092bb466f0a5e103b466e9d074925350eed13a1fa66e5d0929be7768cdcba1254e87e803bc207689d0929fa2e8615c003b43f45d19612520ed0813a17466e495da1ef74e85d09284c11eed1cdbbb44e85d092b4e1eb121c003372e89d1d49251eaced0ba1251eacdd3a38d77689d0fd17424ac91b1bc20768cdd3a1fa24a285d9ba743f4495da01e166eed19ba743f45d09289d7
  | 7, 2, 3 => 0x840ed0fd17424a9d144bb374e87e81117424af4ddda3373f42cd3a1258feecdcfd1744e8ed092be877689d0fd1132e8589b23bb466e9d0ba12502c7f5dda12566e51d25a748eeeed19b9741ea8793a4777768cdd3a1252e829c1139fa2e84959ba74769005d9b9fa4e8ea4ba1251d2f0819ba742e8ed092a377840cdd3a1fa22e5d0e33bb466e5d092a741eb1ede103374e8495da1a833aeed0ba12566e7e93a4727
  | 7, 2, 4 => 0x7689d0fd12566e13c59bc204e87e8ba12566ed55dda3372e849447a6a8eeeed19ba743f45d0060ce77689d0261744964962abc20768cdcba1253aabd9dda3372e849447c205e8eed19ba742e87e8928f97840ed19ba743f426c74bc207684959ba742e88d5dda3373f4494ba1808eef0819ba742e8fa8f5917766e7e892974592ed1cdbb374e87e8598ce768e6ddda3372e81cc928f5890f081da33724a6a07aa9a7
  | 7, 2, 5 => 0x3f45d09283966e9d1c6bbb466e9d0929742c484ddda1fa2e84959ba7471cecdcfd17424ae6c39bc270010819ba74072494d43000840ed19ba742067319da3374e833a10174488ecdcfd1254e8ea4ba3f2766e9d0fd12538a5d0b13c2066e9d0fd17424af15dda2743f4494ba337024ecdcfd1747689d2020ce7840ed092b374e853925bc2066e9d0929a8768fc9c003373f4495d497459cced0fd1252e8b399bb8d7
  | 7, 2, 6 => 0x768cdcfd27424a5d0b3bbb466e7e93a125282589dda3372e8494f9a748eeecdd3a1fa2e8ed09281f766e7e8ba12504497604bc20768cdd3a17424a21dd9b9fa24a5d1da162580eed0fd17424a1cc3884c77687e8ba12566e1cc36bbb43f45d19b9254b2089e103b466e9d092938496ecdd3a1743f4495da3a074e87e8ba3b466ec34673b374e87e8ba12503ced9dda3374e87e8ba00c252f0819b97424aed0fd27c7
  | 7, 2, 7 => 0x768cdc9297449658964bc207685d0929fa66e955dda3374e84962a97448af0819b9fa24a9d0ba05f77689d0fd17424acdd923bb466e5d092c203f4225d9ba743f45d1da1251a4e7e8ba1254e91ddd484c766e7e892bb42a45d164bc2066e7e8929744bab05d9b9743f4495ed2748eeecdd3a1fa2e8495da3ce7840ed09284c0e65d125bbb44e85d0260f524b155e103b43f45d026107546f081da3372e8338fd29a7
  | 7, 2, 8 => 0x768cdcfd17424a6b0113bb44e8494478b366ec91e103b44e87e8ba1251c4eed19ba742e8494f8448766e9d0fd0ce7685d1f6bbb466e494ba420496c25e101fa24aed0ba274550f081da3374e84952598c77689d0ba42066e494f0bb372e84953a3a93f423de103b44e85d0928966feeed19ba7424a8f8ba24b78407e8ba27424aed1903c204e85d1da1fa24ad7ddda3374e8494ba23e8dcf081da3374e823c929a87
  | 7, 2, 9 => 0x768cdc928f52e858964bb374e87e8ba3b424a461dda3374e8088928f5350e0019b9fa24a5d164abb6840cdd3a1fa2e80a88bb9fa2e8495da3374e91d9e103b42e8130399251eaf0813a174768494f584c7840ed19ba742e8214983bb43f45d13a32c24a339e1033776849531174496ecdd3a3b42a492c92c557768496102746585d125bb373f44953a4772e8ebddda27424a5d12584c85ef081da3373f45d0928e17
  | 7, 2, 10 => 0x840cdc9287376854925bc2066e5d1da26224a3d5dda1fa2e89d092a9c648eed0ba4204e8cb0928f577689d0ba1251ea13217bc20768cdd3a12539892de101fa24a9d0ba2bd098e9d0fd1740980e492c5577687e8928b366e9d1c6bbb43f4496101744e8aa9cfd17424aea59ba74720eed19ba742e88f8928f57768cdcfd17424a1cc96bc2066e9d09297414ef19e102742e87e892bb4632f081da125350cdd3a3907
  | 7, 2, 11 => 0x8407e8ba1250980e439bbb424a9d19bb2c2e892ddda3373f4494ba0ac8eef0819ba743f45d01812a766e7e8ba3b44e84963ebbb44e85d0928de66ec91dda2743f45d1931256c8eed0fd1744e8cb092b647768cdd3a1fa2e8088673bb466e7e892a742e82d5dda3374e85d0929c8324eed19b9fa2e84953a28f77685d092b373f49d1ccbc207689d0fd33724a5e1dda3374e8494ba162314f0819ba742e8494139e77
  | 7, 2, 12 => 0x4e87e8ba125768131de3b374e8494fd17447c0e5d9b9fa2e89d092bb48f8f081da27424a51d19b7277687e892c206585d1673bb466e7e8ba1254e8011dda2742e849507b37648ecdcfd1250725d0b12c97840ed13a1fa2e844db23b374e85d0928393e11a5cfd125768cdd331742c4e9d0fd17424a1301cc2a7840cdcfd1254e85d1df3c2066e9d01c8ce2e892de103b466e4953a1a832ae9d0fd17424aed19bb0e7
  | 7, 2, 13 => 0x7689d0fd04c1664962abbb42e89d19bb2c24a3d5dda3374e8494ba1620fceed19ba7424a2ce1f1f27840cdcfd17424a9881cbc20768cdcba1253266b1dda1fa2e84959ba74500e7e8ba1258409d1960397768cdd3a1252e85a4f9bbb466e7e8ba1254e91e9dda1fa24a5d13a337554ecdcfd1257689d0ba15b7840cdd3a12516629c1cb80066e7e8ba1254bb019a103b424a51d25a744a8eed19b9252e892d864777
  | 7, 2, 14 => 0x66e7e89297459caf63bbc2066e494ba274496c05dda3374e85d0929fa884eed13a12566e5d0a2a32766e5d09287311eed1cdbbb466e7e8ba27424a425d9b9fa24aed0ba420580f081da27424a5d19b9df77689d0ba12566e7ea163bb44e85d19b9253c4d81e103b466e9d0ba125426eed19ba743f449459c3a7840cdd3a1fa24a5d0e2bbb44e87e89284c2e8589e103b466e7e8928ac50af0819ba742e80e4670f57
  | 7, 2, 15 => 0x7687e892b376585d1673b374e87e8928392e858de102743f44941c9476e4f081da1fa24a5d02627e7768cdd3a1251667c234bbb42e8494e7af666ec91dda33724b080ba24b592eed19ba742e8494f9c6c7768cdcba1253f49d21b3c20768cdd3a0b319c92de103374e85d1da1251f4eed19ba743f4494b4c647768cdcfd12520e5d22e3c204e84959bbb428892de103b43f449426073166eed19b9fa24a9d0ba13e7
  | 7, 3, 0 => 0x7687e8ba27424acddc8bbb466e9d0928852e8589e103b466e5d10f0f5534e7e8ba1254e8cdd9603977689d092b3728a5d125bc2066e7e892ace57a4f5d9ba743f4495da0b3790eed19ba742e80886720f7840ed19ba742e864c673bb466e9d0929fa47c2cdd3a1fa2e84958839b82af081da27466e494e124b7768cdc92a7427a58925bbb466e7e8928b32c4b25dda3373f449467174592f081da3374e8494d40a17
  | 7, 3, 1 => 0x7689d0ba0f569c4962aba743f45d1da12562cf95d9b9fa24a5d164bb47e2eed0fd1744e91dc92b327768cdd3a1252e829e1f3c2066e7e9da1254c42cddda3370e65d1259258aaf081da17424acdd3a29577687e892c204e8cb059bbb466e7e8ba107547155dda2743f44945984c85ef0813a1fa2e8339da35d73f45d092c207689d18dbbb42e84953a1fa5cac91dda3374e8494ba0223f8e9d0fd17424acdd930397
  | 7, 3, 2 => 0x840ed13a12528e7e9c1bbb44e8cdcba14524a3d5d9ba742e87e892c207b2eed13a12566e5d0a2a337001081da17424aa69a734204e87e8ba125092ef5d3a1fa2e8495da324824eed19ba742e8494061f37768cdd3a17424a2161abc20768cdcba24b24aa6de103b44e85d12592569eeed19ba742e87e892c487768cdcba1253f4bda3fbbb466e4947ac202e8b25e103b466e9d0598ce1eae9d0fd33724a52dda39b7
  | 7, 3, 3 => 0x840ed13a12522651d25bbb466e7e8ba2c924ab8de103b43f45d092a745bcf081da2743f45d09289f78409d0ba1250980e447bbb43f45d19ba7424b141dda3374e849610174314f081da3372e89d12590f77687e8ba2c966e495b23b373f44953a174768faddda3373f49d0929748baeed19b9740e63d492c55766e9d0fd17424aed01e3bb466e9d0fd174199105e103374e8494a924b800f081da3374e8494839a87
  | 7, 3, 4 => 0x768cdcba1254e87e84cbbb466e4953a174497199dda27424a5d0d4337648f0819ba743f40e4598ce78407e8ba125768cdd333bb466e7e89293d2c4b39dda1fa24a9d19bb2c166e7e8ba1257689d19bb1b7840ed0ba27424acdcf23bb466e7e892c552e8b35e103372e87e892a9a7b4ecdcfd2742e8af492c5578407e8ba1254cced1883a742e8495da1fa66ec61d9b97424a79dff2748eef081da1740e64947ab4e7
  | 7, 3, 5 => 0x768cdc929a88409d1353c2066e9d0929c53f492dd9ba743f4494a914f7e4eed0ba1254e8cb0fd1f074e87e892b372e85141cbc203f45d092b9070e951dda27424a0899b947496eed19ba742e80887aa1e766e494ba24b7689d239bc207685d092a745cadfddda33724a9d0ba16e490ecdd3a17424a7e9feb9b766e9d0fd17424aed2223c2066e7e8ba3b424a1bdd9b9fa24a0e610174592f081da3373f45d063a907
  | 7, 3, 6 => 0x7689d0fd12566e5d0233b374e87e89297429e0e5cfd17424aed19ba6681eeed19ba7424a7e8ba08077689d0fd17424a132103bb43f44959ba742e8abdd9b9fa24a9d0ba3b481af0819b9fa2e849412a5d7768cdcfd1252e89d166bc2066e7e89297457a1cddda3374e85d0928de890eed19ba7424b080ba07e766e7e8ba0390e64962abbb43f45d13a32c24b1fde102743f44959b8b3682eed13a1252e81f59bb247
  | 7, 3, 7 => 0x768cdc929fa2e89d1843bb466e9d09296249717ddda33724a5d125a748eeeed19b9254e85d0b12287768cdcfd1254e85d0bf39fa2e8cdc92be44e91ddd9b97424a3d5da2748e6f081da27424a130478b374e87e8ba33724aed1a9bc207689d092b371ea66dc003b466e494ba244592ccdcfd1254e85d15eac67840ed19ba7424a3d462bbb466e5d0928f54e9199dda3374e87e8928b287ceed13a1fa24acdcba0427
  | 7, 3, 8 => 0x7689d09297414ecdd923c20768cdd3a1252e863ddda3374e87e8ba0ce87cecdd3a1fa2e8339da4517840ed19ba7424a5d0c13b374e85d0111fa24af69dda2743f4494ba16269ceed19b9fa24a2ce102c97840ed19ba742e840c673bb466e9d0ba1253e6089dda3372e8494eaa748eeecdcfd17424a1cc1cc2a766e9d092974488ed1cdbc207689d092b3717892dd3a1fa2e8495da40f098eed0ba1253f4bd99bb8d7
  | 7, 3, 9 => 0x840ed19ba7419c5d0c63c2066e9d092bb411e54dd9b9fa24aed0ba2ce8e6f080fd17466e4952cb5574e87e8ba12566ec91e9bbb466e7e8ba1254e8a91dda3374e84947a9628beeed19b97424a3d53a47777689d0fd12566e51459bb372e87e892a9a768e6ddda1fa2e84952a32471aecdd3a1fa2e8495e9bce7840ed19ba742e849442bbb424acdcba2334e91dde103b466e494ba1fa508f081da27466e5d0929017
  | 7, 3, 10 => 0x840ed0ba12566e9697b3bb466e7e892a742e8175e103b466e9d07a974328eed19b9fa2e83393a2787840ed13a17424a378263c20768cdcba08f20ea8dcba1254e8cb1da1fa3ceeed19b9fa24a1ccba1627768cdcba1250e61c447bb373f45d092bb44e8099e103b42e8cdd3a1253a6eed19b9fa0e62cc92c5577687e892a742e8cddb3bbb44e85d0928f569cd29dda1fa24acdcba145568ecdcba1250729d0fd4667
  | 7, 3, 11 => 0x66e7e8ba1250729d23bba743f45d09284c768e75e1017424a9d0fd33772eeed19ba743f45d0741c87840ed19b9252e887d7b39fa2e84952ec0966ec91c001fa2e84953a32c752ced0fd17424acb13a38d766e7e8929527e49d23bbbb466e7e89297459d1dde103b44e87e89294b690eed19b9fa4e91dc9297078409d092974496c420abc207689d0ba04c24a83ddda1fa2e84953a07b648e7e8ba1254e8ea59bc837
  | 7, 3, 12 => 0x7687e8ba125358cdd923b372e8495da2ee4e91dde102742e84947ab1082af0819b9254e85d15e88f766e9d0ba03911e4962abbb466e49459a743f5199e103b466e494ba08f306eed19b9254e87e8ba16a7768cdc929743f47c164bc207689d19b92529692de103b466e7e89293d59ce7e8ba1254e91ddda33677689d0fd17409847a2abc204e87e89297428ef91d9ba743f44941c9628beeed0929742c4cdd3a2e87
  | 7, 3, 13 => 0x840ed13a3372964947abbb466e5d0929fa42f1ddd9b9fa2e8ed092a74818f0813a1fa2e8cddaa8ce7840ed13a125350cdceebb374e87e8ba125073095dda1fa24a9d0ba2ac648eed13a1251ea6a19bb247768cdd3a17484049520bc2066e9d0fd125174fc9d9b9fa2e8495da3a90e6eed19ba7424a5a4ba24b7768cdc929742c43d54d3b373f449459bb44e91cde103374e87e874bb438ceed19ba742e84947a8dc7
  | 7, 3, 14 => 0x840ed19b9253509d14d3bb466e9d0ba1252523dde103b424a7e8ba2745f6f081da3372e87e8928d97840ed19b9254e85d1143bb466e9d0ba16924a3d5e102743f4ed0ba1256bcecdd3a17424a23c1cc2a7840ed19ba7419c4e125ba743f45d092c55768cd5e103372e84941c87311eeed19ba7424a5d0d444873f45d092b374e8ed2013c2066e9d0599251eaf69dda17424b081961fa5ecf081da17424a130e7af67
  | 7, 3, 15 => 0x840ed13a1743f4495a73b373f45d092c204e8ed5dda2743f45d067337648eed19b9fa1d27313a47774e87e8ba33724aed1f03bb466e9d0fd17424b161e103b43f45d1b2259226ecdd3a1fa2e8ed09282c7840cdd3a17424a84de9bbb466e9d0fd17424b155e103b43f45d083b3753af081da33724a730d624b7768cdcfd1251669d23bbbb43f45d13a12566ed45dda3374e87e8929a8342ecdd3a1250725d0b12447
  | 7, 4, 0 => 0x4e87e8ba337648495f1bbb466e9d0ba12511f0d5dda17424acdd961fa5ecf081da2742e84947a8fc7768cdcfd17424a1ce103b374e849459a4b768e6ddda33724a7e8ba23e612f0819ba743f4ed0928b97840ed0fd17466e4943d3c207687e89297466e959d9b9fa2e8ed13a125816eed19ba7424a23cba1627768cdd3a1744968f8673bb466e9d0478b324b155d3a1fa2e8ed092be5098e7e8ba1254e8cb1da48a7
  | 7, 4, 1 => 0x768cdd3a125166589223c207689d0261252e86a1e103b466e9d0671cc496e9d0fd17424ad75da39b766e494ba24b7689d2023b373f45d1da1254e8f9de103374e85d092bb4416ecdd3a1fa768494ba1557768cdcfd1252e89d1633c20768cdc9287311e2cdd9ba742e8494c9bb4736ecdd3a1fa24a5d0b4839766e9d0fd17424ae6e43bbb466e9d09280c2e892dc003b466e7e8ba12551eccdd3a1fa2e8495da42a7
  | 7, 4, 2 => 0x66e7e8ba1254e8e6dd4bc20768cdc92974496a69dda3374e85d06f1258aaeed19b9fa2e84953a1ca766e9d0929a8840ed1cdbc204e87e8928b3621055d9ba742e8494fd3b47f4f0819b9fa2e8494d61c57768cdcfd17419c9d147bc202e84953a2e8768c41e103b466e5d0928de1b2ecdd3a0b324a3d5da39b73f45d092bb466f03c39ba7424aed19bb0d2e892de102743f45d092b3779af081da3374e85d0929907
  | 7, 4, 3 => 0x66e5d092a74768ea447b9fa2e89d1963b424afa9dda2742e8cdcfd125702ecdd3a17424a088f3bfe78407e8ba1254bacde01bc20768cdcba1253aaa69d9ba743f44962abb42e6f081da2742e84946f34e766e5d0928f57689d2023c2066e9d0929740727f9d9b9fa2e8495da2748f0eed19b9fa2e841c92c7f7840ed0ba12566e9d1743bb466e9d0fd1252e82e1dda3374e85d0061251eaf081da27424a5d03e84c7
  | 7, 4, 4 => 0x768cdcba1253f4bca3bb9fa24aed13a31d2e8589dda1fa2e84953a32c90cf081da3372e84946f0737840ed19b97424a3d54d3c207689d0ba1253c4dfddda3374e8494ba1fa876eed19b9fa2e89d0020ce77689d0ba0ce41ecdd923bb466e7e8929742c4a51d3a1fa2e8495da337842ecdd3a125768fb4ba24b74e85d1da33761a4947abbb44e8494ba1623badfddda3374e87e8ba0cc8aaeed19ba742e883c92c557
  | 7, 4, 5 => 0x66e9d0fd17424a0301cbc20768cdd3a0ce2e884dd9ba747685d1f69251eaeed19b97424a7e979c777840cdd3a1fa2e8714673c20768cdcba07324a83ddda3373f45d164925216ecdcfd1747689d092c0577689d0fd04c19c5d0b13b373f44953a3a92e8549d3a1fa2e8495da04c776f080fd1252e8af59ba547840cdd3a125768548d43c2066e9d0929741eaf31e101fa2e8495da3374f2eed19ba743f4494b48b37
  | 7, 4, 6 => 0x7687e89284c2e89d164bbb466e9d0929741702a1dda3372e873d7b1258aaf0819b9fa2e84952ebdf74e87e8ba02266e495f23a743f45d092b3761a0e5dda3374e8494d40f5890eed19b9fa2e81cc8f4557840cdcba1257689d0363bb44e85d0fd12566ed29d9ba7424a0e610174488ecdcfd17424a0e53a4047768cdcfd2742e8494e5bc2066e9d09287d768549e103b44e8494ba0a7098eed19ba7424a5d125c347
  | 7, 4, 7 => 0x7689d09282266e5d119bbb44e85d07aa1e66ec91d9ba743f4494ba3ed072f0819b97424aed13a058766e7e8ba1257689d03c3bb466e9d0fd17424b125d9ba743f4495f93ed2a4f0819ba742e87e89282e78407e8ba12563a9d12ebbb466e5d13a1253aa089dda2743f4494ba337686ecdd3a1fa24a5d1da39e7768cdd3a17424a23e103c2066e5d01c9fa24aa69dda1fa24acdcba147568eed19ba7424a088ba24b7
  | 7, 4, 8 => 0x4e85d092bb466f03c47bbb466e7e8ba27424a499dda3372e8494fd2f68cceed19ba742e8338fd44877685d092a743f4cddcc3bb466e9d0ba02224a3d5dda3374e908092974486eed0fd1254e8cb0ba146766e9d0ba125206ed1cdbbb43f45d0928734a8c91e101fa2e84942625d812ecdcfd17424aed01e8737840ed19b9252e829d423bb44e8494a3a4b66ec91dda1fa2e849483b3771ae001da33724a6a13a4776
  | 7, 4, 9 => 0x768cdd3a1742c4494c93a743f4495da33761a2cde103b43f45d0929ac098eed19ba743f4494ba0137768cdcfd2742e849631bbb466e9d0928b3840911d9ba7424a5d0c63b4736e9d0fd17424aed19b8367768cdcba1fa24a9d2233b372e8495da1fa5ed1cde103374e87e8929527a6eed0ba1254e8cb0fd46977689d0fd1252c4cddb7bc207685d0fd12566e96ddda3374e87e89280c166eed19ba743f43a4ba1c87
  | 7, 4, 10 => 0x840ed13a12566e2b925b800768cdcfd1252e8b3599ba743f45d1da1167cceed0fd17424acddc6a6a78407e8ba1254ba951883bb466e9d0ba24b24a941dda3374e85d0d41258aaf0819b9fa4e8494ba1af77689d0ba1253e6cdd923bb43f45d092b2c4e81cdd3a1fa2e8495da337676ecdd3a1fa24a088a93f27840ed19b8b33f44954d3c2066e7e892bb42e89ede103b44e8130928f5350eed0fd1254e8cb0ba3707
  | 7, 4, 11 => 0x8407e8ba1254e8ed18ebbb466e9d0ba07d24b155d9ba742e8ed092c203f2eed19ba742e849509c45766e9d0fd125768fb459bb374e87e892974073099e103b44e8494ba1a869cf081da3373f45d092a9473f45d092bb44e8c758d3a742e87e892bda66ec91dda3372e8494fd2f68eeeed19ba743f4494ba1667840ed13a17424a775bfbb374e87e8ba1250440e5d9ba7424aed0ba162476f080fd174768cdd330ce7
  | 7, 4, 12 => 0x840ed19b9252e81f439bbb44e8cdc929e22e8589dda3374e85d04791e8aae9d0fd17424aed19b8217840ed19ba7419c494d43a743f45d1da33724b151e103b44e87e8ba04c19cf081da3370e6494ba1a877687e8ba12509e9d12a3c2066e9d0fd1741a6fa9d9b9fa24aed13a1742daf081da3372e8494fd291766e7e8929742c4b255dbbb43f45d092c204e8135d9b97424a089da2745dceed19b9252e89d125c6d7
  | 7, 4, 13 => 0x66e9d092938496ed1cdbbb43f45d21032c24a41ddda3374e85d09299338eeed19b92516629d3a4777840cdcba125534ed1ed3bb466e9d0fd1250442cdd9b9fa24a9d0ba3b42a2eed13a12566e5d119a30766e9d0fd1257685d0103c20768cdd3a1252e8825dda27424a5d19ba4b454e9d0fd17466e495aab9b7768cdc671744969d23bb800768cdd3a1252e86899da1fa2e8494260738eeeed19ba7424a5d0f82447
  | 7, 4, 14 => 0x768cdcba27424b080fbbc207689d0d433724ad91dda1fa2e84953a33709af081da3374e85d0428ce766e9d0fd1747a64962aba743f45d092b16768e6de103374e84941c8b3496f081da3374e85d0928e07840ed19ba7424a394d43bb466e9d0fd0221d2731dda2743f45d092b37036eed0ba12511e9d12a324766e9d0ba1257680f447bbb43f45d092b2c4e91dde103b466e9d092974142eed19ba742e829c92c557
  | 7, 4, 15 => 0x840cdcfd17424aed1323c2066e7e83997424af4de103374e80e4599251eaf081da33724a5d0538737840cdd3a17424a7e9273c204e87e8ba03924ad75e103374e8495da1c5496ecdd3a1fa2e8ed0924557768cdcfd17424a0613c3bb466e7e8398ce2e8589dda33724a5d1649fa8d2f0819ba742e8494c98397840cdd3a3b424a560f5bbb466e7e892a742e85b9dda1fa24a5d19b945592eed19b97419c3d53a4777
  | 7, 5, 0 => 0x7689d092c2066e5c525bb373f45d01c8ce4e91dde102743f4495da174674ecdd3a1fa2e8ed09292b73f45d092bb44ba951923c207685d19ba7424a435dda1fa2e8cdd9612520eeed19ba748405d0929927768cdcfd0ce2e8b3a3bbbb466e9d0ba21e1eb121dda3373f449439974592ecdcba1257687ea102ef7840ed13a17409833907bb374e87e892974768541dda1fa2e8cdd2c9258aaeed19ba742e8588929027
  | 7, 5, 1 => 0x840ed0fd17424a11d3fbbb466e9d07a9a824b155e103b466e5d13a125114eed19ba7424a5d2101f27840ed19ba7424a64c59bbb466e9d0929744970f9dda3373f45d0d61258aaecdd3a3b424a5d125c5177689d0fd04c2e849622bbb466e9d0fd17424a4d1e103b42e84959b8f552ceed0fd17424acdd3a4707840cdd3a1257685d11dbc20768cdcfd0ce27ab39d9b9fa2e84941ca7480cecdd3a12539892dda39b7
  | 7, 5, 2 => 0x66e9d0fd3b424a560b13bb466e494ba24b4e89e1dda3373f49d0929742e0f081da3374e85d081a5177685d09284c11e9d23bbbb466e9d0ba1253e7121e103374e8495da17433ee9d0fd174226ed1cdb6473f45d092b2c7689d12ebbb466e9d09297414f0ede103b466e5d0fd1250c8f081da27424a6a07ab4e7001081da33724a6a14d342066e9d0929fa166f19d9b9fa24b080ba2c9576f081da3374e8730c98e97
  | 7, 5, 3 => 0x768cdcfd0b319c9d23bbb373f4495da1744e8fbddda2743f45d0928cc098eed19b9fa2e84961026e7840ed19b8ce4e85d1143c20768cdc399251ea6a1d9b9fa2e89d092bb475cf081da2742e84959b9e2766e9d0ba1fa24af6a243bb466e5d0fd1255351eddda3374e8494fd174310eed19ba742e84947ac3e7840ed0ba1fa24a9d1a4bbb43f4494ba1624a8e41dda3374e85d0b1125424ecdd3a1741eaed092c517
  | 7, 5, 4 => 0x768cdd3a1fa2e915494bb373f4495da39b2e8b01dda3374e823c671742c4eed19ba743f45d00611e7840ed13a17419c7e9a73bb466e9d0fd16924a731d9ba742e849509bb4736ecdcfd1744e8495da40a7768cdcba1251ea9d13c3b374e87e8ba12538ae6dd9ba742e8495da0f588eeed19ba743f45d0674557768cdcfd1252c4b262fbbb466e7e892c772e8b25e103b44e849426147496f081da2742e81307aa1e7
  | 7, 5, 5 => 0x840cdcfd1252b09d12ebc20768cdd3a1251ea285e103b466e7e8ba07319cecdcfd17424a976104067768cdc929742c47e97a3b374e87e8928392e90f9d9ba743f45d01c9258a2f0819b9fa2e8ed092a7a766e7e8ba1254e9021cdbbb466e7e8ba1254e9101dda2743f44959317428ef0819ba742e8494818397768cdd3a1fa24a588e4bc20768cdd3a17424a291dda33724a9d0b71fa496e9d0ba1253ceff99bb247
  | 7, 5, 6 => 0x8409d0ba04c3f4495ed3bb466e9d21017424a409dda3374e8494d44203e0ecdd3a1fa24a5d1da43d77689d0ba42024a7cc263c2066e9d0ba3b419c82ddda3373f49d0ba2c619ceed19b92511e5d13a2c978409d19b9256aa5d125b800768cdd3a02224a6a199ba743f45d06739b90ef0819ba7424a0e4ba18c7000ed19b9fa2e833947b3374e87e8ba3b419d0a9e101fa2e8cdc92bb44cef0819ba7411e5d092bd37
  | 7, 5, 7 => 0x840ed0ba0ce66e9d1743bb466e9d0fd174170339d9ba743f45d08bbea736f081da3372e8494398fd77687e8ba2746584948f3c207685d19b9254b223ddda3374e85d0928f51f2eed0fd1254e85d19bc5b766e9d0ba3b43f4fe8673bb466e9d09297447c911e102743f45d092b167c8eed13a1fa2e8495a43247768cdc9297448858964bb373f45d0928394e89e1cfd17424a1313a25d736f0813a1fa2e8ed09284a7
  | 7, 5, 8 => 0x8409d0ba1253f4ed1893bb44e87e8ba33724ad85dda3374e87e8928b387cecdd3a1fa166ed092c517768cdc929743f44dd64bb373f45d092bb44e90a1dda3374e85d06720f8aaf0819b9fa24a9d0ba0347840ed19ba7424a40c59bb373f45d0929077691cddda1fa2e8495932744a8eed0fd17424a9d12a32c7768cdd3a1fa2e8494e43bb44e87e8ba33724ad81dda3374e87e892962350f0813a17466ed54928f57
  | 7, 5, 9 => 0x840ed19b9740e633907bc207687e8ba1254a8e41dda3374e85d092c20424e9d0fd12566e5d1b683978407e8ba1254bacddc53a743f45d092ba366ec41cfd17424acdd333b4736f0819b9fa2e84954a3d3766e5d0928f57b49d23bbbb44e8494ba23366ec91e103b466e9d0928b3318f081da3372e8494d608f7840ed19b97419c3d54d3bb43f45d092b374e8015d9b9fa24a5d1da25d592f081da2743f4494a39c27
  | 7, 5, 10 => 0x768cdd3a17424a24a34bbb466e7e83997424b115dda3374e808867174496e7e8ba1254e8ed1964147840cdd3a1250724e125bc2066e5d0929fa0729f1e101fa2e8495da2740a0e9d0fd17424a131da39b7768cdd3a1fa24a5d0d0b8008407e8ba12563a97593a1fa2e8ed092be6098eed19b9fa2e849483c777768cdcfd1251669d13c3b374e85d092bb43cafeddda33724a7e8ba27448ceed13a1fa2e8cdc9280d7
  | 7, 5, 11 => 0x768cdcba1258407e97a3b372e84953a3a93f4799d9ba7424a5d125a3e072eed0fd17424a9d1960227768cdd3a1741ea87a2abbb466e4953a0042e892de103372e84954d3b47fcf081da3374e87e86218e7768cdc92a743f45d110bbb43f4494ba1454e8951dda3374e8494598a7044f081da2742265d125b6477689d0fd33724a5d0e03c20768cdd3a17411e339e102743f45d089be46c8f0813a1fa2e84958b0397
  | 7, 5, 12 => 0x840cdd3a12538a5d125bbb466e7e8ba27424a4b9dda3373f45d0928730e4f0813a1fa66e495aa8b377689d0fd17424a6ecdbbc207689d0ba1250983edd9ba742e849442bb4736eed19ba7424a730e3a4b77689d0929fa2e8cddc1397424aed13a2ee66ec91dda3373f4494ba2740b8eed19ba742e8088670f57840ed13a17443c3d5a73bb466e5d09287311f1dddda3373f45d092a6a8eef0813a1fa24ac40ba41a7
  | 7, 5, 13 => 0x8409d0fd1252e8131dcbbb44e8494ba33728a911e1027424acdcba3b445ef0813a1fa24acdcba17a7840cdd3a03924a73125bbb466e9d0fd174026339dda3374e87e8928082c4eed19b9258405d1222c97840ed19b9740e63d50f3bb466e5d13a00424a3d5dda3373f44948f174592eed19b9fa2e84946607373f45d092b1082a9d23bb8007687e8ba1256581cd9da1fa2e89d196125226f081da2742e83d489b647
  | 7, 5, 14 => 0x768cdd3a1254968f859bbb43f45d13a125546cc9d9ba743f45d092c2074ceed19b97419c7e97b4777840ed13a17419c775bfbb374e87e8ba022072339d9ba742e87e9ed1258aaf0819ba742e8714928f57840cdcfd1744e8495e03c203f45d1da33724a95ddda1fa66e494a5a748eeeed19ba742e87cc92c557768cdcfd1254e85d004bc20768cdd3a1fa24a6a1d3a1fa2e8ed19b9256b0ecdd3a1fa768494ba1687
  | 7, 5, 15 => 0x840ed13a33724a5d11a3b374e85d1da1257cc7a5dda3372e9080929f30e6ecdcfd17424a9d0020397840cdcba1254e8bd9ed3b374e8495da1522c492ddda3374e8494ba0f5884f0813a1fa2e80e489b6477689d0fd3372e8495b73c203f45d1da27463a339dda27424b0819b974494eed19b9fa24a010ba2ce766e5d092a743f4ed1fbbbb43f45d092b377181cde102742e87e892b4e7b4f081da3373f4338ba2947
  | 7, 6, 0 => 0x768cdcba1254e87da40bc2066e9d01c97424a84ddda3374e823cba12588ae9d0fd1250980e4ba16278409d0ba12509879dff3bb466e9d0ba1251e9121e103374e87e8928af792ecdd3a174768e6c929e97840cdd3a12516629de33b373f45d092a74768979e103372e81ccfd1257b4eed19ba7424a5d125c487768cdcfd1252d29d09ebb374e87e8ba12507a079d9ba743f45d0929c538eecdcfd12527ab39da39b7
  | 7, 6, 1 => 0x768cdcfd1252e8588bfbbb466e7e8928b31591ddd9ba742e8496100f57b2eed19ba7424a5d0099fc7768cdcfd1250445d164bbb466e9d0fd022166339e103b466e4953a0f1350eed19ba742e84962a89078407e8ba1254e8999883c2066e9d0fd125768569e103b466e9d0928de350eed19ba742e84947ac487840ed19ba742e833904bbb466e496102742e8921cfd17424b0813a32c752f081da3373f4494a0ace7
  | 7, 6, 2 => 0x840ed0ba33724a7892cb8007685d092a7465823da1017424aed19ba665e2f0819ba7424a5d0c61877768cdcfd2742e85b8673bb466e7e892a740082cddda3373f44956713d8b8ecdcfd17424a9d1e139b7840ed13a1fa16644db23bb466e9d0fd1250265d5e10125768cdd33174496eed13a1fa2e8cdc0d8ce766e4953a174450ed1cdb9fa2e84959ba74840ecddda1fa2e89d23bb2c19cecdd3a1fa768494ac3e57
  | 7, 6, 3 => 0x3f45d092a74752cdd963b374e85d01c9fa24b121e103374e87e8929c5166ecdcfd17424a9d1d483b7768cdc92a748ee5b925bc202e8ed19ba6624a3d5e103b466e9d0ba0de10aeed19ba7424a5d1258807768cdd3a1252c49122fbbb466e494ba2444e91ddd3a1fa2e8cdc92b556a4f0819b97424aa687abda7768cdd3a17424a33047ba743f45d0929bb768e6ddda1fa2e84953a3370daeed0fd33724a44cba2c97
  | 7, 6, 4 => 0x840ed19ba7424a26d25bc207689d09284c2e88cddda2743f44959b97417ae9d0fd17466e495f244f7768cdc929744e892d843c203f45d092a74620e2ddda3373f45d13a1228fef081da3374e873074a137768cdcfd17424aa5222bbb466e5d0fd1255351dde103374e87e8e61c51d2e7e8ba1254e8ed19bb0f7840ed19ba7416649509bb373f45d092873768e6de103b466e7e8928c059ceed19b9fa2e84953a0cd7
  | 7, 6, 5 => 0x768cdc928732c45d125bbb466e7e8839742c4a8ddda3374e8494538b387cf081da27424acdcba0817840cdd3a12576854925bc203f45d092b374cc0e5dda3373f45d039925896eed19ba742e849481a3e7768cdd3a1fa24a5a62fbbb466e7e8ba27424a4b5e103374e8339da174476eed19ba74840494ba2457768cdd3a1252e86a0d0bbb43f45d092c5566e9c1dda33724a9d0ba2288b8eed0ba12566e9d1c608f7
  | 7, 6, 6 => 0x840ed19ba74206494e63c204e87e8ba1250980e5d9b97424a3d54d3b4736ecdcfd1254e85d1da2ba78409d0ba1fa24acddeabc207689d0ba3373c4339dda3373f44963b96e59ceed19b9fa4e84955197074e87e8ba125620c360abb374e85d0fd125768f5ddda3373f4494399748b8eed19ba741667e892c4877689d0929742c43d5a73bb466e5d0929fa0ad1dddda3373f45d092c2051eeed0fd17424b1553a3327
  | 7, 6, 7 => 0x66e7e892a7457a5d0b13c20768cdc9293d496b39dda3373f4496101742feeed0ba12566ec90fd2ea766e4941c9744969d23bbc202e8494263b44e8bb9d3a1fa2e8495da3370a8eed19ba743f45d09289c7768cdcfd1252e89d21e3bb466e9d0929a88411a5e103b466e7e8ba1250caeed19b9254965d1674777768cdc399251ea5d0b13c20768cdd3a17424a295dda1fa2e8cdc92a596c0eed19ba7424a5d09ba447
  | 7, 6, 8 => 0x768cdcba1250441cc47bb374e85d09288f768e6dd9b9fa2e8495da274844ecdcba03924a3d53a4777840cdd3a17424a2141cbc207689d092b371e46a1e103b466e9d039925350ecdd3a1fa2e8f99da117766e9d0fd17424aed1cfbbb466e4947a97459d1dddda3373f45d13a0ce880eed19b97424a23c4447778407e892bb466e99859b800768cdc9288f2e8b259da3374e87e8928b8026e9d0fd174072cdc92c4f7
  | 7, 6, 9 => 0x768cdc928b34969d23bbc20768cdd3a1741bc879dda3374e8494ba162344e9d0fd17466ef9092c5577687e8ba1254e8cdc01bc20768cdcfd1740cc4bdd3a1fa2e84941131082af081da3374e84944318c766e7e8ba1254e91dc1c3bb424a9d1961fa2e892de103b44e87e8a5925226f081da2743f44942297d7768cdcba1253f49be3bbbb466e494fd174496c25d9b9fa24a0e4399742c4f081da33724a3d49eace7
  | 7, 6, 10 => 0x768cdcfd17424a4323bbbb42e89d1961fa24a3d5dda2743f4cdc9294b044eed19b9744e875492c557840ed13a1252e892da73bb466e5d0929934e91dddda3372e823d3a125896eed19ba743f4338ba1c877689d0fd17466ed80673b373f44941c97459d1dddda1fa2e849426073648f081da3372e849435a067768cdd3a1744964962aba743f45d19b9257c8f81d9b9fa2e84953a3a98e6eed19ba7424a92d1f1387
  | 7, 6, 11 => 0x768cdc929744968f984bbb466e9d0fd1740224a5dda3371664947aa748eeeed19b92511e9d0ba45c7768cdcba1fa24b0814cbc203f45d039b3724af91dda3374e84947a9a8342f081da3374e8494428b37840ed19b9253f42cd423c20768cdcba1251ea365e103373f44941c93d59ceed19b9fa2e84943887377689d0fd17466ed84673bb466e9d0fd0ce1670f9e103374e8494fd3b42a6f0819ba7424aed09b24b7
  | 7, 6, 12 => 0x768cdcba1250087e97b3bb466e5d13a1fa24b135dda3374e85d0928221eef081da3372e8494ea873766e7e8ba125528ed1cdbb374e8494ba24b73721de103b44e85d0928f569cecdd3a1257685d125c2a7768cdcfd1250e62ccb13a743f45d092bb403c131dda3374e87e8ba1208aaeed19b9253510813a4777840ed19b9250e65d125bbb466e9d0ba0f524b155e103b466e7e8ba107546e7e8ba3b424a9899bb247
  | 7, 6, 13 => 0x768cdcfd125166b3a3bbc207685d13a2e824ad91d3a1fa2e8130673b4736ecdcfd1257685d13a40e766e9d092bb47f45d125bbb466e9d125a3e24a731e103b466e5d0399251eaeed19b9fa4e8494ba1b2766e7e8929747689d15f39fa2e84953a31d768e6ddda3373f45d039925252eed19b9fa2e833883c777768cdcfd17424a35a3bbc20768cdcba125206a6ddda33724a9d163174496f081da1fa2e83392a3907
  | 7, 6, 14 => 0x768cdd3a17424a7e927bbb466e7ea101252e8b35dda2743f45d09284c09ef0819b9fa24a5d13a2bd766e9d0fd1740724962abc20768cdc929fa2e860dc003b466e7e8929740b8ccdcfd1250722cd3a4777000ed19ba7424a6a22433b466e9d0ba2c624a3d5dda3374e84945c174496f0819b9250729d0ba228766e9d0ba1251eae6e43bb374e87e8a93f224b155dda3373f44962aa742e0ecdd3a1747684947ac2a7
  | 7, 6, 15 => 0x840cdcfd17424a0e439bbb466e494fd174496b25dda3374e85d05c1251eaecdd3a1fa2e8495d1c887840cdcfd1250e6549f93bb466e7e8ba0ce4d51ddd9b9747689d1771258aaeed19b9fa2e849438c7778409d0ba3b466e494f03bb466e5d0674203f4bd1dda3374e85d0fd12501eecdd3a12507223cba162766e9d0ba3b47f44947abbb42e84953a32c3f4df5e102743f45d0929bb072eed19b9fa2e8494e38737
  | 7, 7, 0 => 0x768cdcfd1251ea5d164bc204e87e8ba1250a7055d3a1fa2e84941cb3785ef081da33724a2cd3a2287768cdd3a1258405d0d13c2066e5d092873768bb9e1033724a6a1da2744bae9d0fd17424acddda3bc77689d0ba12509823d923b373f44953a17458c0e5dda3373f45d0670cc0e6eed19ba7424a088ba244766e9d0fd17424a0e6153bb466e7e8ba42024a421d9b9fa2e84953a033736eed0fd17424a9d00232c7
  | 7, 7, 1 => 0x66e7e8ba1254e80e63c38003f45d092a7475213199ba743f4494ba0b8072eed19ba743f43a4e64557768cdd3a1fa2e83422abb374e85d092bb43f40a1dda3374e87e8928b38b0f0813a17411ecdc92be47768cdd3a1fa24a5d0b13b374e85d0928393f4fe9dda3372e84953a07111eeed19ba743f42cc92c557768cdd3a1748aa7cc673c20768cdd3a0ce3f46a1dda3372e849481a748eeeed19b9740447e892a9a7
  | 7, 7, 2 => 0x4e87e8ba125072c9241bb374e87e8929747682c1dda1fa24acdcba274568e9d0fd1257685d19bb6c7768cdd3a17411e49494bc20768cdcfd1250e62cde103b466e9d0ba125262eed19ba742e8494061fb77689d0fd12566e5d21fbc20768cdd3a12539884ddda3374e85d0fd12586af081da1fa24acdc59a567768cdd3a17449649624bbb466e7e8ba16224aa4ddda33724a5d0c62748eeeed19ba7424a23c599627
  | 7, 7, 3 => 0x768cdd3a1250265d125bb373f45d092bb47461cde102743f45d18b12522eeed19b9252e8b24fd1d674e87e892b372e8ed20cb9fa2e84959ba7470ee31dda3373f44953a2c6166eed19b9fa2e89d0928017768cdd3a1fa24a58a1f3b373f45d1da1254e91d1d3a17424acdcfd37a072e002101fa2e849533310666e9d0fd125166e6e43bc20768cdcfd0731d2731e103372e80e4928f5534ecdd3a1fa24aed059c2a7
  | 7, 7, 4 => 0x840ed13a1253f4130bcbbb466e5d092a741eb119dda3373f4494ba0b815aeed19b9fa2e849438c337768cdd3a1252e8588543bb466e9d0fd1251662e1d9b9fa2e84953a3b4752eed19ba7424a378ba16273f44953a3a966e5d1b93bb466e9d0ba12538e23dd9ba743f45d0928398aceed13a17424acdcfd01c78409d0fd1252e8ed189bbb466e9d0ba0ce1eb121d9ba7424aed0fd3fa166eed13a1253f45d19bb657
  | 7, 7, 5 => 0x768cdd3a17419c33047b9fa2e8cdc92b554e91dde103b466e2cc928f5534ecdcfd1257685d13a4757840495da27463a5d125bc2066e9d0ba3b424a231dda3374e8494fd0b3876f080fd174768495aea587840cdd3a17424a0e447bbb466e9d0929742c483ddda3374e85d0099251eaf081da33724a5d125a947768cdd3a42024a478d43bb466e494ba24b5ed1ddd9ba7424a0881c974496f0819ba7424a23ca93f27
  | 7, 7, 6 => 0x8405d1da27463a4947abc20768cdcfd1250d2601d9b9fa2e81cc673b4736eed19b9fa2e89d0670cd7840cdd3a1fa2e8495edbc20768cdcba1251eaa51dda33724a4e125a748eee9d0ba1251eaf699bb247840ed19b9fa24a9d0cbbbb466e5d0928f55ed1dddda3374e84947a9742ccecdd3a1740440e4928f57768cdcfd1740e64963fbbb43f4494ba337592aa9e103b466e5d092a74414eed19ba742e84962a88e7
  | 7, 7, 7 => 0x768cdcfd17424b08149bbb44e87e892b37166d0dd9ba743f449459bb473cf081da3374e8494478b377684953a4776585d125b9fa2e84959ba7470ee6ddda3374e8494110b3496eed19b9252e8588e7af67840ed19ba743f45d092bc2066e494ba1524e8bb9d9ba743f4494ba013072eed0fd1746589d092aa37840ed19b9252e83d548bc203f45d1da1254c4131cfd17424aed13a337634f0819ba74768494e324b7
  | 7, 7, 8 => 0x768cdcfd17484033947bbb466e9d0110b324a3d5c003b466e9d0d41258aad0819ba743f45d065bcb78407e8ba125768cdc383c20768cdc928b314ea11d9ba742e8495da3a311ee9d0fd17424acddda40f766e7e8ba27424aed1eebc2066e7e81c97424aa51dda33724a9d0b7174496f0819ba7419ced0a924b766e5d0928393f4bda3bbc20768cdd3a08f1d2731e103b466e9d07a9a843ceed19ba742e8494c98227
  | 7, 7, 9 => 0x768cdd3a1742dc4947abb374e87e8ba12503ce6de103b466e9d0928c2496f0813a1fa2e81301c8ce78407e8ba12566e9d1dbbc204e87e99b925296d55dda1fa2e84953a04c85aeed0fd17424a9d19604c74e87e8ba33724aed20b3bb42e89d23bb2c24a3d5e103b466e5d0929fa49aeed19ba74840088929a87840cdd3a174496495273bb466e494e624b4e91ddc003b43f45d13a125664ced19b97424b154fd2f57
  | 7, 7, 10 => 0x840ed19b9744e84944bbbb466e7e8ba00424a41ddda1fa2e844db22748eeecdcfd1257685d160c777768cdd3a1258405d0543c20768cdd3a17424a379dda1fa2e849439b3771aeed0fd1252e8cdd64b9573f45d13a3a966e49489b800840ed19b87324a6a1a103b43f45d092a7468cecdd3a1fa24a561da39b7840ed13a33724a44cd43bb466e5d21027424a751dda3374e87e892813166eed19ba743f45d092a417
  | 7, 7, 11 => 0x768cdcba08f4e84963fbbb466e9d092c20351185e103b466e7e859925528eed0ba1254e87ea103347840cdd3a1741eaed10d3bb466e5d0fd1254291dddda33724a2ccfd2f68eef081da3374e85d092a0f766e9d0fd1250440e459bbb466e9d0929622e86a1d3a1fa2e8ed092b376b6ecdd3a1fa7684961017377687e892c776585d1673c204e87e892b552e8dc9dda3373f45d092873864f081da3374e84946224b7
  | 7, 7, 12 => 0x66e9d0ba12576823de1bbb466e7e8ba125546b25dda3372e849509a748eeecdcfd1254e85d0b70397001081da3374e849450b3b466e9d0fd17423d155d9b9fa2e8494e2a748eeecdd3a17411e339da39b74e87e8ba12566eed1cebbb466e9d09287d2e8589e101fa24aed13a31d166ecdcfd17424af953a25d7840ed19b9fa3983a54a3bb466e7e89296e2e8b39dda2743f45d19b925250eed19b97424b080fb2f67
  | 7, 7, 13 => 0x768cdd3a0b314e4962abbb466e7e892a742e90c5dda3374e85d092903044eed19ba743f4496101a47768cdcba1251eaa6a3dbbb43f45d092a744a8c91e103b466e5d0929cf5ececdd3a1fa2e8495da03d78409d0fd17466e495dc3bb466e9d067174497155e1027424a51d25bb482af081da3372e84947a8647840ed19b9fa2e843151bc203f45d092bb470e951dda3373f45d0928044d4f0819ba7424aed0ba0aa7
  | 7, 7, 14 => 0x7687e892b370985d164bb374e85d092bb43f508de103b466e7e8ba125140eed19b9fa24a9d0b70b37840ed19b87319c5d125bbb466e9d0ba0ce1eb155d9ba743f4495da174848eed19ba7424a088ba18c7840ed19b9fa2e835951b9fa2e84941cb374e91c1d9ba743f4494ba1627a6eed19b9fa2e81cc388ce77687e8ba2746584962abbb466e9d0928a72e8589dda1fa24a9d23bb2c166e9d0fd17424acddda01a7
  | 7, 7, 15 => 0x7687e99b9254b25d0b13bb466e494ba1fa2c4a95d9b9fa2e8495da25c80cf0819ba742e8495da1ed77685d09288f66e9d1c6bbb466e5d0929fa0e6811dda2743f45d092b37370e9d0fd12566e5d1da14377687e8ba125840cb039bc20768cdc928b314e1cde103b466e9d0fd0e4398eed19b9253f45d13a3097768cdc929fa2e88f839bc203f44953a17457aab1e103374e8494ba236800eed19b97424a1ccf84697
  | 7, 8, 0 => 0x840cdd3a1252e823cc3bc20768cdd3a1252e86a1e102742e8130928f57b4f0819b9fa4e85d15e8ce7768cdd3a1253905d125bbb466e9d0ba1fa243155dda27466e495b0174496e7e8ba125768cdd334777768cdd3a1252c47e9213800768cdcfd27424a5c19da3374e87e892974014f081da33724a9d0ba1967768cdcfd1252e89b63bbc20768cdd3a1fa14c4cde103b466e5d0398ce1eaeed19b9fa2e84946628f7
  | 7, 8, 1 => 0x8409d0ba1256207ea0e3bb466e9d0928b314f0eddda3374e83d4ba125390eed13a17466ed80928f57768cdcba27424b1fcfbbc2066e9d0928392ee92ddda3374e8494b10f5350eed19ba7424b154ba1f57840ed19ba7424a5d03ebc203f44953a17466ee51dda3374e8496100b33e4eed19b9fa24a6b0ba16277689d19b9256c25d125bbb466e9d092a4b1670f9e101fa2e8495da3370ececdd3a1fa2e8495da0ca7
  | 7, 8, 2 => 0x4e849426174496ed1cdbc2066e9d0929583f4ff9e103b44e84959b94c496f081da1254e85d19ba2673f45d092a74658ed01cbbb466e9d09282227092dd9ba742e8494f83b47f6f081da3374e85d092884766e5d092a743f4ed1fb3c207689d19b9253c42cddda33724a41cba24b8eeeed19ba7424a3d459c3e7768cdc929744e892d233c20768494ba24b4a8e41e102743f45d092b106bae9d0fd17466e495aa8227
  | 7, 8, 3 => 0x768cdd3a42024a72525ba742e8495da3373f4ddde103b466e9d0928a72e8eed19ba742e849446c377768cdcba12510a9d23bbbb466e5d07a92520f1ddc003b43f44959b974568ced19b9fa24a5893a2c877687e8ba27424a489963c207685d0928f54a8e41e103b44e8494a3a4b6feeed19ba743f4338ba1627768cdcfd1745924962abc203f45d092c154ccc41dda3374e87e8598ce8aaf0819ba743f45d08d3ea7
  | 7, 8, 4 => 0x7687e892b372e851439bbb44e8494ba337496e09cfd17424aed19ba74712eed0fd1254e85d19bb277768cdcfd1252e89d164bbb42e84961027465823de103b466e7e8398b319ceed19b9252e892d354777768cdcba1254e87da34bbb466e49610174496bd1d3a1740984947abb4736eed19ba7424a5d07a9a178407e892bb44cc5d0a3bbb466e9d09297447c23de103374e87e8ba1257a6eed19b92511e5d0b12c97
  | 7, 8, 5 => 0x840cdd3a3b424a5611e3b373f45d13a3a924afa1dda3372e84947aa6a8eeeed19b9fa2e89d092862766e494ba2c97687e9ff3bb466e5d0928f5840bd1e103b43f45d092b374b2eed19b9253f45d2102a57768cdcfd17424a41a3bbc20768cdc929744e8749dda3374e8088929cc496ecdcba1257687e93a3fc7840ed13a1fa24a52c263b374e87e892bb41670f5dda3373f4494ba2c6592eed19ba742e8494031f07
  | 7, 8, 6 => 0x840cdd3a1743f446df53c20768cdcfd1252e86b1dda3374e85d0b10ce41ef081da33724a9d0ba0ab77689d0fd17404444db23b373f45d13a125769129dda17424a9d0fd3378caeed19ba7424b0807a1a87768cdd3a1fa166494e43bb44e87e99b9256c02cddda3373f4494ba0b8592eed0fd17424a9519bb8d7840ed19ba74496494d43bb466e7e89293d59d1dde1027424aed19b97447ae7e8ba125768cdd3a3887
  | 7, 8, 7 => 0x840ed19b9252e81cd01bb374e87e892969768549dda3374e8088ba125426eed19b9fa16649483c777768cdc929744509d23bbbb466e494ba16e3f4bd9e102742e8495a70f57b4f081da1fa24a2cd2a390766e9d0fd17424a714113bb466e7e8929740e61a1dda3372e8494399fa8cceed0ba1258eecb0fd2f67840ed19b9744e8339053bb466e5d0fd125535121e103b466e9d0928f5350eed19b9fa2e84953a4627
  | 7, 8, 8 => 0x768cdcfd17424a1ce3bbbb466e49447c202e8b25cfd17424a131da274808f081da3374e823c598ce7768cdcfd1252e85882e3c20768cdd3a1fa206731e103b466e9d0ba0851eae002103374e8494e2a4b6840ed19ba7424a29d25bbb466e9d0fd17419d081e103374e8495da1fa2ece9d0fd1250982cdda39b766e7e8ba1254e91dddabbb44e87e8ba12566e451d9ba743f4ed0ba1258a4e9d0fd125768cdcba15f7
  | 7, 8, 9 => 0x8409d0fd17476849464bbb44e87e8929740985f1dda1fa24a9d0ba16e658f0819ba743f4714928e97840ed19b9744e84947ebb372e84957b3b47fd1dddda3372e81cc479258aaeed19b9fa24a2cd3547774e87e8ba3b466f03c673a743f45d19b925840f8de103374e87e892bb4340eed19b925167080fd2f477689d092b372e851447bbb466e9d07a9742c4879e103b466e9d092974498eed19b9fa24a1ccb145f7
  | 7, 8, 10 => 0x66e7e8ba1254e8e6e39bbb466e5d0928f55351dde101fa2e849439b1082af081da3374e85d06720f73f45d092bb466e998113b374e85d0929eb768e6de103b466e9d0670c4496eed19b9250e65d0b12447768cdd3a1253e65d0b13bb466e9d092c553e62cde103b466e5d092a743b2f081da3374e85d0670de7840ed0ba27424acdd0b3c2066e9d0ba125326715dda2743f4494ba04c2f6e9d0fd17462105492c557
  | 7, 8, 11 => 0x66e9d0ba1257683d5ebbbb43f45d0672744a8c91e103b466e5d0671cf5ececdd3a1fa2e8ed01e8ce7768cdd3a12511e58a2fbbb466e5d09288f4e91dddda3374e82cc928f5890eed13a1fa24a5d19bb427768cdcfd1252e85a439bc204e8494260392e892ddda3373f45d092a74886eed19ba743f45d092c457768cdcfd17424a33947bbb466e5d09288f4e9199dda3373f45d151907896eed19ba7424b080ba1fc7
  | 7, 8, 12 => 0x768cdcfd1252e85b964bc204e87e89297466ef1de103b466e9d0ba0f543ceed19ba743f45d0661257768cdcfd2742e849563b8007687e8ba1254e8cb19da3374e85d092885044eed19b9fa2e89d09287273f45d092bb44e90198db800768cdc929fa2e8c25a102742e81301c9251eaf080ba1257689d19bae67840cdd3a125350ed1ed3bb466e7e892c202e8171e102742e84959b8f57aaeed19ba7424a6a2104487
  | 7, 8, 13 => 0x66e7e8ba2744ba495f33c204e85d09288f621055dda1fa24a9d196174166eed19b9fa2e84940607377689d0fd12566e5d0b23bb466e5d0fd29a24b155e1017424aed0fd3374d2eed13a1fa24acdca2b6f7768cdd3a1fa24a2e22fbbb466e7e8ba0ce198a3de102743f45d092b376e8eed19ba742e84961020e7768cdd3a1fa23c5d0e43bb466e9d0ba24424b155dda3372e87e89290e8eee001da3374e8494d41a16
  | 7, 8, 14 => 0x7687e8ba1254e91dc26bbb466e494398712e892de102742e8494fd04c774e7e8ba125768c753a4777768cdd3a1fa24a04cb13bb466e9d092c202d692dd9ba743f45d1da0ce194f081da3372e8494442827840ed19b9a84e849551b9fa2e8495da33761a1cddda3373f4494ba13c592f081da3374e8338ba1a87768cdcfd1250444f5673bb466e7e8ba1255291dddda33724a1ce10174488eed19ba742e8496101f37
  | 7, 8, 15 => 0x768cdcba0730e24947abbb466e9d092974170911e103b466e5d0929cf534ecdcfd1257685d1f68737768cdcba1258aa7cd7abc20768cdcba2a33aa41ddda3374e8494ba16911eeed19ba742e84946620f7768cdcba1258407e82bbbb466e7e8929744e91e5e103b466e4953a142496ecdcfd1254e85d2103af7840ed19ba742e81f4673c20768cdc83974496a8dd9ba743f4494ba14f7e2f081da17424acdd3a2817
  | 7, 9, 0 => 0x768cdcba1253f42223bbc2066e4953a2bd2e892dc003b466e7e892974592ced19ba742e90809289077687e8ba47765849483bbb466e7e892a741670f1e103b44e8cdc26125350eed19b9fa2e84953a2e27840ed19ba7424a2cc52bbb466e494112742e88a1e103b466e5d07a907546ecdd3a1fa2e8fa88bc5178409d0fd1250980e459bc204e87e8ba3646aa44ddda3372e8496100f5532eed19ba743f4494ba0ea7
  | 7, 9, 1 => 0x768cdd3a1748aa7cc8f3c2066e9d0ba2bd24a3d5dda33724a7e8ba2a68eeeed19b9fa19c5d13a2c97768cdcfd17424a08839bbb466e5d0929f05e91a5e103b466e5d09285639ef0819ba743f4338ba3d37768cdd3a17449649527bbb466e7e8ba16e24a41de103b466e9d0ba0a719cecdcfd17424aed039bc17768cdc929743f491164bc20768cdcba1fa24a3f9dda3373f4494b727459ceed19b9744e91dc929f77
  | 7, 9, 2 => 0x840ed19b97411e4954d3bb466e9d0929622e892ddda3374e82cd259258aaeed19b9fa2e89d092c4b74e85d092bb466ec3447bbb466e7e8ba125252421e103374e85d0928323fef081da3374e85d09287c7768cdd3a17424b154fdbbb466e9d0ba1251ea03ddda3373f449459974592eed13a1252e8cdcb12327768cdd3a17424a03047bbb43f45d092c776589a9dda3374e8494fd17402eeed19b9fa2e8494d64627
  | 7, 9, 3 => 0x840ed19b9250e62cd25bbb466e9d0598f524b155e103b466e7e859907546f081da3374e83387a9a87768cdcba02224a3d54d3b374e8495da1747da23dc003373f4494ba274576ced19b9fa24a1cc388b37840cdd3a12539871525bc20768cdcfd174358339dda3374e8494ea9742c4eed19b9fa24a9d0ba45c7768cdd3a1743264962abbb466e7e8929744e8a19dda3373f45d0929c8592eed0fd17466e496102707
  | 7, 9, 4 => 0x768cdcfd1254e85d09fbb374e87e8929522c4fc9d9b9fa2e8495da2744eeeed19b9fa2e84953647f766e9d0fd17424af4e22bc20768cdc398b324a3d5d3a1fa2e8495da337860eed19b9fa2e84953a28e7840ed19b97424a64c39bbb43f45d13a125840cc9dda3374e87e8ba1251d6f081da3374e8494da24b77685d19b9253c49d23bbbb466e9d0d442024b155e103b466e9d0fd125264eed19ba7424a3d4ba1627
  | 7, 9, 5 => 0x840ed19b9fa24a4f4da3bb466e494ba2c93f4c2de103b466e5d092a74420eed19b97424abd0fd46977689d092b372e9081193bb424a9d1961fa2e84e1dda3373f4494ba1b48eeeed19b9fa2e841d51c7f73f45d092bb466e99a3b3bb466e7e892974592171d9b97424a9d1d49fa7fcf081da3374e85d06724c7768cdcfd1740e633a3bbbb466e7e892a742dd17de103373f44953a2bd166eed19ba742e84941108f7
  | 7, 9, 6 => 0x3f45d092bb44e8c74113bb466e7e8ba1254e8b81dda3374e85d0c61258aaeed19ba743f45d09292978405d092bb466e9d178bbb466e7e81117424aa51dda3374e87e874962398f081da3372e84953a1d5766e7e8ba1257689c63bbbb466e7e8929742c42b5dda3374e87e892962166f081da33724a9d07a99773f45d092a74768cb187bbb466e9d0ba10324b155e103b466e9d092974496eed19b9fa2e849438a747
  | 7, 9, 7 => 0x840ed19b9250e65d0c639fa2e84953a32c769055e103b466e9d092994496eed19ba743f4338ba445766e7e8ba1254e89c5cdbbb466e7e8928732e90f9d9b9fa2e81cdda1258a2f081da3372e892c92a4d77687e93a32c2e8494e63bb466e5d13a1253f519de103b466e5d0929030e6f081da3374e8494599317840ed19ba742e84947aba7424aed19bc0f2e892dd3a17424aed0fd337836eed0fd17466e4952cc717
  | 7, 9, 8 => 0x768cdd3a1fa2e8330673c207689d19b9252e88b9dda3372e84963b9fa5e8f081da3372e87e8872a3766e9d0ba1253f40e613bc20768cdcfd17424a1a9e103374e87e8929527e4eed19b97411e3393a4777768cdcfd27424b080b83bb466e7e8ba1250e69e1dda3374e87e8ba125020eed19ba743f4494ba1c774e85d1da33781e4947abbb466e7e8ba1254e8b8ddda3374e85d092a4b482f081da3374e8494ba2297
  | 7, 9, 9 => 0x768494ba24b4e8951923bb466e9d0fd125167081dda3374e85d2101f319ceed19ba742e83d48f45578407e8ba33724ad5439bc2066e7e93a1257686c1dda3373f4494d42748eee001da33724a9d0b724b6768cdd3a174840339073bb466e9d09c24b24b155dda1fa2e89d196125224eed0ba12566e9d2102e778409d0fd1252b0cde0abbb466e9d08f174497155d3a1fa2e8cddaa9258aaeed19b9253f44e0ba2c97
  | 7, 9, 10 => 0x3f4494ba2c9768cde0aba743f4495da33781e2cddda3374e85d092903892eed19b9fa2e8494e62c97768cdcfd2742dc49474bbb466e9d09288f2e90f9d9ba742e823dda1258a2ecdd3a1fa2e8495da3a37768cdcba1fa24a9d2353b373f45d092b9b812975e103b466e9d0fd0e9398f081da33724a1cc9c24b7840ed19ba742e831907bbb44e85d0fd125648d39dda3373f44961017415aeed19b9fa2e84963ba787
  | 7, 9, 11 => 0xed19b9fa19c5d164b420768cdd3a1251bc2cddda33724a9d23b974490e001da3373f4494b72ce63f45d092a746591ddd4bbb466e9d0ba125390911dda3372e849447a744f0eed19ba7439892c92c557768cdcfd1744e848a2abbb466e494ba24b4e8c25c003b466e9d092962350ced19b9252e892d1f0737768cdd3a1258403d4d23bb466e9d0ba0cc19c83ddda3373f49d092974362eed0ba1251ea9d12a3247
  | 7, 9, 12 => 0x768cdd3a1744264962abc207687e8ba073226d91d9ba743f45d0e29258aaeed19ba743f42cc8f4557768cdd3a174840494473c204e87e8ba12523ac41dda3373f45d01107319ceed19ba743f45d0928e37768cdd3a1fa24a5d0d13c20768cdd3a0b324a83ddda3373f45d13a1258feeed13a1fa2e844db24557768cdd3a1fa2e849493bc20768cdc3992539892de103b466e494ba21f618eed0fd1254a85d1673247
  | 7, 9, 13 => 0x840ed0ba12566e23d2abbb466e7e8672742e9171e103b466e1ccba125426f081da33724a2cce7af67768cdd3a17424a331073bb466e9d0671622e892de103373f45d0929c50e6f0813a1fa2e8495a43d37768cdcfd17419c9d225bc20768cdcfd1072e86b5e103b466e5d13a125440eed19ba743f45d09281578409d0fd17424a714ddbbb466e9d0fd1252e8635e102742e8cdc92b5511eeed19b9fa2e8494020737
  | 7, 9, 14 => 0x768cdcba0733f4496243c20768cdcfd125350a69dda33724a3d4ba274592eed19b9fa2e89d092c327768cdcba1fa24a9d23dbbb466e7e8ba27419ca39cfd17424a1301ca748eeeed19b974840494fd2f57001081da3374e8494d43420768cdd3a12514e821e102743f45d08bb376b2eed19ba7419c3d4ba1627768cdc929744969d164bc20768cdd3a17424a35de103b466e9d081974398eed19ba7424a2cc539627
  | 7, 9, 15 => 0x768cdcfd17424a9b23bbbb466e9d0929742d2915dda3374e8494ba43e3e4f081da3374e84943e8b37768cdcfd1252e8b3964bbb466e5d092a7400823ddda3372e8494111fa5e8f081da2742e823c89b647840ed19b9253585d125b9fa2e8495da3374e9079dda3372e8494fd2068eeeed13a17424ac91bf9dd7840ed19ba74166494d43bb466e9d0ba02211e339cfd174768cdd331258aaf081da3374e85d0860f57
  | 7, 10, 0 => 0x840ed19ba7449640ce63bb466e7e8ba12535871ddda3373f4494ba162592eed19ba743f42cc671627768cdd3a17424a7c234bc20768cdd3a0ce2e892ddda3374e8494ba18c310eed19ba740447e8929a87768cdcba1254e87e8e83bb466e5d092a9a1eb121dda3373f45d13a07119ceed19b9fa24a4f4ba2c978409d0fd1252e85120abc20768cdcba1ac24a3d5e103b43f4494a3a74560eed19ba743f45d092c3a7
  | 7, 10, 1 => 0x840ed19b97424a21439b9fa2e8495da3378409cddda3373f449459a74592eed19ba7424b080d41a17840ed19ba742e83d4673bb466e5d092a743f4811dda3374e87e8ba0ce252eed19b9250e65d125c777768cdcfd17420ea8e3bbbb466e7e8929740e65f9e103b466e9d0928a7166eed19b9253f45d2103097768cdcba1254e823e1b3bb466e9d0ba08524b155e103b466e5d13a1d519ceed19ba7424a5d0fd23e7
  | 7, 10, 2 => 0x8405d092bb466e99847ba743f45d1da33724ad5de103b466e7e8929ac166f081da3374e8494c99a87768cdcfd1252e8b223bbbb466e7e8ba1251d0b25dda3373f44f5671258aaeed19ba743f4494ba0c37768cdcfd17424a9d13abc20768cdc9293d450b39e103b466e5d092a13528eed19ba743f45d0e38ce7840ed19b9254e82cce93bb466e5d0399251eb1dddda3374e85d047925890eed19b9fa2e84954a47a7
  | 7, 10, 3 => 0x840ed19ba7424a4e925bbb466e7e8ba1255211dddda3374e87e89297416ceed19b9fa24a5d13a2767768cdd3a1744504962abbb466e7e892ace58c4f5d3a1fa2e8ed19b925820eed19ba742e83d61021c7768cdd3a1252e892e22bbb466e7e892a742e82fddda3373f4495649748beeed19ba742e8496101f57768cdcfd1254e85ba403c20768cdcfd1cc3583a5dda3374e85d092c55482eed19b9253f45d1864777
  | 7, 10, 4 => 0x3f4494ba2c9768cdd883bb466e9d0fd17424b0e1dda33724a1cc479742c4eed19b9fa24a5d0b4acd7840ed19b9fa2e84954dbbb466e7e8ba27424a039dda3373f45d0399258aaeed19ba7424a330ba24b7768cdcfd1250e62ce3bbbb44e87e892b372e8515e103b466e49439974450e001da33724a5d125b096768cdd3a17424a7e9063bb466e7e892c202e8b25dda3374e85d0928f588af081da3374e87e8598ce7
  | 7, 10, 5 => 0x768cdcfd17419c9d23fbc20768cdd3a1250fa4e1e103b466e5d13a125404eed19ba7424a5d11f4697840ed19ba7424a40cd43c20768cdcfd17424a3b5dda33724a23cba2ce8eeeed19b9fa24a5d163073766e7e8ba1250e6e6e43bc20768cdd3a1252706a1d9b9fa2e8495da073854e9d0fd1252e8589884157768cdcfd17424a19a3bbc20768cdcfd1744e843ddda3374e85d0661251eae9d0fd17424a0881c84c7
  | 7, 10, 6 => 0x768cdc929745927e97b3bb466e9d0fd17419c635dda3374e87e85992588af081da3374e84943e98c7768cdd3a1252e81f51f3c20768cdd3a1252e8895e103b466e4953a174406eed19b9fa24a5d05c0737768cdcba0f55344962abbb466e9d0ba12541e831d9b97424aed0fd3fa0e6f081da33724a23c9eace7840ed19ba7416633907bbb466e7e892a742e81a1e103b466e9d0fd12518aeed19b97424a9d0fd4667
  | 7, 10, 7 => 0x420768cdd3a1251bc315dda33724a5d0fd1cf592eed19ba742e823c92c557768cdcfd1252e8b1a3bbc20768cdd3a07d24a731dda3373f44953a174032e001da33724a5d125ac96768cdc9288f1669d23bbbb466e9d0ba0ce198839dda3372e87e892a1e592f0813a125350ed19bc157768cdd3a1fa24a58a2fbbb466e7e8ba1254e91dde103b466e9d0929cc350eed19ba743f473074c457
  | 8, 0, 0 => 0xed19ba7424a5d0b124478409d0fd17424aed19bb3c8840cdcfd17424aed13a03387689d0fd17424a132103248001081da3372e84943988f7768cdcfd1252e82cd3a4778840ed13a17411ecdc92913866e5d092a743f473dda39b8768cdd3a125497080ba45f8840ed13a1740987e8928f58840ed19b9fa24a2cd3a2ce866e9d0fd17424aed1cd83d8000cdd3a1252e892dda39b766e9d0ba1fa24a879da39b866e7e8ba1257690253a477866e7e8ba1257689d21025c8
  | 8, 0, 1 => 0x768cdcfd17419d0813a26a8768cdd3a1251eb080ba45f8768cdcfd17424a9d21007187687e8ba12566e9d1c838c8840cdcba1257687e93a26588407e8ba1257689d19bc1f80010813a1fa2e8495884157840cdd3a17424a7e81c8328840cdd3a1fa2e84941c8308768cdd3a1fa24a5d0110138840cdd3a1253f45d1da1368840cdd3a125768548fd24b866e9d0fd17424a0e6104878000cdd3a17424a3d5da39b7840ed19b9fa24a2cd3a13d87687e8ba27424aa8d9bb248
  | 8, 0, 2 => 0xcdd3a1fa2e84941cb9b77689d0fd17424a1319bb24866e9d0fd125736ed0ba3f28000ed19ba743f4494ba169766e9d0fd1258405d1da3f1866e9d0ba125768e6cfd1e5866e9d0fd17424aed0113b68768cdd3a1fa2e9080929298840cdd3a17424aed0fd0938840ed19b9fa2e84953a2e48001081da2743f4cdc9294b78409d0fd1257685d19bb178768cdd3a1fa24a2ce101628840ed19ba743f45d0671258840ed19b9fa24a9d059a85866e9d0fd17424a3a5da39b8
  | 8, 0, 3 => 0x768cdd3a1252e8588fd1f087689d0fd17419d0819bc8388409d0ba1251eaed19bb1088409d0ba12566ec40fd3fe87687e8ba12566e9d12a470866e9d0ba1253f423dda39b866e9d0fd1257685d21045e8768cdd3a1fa2e8496101c787689d0fd174840cdc929238840ed13a1fa2e8cdc92b6484e87e8ba125768cddcdc1288409d092974496ed19bb10866e9d0fd125167081da4878840ed19ba742e8494fd0e5866e9d0fd125073080ba45f8840ed13a1fa2e84959bb488
  | 8, 0, 4 => 0x840ed19b9250e67e8ba24b8768cdd3a1743f43d492c5580009d0fd17424aed19bb0d7840ed19b9252e892d3a2f68000ed19ba7424b080ba2447000cdcfd17424aed13a4047000ed19ba743f45d09280c7768cdd3a1fa24a2ce1045f8768cdd3a1fa2e892c92c558000cdd3a1fa24a2cdda39b73f45d092bb4736cdd3a3908768cdd3a1fa2e9080670cc8840ed19ba742e84946720f8768cdd3a1748407e892a1c8840cdd3a1fa2e8495da0e787689d0fd17424acdc1101b8
  | 8, 0, 5 => 0x840cdd3a174768494fd1eb8000cdd3a1fa24aed0ba3ed7840cdd3a17424a7e81c9ff88407e8ba12566e9d1da38788409d0fd12566e5d1da3ec8840ed19b9254e873cba24b8840ed19b97424a3d53a2f6866e7e8ba3b424a45d3a4778840cdd3a1fa24aed0ba02987689d0fd17466ec9092c558840ed19ba7424a878ba24b8840ed13a1743f44947ab4e8001081da3372e87e892a9a7840ed13a17419ccdcfd1dd87689d0fd17466e4961011188409d0fd17424a0e59bb108
  | 8, 0, 6 => 0xed19ba743f45d092822766e9d0fd17424b081da01e8840cdcba1250729d0fd2f68840ed19b9254e87e8ba22384e85d092b37648ed0fd3fe88409d0fd125166ed19bb108840cdd3a17424a7e9da3c48840ed19ba7424a3a4ba24b8840ed19b97424a3d53a1cf87689d0fd1258405d19bb2887687e8ba1250e70819bb248840ed19ba742e83d492a1e866e9d0fd174840495da3a38840ed13a1fa2e849474b488840ed19b9740e67e8928f5866e9d0929742c4ed0fd1e78
  | 8, 0, 7 => 0x840cdd3a1fa7685d0929c6866e7e8ba125044ed13a409866e9d0ba125768e6cfd3fb866e9d0fd17419d081da39b8840cdcba1250729d0fd1cf8768cdc929fa2e84e13a4778840ed19ba743f45d06718e8840ed0fd1740989d092aa38768cdcfd1744e84961047f80010819ba7424a0e4ba24b7840ed0fd17466e4953a29e8840cdd3a1740727e892a1e8768cdd3a17424b080fd1f08840cdd3a125496ed0ba3f28840ed19b9252e84f4fd2f68840ed19ba742e83a4928f58
  | 8, 0, 8 => 0x8409d0fd12566e5d1da41a8840ed19b9743f44953a2148840cdd3a1fa0725d0928e98840ed19b9251669d0fd2f68840cdd3a174768495f51eb8768cdd3a1fa24a088ba0b384e87e8ba1257680e59bb2480010819ba742e80e4928f5766e9d0fd174840495da3e98840cdd3a1fa7685d09291a8840ed19ba7424a23cba24b87689d0fd17424b0819b84f8840cdcfd1257685d13a2c1866e7e8ba27424a41dda39b8840cdd3a1251eaed0ba3f28840cdd3a1fa24a5d1da0af8
  | 8, 0, 9 => 0x840cdd3a1fa24a0e4ba3f28840cdd3a17424aed0fd1e78001081da3374e85d09299377689d0fd125840cdcba36f87689d0ba12511f0819bb248840ed19b9251669d0fd1cf8768cdcfd17424a7313a4778840ed19b97424a7e839a068768cdd3a1fa2e8494110118768cdcfd1744e849483c4b8001081da3374e849459a4b7768cdcfd17424b1553a26c8840ed19ba741667e892a1e8840ed19ba742e823c928f58840ed092974496cdd3a3908840cdd3a1fa19ced0ba1528
  | 8, 0, 10 => 0x7687e8ba12566ec913a2538840ed13a1fa24acdc598ae8840cdd3a17424a0e4fd08f8840ed19ba743f4494ba0c48840cdd3a1fa2e8ed09282a8840ed19ba743f42cc928e98000cdcfd17424b0813a3a977687e8ba125840cdd3a38d88409d0ba12566e7e9da3f98001081da3374e82cc928f57840ed0ba1251eacdd3a3908840ed19ba7424a7e8ba0c284e87e8ba125840cddda3b180010813a1fa2e8ed092b5d73f45d092bb466f0553a477866e7e8ba1254e89a9da39b8
  | 8, 0, 11 => 0x8407e8ba125768cdd3a26688409d0fd1252e851dda41587689d0fd17409908092c558840ed0fd17466e495b225984e87e8ba125768e6d9bc8387689d0ba12566e7ea104688768cdcfd1258405d13a26d866e9d0fd125840ed0ba1728768cdcfd1748404953a2a280010819ba743f44941c8b378407e8ba125072cdd3a3908840cdd3a1fa24a2cdda3f28840cdd3a1747687e89291b866e9d0fd1742c4ed092bea8000cdcfd17424aed13a4067000ed19b9fa2e83393a4777
  | 8, 0, 12 => 0x840ed19ba7424a41cba24b8000ed19ba743f4494ba43e7000cdd3a1fa2e8ed092c517768cdd3a1253f45d21023e8840ed19b9744e87e892a158768cdcfd1258405d0b12c98001081da3374e85d0929037768cdd3a17424a7c2104698840ed19b9fa2e81cc92aa38840ed19b97424a9d0fd06b8840ed0fd125166cdd3a390866e7e8ba1257689d21048a87689d0ba12566e7ea101db8840cdcfd1744e897492bea8840ed19ba7424a7e8478b38768cdcfd1744e8a8c92c558
  | 8, 0, 13 => 0x840ed13a1fa2e83399bb648840ed19ba742e8494fd20f8840ed19b9741ea9d0929078000ed19b9fa2e84953a2787840ed19b9743f44953a0f188407e8ba1257689d19bb8b8840ed19ba742e87e8928de8768cdd3a1252e8588fd4698001081da3374e8494ba18c77685d092b373f4dfd3a47787689d0fd17466e13092c5588409d0ba125098ed0fd3fe87689d0fd17424b0802642f87689d0fd1252e8cdcb114584e85d092b373f4775da39b866e9d0fd174044ed0929178
  | 8, 0, 14 => 0x840ed19b97424a73cfd2f68768cdd3a1250447e8ba1388840cdcfd1740729d0929078768cdcba1251eb0813a26a8768cdcfd1744e8496101068768cdcfd1252e8b393a4778840cdd3a1fa768494ba15888409d0fd17424a131da03987687e8ba1258409d19bb2c8840cdcfd17424aed13a02587689d0fd17424acdc2642f8840cdd3a1fa24a5d01c9778768cdc929744970813a26a8768cdd3a1fa24a5d059c3e8768cdcfd1254e81ccba1628840ed0fd17424acdc260738
  | 8, 0, 15 => 0x768cdd3a1fa840494ba1c98001081da3374e84949c24b7840ed13a1fa24a51d9bb728840ed19b9fa2e84943986688409d0ba12566e7e9da3768840ed13a1252e851cfd37f8768cdcfd1252e84f53a4778840ed19ba742e8494fd2518840ed0fd1744e84959bb928768cdd3a1fa8405d09292088409d0fd1747684948bb5d80010813a1fa2e8cdc92b557840ed19b9fa24a41cba13d866e9d0fd174768e6c92be68840ed13a12566e7e8ba14c8840ed19b9fa24a4f53a2ce8
  | 8, 1, 0 => 0x768cdd3a17424b080fd4698768cdcfd1740e708092c55866e9d0fd1252e8549da39b8768cdd3a1fa0445d0929cc87689d0fd12566e5d2101458768cdcfd1748409d092aa18840ed19b9fa1669d0929078000ed19ba7424a5d125a3e77689d0929744970819bc83866e7e8ba1250730813a26a8000ed13a1fa2e84959bb247840ed19ba742e8494fd0c68768cdcfd1252e85893a4778840ed13a1fa2e84959b8c88840ed19b9fa24a9d0ba0698840ed19b97411e9d092aa38
  | 8, 1, 1 => 0x66e7e8ba1254e91ddda3a98840ed19ba7424a7e8ba07d8840ed13a1743f44959b8f28840ed19b9fa2e849439a7487689d0fd1252e82cd9bb24866e9d0ba3b43f4ff892c558001081da3374e8494e624b7840ed19ba743f4494ba1a887689d0ba1251eb0819bc838840cdcfd17424a9d01ca7d8840ed13a1fa24a5d0260458840ed13a17424acdc2608f866e7e8ba1254e91ddda48787689d0fd17424b0802604b84e87e8ba125044ed19bc158768cdd3a1fa2e8494670cc8
  | 8, 1, 2 => 0xed19b9fa2e84953a0047840ed19ba743f43a4929cc8768cdd3a1fa2e9080928d08768cdcfd17424a9d0110188840ed0fd17466e9d092a9d8768cdcba1254e87ea104668001081da2743f45d089b647840ed0ba1254e87e99bb9a8768cdd3a1252e87e8b11378768cdd3a1fa24b154ba4648840cdcba1250e6ed0fd3fe8768cdd3a17419d080fd1f08840cdcba1254e8bd9da3fe8000ed19ba743f45d0110ce7768cdcfd1251670813a26a8840ed13a12566e774ba24b8
  | 8, 1, 3 => 0x840ed19b97424a9d07aa9a8001081da3374e85d092a13766e9d0ba1257687e9ff3fa80010819ba743f45d0929c57840ed19ba7424a5d0fd0a78000ed13a1fa24a130ba1627840cdcfd1254e85d1da2bd8840ed19ba742e8494e619388409d0fd17424a45d9bb10866e9d0fd174768495f53e5866e9d0fd1747684948bc518840ed13a17424a3d59b9dd866e7e8ba1257689d2104738768cdcfd1252e917d3a47784e87e8ba1250730819bc83866e7e8929742c4ed13a25d8
  | 8, 1, 4 => 0x768cdcba1254e87ea101ce8768cdd3a17424a7ea104378840ed19ba742e87e89288383f45d092bb466ec413a4778840ed0fd1254e85d19b93b8000ed19ba742e87e892c4877689d0ba125044cdcfd37f87689d0fd1252c4cdcba372866e9d0fd17424a339da39b8768cdd3a1fa24b080ba008866e9d092974497081da39b8768cdd3a17411f08092c5588409d0ba125072cdcfd1dd87689d0fd12566e51cba1628768cdd3a1fa24a58a1045f8768cdcfd17424b0813a4778
  | 8, 1, 5 => 0x1080fd17424aed19ba667768cdd3a17424b080fd0168768cdd3a1253f45d2101378840ed0fd12566e9d0ba2b084e87e8ba3b4736cdc92b648840ed0fd17424acdc3986e8840cdd3a125768548ba24b8840ed13a125166cdcfd1dd8840ed19b9744e87e89290e8840cdd3a17424a23dda3fe8840ed19ba743f44947a9a88840cdd3a1252e8ed125c00866e9d0ba1251eb081da39b8768cdd3a1258405d0b12448840ed19ba743f45d0670c48768cdd3a1fa24a478ba1628
  | 8, 1, 6 => 0xed19b9252e892d3a4777768cdcba1fa24a8793a4778768cdcfd1250449d0ba13d88409d0fd17424ac419bc158840ed19b9fa2e84953a2948768cdcfd17424a9d2104338001081da2743f45d09284c7768cdcba1253f4bd93a4778840cdcfd1744e8495da3df8840cdd3a1251eaed0ba1528768cdd3a1fa840494ba1698768cdcfd1250449d0ba2ce8768cdcba1254e87e8e7c668768cdcba1254e91dcfd1f684e87e8ba3b424a45d9bb248840cdcfd17424aed13a25d8
  | 8, 1, 7 => 0x768cdcfd17424a3a53a47787689d0929fa2e84e19bb248000ed19b9fa24a1ccba1627840ed13a1fa24acdcba37287689d0fd33724a44cba162866e9d0fd125167081da39b8000ed19b97424a3d53a4777840ed0fd17424a9d19bb3e88409d0fd125768c40ba3728001081da3374e85d0928857840ed13a1fa24a130ba0b38840cdd3a1fa24a0e4ba1528768cdd3a1fa24a088ba1628768cdd3a1743f44961046c8768cdcba1253f473d3a4778840ed13a1fa24acdcba1478
  | 8, 1, 8 => 0x66e7e892bb42e8fc93a4778000ed19b9fa24a5d1674777768cdd3a1258407e8ba16b8840ed0ba12566e9d0fd1e388409d0fd17424acdc1c83584e87e8ba125768cde1030d8840ed19b97424a7e93a08888407e8ba1254e8951da3108768cdd3a1fa2e90809291e866e9d0fd17424a089da487866e7e8ba1257689d2104048840ed19ba742e87e86720f8768cdd3a1258405d0fd1f48768cdd3a1fa2e90809280c8840ed19b97424a9d047a828768cdd3a17424b080fd1fd8
  | 8, 1, 9 => 0x768cdd3a1fa24a088ba45f84e87e8ba125648ed19bc1584e87e8ba125768cdd8830d8768cdcba1253f423d3a4778840cdcba1254e87e9da2ec87689d0fd17424a7319bb24866e9d0fd1257685d2103ed8840ed13a17424acdc4788b8001081da3373f44949eace7840ed19ba7424a338ba24b8840ed19b9254e87e8ba1428840cdd3a1fa2e84941c92a8840ed13a17466e494fd2198000cdcfd17424a0e53a4777840cdd3a1fa24a2cdda1528840ed19b9253f45d13a2a68
  | 8, 1, 10 => 0x1081da2742e87e892b4e7000ed13a1fa2e83399bb247768cdd3a1fa2e8494114208840ed19ba742e87e8670c6866e9d0ba125840ed0fd1f88000ed19ba743f45d092c557000ed19b9fa24a2cd3a4777840ed13a1fa2e8cdc670c888409d0fd17424acdc1cb3c8001081da33724a9d0ba2287840cdcfd17424a9d01c8338840ed19ba742e83d4fd21e8840ed13a174496cdc92b648840ed0fd1254e85d19bb688840ed19ba742e8338928f5866e9d0ba1253f47c1da39b8
  | 8, 1, 11 => 0x840ed13a1fa2e84959bb758768cdd3a1fa2e82cc92c558000ed19b9fa24a9d0ba2c6766e9d0ba1253f479dda39b8000cdd3a1fa2e8495cdc877000cdd3a1fa2e8495da42a7768cdd3a174840494fd1f38001081da3373f45d0928737840ed13a1fa2e8cdc92913866e7e8ba3b44e902492c558768cdd3a17419d080fd4698840cdd3a1fa2e80e4928ce8768cdd3a1748407e8929218840ed13a1741eacdc92b648000ed19ba7424a23cba1627840ed19ba7424a5d07a8e58
  | 8, 1, 12 => 0x840cdd3a1257687e8ba2388001081da3372e84947aa9a7840ed19b9fa4e8494ba1b48840ed19ba743f42cc928ce8840ed19b9fa24a1ccba0b387689d0fd17424b0819bb398840ed13a1743f44959ba188001081da17424acdd3a2e87000ed19ba743f4494ba0b87840cdd3a1fa2e8494e61c588409d0fd174072cdc92b648000cdd3a17424aed0fd3fa78409d0fd174098ed0929178840cdcfd17424a1cdda4098840ed19b9fa2e89d0398ce84e87e8ba125044ed19bb108
  | 8, 1, 13 => 0x7689d0fd17424b1559bc848768cdcba1250449d0fd1cf8768cdd3a1258407c0ba24b88409d0fd1747684959bb5d8001081da3374e85d09288f78409d0ba1257687e99bc1c8768cdcfd17424a41d3a4778000ed19ba7424a088ba24b7768cdd3a1740447e892a1e8840ed0fd17424a9513a3908840ed13a1250987e8ba1388768cdcfd17419d0813a4778840ed13a1fa166cdc92b648768cdcba1250449d0fd2f6866e7e8ba125840ed13a27187689d0ba125648cdcfd37f8
  | 8, 1, 14 => 0xed19ba743f4494ba0137840ed19ba7424a23cba0b387687e892a742e84f59bb248768cdcfd17424a9a93a47788409d0fd17424aed19b8538768cdcba1258407e93a2f48768cdd3a1fa0445d0928e988407e8ba125768cde0aa668768cdd3a17424a3d6101f08840cdcba12511eed13a4098768cdd3a1252c47e8ba24b8000ed19ba742e8088928f577687e892a742e8b399bb2488409d0ba125768cdcfd1ee866e9d0fd1257685d1f93ed8840ed19b97424a9d0fd09a8
  | 8, 1, 15 => 0x66e9d0fd174736ed092bea8001081da3373f45d092a947768cdd3a1fa24a5d21043e866e9d0fd17476849610451866e9d0fd17476845c92c558000ed19b97424a7e97b4777001081da2742e8494eeb7f7000cdd3a1fa2e84941103978407e8ba125768cdd3a38a87689d0fd1252e85899bb24866e9d0fd125044ed0ba3f288409d0fd17424a131da4158768cdd3a1fa24a3d4ba1628840ed13a1fa0985d0929cc8768cdcfd1744e8496102a088409d0ba1257687e99b9da8
  | 8, 2, 0 => 0xed0fd17424a9d23bb2c7000ed19ba743f4494110b378407e8ba1257689d204b1d8840cdcfd1740e6ed0929178768cdcfd17424b0813a2788768cdd3a17424a088fd08f8768cdcfd1254e91dcba4808840cdd3a17424a79cfd3fe8001081da2743f45d0260ce7001080fd17424aed13a31d78407e8ba1257689d19ba528840ed19b9fa24a5d039980866e9d0ba125073080fd1f08840cdcfd17424a975da4098840cdcfd17419ced13a25d8840ed19ba743f45d0929948
  | 8, 2, 1 => 0x840ed19b9250e67e8ba138866e9d0ba125768e6cfd4698768cdd3a1fa2e833a1011e8840ed19b9744e8494fd1d58768cdd3a1743f4496100f487689d0fd12566ec90ba45f8840ed19ba7424a7e8ba24b8768cdd3a1743f44961021b8768cdd3a1253f45d21046e8840ed13a1fa19ccdcba3728840cdd3a17424a0e4fd1e78000ed19b9fa24a9d0ba16e7768cdd3a1fa2e84e092c558840cdd3a1fa24a5d1da3c98000ed13a1fa2e84959b81b7768cdd3a125167080fd1f08
  | 8, 2, 2 => 0x8409d0fd1747684959bb168840ed19b9fa0e65d0929cc8001081da2742e8cdc929e2766e9d0fd1257685d0a914f84e87e8ba3b466f05492c558768cdd3a1fa2e873092c558768cdd3a1252e908125a3e8000ed0fd17424acdd3a47070010819ba7424aed0ba23b766e7e8ba1254e81cdda39b87689d0fd17424b0819bb248840ed13a17424a130fd37f8840ed19ba742e87e8928f58840ed13a12566e5d0fd23387685d092b373f47753a477866e9d0fd125768e6cba14f8
  | 8, 2, 3 => 0x840ed13a1fa2e83399b9138840ed0fd1250989d0ba13d8768cdcfd17424b0813a0048840cdd3a17424afa8fd3fe866e7e8ba125768e6d3a4778768cdcfd1740449d0929078768cdd3a1fa2e9080110ce8840ed0fd1250989d0ba2ce8000ed19ba743f45d0674557840ed19b97424a9d07a8f18840ed19ba742e84947a8de8840cdcba1257689d0fd2ee88407e8ba1250e6ed19bc158840cdd3a1fa24a45cba15284e87e8ba125768c419bb248768cdcba1254e91dcfd4818
  | 8, 2, 4 => 0x840cdd3a1fa2e80e492bea8000ed13a1fa2e8cdc92b607840ed13a1fa2e844d9bb648768cdd3a1253f45d21045a8840ed19ba7424a5d04798c8768cdcfd17424a0893a26a866e7e892bb42e85493a4778840ed19b97424a9d0fd20687685d092a743f4bd99bb2487689d0ba1258407e99bb7e8768cdcfd1742c49d092aa387689d0fd125099080ba1628840ed19ba742e892c92a518768cdd3a1fa2e8496104418840ed19ba7424a23cba1388001081da3373f45d0398ce7
  | 8, 2, 5 => 0xed19b9fa2e849483c777768cdcfd17424a9d0398718001081da1fa2e84952a390766e7e8ba1254e8975da39b8768cdd3a1258407e8ba2428840cdd3a1743f4495da3da88409d0ba12511eed19bc158768cdd3a1743f4496104488840ed19ba7411e5d0929cc87689d0fd12566e130ba1628840cdd3a1fa24aed0ba0ba8768cdd3a1252e892e104698000ed13a1fa2e8cdc92b617000ed19ba743f449459c3e7768cdcfd1748404953a26c8000ed19ba743f45d0929c87
  | 8, 2, 6 => 0x4e87e892b372e851dda39b8840ed13a17424acdc7a8f28840ed19b9744e81cc928f58840ed19ba7424a5d0478868840cdd3a1257685d0fd1ec8840cdcba1254e87e9da3f88001081da3374e85d0478ce74e87e892b37648ed0ba3f28768cdd3a1fa24a5d2100b28840ed19b9743f44953a2f88840ed19ba7424a5d07a9a880009d0fd17424a131da39b7840ed19ba7424a5d12587d8768cdd3a17424a3d6104698840ed19b9254e81ccba24b8840ed19b9fa2e841d3a2a38
  | 8, 2, 7 => 0x7689d0ba125044cdcfd1dd8768cdcfd17424a3393a4778840cdcfd17424a0e53a0738768cdc929744970813a4778840ed19b9253f45d13a30c8840ed19b9fa24a1ccba2ce8768cdcfd1258409d0ba2c88768cdcfd2742e84f492c558840ed19b9fa2e89d092aa38840ed19b9254e85d09ea28866e9d0ba125073080fd4698840cdd3a1253f45d1da2368840cdcfd1744e8495da29f8000ed19b9fa2e8495354777000ed19b97424b080fd2f47768cdcfd2742e8b3892c558
  | 8, 2, 8 => 0x840ed19b9fa2e84953a2908768cdcfd1250e7080ba1628768cdd3a125167080fd4698840ed13a1fa2e8494263378768cdcba1251eb0813a4778840ed19ba742e849474a1387687e8ba1258409d19bb8f83f45d092b374e8951da39b84e87e8ba125768cddcdb0d8840ed19b9fa24a1ccba13d87687e8ba125648cdd3a390866e9d0fd17424a479da39b8768cdd3a1fa2e858892c558000ed19ba742e84962a9f37768cdcfd1254e85d1672c68001081da3374e87e8929a87
  | 8, 2, 9 => 0x840ed19b9fa2e89d0928668840cdc92974496ed13a25d8768cdd3a1fa24b080ba1758840ed19b9253f45d13a21f866e7e8ba1250730813a4778768cdd3a1fa24a5d0b10b8866e7e8ba1250e7081da4878000ed19ba742e84947ac487768cdcfd1252e8b3a104778840ed19b9fa24a9d0398b3866e9d0929742c4ed0fd3fe8840ed19b9fa2e84953a0e6866e9d0fd125768e6cba3ee87687e8ba33724ad913a477866e9d0fd17424b155da4878840ed13a17424acdcfd2018
  | 8, 2, 10 => 0x768cdd3a1fa2e908092c558768cdcfd1251670813a4778840ed19b92511e9d0ba13d8840ed13a1fa66e495b214b8840ed19ba742e8338fd0f58768cdcfd1250e7080ba45f8000cdcfd17424a1cdda39b7840cdcba1251eaed13a25d8840ed19ba7424a7e8598a78840ed19ba743f4494ba13a8840cdd3a17424a79dda3fe8840ed19b92511e9d0ba2ce8768cdd3a17424a7c0fd4698840ed19ba7419c7e8ba24b8768cdd3a1fa24b154ba45f866e9d0fd17424a089da39b8
  | 8, 2, 11 => 0x768cdd3a42024a478ba24b88409d0fd125098ed0ba3f284e87e8ba3b466ec4092c558768cdcfd1254e85d2102c6866e9d0fd17424ae6e10487866e9d0fd17424aed21042a8840cdcfd17424a0e53a25d80010819ba7424aed0a924b7840ed13a12566e5d0a3a338840ed13a1fa24ad90ba3728840ed19b9254e85d0fd1d78840cdcfd125768974ba2ce88409d0ba125768cdcfd3788840ed13a1253f45d19bb668768cdd3a12511f080ba162866e9d0fd125044ed0ba1528
  | 8, 2, 12 => 0x840cdcba1254e87e9da1cd88409d0fd125072cdcba1478768cdd3a17424b0804788d8768cdd3a1741eb0809291e8768cdcfd1744e91dc92c7f88407e8ba1250e6ed19bb108768cdd3a1fa24b080ba0b88768cdcba1253f47c13a4778840cdd3a1fa24a3a5da1528768cdcfd17424b0813a0758840ed13a1fa2e84959b9bb866e9d0ba1257687ea103fa866e9d0ba12511f081da4878840cdd3a17424aed0fd3fe80010813a1fa2e8494260397840cdcba1257689d12eaee8
  | 8, 2, 13 => 0xed19ba742e892c92c557768cdd3a1743f487892c558840ed19ba742e849447885866e9d0fd1740730809291e8768cdcfd1748409d09292288409d0fd17466e495da1108768cdcba2743f4bd892c558768cdd3a12511f080ba45f8840cdcba1257687e93a2f08840ed0fd17424a1313a3908768cdd3a1fa2e9080674418000cdd3a17424a23dda39b7840cdcfd125166ed13a25d866e7e8ba125768e6d3a4068768cdd3a1fa2e849610464866e9d0fd17424b081da0008
  | 8, 2, 14 => 0xed19ba742e83d492c557001081da3373f45d083aa37840ed19b9740e67e892a1e8840ed19b97424a7e93a2828768cdd3a1fa2e8494111298840ed13a1fa2e844c92b648000ed19b9fa2e84943987177689d0fd17424ac919bc838840ed13a1253f45d19bb838840ed13a1fa24acdcba17d8840ed19b97424a1ccfd2f68768cdcba2743f473c92c558768cdd3a1fa2e8088928ce88409d0fd125768cdcba1608768cdd3a125840088ba24b88407e8ba125072cdd3a2548
  | 8, 2, 15 => 0x840ed19b9fa0e65d0928e987689d0fd17424acde1004b8001081da3372e81cc928f57768cdd3a1fa24b080ba01388409d0ba12511eed19bb108840ed13a1741eacdc9291387689d0fd174044cdc92b648768cdd3a1fa1670809291e8840ed0fd17424a9d19b86e8840ed19b97424a1ccfd1cf8768cdd3a1fa2e83a492c558001081da2742e84947ab4e7768cdd3a174840088928f58840ed19b97424a73d3a2f68001081da33724a1ccba24b7840ed13a33724a44cba24b8
  | 8, 3, 0 => 0x66e7e8ba1254e91ddda48a8840cdcfd1747689d09291c8840ed19b9fa2e83393a2a38000cdd3a1fa2e84941cc2a70010819b9fa2e84941c8737768cdd3a1743f423c92c558840cdcfd1250e6ed0ba3f28840cdcfd1257685d13a2638768cdcba1253f4bda10477866e9d0fd17424b080110398768cdcfd1252e89d0b113c80010819b9fa24a9d0ba2bd7000cdd3a1fa2e80e492c557840ed13a17424a7e99b88b866e9d0fd3b42e8fc892c558840ed13a1fa24acdcba0458
  | 8, 3, 1 => 0x768cdcfd1258409d0ba16e8840ed13a1fa2e8cdc260ce8840ed19b9fa2e84943992f8840ed19b97424a23d3a1cf84e87e8ba125768cde10482866e9d0ba1fa24a3d5da39b87687e8ba1258409d23bb2c8768cdd3a1252e87e8b12448840ed19ba742e823c92a1e8768cdd3a1fa24b080110b38000ed19ba743f4494ba1627000ed19ba743f42cc92c5578409d0fd174768cdc9291d8840ed19b97424a1ccfd08f8840ed19b97424a23d3a2f6866e9d0929fa2e892dda39b8
  | 8, 3, 2 => 0x840cdd3a12511eed0ba3f28840ed0fd17466e4953a2598768cdd3a17424a088fd1f08768cdcfd1254e85d21013c8768cdd3a17424b080fd0928768cdd3a1fa2e8588929c88000cdcfd17424a9d1da3a97840ed19ba7424a5d0fd2088840ed19ba7411e5d0928e98768cdd3a1fa24a2ccba1628840cdcba125768974fd2f68840ed19b9fa2e89d0672908001081da3373f4494398b3766e7e8929742c4ed13a4098840ed13a1fa166cdc9291384e87e8ba12566ec91da39b8
  | 8, 3, 3 => 0x768cdcba1253f51a53a4778840ed19b9fa2e84953a0c78001081da3374e8494478b37768cdcfd1744e841c92c558768cdd3a1258405d0fd2448840ed19ba743f45d0929338001081da3374e87e8ba1257768cdd3a1fa2e833a1045588409d0fd17424afa99bc158840ed19b9fa24a9d0ba05a8840ed19b9fa2e849474a948840ed19b9fa2e84953a1ac8840cdd3a1743f4495da3ff8840cdd3a1fa24a548ba3f28840ed19ba742e84944793080010819ba742e84941c88f7
  | 8, 3, 4 => 0x768cdd3a17424b0807a8f48840ed19ba743f45d0928e48001081da3374e85d0928de7840ed19ba7424a3d4ba24b88409d0fd125768cdcba36b8768cdcfd1744e89a892c558840ed19ba743f43a4ba1cc8840cdd3a17419ced0fd3fe8840ed19ba743f4494599748840ed0fd1254e85d19bb968840ed19b9253f45d13a1358768cdcfd17424a1cd3a4778840ed19b9fa2e81cc9290780009d0fd17424aed19bc0f7768cdd3a1252e908125c6e8840cdcfd17424aed13a4098
  | 8, 3, 5 => 0xed0fd17424a9d12a3247001081da3372e8494e7af67000cdd3a1fa2e8495da03d74e87e8ba125099081da39b8768cdcfd17424a41e104778840cdd3a1250727e8ba24b8000ed19ba743f45d08f4557840ed13a1fa2e84959bb458768cdcfd17424a1ce1026a88409d0fd17466e495b235587689d0fd174840cdc92b618768cdd3a1fa24b08059c3e8001081da3374e85d092a0f7768cdd3a1fa2e9080928118768cdd3a1fa8405d0929c887689d0fd17466e496103608
  | 8, 3, 6 => 0x7689d0ba12566e7ea104858768cdd3a1748404962a9f38840ed19b9fa24a9d0ba18087689d0fd17466ec90929118840ed0fd1744e84959b9058840ed19ba741667e8928f587689d0ba3373f477492c558840cdcfd17424aed039bc28840ed19ba742e8494fd1938840ed19ba7424a2ccfd24b88409d0fd17424acddda0498768cdd3a1253f44e0ba1628768cdcfd17424a9aa104778840ed19b97411e9d0929078840cdd3a1fa24aed059bc987689d0fd17466e496104848
  | 8, 3, 7 => 0x768cdd3a17424a088fd46980010819ba743f45d092bd37840ed0fd12566e9d0ba14e8001081da3374e8494ba0a77000ed19ba743f4338ba1627840cdd3a17424aed07abda8768cdd3a17424b0807ac4884e87e8929742c4ed19bc158001081da3374e8494ba07d7840ed0ba1250e6cdcfd1dd8768cdd3a1fa2c45d0929cc8840ed13a17424acdc47b408001081da3374e8494ba1a8766e7e8ba1257689753a4778840cdcfd17424a41dda25d8768cdcba12511f0813a26a8
  | 8, 3, 8 => 0x840ed19b9741ea9d092aa38840ed13a17424a23d9b9dd866e9d0fd3b42e854892c558840ed19b9252e89d125b0c8840ed19b9744e8495519d58840ed19ba7424a5d0598a78840ed19ba7424a7e8ba18c8768cdcfd17424a0893a0738001081da1fa2e8cdc92a597840ed19b9744969d092aa38840ed19b9fa24a5d13a0ac8840ed19ba743f45d0929038768cdcfd17424a4793a4778840cdd3a1252e8ed125a368000ed19b9fa24a5d13a2c97840ed19ba7424a7e8ba1388
  | 8, 3, 9 => 0x840ed19b9252e89d125a1f8001081da3374e87e8ba0ce7840ed0fd1252e851d3a2548840cdd3a1747687e892a1a8768cdcfd17424a0893a47784e87e8ba125768cde0ac0f8840ed13a17466e130928f58840ed19b9fa24aa8cba2ce8840cdcfd1254e85d1672bd88409d0fd17424aed19bc158001081da3374e84947a9a87840ed13a12566e130ba24b8840cdcfd1250e6ed0ba15288409d0fd17466e495da4188840ed19ba743f45d0929cc8001081da3373f45d0929ac7
  | 8, 3, 10 => 0x7689d0fd1252e8cdcb13718840ed13a1fa66e494ba1c28768cdcfd1254e84f4ba1628840ed19b9fa1669d092aa38840ed19ba743f45d0598ce88409d0fd12566e5d1da1448768cdd3a1253f45d125a3e8840ed19ba743f45d0928a68768cdcfd1252c49d0ba2ce8840cdcfd17419ced13a4098000ed19b9fa2e849439c777768cdcfd17424b0813a0188840ed19ba7424a4e0fd24b8840ed19b9fa2e89d0670c78768cdd3a1fa24b080598b28840ed19ba7424a7e8ba0868
  | 8, 3, 11 => 0x7689d0fd17466ed9092c55866e9d0fd1252e8589da4878840ed13a1fa2e8cdc928448000ed19ba743f45d092c457840ed19b9fa2e81cc928ce8840ed13a1fa24acdc260b38768cdd3a1741eb08092c558840ed13a1fa2e8cdc673458768cdcfd17424b08039871866e7e8ba125044ed13a25d8001081da3374e85d06720f7768cdd3a17424a7e8110168840cdd3a12511eed0ba1528840ed19ba7424a730fd24b8768cdd3a1fa2e833892c558768cdd3a17449708092c558
  | 8, 3, 12 => 0x768cdd3a1fa2e80889291e8768cdd3a17424a7e8111fd8768cdd3a1fa24a588ba45f8840ed19b9fa24a9d0ba2ce8001081da3374e85d07aa1e7000ed19ba743f45d0928cc7000001da1fa2e84953a32c68409d0fd17424aed19b8238840cdd3a17424a3d5da3fe8840ed19ba742e8494fd2138768cdd3a174840494fd21d8840ed0fd1740e6cdc92b648768cdd3a1fa2e8588928e88000ed19b97424a23d3a4777768cdcfd1744e849551c7f8840cdd3a1252e892dda3fe8
  | 8, 3, 13 => 0x768cdd3a17424a7ea1008d8840ed19b97424aa8cfd2f68840ed13a17411ecdc92b648840cdd3a125166ed0fd3fe84e87e8929742c4ed19bb108840cdd3a17424aed0fd032866e9d0fd17424b081da487866e9d0fd17424b155da3a38840ed0fd17424acdd3a27f8840ed19ba742e823c928ce8840ed19b9744e8494fd2178768cdd3a1fa24b080ba1628000ed19ba742e9080929f37768cdd3a1fa16708092c558840ed19b9fa24a5d13a2858840ed19b9fa24a9d0ba13d8
  | 8, 3, 14 => 0x768cdcba1fa24a3d53a4778768cdc929742c49d0fd2f68840ed19ba742e87e8928858840ed19b9fa2e8494e61ac8768cdcba1250e7080fd1f08768cdd3a1fa24b080ba45f8000ed19b9fa2e8494110737840ed19ba7419c7e8ba13884e87e8ba125768cde1048b8768cdc929fa2e892d3a4778768cdcfd17424b1553a47f8840cdd3a1fa2e8ed0928d38768cdd3a1743f47c092c55866e9d0fd1257685d2104898000001da3373f4494ba2c96768cdd3a1fa2e8496100e88
  | 8, 3, 15 => 0xed19ba742e84941108f7768cdcfd17424a9d23b804866e9d0ba1258407e9da3a788409d0fd17424aed19bb108768cdd3a1fa24a3a4ba1628000ed19ba7424a3d4ba16274e87e8ba125768cde1040f88409d0fd17419ced19bc158840ed19ba743f4338ba1cc8000ed19b9fa24a9d0ba45c7768cdc929742c49d0fd1cf8768cdcba1258409d0fd2f38000ed19ba7424a588ba24b7768cdd3a1742c47e892a1e8768cdcba1254e87ea102f28000ed19b9fa2e89d092c4b7
  | 8, 4, 0 => 0x840ed19b97424a7e83986b8000ed19ba743f45d0929297001081da3372e89d0929d57840ed19b97424a9d0fd1cf8000ed19ba743f44945996277687e8ba1254e8952103248001081da3374e8494ba24b7840ed19ba742e87e892a1e8000ed19b9fa2e84953a0717840ed19b97424a9d0fd2f68768cdd3a1253f423cba1628768cdd3a1fa2e847a104558768cdcba1258409d0fd1f68768cdd3a17424a23e101f08840ed19b9254e85d0fd2288840ed19b9fa4e85d0929ad8
  | 8, 4, 1 => 0x4e87e8ba125840ed19bc128000ed19ba743f45d0670cc7840ed19ba742e87e8929308840ed19ba742e82cc928f580010819ba743f4494a93f27840ed19ba7424a7e859a088000ed19ba743f45d0929c77840ed19b9743f44947aa9a88409d0fd174768cdc92b598840ed13a17424acdcfd0418840ed19ba7424a2ccba24b8768cdcfd17424a9d0112788840ed19ba743f45d0928e9866e9d0fd17424a45dda39b8768cdcfd1252e89d0b12c98001081da3374e85d0928f57
  | 8, 4, 2 => 0x768cdd3a17424b154fd46987687e8ba12566e1313a4778768cdcfd27424a41cba1628840ed19b9fa24a5d0398698001081da3374e87e8749cc7840ed19ba743f4494599338001081da3374e87e8928b37768cdd3a1fa19d080ba1628840ed19b9fa2e89d09292f8768cdd3a1740447e8928f58840ed19b9fa19c9d0ba13d8840ed19ba742e8494479fa8768cdcfd17424aa8d3a4778840ed19b9fa2e841c92aa38768cdd3a1250447e8ba24b8840ed19b9fa19c9d0ba2ce8
  | 8, 4, 3 => 0x840ed19ba742e892c929038768cdd3a17424a23e104698840cdd3a1fa2e80e4929178840ed19ba7424a4e0ba24b8768cdcfd17424a1ce104778840ed19b9fa2e89d092907866e9d0ba125840ed0fd3fb8768cdcfd17424b1553a4778840ed0fd17424acdd3a07b8768cdd3a1fa19d080ba45f8000ed19b9fa2e89d092c7f7768cdcfd1252e85893a26a8768cdcba1250e7080fd4698768cdcfd1744e81cc92c558768cdcfd1258405d13a2c98000cdd3a1fa2e8495da3a37
  | 8, 4, 4 => 0x840ed19b97419c9d0fd2f68768cdcfd1740449d092aa38840cdcfd17424a1cdda25d8768cdd3a1fa2e8496104458768cdcfd1744e91dc929228768cdcba1258407e8f82f488409d092974496ed19bc158768cdd3a1fa24b154ba1698840ed19ba7424a730ba24b866e7e8ba3b44e897492c558768cdd3a17424b080fd0068840ed19b97424a9d03988f8768cdcfd17424b0813a26a8840ed19ba7424a3d4ba13888409d0fd17419ced19bb108000002103b466e9d0929a86
  | 8, 4, 5 => 0x768cdd3a1fa2e8496100cc8001081da3374e8494598a77840ed13a1fa2e8cdc9292c8000ed19ba7424a7e8ba23e7768cdd3a1fa2e8494e61c78840ed19b97419c9d0fd1cf8000ed19b9fa24a5d0b12c97000ed19ba742e8494f84697768cdcba12511f0813a4778001081da3374e8338ba24b7768cdd3a17424b154fd46c8840ed19ba742e8338fd21e8768cdcfd17424b08039c3388409d0ba1251eaed19bc158840ed19ba741ea5d0929cc8768cdcfd1254e85d2104808
  | 8, 4, 6 => 0x840cdcba12511eed13a25d8840ed19b9fa24a9d0ba0c08840ed19ba743f42cc929cc8840ed19b9743f44953a29a8768cdd3a1fa24a5d0111758768cdcfd1740e70809291e8768cdcfd1254e85d09ec5c8768cdd3a17424b08047c378840ed19b9fa24a9d0598ac8768cdd3a1fa2e847892c558840ed19ba743f4338ba0e98768cdd3a1fa2e84962a80c8840ed19b9fa4e8494ba1418001081da3374e85d0670f57840ed19ba7424a2ccfd13887689d0fd17424a0899b84c8
  | 8, 4, 7 => 0x840ed19ba743f45d09289b8768cdcfd17424b080110738768cdd3a17424b154fd1f38840ed19b9254969d0ba2ce8000ed19b9fa2e81cc92c557768cdcfd1254e91dcba16e8000ed13a1fa24acdcba1457840ed19ba743f4494ba18e8768cdd3a1fa2e849474c458000ed19b9fa24b080ba2c97840ed19b97424a9d0fd0568001081da3374e87e8598ce7768cdd3a1fa2e808892c558768cdcba1254e87ea104818840ed19ba742e87e8478ce88409d0fd125166ed19bc158
  | 8, 4, 8 => 0x8407e8ba1257689759ba548768cdd3a1251eb080ba1628768cdd3a1743f44947ac488768cdcfd1254e85d21045c8000ed19b97424a9d0fd4667840ed19b9fa2e89d0928638768cdcba1258407e93a26f8840ed19b9251ea9d0ba13d8768cdd3a1fa24a338ba1628768cdd3a125840588ba24b8768cdcfd1744e84961044b8840ed19b9251ea9d0ba2ce8840ed19b97424a9d0478888768cdd3a17411f0809291e8840ed19b9254e84f4ba24b8840ed19ba743f4494598a68
  | 8, 4, 9 => 0x840ed19b9fa2e83393a1078840ed19b9fa2e89d0928d68768cdd3a17424b0801108f8000ed19ba742e823c92c557000ed19ba743f4494b145f7000ed19b9fa2e84953a4777840ed19b9fa24a4f4ba2ce8840ed19b9fa4e85d09290c8
  | 9, 0, 0 => 0x768cdd3a1fa2e8496100228000ed19ba743f45d092c557768cdd3a1fa2e90809291e8840ed13a1fa24acdcba3728840ed13a1fa24acdcba1478001081da2743f45d09284c7840cdcfd17424aed13a25d8768cdcfd17424b0813a4778840ed19b9fa2e84953a0738768cdd3a17424b080fd4698000ed13a1fa2e84959bb247840cdd3a17424aed0fd1e78768cdd3a17424b080fd1f08000ed19ba743f45d0928227840ed13a1fa2e8cdc92b648840ed19ba743f45d0928ce8
  | 9, 0, 1 => 0x840ed19ba743f45d0929cc8840ed19ba7424a7e8ba1388840ed19ba743f4494ba0b38840cdcfd17424aed13a4098001081da3374e87e8ba1257000ed19ba743f4494ba1627840cdd3a17424aed0fd3fe8768cdd3a1fa2e908092c558840ed13a1fa2e84959b84c8840ed19b9fa2e89d092aa387689d0fd17424b0819bb248840ed19ba742e87e8928f58840ed19ba7424a7e8ba24b8001081da3374e85d09288f7001081da3373f45d0928737840ed13a1fa2e8cdc929138
  | 9, 0, 2 => 0x1081da3374e87e8928b37840ed19ba742e8494fd08f8840ed19ba743f45d0928e98001081da3374e85d0928f57840ed19b97424a9d0fd1cf8001081da3374e8494ba24b7840ed19ba742e87e892a1e8840ed19b97424a9d0fd2f688409d0fd17424aed19bb108768cdd3a1fa24b080ba45f866e9d0fd17424b081da4878768cdd3a1fa24b080ba1628840ed19b9fa24a9d0ba13d8840ed19b9fa24a9d0ba2ce8001081da3374e87e8ba0ce78409d0fd17424aed19bc158
  | 9, 0, 3 => 0xed19b9fa2e84953a4777768cdcfd17424b0813a26a8840ed19b9fa2e89d0929078
  | 10, 0, 0 => 0x1081da3374e87e8ba1257
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 81
  | 7 => 81
  | 8 => 92
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 100 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 100 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1164 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_704 : ∀ i, 704 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_768 : ∀ i, 768 ≤ i → i < 832 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_832 : ∀ i, 832 ≤ i → i < 896 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_896 : ∀ i, 896 ≤ i → i < 960 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_960 : ∀ i, 960 ≤ i → i < 1024 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1024 : ∀ i, 1024 ≤ i → i < 1088 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1088 : ∀ i, 1088 ≤ i → i < 1152 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1152 : ∀ i, 1152 ≤ i → i < 1164 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 12 1152 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 1164 → wireDOK i = true := (range_split (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 wireD_ok_all_192)) (range_split (range_split wireD_ok_all_256 wireD_ok_all_320) (range_split wireD_ok_all_384 (range_split wireD_ok_all_448 wireD_ok_all_512)))) (range_split (range_split (range_split wireD_ok_all_576 wireD_ok_all_640) (range_split wireD_ok_all_704 (range_split wireD_ok_all_768 wireD_ok_all_832))) (range_split (range_split wireD_ok_all_896 wireD_ok_all_960) (range_split wireD_ok_all_1024 (range_split wireD_ok_all_1088 wireD_ok_all_1152)))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1164 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1164 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
theorem z5_128 : ∀ i, 128 ≤ i → i < 138 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 128 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 138 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1033 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1024 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1033 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024)))))))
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
theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2687 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 2672 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 2687 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232))) (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 (range_split z7_1472 z7_1488)))) (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568))) (range_split (range_split z7_1584 (range_split z7_1600 z7_1616)) (range_split z7_1632 (range_split z7_1648 z7_1664))))) (range_split (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 (range_split z7_1728 z7_1744))) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 (range_split z7_1808 z7_1824)))) (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))) (range_split (range_split z7_1920 (range_split z7_1936 z7_1952)) (range_split z7_1968 (range_split z7_1984 z7_2000)))))) (range_split (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080))) (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 (range_split z7_2144 z7_2160)))) (range_split (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 (range_split z7_2272 z7_2288)) (range_split z7_2304 (range_split z7_2320 z7_2336))))) (range_split (range_split (range_split (range_split z7_2352 z7_2368) (range_split z7_2384 (range_split z7_2400 z7_2416))) (range_split (range_split z7_2432 z7_2448) (range_split z7_2464 (range_split z7_2480 z7_2496)))) (range_split (range_split (range_split z7_2512 z7_2528) (range_split z7_2544 (range_split z7_2560 z7_2576))) (range_split (range_split z7_2592 (range_split z7_2608 z7_2624)) (range_split z7_2640 (range_split z7_2656 z7_2672))))))))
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
theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 1168 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 1176 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))))) (range_split (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008)))) (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_95357__k11

theorem PEqualNP.Outside.V_meta_95357__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260492733995530411314516575344471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95357__k11.upper, PEqualNP.Outside.V_meta_95357__k11.lower⟩
