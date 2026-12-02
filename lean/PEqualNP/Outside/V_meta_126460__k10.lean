import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126460__k10_aux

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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x880a8a0a880a8a0a880a8a0a880a8a0a880a8a0a880a8a0a880a8a0a880a8a0a
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x505a0a0a000a0a0a505a0a0a000a0a0a505a0a0a000a0a0a505a0a0a000a0a0a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xd85a8a0a880a8a0ad85a8a0a880a8a0ad85a8a0a880a8a0ad85a8a0a880a8a0a
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (16, 17), (21, 17), (20, 52), (32, 33), (37, 33), (36, 52), (48, 49), (48, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [0, 5, 16, 21, 20, 32, 37, 36, 48, 48, 53, 53]
def r2sG : List Nat := [1, 1, 17, 17, 52, 33, 33, 52, 49, 52, 49, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x13196f7a
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300000000cc000000cc00033000000000000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0f1cf00cdac4a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f9cf90a9056f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (7, 3), (7, 15), (8, 9), (13, 9), (25, 9), (10, 11), (13, 15), (14, 15), (16, 17), (21, 17), (25, 17), (18, 19), (23, 19), (23, 31), (25, 27), (26, 27), (29, 31), (30, 31)]
def r1sG : List Nat := [0, 5, 2, 7, 7, 8, 13, 25, 10, 13, 14, 16, 21, 25, 18, 23, 23, 25, 26, 29, 30]
def r2sG : List Nat := [1, 1, 3, 3, 15, 9, 9, 9, 11, 15, 15, 17, 17, 17, 19, 19, 31, 27, 27, 31, 31]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff880f13f066596ab8a38bb2da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff800f83f8641843f8e39fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (8, 9), (13, 9), (25, 9), (16, 17), (21, 17), (25, 17), (20, 52), (28, 60), (32, 33), (37, 33), (36, 52), (40, 41), (45, 41), (57, 41), (44, 60), (48, 49), (48, 52), (53, 49), (57, 49), (53, 52), (56, 60), (61, 60)]
def r1sG : List Nat := [0, 5, 8, 13, 25, 16, 21, 25, 20, 28, 32, 37, 36, 40, 45, 57, 44, 48, 48, 53, 57, 53, 56, 61]
def r2sG : List Nat := [1, 1, 9, 9, 9, 17, 17, 17, 52, 60, 33, 33, 52, 41, 41, 41, 60, 49, 52, 49, 49, 52, 60, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 6
  | 4 => 57
  | 5 => 119
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf96874efd4c31826bf871c019ca1d3c051add5b603209be8
  | 4, 0 => 0xfbc90af2f4136197f3874e38f2958447f277b8e1f1e44ec5f0f0b258e7c356cbe36744b5ddc136cddbfe5d80da16f5d7d46cbc1ed02e8846cccd70e8c6412e91c194b635be9f07f8bd65f067b3af9c5daa160804a56c8212a4e06eb3a4cdbaf4a0212dad9d2a0a9e9a9bb6c4970ec3819593a2718b4ce0338a3220a9888ae1be849aba5f7a591a4e79260262741003f06dc94eb15cce2cdf5bf3335d5a89ccda52f82b784f1daca844ec0103449a6ce741d06fcc409fabfd3f70825b3153dedc26e112b820887a3a1d08c65d1aea9dab10976a2b0fda47010f629bd508bd900308317ca4
  | 5, 0 => 0x7cb9b0517ac6c40f788d0285782e51cd7803523e772ce964758e19157587f23d747a54347430f06f73ee40d573685e4071e157b76a00ee96695cab88661c95a365250d4861c1332d59e07bb953ef87fb5363749c524699ac5185ea6c506ca3404c076f6a4b7b5c0b4b6663a04a8068e149f455824798b62946cfb62346ad70e0449fb9714441741443e2c35c41fba8d241cda71241b065993e2f4fbf3daba10f3da9b0d93c22aa5039f31c3b34871b0934421b7c3426683c2f6d269a2f0e75e226fbef9726e112b825a9ce352526fd3b21bc99d51ef1044d1e7960b51e1aaffd1deeb98717ca4b8b1775b61e0e1f18990b22c60809457f870182928b006bdb7e
  | 5, 1 => 0xf71871dff6b9c127f68c5e80f62dadc8f5eee4daf1a752f6f1258005ee39b18bee30414ee8bab34ee85c0296e7e81ae2e7ba0542e66118d8e3c1d732e335c3d3e0d29abddf4b9434de67d8a8dc5a25fadaef821ed81e6830d6cd5221d46cbc1ecd7c0010cbf4f987c2d7cff4c1a35669b8a80af4b4ee2dd0af7648c1aeea3562accf08efa8fc939ca0ef6cd79bdb430a9aa1fb479a15e7e89930719f97a96b1690fe5cc88cfcb37b8cb2ef038caa87f38b84ec7a8a3220a989ae356289222203887b2b8484c121cc848fb5f9845c242582d51d9c81be97b47dc47478
  | 6, 0 => 0xf5eee4dae3c1d732e335c3d3e054aec2dda09adcd56418a1cd7c0010cc9e836fcbf4f987c7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21da323d1d6938a2981788d0285782e51cd6921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0130ead9672f8f29321c168bed1acbddc71944d73e0b22c608
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc00000cc800003030303020202020cc000000cc000003030202020202020ccc0000088800003230000022000000c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0xcccc0000cccc000333033303320332044444444444444473333333000000000c0c0c0c0c0c0c0f330000033300000ccc0c0c0ccc0c0c3030000000000000
  | 0, 2 => 0xcccc00000c0c0003300000022000000cc00cc00cc000003300330033003300cccc000000000000000333333333333cccc000088880003300330022002200
  | 0, 3 => 0xccc0000000000003333222200000000cc00c000cc00c003333222222222222cc440000cc440003230000032300000000ccccc000ccccf330000033000000
  | 0, 4 => 0xc0c00000c0c00003232000022220000880088008800880323032302200220088888888c8c8c8cb330333033303330c8c8c8c88888888a020202020202020
  | 0, 5 => 0xcccc4444cccc303030313131313c0c08080c0c08083330333022202220c0c0c0c00000000222200002222000000cc00cc00cc00cc000000033333333
  | 0, 6 => 0xc8c80000c8c80000000000011111111cc44cc44cc44cc47333222233332222ccc0cc00ccc0cc03330333000000000cccccccc88888888000333300003333
  | 0, 7 => 0xcccccccc0000cccc303030333333333cccccccc80808083300333333003333ccccc0c000000003333333303030303ccccc0c0ccccc0c0000000033330000
  | 0, 8 => 0xcccccccccccc000333333000000000000000000c0c0c0c3333202033332020cc80cc80cc80cc83330333033003300c8c8c8c800000003232323232323232
  | 0, 9 => 0xc8c0c8c0c8c0c8c333333333030303088888888cccccccc03300000033000088808880888088803000300030003008888888800000001111111100000000
  | 0, 10 => 0x3333333333003300cccccc00cccccc03322332233223322cccc0000cc000000022002200220022cccccccc88880000003000300030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5060062440030e1801850800c181006080803
  | 4, 0, 0 => 0x18680804180401941e143004186008042e5008042258080426540804225008040a0440041e502004262808040a040124224008041e383004182808d4182800b4
  | 4, 0, 1 => 0x140402841825380422140804289808041e180254182808041e9008041e500a341e8830041e510a04147c08043c1408042674080438140804186c08d41e5030d4
  | 4, 0, 2 => 0x22040254186c0804262408041e503004280402f4228808041e5002e4181568042e5000b41e4030041eb0080430055804225008d4225000b438500aa41e180294
  | 4, 0, 3 => 0x64280804261408d4261400b422040294140558041e255804622808042818030422503004
  | 5, 0, 0 => 0x743ca0016a0089402010639289c028f28040385183ca0600a30a37020146220201828f440402851e500806ca3ca21020147912804028c1ed40805183d10100a4ca0100c146342805528c1ecc0805
  | 5, 0, 1 => 0x1e5208100a3008052c1478100a5428c1e5168051828a0100a3079480815f8f2804028f280403e51e140ab00ac47850201460f120402bd1e500805183de0100aec794020146010095828f02012a85
  | 5, 0, 2 => 0x724ca0100a307941a2d63932804028c1e1408d5183c28016b1879402015f940201828f280404551e500ab1aa3ca2b002d4644280402b11e5008d5623ca0016a31e0100c1460f8604028f84055805
  | 5, 0, 3 => 0x1e8990100a3078a020146140201828f28040285183c08098a30781012d460f002e5280261408041e4ca011aa308940201479328005a8f44055805623d10100ac4794032547940202428f26140805
  | 5, 0, 4 => 0x623c08052a3ca010049460f0202828c1f3c0805183da811aa5008060a1400c1404020c1e8808d5183d10016ac47940c014794021802ce1e5158051e055804aac47810095479403340293280402a5
  | 5, 0, 5 => 0x3ca060083ca015601588f2804028c261408051e4c08052a31a050201588f2004028c1e046a95183c00b52a3c98100955d0f2804028f280440051e4d10100a307814a35460f00945a8f02ac0295
  | 5, 0, 6 => 0x1e5158040a78794020146050201828f0a0402851e5008d90a3110a02014605029c028c1e5008d5183ca0016a500ab00c158940201828c1f080805383ca0100ac48940201688f2804028f64500805
  | 5, 0, 7 => 0x30a011ac147940235428c28005b051e5000b50a3c994020146532804028c1e040525
  | 6, 0, 0 => 0x183ca01002d800c28040305003ca0100a1460f2804030619547940201860f2805380600307940201460f2650080618d07940201860f28040206003078100a5460fa850080600307810095460f2805580662307940201800c1e880805
  | 6, 0, 1 => 0x3c9940201400c1e5008d50030794002d460f29000806183ca0100a9800c1e140805003ca015601670c1e50080600c479402016b0c1e500806183ca0100a186391e500806183d1140201860f280404968e307940201860f280400d6
  | 7, 0, 0 => 0xc1e500805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf882d0a9584ad08290a8484af880d0b88090a95b4ab8c8da
  | 0, 1 => 0xfe83f0f9fade473725fffc0056a4b5f883d0f9dbdaa80000
  | 0, 2 => 0xfe80b0d08090d1e290d1e29cfe8000017ffffe80d0d1e098
  | 0, 3 => 0xf88000fec800d1c298fec8dad683b0b883d0077c2ff88290
  | 0, 4 => 0xa80340b880d090c098b9d898b8cbdaf9fbdeb9d8daa8484a
  | 0, 5 => 0x17f2f56a7b5a84b4af9f8daa95800b880d02e1d630003ff
  | 0, 6 => 0xb883d0000325d7f7bdfecbfaf9e3dcf9f800fffcda017c0f
  | 0, 7 => 0xfffc0f56a7fffffc4ad1fe9fffd800fffcb5ffdbfa0003f0
  | 0, 8 => 0xfffff0ffe00000034afecbfaf9eadef9fa9cb9d800b9dbda
  | 0, 9 => 0xb9dbdaffff4ab8cbff2e0160b8c8da50a094b8c800473400
  | 0, 10 => 0xfffe9cffe3fcf9eadefe8290280842fffcd0060421
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe51300e51300c10200e51300e51300e51300e513001aecff
  | 0, 1 => 0xff13e0e5f31ce51300ffff001aecffe51300e51300e51300
  | 0, 2 => 0xff13e0c10200c1e200c1e21cff130000ecffff13e0c1e21c
  | 0, 3 => 0xe51300ffff00c10200ffffffe51300e513001aecffe51300
  | 0, 4 => 0xe51300ff13e000e01ce5f31c1aecffe5f31cffffff000000
  | 0, 5 => 0xec1f1aecffe51300e5f31ce513001a00e03e1de30000ff
  | 0, 6 => 0xff13e0000000e5f31cffffffe5f31ce5f300ffffff00ec1f
  | 0, 7 => 0xffff1f1aecffffff00c1ee1fff1300ffffffff13e00000e0
  | 0, 8 => 0xffffe0fff300000000ff13e0c1e21ce5f31cffff00ffffff
  | 0, 9 => 0xe5f31cffff001aecff3e11e000e01c00e01c1aec00e51300
  | 0, 10 => 0xffff1cfff3fcdbeeffff13001a0ce3ffffe01a0ce3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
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
  | 4 => 5
  | 5 => 20
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd1dfa70f7587f23d7561371f3bff64df36cfc4d0
  | 5, 0 => 0xf78ebd1af35dec8de822043fd56418a1d53d5d83c75fc3f3bcaa5343b12a310796abeb3491300540653667d84e2f9c2130ead9672d2378a628938e01285a2086270d52a31c168bed1bde044012045036
  | 6, 0 => 0xe8865fd0d3b21256b479dde18cff9f0a26460bbe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xfffbf
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 119 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 119 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (7, 3), (7, 15), (8, 9), (13, 9), (25, 9), (10, 11), (13, 15), (14, 15), (16, 17), (21, 17), (25, 17), (18, 19), (23, 19), (20, 52), (22, 54), (23, 31), (25, 27), (26, 27), (28, 60), (29, 31), (30, 31), (30, 62), (32, 33), (37, 33), (34, 35), (39, 35), (36, 52), (38, 54), (39, 47), (40, 41), (45, 41), (57, 41), (42, 43), (44, 60), (45, 47), (46, 47), (46, 62), (48, 49), (48, 52), (53, 49), (57, 49), (50, 51), (50, 54), (55, 51), (53, 52), (55, 54), (55, 63), (56, 60), (57, 59), (58, 59), (58, 62), (61, 60), (61, 63)]
def r1sG : List Nat := [0, 5, 2, 7, 7, 8, 13, 25, 10, 13, 14, 16, 21, 25, 18, 23, 20, 22, 23, 25, 26, 28, 29, 30, 30, 32, 37, 34, 39, 36, 38, 39, 40, 45, 57, 42, 44, 45, 46, 46, 48, 48, 53, 57, 50, 50, 55, 53, 55, 55, 56, 57, 58, 58, 61, 61]
def r2sG : List Nat := [1, 1, 3, 3, 15, 9, 9, 9, 11, 15, 15, 17, 17, 17, 19, 19, 52, 54, 31, 27, 27, 60, 31, 31, 62, 33, 33, 35, 35, 52, 54, 47, 41, 41, 41, 43, 60, 47, 47, 62, 49, 52, 49, 49, 51, 54, 51, 52, 54, 63, 60, 59, 59, 62, 60, 63]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 219
  | 6 => 869
  | 7 => 471
  | 8 => 34
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef021f329d54fb13
  | 5, 0 => 0x4ec7d310457a8313446c3e7b4422e4704290b77240dcd0113f1926133e12a65d3d7e7fd73cf59fa73c211e073b86d9e23a1ba1ac397c348533699c9632c7797f3143c20330d7ca742fd01b3d2e826bc92cec0fce27e134b726d9858025deae2424c98c0c24693c7b23eaa6a023c1dcd52071d9d720513e0a202215df20095b751e3fb5451c36e31b1bc6681f1abeb8e81a077bf218d10e5914bdbfd212fe940e12f990eb12deff40124caba5114557ed1137229c10e2cd790fbcad240e3de3f70dbf64770c3ca88c0bd8c4a20a4f2fef09aa46f808a297c107e7a3960782b05a0605717503d933210368d2110366593503502cfb02d183ea00b3c5a60005a463
  | 5, 1 => 0x92eb774e92c6dad491e3c81791bf2b9d8fc0fbaf8f73c3e28f4176b68cb306488c3339e38bbd346d8b2958a48970e6ec88d8677e88b83cce86d9b7d0864e5ab7840a80e182cbeb9d82993e5a7d1108877bcd559e7ac5a66779738b4c7709f64975f4be3774f967c57365abd0712992ca70fb5f6b6e15ab356d09d7766cf5e44a6c39d3946c02283f6b140a116a6caa6b6a5776a16a284f276a0153b2679da6136654c99665d52cb662db44ce628a48936182995c5ddf64aa5ddd40aa5ccb4b7b5c161b025bc39c445bba444d5b5c6abb5b0e6bcb5afaef6d59df37c558eb97605774245e576ebafc5688cf51531f85455217d60e50d0fc84502357f04fc94d4d
  | 5, 2 => 0xddc7bcf9dc64c377db5d1440db410a66da858b9dda390a03d991aa5dd46eee3dd36bb780d3567919ce29f320cdc8a799cd5717b5cba49ca0c8a7191fc8877880c7ef2a7ac64722c0c241d7f8c1c1dcf3c1330727c0d7e2c4c095808cbdc9bd1bba346190b8f20299b8286772b623e48fb6028a22b4b8d130b47cf957b18cab45b0ef3793aecd1c46add6e14dadbcad42ab23472da84f5915a70ba62ca603f6f5a5c8e883a4c1394ca4266c5ba2ff1743a2eba292a2515439a1d5a284a1330ec5a0ae09bb9fa65a849e3bc55b9c55e15c9b5b399f9a538a689a511fe69a177e3a99bd0b2a997caa679958b30c993395a498c2a3a49703876a9588b50993d047c9
  | 5, 3 => 0xffad3ecbffac166ffabb9581fa280727fa210620f98fd28ef98b3b7ef92aebedf92057f0f8d2f507f8882357f8838c47f878a8d5f872d0f7f788b4ebf6dd71b9f1f0eb8fecc9ec88eb79ce69ea909449e30eca69e23e0bdde1cc499ae132df20e0fe57fee02f983ce00380a2
  | 6, 0 => 0xfeca8e60fbf3aac0fbaa39c0f39231c0f14fb230ea810f30ea239150e92f8d30e61e8730e073a540d7a66490d5a393c0c3ca88c0b1171b00b099d750a533d690a3edfed0a09c27909ac662209abaf5b0992267b097f425508e5298e08a714d3082a1dbb082053ad07b6503707793dee07467726073b43830730cf00072c37f00718331806d75f9906b6b959068bc508067f5af4064fcace064f889905810d2f0573298d0567fa5104dd387604547ac40438fa7d042a172103e8417903a132b8032150b002f2e5b202d338cd02a877cd023e59480226795401c7ab9e01ba37ed019ed95d012c81940115eb3900d6de480084b00c00412c3d0024d25d0010041b
  | 6, 1 => 0x2014b8841fd9af161fa27fa11f601c511f1ebaeb1ec41a3a1e586d1a1e170bb41df000af1de8e6291dd4ff171dbd2d6f1da213231d815c911d53b8b41d4112db1d31ad421c70b31c1c34d9931c29fe0b1b8f311a1b7a5ef31b086a1c1af080381a81704b1a795ca61a3d0b5f1a089b3f19b9c86819264f9418a1f777188d8bba18667dc9185ae160181ea05d17d04b0317953864178f9dc81783d36c174b436a170095b516e32dc415bd53df151be13613e9ada913c0ad1d132849aa1305faff12e6d71512d7e57c128e14221259761f1212d1a412088af211f9d5691182c6e9117a2f931152140b1110845210c6dce4107ac06410576f45100ec8d51008d51b
  | 6, 2 => 0x331227f43233b97b32328c1131fe90ef31f5d03d319ff7d5315e430b3143c2033123821830d6f4ba3012c0033007fae52f92e6a22e5fa13e2e5f7ef52d8ca94e2d7eac952cfd4cb22ceb468f2cdd29eb2baf016a2bac739c2b526e412b1b95212b07add72ae5a1242ad82ba32aceb6342a9f1cce2a6c0b5e2a4f350e29e3b2762979534b2967649128d427a8288577b62818b9f22791efa1275bfa66258e498024c98c0c24693c7b24313815241a1c8a2412110a240dc1c623eecc9523c1dcd523b5113223940b342367f391230fdbf7230a61d322f803f722e5baf6228c5bfd223769d321dc168d21d820772144fbc921090dae2104769e20476526203d4c92
  | 6, 3 => 0x46f8474e4693772e465d31f045eb319d45b7ad3445aad4ef44b1d3e7448280fb447765e34421a80f43cbdc4843bdc425433fa33f42fbfe6c41f44f35417e42e3417ae7e740fe879440fb2d0a40595bf1404969473fe037ec3facf5893fa021c53f313b653f1cd61d3eebff8f3ee3ef8c3eba6e693e78c6e63e26d9273e109cd53d6af45c3d3825f73d3209773c8cf5fa3c6b388b3c5d338d3c211e073c1196d73c0ea2853b4d19633b061d533af8f42a3a7427e33a728eb6397c3485395f96ae387d1ace3827a0bb37ad689436e641553690e87b35bd9f70359c705f3582312935389f9734e1be4134bb21593459aef9344e166f33bf6f823395cf30332ff082
  | 6, 4 => 0x5bb55b165ba056165b5110915b45a6f85b0453ff5a98a6df59c7cec759b702a0599d30ae58dbfe4c58c2049758c01f905873d0ef5851059457ce9d9057bd3fff57258dfa56ab69a85697767c5688cf51563fa2b2560d06c255ac0d7054ed3fc354c501db54b5972c542533df53c061ca5359c9a5531f8545531158dd526d55f35217d60e51a3b22950fcb6f250fc577850d7a5cd504385ab4f6f88a34f5a6fd74e3654854e240b844d78bd8b4cd391e84c8f38ac4c84835c4c40d5d74c2ce2ab4c2af8504c272b804be198184ac7e8444aab58034a026ac849b1cb3f49534563490afc4f4834d82f482f817748034d1847a969a6479899714760de2447073292
  | 6, 5 => 0x6eaac2436ea5d2516e804f296e1caac56e02eec26db1357f6d7ff5b76d69a7736cff97826cf1b3e06cc2fab26c55d0e46baa68286a5776a16a34c3b46a145e3369b7177468576f076821124f67cb4688675f4ef9675ef956675a6f456753536d671865686700c336670064a266ecd00a6652c00e664ba4366624a083661766a5660b61fe65ff6a2e65f0de8965a93fcd656ee7d0656b456265033ab0648f1a2b63b6134d632c349262d8cb5d62b9d8a962a4bdd9628562b162264367621c1f5561cbb6236136ff88605add0760548a28602bb2d35f45ed185f3c4a0f5f07bf1b5ee642cf5e71f8f65e68b93c5e656a0e5dde93985dd0206d5d70dc9f5d3ce17d
  | 6, 6 => 0x81a3c1c0819b4b088162bb068133b044807da9b3802c010d7fefa5537fe5081c7ee26c7b7e7658d47dd824b97dd7e6017d901e307d384bf87d2fce9f7d1d729b7c886ef97c20028e7b91a72f7b61a87e7acf1df47aaad3e87a2be2bb79bb57ff792cb174791556147901513c78b9b0b1784a37a478249e1f776a2b5376726223766043757603a2dd75c4415e75b029e4756ab2ec7558943e7543c5ee750a6ed474adc104746fdb907452eaad74391d8f73a611cd7387f781730b44dc72fab39972d87a347280484a72458320722375c471fe05ed71e57b5971c71b6c716e0c887148469c70592c397045843b6f68b0726f5480cd6f2dc9df6ed9c95b6eaf552a
  | 6, 7 => 0x9014579a8fd91ed38f8cf8c18f7d1bab8f6a7ab58ef463db8ea119658e8f081c8e410d9e8e26e5f78e1df7b78de30e678dc899218d3702c38cc0e9ea8c8fa31d8b92dab68b0d2bca8b047cde8ab8cb878a4f9bed8a460fa98a0a542789c46d0189b9f73d89a709ca89a57b34896e5210896aafa289082d82889dcbfd885da75187f329e787d94dc787bf84e187b1a13f87588a7787347efa8651ea648642a48d863e5630862496c985a6a8b685a4a126858bfc458577d8858534d0798508bd1084ffe6e4849fcae68498e7e784959beb847b5ba0846fbb3c840206a983e2f38d83a276fb838f56228341e6cc83393f9483254c688232a1da821d45e281d852c7
  | 6, 8 => 0xa0fdb8f1a0d1cd45a084a1fba06fa8c1a05590c29fbfd4439f67cab99f18498f9efdaaf79ee7a4ec9ea165819e2dbe589e10cf259d1633789d00bb7c9c82001a9c7f14889c7675b69c72a3fe9c224ca49c029e899bab20199ba7edc29b6f6d719b6995939b6827d69b5bb1f19b5b399f9b27740c9b1a9d6d9aa4f57b9a538a689a11884b9a0061619958b30c99428cac993cbbb599179fc89909d91498ad8ec497f9279a97a5df8d978761c1958263799577921094e7b02b94b46ef494831296947b455e946f1f6a9466acaa9419aea493ff390693c13e9b936d80d392f9ae4292ed94c2929d9f879242c6a991fcbdbc9180cfe59136f1f990be5ef190ad385e
  | 6, 9 => 0xb3d88913b369e4f5b2a00218b296db05b28d777ab254da23b18cab45b18aa1bdb17ca6beb13c9edfb132d30cb0e4f944b0b3c1bcb06aacf9aff9baf9afd73875af5aa227af4f6175aec6dd02ae73e517ae5456afae4f062dad818e10ad7e5da4ad70f268aca10b94ac540d63ac4429e2ac111203abe61769ab6b67d5ab42051eab3a3f82aade6832aa9e82cdaa4ba25eaa32904ba9539ebaa9534a23a91adf6ca9167547a8f642f2a84f5915a8255610a8251c4ca7e25dcda76b4f4da6f81304a6b8da5ba647cbeca5a32c00a4eee44fa4a78640a406231da3ea1d9da3e292d5a3aa8a42a34690bea2dae39ea26028aca2008a8ba1ea4d8da167a813a10291ec
  | 6, 10 => 0xcd4223a3ccd15045cc90497ccc3dbb03cb7a0fdfcace142aca7e7a80ca2828fbca011952c9be210fc962a72fc8897092c8357b33c82744dbc8047a66c7b2fc3cc75cace6c6fccb2fc6998a2dc5d98af8c591daf6c3a85e1ec3404222c3248b03c31e08c5c241d7f8c1fd94bec1438dfbc13d0596bffbb802bfa4fd38bf977799bd462f5abd3b0e4abd15ea60bcf80b4bbccc6f0fbbf850a1bb874919bb2d697cbae59c56b9720104b9632503b9409f6fb93e8312b8fe78c3b8ce435ab7c0a8dbb7903527b75e26bbb6ecff02b6eb0984b6dd71d9b6c22164b6608407b63ed77ab63ea31cb6187b80b6142983b541d441b533f09fb4aca29eb44e9c26b440ab0f
  | 6, 11 => 0xdf7efb9ddf044003deb9fbbcdeadab92de6e1594de55453ede53d5edde3eef08de29ad41dd932ab1dd22bc78dc3aed60dc0d1a39dbfcf2f5dbd173efdb47ae8ddaf593efdaaa069cda5ffe49da5fee47d9084f52d8c6d0efd8c239dfd854acfdd83bde32d813df49d8093b49d7c8ad1bd7365793d59f3171d51552b6d4d50ce6d4919ab1d47d3f94d42ff5c3d4283aa2d41e6c0dd41c88e2d403b79cd3f92539d3d5adacd3cd5dafd3253ce9d323090cd24b31b6d23889ebd2303464d213f0dad204b5ecd1c8a31cd1793065d1256833d09b165fd02ede41cf40b21bce978d00ce84e14cce7113a0ce604b23ce152e9acde5b850cdb5173bcdb2e7aecd4d64d9
  | 6, 12 => 0xf382273ef36d449cf34bd92af31a1c8cf307f37ff2942b95f21f4530f1f05dbcf1405100f13e2b22f0c8c1b2f038a1c9efc142ddefc1127befa703a7ef0690bfee39e296ee0920b2ed7ac553ed2465baed02a65aecf662d8ec9a86ffec94a112ec7772b1ec675a5eec41d777ec17723aebfaf723eb8cf1dbeaa2ced5ea04d650ea012874e985e137e8e14559e8aa9c7ce8821dd7e864242ae8197b1de7005e58e68f2b45e5877c0ee542f83be53c6fd6e4ffbeeee4e55386e4c24b84e4ae5858e42f6ec6e3d77857e34e74c9e33164c0e330b0c0e32ccdb0e3103182e2923d9de25296f1e23c15bbe2295a12e1a5483ce17cf3aae0b3edade00bef3adf962dfa
  | 6, 13 => 0xfffc5d35ffc21017ffad3ecbff99db15ff6a265dff254370fdfbf995fdd01ee1fdaefc54fd93ab53fd42f7a9fc3bb189fb6d2ecffafd6680facfb439fac0f34cfa8559f5f9f0e2f7f99e9bb1f941a89bf914bcf6f8cfc7b4f86d73fbf8356f53f7f56088f77c0b91f760f6a9f6af865bf5c42351f58eb032f5297be4f524d273f4be97b3f42f8431f421cbc3f40c38dff386be4e
  | 7, 0 => 0x1a28899f19c2d8051983ef5b196939d218b98c20189246be186b8f5c17802805175be9b21728990216ed244d169ad4dc161ad83315303b88147ef837147be17a147387c8140ddc32131d3b5412374acd11c9fc59107ac064106602d210009c120feca8e60ecd7e060e6b1e3e0dbed9ef0db3a33c0d7a66490d359d660c23ba7d0c11c00d0b5d6d290b0770120ae68dfb0a5133e10a4a180909c8d28f09ab8b68093db6800937a1e208610d060858d43307852a5a07793dee076fb91e073b438306d33f740544cdf6046cf47e0451cc9a04008a6d03320e780306fda902fbbdeb02f5fddb02cb099502c7e1c602c409300253480f01dd076b007bfa2a0024e540
  | 7, 1 => 0x3af8f42a3aefec363a9cdd1a3a4179283a2919be39c373523913ae5c3889bf7238495668377463e7375c328c35db239335895b0434d1c21a34bd92e333611560326a887e325683a631b30d7c313507a630c2219f30bf5dbd30b17a1b30a941482f55b7b22ee5f83b2e5fa13e2cdd29eb2c9d909e2b3aadc32ad82ba32ad2a9b42aa9504828a5bcb4273fec7026c74c0624915091241a19e72373bfe122f2b39022d42c94226bc2442232fccd2222d264216845b42140d9ce20bd10b41f601c511ec41a3a1ec077cc1eb180c41e5873bd1e586d1a1d8af6f41d0c61251c7f660e1c1160c61c02e4e51b9b06e31b96e8611b3be7891ae554351a93f4c61a4d160f
  | 7, 2 => 0x6001d5a75fecffb25f3a646d5e4f53365cc71c915b8b47325b1760205ab5abb15a910ab55a0f56b1595bb8d4592b668a58bcfd2358871ddb57c4634856713ef9560409b255fdc57d55a9608453e4bf65537f76e652bef5e252b2351452652dd551d26b815164663950c1bb7d509cfade50429db54f85907a4f1c75a54e240b844d1671054cd3f7294cae6cf64c8d80f44c42c72c4b550f714b0d46544a026ac8492e513d48bfad1f48be36e948a30f4847c09368479da6ee47732a2145d1eda14541e8484514c0b444aae8624422c4e743a4ce5742a809fe417604ab409f8ab4408d44063d99f5103d7b1e3a3d3825f73cf2ea2c3cd4cbae3cc117773c5cd091
  | 7, 3 => 0x84013fe783b31a7d825a76bf824f20f6824ebd768128f3f380b18522804dee4d7dc3c7c37d82bb8b7c3a52057b7c8fb07b2a9c047ac3e1087a98c0657a9238007a5ac63379fc07f6795af538794886ac78e4f5a278ba6f2e77e48d257799289e778709f0770282c0764d3db57515aaed74cad6bb74aebdfc72970f857278be2071cfbe3471cfa26f711403f870694de36fb5b6716ea4acc46d7ee3416cb455396bfb0bf96afb3f026ad542766a75398c6986998d694eed6369415288690b0d3968f8c50e67e36ec267a98919679b211f6640f86d64bb1a68644d15206430b85d626c61f961b0ce8d61279f2a60c081b7606aaea5603fd012603ddda46013f455
  | 7, 4 => 0xa5cfa42ba5095950a3f8013fa3bebdf8a304b735a1f4e361a0c6aa12a07a6a93a039bc459f57d0349e60f45a9deb9d439cee05e09c86972a9c82001a9c31e4e49c26fc249c0a3ca09bca85189b4c7f429b384ec69b0e75849b0132a199d4553f98fd6fd7979421729763186296f519d99679584795feb81b95546bd09552255f94ea215094dbd1b49408740b93bf864e92a47a849298bfd391ffdd079191109c911bcb6190dec3a2909436918ef463db8ed4acb68e6a85208d8425078ca1ca418c8fab938b1d15ca8ae474e18add29228a7a9a9d89b75f9f88c8f86087263362861a5c8185cf5b4385a3bc0f857f377784fccbd184d2c17584613cd484135e95
  | 7, 5 => 0xcc39a4bbcbcb9f73cad7f953ca86cefdc9ad816cc98e47ffc8357a45c82a4e78c724aea6c6998a2dc5ca4838c591daf6c5825014c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0701b3dc026c9e4bfa4fd38bf42ed9bbebd2cbbbe769f18be620e8cbab4727aba11faf3b9653685b8db3bf4b7f96484b7aa7e56b4f847cbb467ab42b4659c05b40c0b47b296db05b18aa1bdb1838f47b0e4f944b0b62913b0b06ff8b040f069b0316723afd73875aee5b794aedcf6e2ae08364cad7136f2acf9e6a8acd99b96aca10b94ac6105fdaba7945fa9167547a8fc3611a8aceb64a85bc329a75e531ca6ea9da8a6cff7bda6bea662a64e8b36a5ef21d7a5dd0329
  | 7, 6 => 0xf8037aa5f77c0b91f75ba0adf63b5758f542c7dcf46969daf3c7c120f267177bf04782b3ee296cd5ee18b783edbb678dedacebaced98e6d4ed6973f8ecfedf3fec7b5624ec663512eb5f51f7eb406b8feb373cc0eb047504eace13c6eac36ef1ea57a2c0e9a376e3e9430aa7e7baf5ffe6f9921ae68b8cd2e6527f1ce50d18f3e2ce85b5e2760958e2295a12e17cf3aae173acfee0637ff5df1b03fdde53bb01de33e284dcf66048dc851221db27b5cbdae1e332dab6ff36da067d68da02dafad7ca020fd7c3a15ed6a4388cd6363344d5fbd361d5f72ec6d3ce8f10d35f5289d358ca24d271ba71d1e2be24d0774f61cedaf033cecbf8a6cdc8ba32cc3c097f
  | 7, 7 => 0xff0cdf9eff0a3806fee14d72febb539efe3ef46efd76da79fd210eb2fcbe9363fc68aba3fc4e4806fb6d2ecffb236d54fab21684faa3a2ccfa5ed6e4fa4e329afa359d84f9db42bef99e9bb1f8ec2452f8dc5f91f85d4df5f80fa0d3
  | 8, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308dcc8f24bd43a869fc7c050a8c708d5a6c68acfd0c43bc065c09075edc02871debc1d1430b40748eeb158ad0fb03b1c5fa5d0888ea42346309437159c8ff96af68f8b65ae8302b3d677cbd1824e31041e46d957713e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0aa00aa00aa00aa000000ffff55ffffffff00a000ff00a000ff00f000ff00f000f0f0a0a0a0a0a0a0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00aa00aa000f0f0f0f5f5f5f5fffff0000ffff0000f0f0f0f0a0a0a0a055ff55ff55ff55ffffff0000aaaa0000ff00ff00ff00ff00ccccccccdddddddd
  | 0, 2 => 0xff00ff00ff00fff0f0f0f0a0a0f0f00000ffff0000ffff55555555555555550f0f0f0f0f0f0f0ffff0fff0aaa0aaa0f000f000f000f000ffffaaaa00000000
  | 0, 3 => 0xfffff0f0ffffa0a0f0f00000a0a00000fafa0000aaaa0000ffff000000000000fff0fff0fff0fff0ffff0000ff000000ffff0000afaf000000aa00aa00aa00aa
  | 0, 4 => 0xaaaaa0a0aaaaa0a0ffff0000aa000000fffff0f0aaaaa0a0f0f00000f0f00000ff00aa00aa00aa00ffffa0a0ffffa0a0fafafafaaaaaaaaaa0a0a0a0a0a0a0a0
  | 0, 5 => 0xff0000ffff0000ffff00f000ff00a000ffaaffaaffaaffaaffffffff000000005a5a5a5a5a5a5a5aaaaa0000aaaa0000fffff0f0fffff0f0ffffaaaaaaaaaaaa
  | 0, 6 => 0xfffa0000aaaa00005555ffff5555ffffddddddddddddddddf0f0f0f0f0f0a0a0aaaaaaaafafafafa0000ffff5555fffffff0fff0ffa0ffa0f000f000a000a000
  | 0, 7 => 0xfa00fa00fa00fa00f0f0f0f00f0f0f0fffff00000a0a0000ffffff00aaaaaa00ff000000ff000000ffff00000f0f00000f0ff0f00f0ff0f0fafaaaaaaaaaaaaa
  | 0, 8 => 0xf0f0f0a0a0a0a0a000ff00ff00aa00aaf0f0000000000000ffff0000aaa00000a5a5a5a5a5a5a5a5faf00000aa0000000000fffff0f0fffffafa0000fafa0000
  | 0, 9 => 0xfffffffffffff0f0a0a0f0f0a0a0ccffccffccffccffaaaa5555aaaa5555ffff0f0f0f0f0f0f0f0f00000f0f000000005555555555550f0f5f5f5f5f5f5f
  | 0, 10 => 0xffffff00ffffff00ffffa0a0aaaaa0a0f0f0f0f0f0a0f0a0fff00000fff00000ffffa0a000000000ff55ff55ff55ff55ff00ff00ff00f000dddddddd88888888
  | 0, 11 => 0xffffaaaaffffaaaaffff0000fafa0000fa00fa00aa00aa00fff0f0f0fff0f0f000ff00ff55ff55ffff00ff00ff55ff550000ffff0000aaaaffff00000000ffff
  | 0, 12 => 0xff000000aa000000f00ff00ff00ff00ff0f00f0ff0f00f0fff55ff55aa00aa0000ff0fff00ff0fffff00aa00ff00aa00ffff00000f000000aaaaaaaa55555555
  | 0, 13 => 0xfffff0f0fafaf0f0aa00a000aa00a000fff00000ffa00000ff00ff0000ff00ffcccccfcfcccccfcfff00f000fa00f0000505050555555555ffffff00ffaaff00
  | 0, 14 => 0xfff00000aaa00000fa00f000fa00f00055ff55ff00aa00aaff00ff00ff00aa00fafafafafafafafaffff0000ffaa00005f5f5f5f5f5f5f5faa55aa55aa55aa55
  | 0, 15 => 0xf0f0f0f0000000005555aaaa5555aaaaff00ff00fa00fa00aa00aa00ff55ff55f0f0f0f0f5f5f5f50505ffff5555ffffffff0000ffff55550f0f0f0f0a0a0a0a
  | 1, 0 => 0x5f5f00005f5fffffffff0000f0f0fff0fff000000000ffffffffaaaaaaaaffff0000fffff0f000000000f0f0f0f0f0f0f0f0a0a00000fffffffff0f0f0f0
  | 1, 1 => 0x55555555ffff0f0fffff0f0f0f0f0f0fffffffff00000000ffff00000f0f0000ffff0000ffffffffa0a0a0a0ffff0000a0a00000cdcdcdcdcdcdcdcd
  | 1, 2 => 0xffff000fffff000fffffffffffaaffaaff55ff5500000000ffffffff0f0fffffff50ff50ff50ff5000000000ffffffff00ff00aa00ff00aaffffffff0000ffff
  | 1, 3 => 0xfffff0f000000000cceecceecceecceeffffffff0f0f00000000000050505050ffffffffaa00aa00ffffffffff00ff00f0f0f0a0f0f0f0a0ffffffffffff0000
  | 1, 4 => 0xddddddddccccccccffffffff0f0f0f0f000fffff000ffffffafafafa0000000055555555000000000000555500005555f0f0f0f00000f0f0ccffccccccffcccc
  | 1, 5 => 0xff000000ff005555000000000000ff00ff0000000000f5f5f5f5f5f5f5f50505ffff0505ffffccccccffccccccffffffffff5555555500000000fafafafa
  | 1, 6 => 0xf0f00000f0f0a0a0a0a0a0a0a0affffffffaaaa0000ffaa0000ffaa0000ff00ff0fff00ff0fffffaa00aa00aa000000aaaa0000aaaaff55ff00ff55ff00
  | 1, 7 => 0xaaaaaaaaaa00aa00f0f0ffff0000fffff0f0f0f0a000a000ffff5555ffff5555dd00dd00dd00dd00aaaaaaaa00000000aaaaaaaafffffffffaf0faf000000000
  | 1, 8 => 0xffffffffaaaaa0a0f0f0fffff0f0ffffffff00aaffff00aaddccddccddccddccf0f0ffff00000000ffffffffaaaaaa00fafaf0f0fafaf0f0fafaaaaafafaaaaa
  | 1, 9 => 0x55550000555500000000ffff00000000cccfcccfcccfcccf0000f0f0f0f0f0f00055005500550055ff0fff0fff0fff0f0f000f000f000f000f0fffff0f0fffff
  | 1, 10 => 0xccccccccccffccffffffffff00aa00aaff55ff55ff00ff00ffffffffaaa0aaa0ffffff00000000000000000055ff55fffff00000ff0000005050505050505050
  | 1, 11 => 0xff550000ff550000000000ff000000ffa0a0a0a0f0f0f0f0faf0faf0aa00aa00f0f0f5f5f0f0f5f50000fafa0000fafaddddccccddddccccffffffff0000aaaa
  | 1, 12 => 0xffff00fffffffafaf0f0aaaa0000ffffffffafafafafffffffff0a0a0a0a88aa88aa88aa88aafffffffffafafafaaaaa0000ffff00000000000000ff00ff
  | 1, 13 => 0xfaf00000faf00000ccfcccfcccfcccfc5f5f00005f5f0000ff00ffffff00ffffffffffff000000ff000000000f0f0f0ffffafffaaaaaaaaa0f0f0a0a0f0f0a0a
  | 1, 14 => 0xff00ff00ff000000ff05ff05ff05ff05ffffffff000f000fdddddddd000000000000fff00000fff0ffffffffa0a00000ffff0000fff000000000000055550000
  | 1, 15 => 0xfffff0f0f0a0f0a0f0a0f0a0ffffffff00000f0faa00ff00aa00ff00ffff0000ffff00ffaf00af00af00af00000f000f000f000faaaaaaaaa0a0a0a0
  | 2, 0 => 0xaaaaaaaaaaaa0000fafa000000000000ffffffffaaaaffffffffffff0000555500fa00fa00fa00fa000000000000ffff00000000ffffff00000000005f5f5f5f
  | 2, 1 => 0xffffffff0000ff00ffffffaaaaaaaaaa00000000ffffaaaaf5f5f5f500000000aaaaaaaaffffaaaadcdcdcdcdcdcdcdcffffff00ff00ff00ffffaa0000000000
  | 2, 2 => 0xafafafafafafafaf0000f0f00000f0f0ffffa0a0a0a0a0a0ffff0f0f00000000ffffffff0f000f00fffffffffffff0f055005500550055000000ffff0000ff00
  | 2, 3 => 0xf0f5f5f0f0f5f5fffff0505ffff0505fffa0000fffa000000f000f000f000f000ff00f000ff00f0ffffffffffffaaaaffffffff05050505ccffccffcccccccc
  | 2, 4 => 0xffff555500000000a0a0ffffa0a0ffffccccddddccccddddfff000000000000000000000f0f00000ffffffffff0000005050505000000000fffffafaaaaaaaaa
  | 2, 5 => 0xfffff000fffff000aaaaffffaaaafffff0f0a0a000000000fff0ff00fff0ff00aa00aa00ffffffffccddccddccddccddf0f0f000f0f0f000000000005555ffff
  | 2, 6 => 0xaaaaaaaafffff0f0f0f0f0f0faaafaaafaaafaaaaaaaaa00aaaaaa0005050505050505050f0f0f0f0000000000000000fff0fff0ff00ff55ff00ff55
  | 2, 7 => 0xffffaa00ffffaa00ffaaffaaaaaaaaaafffffffff0f0000000ff00ff00000000fffffafafffffafafffff0f0ffff0000faf0faf0faf0faf0ffffaaaaffff0000
  | 2, 8 => 0xfffffffff000f000fffafffafffafffaa0a00000a0a00000ffff0000f0f0000000ff000000ff0000ffaaaaaaffaaaaaaffffffaaffffffaaffffffffffffff00
  | 2, 9 => 0xffffff00ffff0000fafafafaf0f0f0f0f0f0f0f0f000f000fffffffffff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0ffa0ffa0ffa0ffa0ffaaffaaff00ff00
  | 2, 10 => 0xaaa0aaa0aaa0aaa0ffaaff00ffaaff00f0f0f0f0f0f0000000000000ff00ff00fffffff0fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2008020040180802004
  | 5, 0, 0 => 0x506c2201002824180100055434090600400a190481c020050501c02000c28341801000614140c008002ea090b0040015505024021409a8280e010002d41a120880400a100181c020050683c020007283418010002d414090382000a07008000c055
  | 5, 0, 1 => 0xd03c0e010028243a010004d4142d038040ca0d168300206516034120115a8240401000a9452090100400a280481c0227513024020009a89412240080141a230100400a2204884022050f8243c0100283412010a03943a07008000ca1c0181c02145
  | 5, 0, 2 => 0x5024020009a82812071a85141a09060d428a0a048d0020050480400131928280e010a05d41a0c008502ea0d10804401750501c020003283412020080141a07008cc0ca0d06004000650380400061928346230008014582f0380400a0d1703002005
  | 5, 0, 3 => 0x38040017192834123e00801450230380454a3d0481c020050503c18010028f0760700801474090085026a1d03804001751102418010028b01201000e541a09008001ca0d048e002205048843a0110287006070080146e090380400a280481c02365
  | 5, 0, 4 => 0x50240e35002834180100119406072280400a2904878020050682418350029101207008014580d0480486a42038040006504804001320a824800c00801450090380454a0a03804001750683002000ba8287e0700801414090600428a0d1f83002005
  | 5, 0, 5 => 0x48ec0401002834120c2680141202008002aa0c008000c1551d024020009a8a01202008a9458090380498a4b04804004a50487418010028240e011512541a090080090a0a0781c021450683c18010a283412470080147407008000ca0a0380400465
  | 5, 0, 6 => 0x298100e0100282402000705541a02008000ca260481c02145051480e010a2834a40c00851438510380400a090600400325068240e500a286412010004d4121d0080040a26008000c1350181c020027a8247007008a9414090393400a0a0493802005
  | 5, 0, 7 => 0x501c02002da828b4070080141a0c00800b6a0d2d030020050483002002ca82802000304d4b0090380400a571d830020051d01c02000ba958120700801438040380400a0f03804003251600c9c010028281255008014a8090600400a090e81c02145
  | 5, 0, 8 => 0x51880e01002834c40c008014c2090080026a220480802005050240e010a2834120c0085141a01000181ca0d0795402005068240e0130297c120c008a941a091080440a5e04830020050600400170aa8240e010a0c941a212e80440a5c0491402005
  | 5, 0, 9 => 0x680802000ba8f412010004d4d0670380400a1d2e81c0200516034cc01002898120700801414520380400a0d29030020050500c0e01002834060c00801438030080026a2c0499402005069900e010a28700e010018d41207008000aa0d0481ca0005
  | 5, 0, 10 => 0x378243c010028700e01001b9412070080064a0d2e8300200514024022a09a8341216008014da090600400a0a0080026175069b00e010028701207358014146a0380400a280181c0200506824022034a8a00e0115019414230380400a090e81c02005
  | 5, 0, 11 => 0x681c02003aa828e8070080141a740600400a26038040c145160109c010028281202008014140c008000ca3a0481c021450783002000aa82812730088141a640380400a72048300200506824420138a8b01a07009c141a01000382ea3a008000c135
  | 5, 0, 12 => 0x683002060a2828127b008014140f0080026a0d108040c2051d00400130ba828120100039412070080082a0903804007a53c82418010028a00e011505d4140900800f0a770481c020050e1d80e0100282418010a0554e40f0380400a091080440155
  | 5, 0, 13 => 0xe812070080141a090602000a092101c02005051f40e010028b01207009f941407268002ea0a038040c1450682404010a2834fa0c0080141a0700800f8a0d0613400175
  | 6, 0, 0 => 0x68240e0c0085185809038040087616034e6011005d90c0d0481c0200606a1412010004d81a091081c02206421e4120700801906090380400826068281207008518ae0a0481c020061609812070080181a0903a040200616034e63f008818582904938020062b834120c00801900093f80400156
  | 6, 0, 1 => 0x681cfe010a05d8341c0481c020061623812010012981a07008000c8d6000980e010001941207008002a8c6140701207008a98580d0781c021461615c7607008518582d038040c156068240e010022d8580927004002a64503412730088181a890481c020061603412074400181a1c0380400186
  | 6, 0, 2 => 0x1625c12070080192c0d0483002006069492a07008019280d0481c020061603526070080181207008502a9261600c0e24008018580d038040091616024e640008819080d04804000e6068703611008019200d0481c020060681c02000323d838090380400156160349a000985d8580d0081828136
  | 6, 0, 3 => 0x16034124e008019080d0393400176420340e01030518580d04a6402006148700e01000199080d049ec02006420341e010004d81a260481c02006050240e010005d8581a0380400066068240e010020981a0906004001760002418010005552c0a0481c020064c0700e0100019858090e81c02006
  | 6, 0, 4 => 0x4f8240e01000558580d03a78001764e834120700801858220201c02006068240e01002719360d008000c1361403412070085185807008502e1561603402000584d814093381c020064d02812070080181a21038040006606824fe010004d9080d3e81c02006068240e7f1a8519340d0483002006
  | 6, 0, 5 => 0x16034c40700851858090380454a264c034120c0080181a090e81c0200640034fe01000198585f3101c022a64c07012010004d8580d0080026186080340e010005d9080d0481c10006068705a07008198120750804001561603412075000181a0900800268f60e01c02001501981a09008011a136
  | 6, 0, 6 => 0x1482812070080192c0d0781c020064203412010a04d8520d04830020061487012010004d94c0d0380400176160240e01000c981aa403804001761606812010004d85809038d428156160240e01002959080d03804000b61617c1207008d99300a0481c0200606a907e0700801812070085146156
  | 6, 0, 7 => 0x54834120700a8d9080d03804001860e02402001504d8580a0481c02006420280e010005d8580d2901c0214616034120c008019080d06004001764d83412070085181a090380400a860681c02000323184409039fc02006160341207538518580d0181c02146068c4120c0080181a091080400136
  | 6, 0, 8 => 0x45034127f00801814090384402006068240e010a2b99081a0481c02006068255a0c0080181a09561fc02146480240e010a05581a090604402006160240e01002ad8580d0481d54006068700e010a05d8140903804002a60681c9a000ba4981a07008182892604a9080070080181a0906004002a6
  | 6, 0, 9 => 0x481c8a01000558580d168040c1365a8240e010005581a0903804003260e2d01207008018580d5981c0200659034120700801838090380400b16000280e01000194000d04808020051603560070085181a850380400176050255a0700801838090380400af6420343611008018000d0600400065
  | 6, 0, 10 => 0x6824021409a49908090380574156068240e015ca3d81a0a0481c020061603412550080196a1c0481c020060681c020005a498500d1181c0200606ae00e0100019838090380400b761615012070080181a1c0481c6a146048ec0e450080193e0d038040006606824020009a3181a093f80400b66
  | 6, 0, 11 => 0x4af80e010005581a075e804000665e0701207008518580d038d40c146420345a07008198500903804002a61114c1207008018000a04804001350681c02000c2498200d04938020060681c02060a28d81a3f039fc020061603412075d85181a09038300200606824427f00881852280481c02006
  | 6, 0, 12 => 0x110701207008018580d0481d88146049000e7f0080193e0d048040013604b0c0e01000558580d2d01c020060681c02000ba3d8580d00850261760686c22010024981a07008011a17661034120700801834090380400926160258224008018580903804005961603412c0008819080d0481c02bf6
  | 6, 0, 13 => 0x148700e010005d8500d0481c020061617812070080181a09008514613606824fe01100518581a038040017600034120100039438096301c020062583412070080181a09039fc6a006163140e01000619080d0380400066340281207008018583f0380400156000700607008015301c0380400176
  | 6, 0, 14 => 0x160340e010332d81a0722804000661617012240080196a0d0380400066530240200098558123b03804004f6160880e01000198580d6500400c96160a412010032181a210380400176638341207008019362603804000660481c0200278558580d048d428136450240e01000559080d0380428176
  | 6, 0, 15 => 0x480240e01003398121d039fc02006160341207668019000d3f80400176160240e350005581a090380400cc6420341234008019080d0380574066068240e015c851934ad03804001560481c0200518559341a5681c02006068b40e01032499000a0481c0200640034120c00801838070080054176
  | 6, 1, 0 => 0x681c02000ba318582204804001366a03412070080181a1c1f81c02006039fc0200030558580d2901c02006698240e010005590c090380400156050241e070080181a07008000cd261634412070080181a0907830020061603412ac00b41858bc0481c02cf642028120c008019080d0481c6a146
  | 6, 1, 1 => 0x3418010005d5ac0d0481c020064203412015d04d9201c0481c020061403412020080181a0952004002061603560070080181a07008502e92606825587f00801920090380400156068248a010004d96a0d048040013606b540e010a28d81a090380400496068240e7f2680181a093f93802006
  | 6, 1, 2 => 0x49fc020009855858090393400156160249c0100055800280481c022a50681c02000313d81a1c0481c6a006450340e01000198380903804004a606824700700801908220481c020060481c02000aa09852093f89002006048843a07008018000a0380400175160340e4d00061838092001c02006
  | 6, 1, 3 => 0x6c03412070080181409039fc020060681c02000328d8580d0481dae006069480e7f0085181a09061fc02006420281e070080181a0906004000e6161000e010001990a540481c020064f8340e010005d9080d0783002006160e812070080181a09038d4289265303402000304d858091d93802006
  | 6, 1, 4 => 0x6825b807008019a60d03804000661603412db008018580d038d428176160240e0100369858260380400066080341207008518580d0481db2146050240e010023d8580d1f804001360681c02145185d8be100481c022a60682418010023d858830481c020065e0701207008018580d038d400066
  | 6, 1, 5 => 0x68240e0100385844090380400926068e81207008019200d0380400066161480e010a05583807008000c156160241801000558200d3101c020065303412070085181a095201c0214606ab40e010038181a0900800264f616149be07008518583b0380400de64503412010004d81a090380400dd6
  | 6, 1, 6 => 0x1603412350004d8580d03801c61764d0355a010004d81a090080146136068240e350a28d81a091083002006420281207008519c40a0481c020062a0240e7f0080181a1c0481c9a006420347e070080181a1c049380200642034120c008519c40d0483002006160258007008a9858092000400136
  | 6, 1, 7 => 0x69fc02000304d908092001c02006148701224008018580d2700400066160880e010005d9a60d048040013606825cc07008019ca0d0481c020060683c0e7f008018ae3b039fc02006068980e010001981a850481c021460681c0200032098003a0480400135068240200102359c80d0480400136
  | 6, 1, 8 => 0x420340e015d05d81a0906004001564203412071a8019200d04804001361606ca81100801838090080026156161c8120700801838090380400276160340e4d0a05d81ae90481c020060683c0e010023d914220481c020060681c8a010005d8580d0480400e86160240e010039d96a0d0380400176
  | 6, 1, 9 => 0x5070120700801858ec0380400af606870a407008518582912004000660682418010005181a1c0483002006069680e010023d8120706004001560502476070080181a0910804002067583412070080181a093f80400ea606824760c008018140903804001560e02476010004d9080d0380400466
  | 6, 1, 10 => 0x160341801000199360d038040c146160340e01058518000a0483002005148401207008018580d049340013614a7c1224008018be09039fc022a6160240e01003b5858010001826156039fc02000b8559080d0781c02146068fc0e010024981a0900800268261603c0e0100055814090380400146
  | 6, 1, 11 => 0x4201c0200030559301c0481c02146160340e010a0618be0a0481c0200616025de07008018be0d0483002006049000e010024981a62039fc02006080240e01000a98580d03bb800176068240e010a23d94c3a0481c02006160280e010001993a0d04804001361603412020080181a0903804288d6
  | 6, 1, 12 => 0x680c0e7f00801858090380400f361606812070085181a07008002e4f6163140e010005d9a209039fc02006450340e010005d8500903804001567903412070080181a09038d400926163c41207008019080d0481c9a00642034124e00801858df0481c02146068240e01003c1838540481c02006
  | 6, 1, 13 => 0x161000e010005d858220493802006068701e07008018ae1c1d81c02006068244207008519ea0d0481c020061603412074f00181a52039fc02006068240e357a05194c0d008002617614870120700851858401f81c02006590340e01000198580d0d84402146160341201001e1850091d81c02006
  | 6, 1, 14 => 0x160340e350005d81a0a038040006616035ec0700801908290489002006161880e01000558580d0481db20061602812010004d8de0a0481c020060e0240e011505181a070080146176050240e1e008018580d29004281360687002000304d85854038040006606824181e008018580d2901c02066
  | 6, 1, 15 => 0x14870060700801936090380400156698340e010005d9080d0481c02f861600c0e010005594c0d0481c020060e025ee0700801858790481c02006420240e01000c99000d049fc0214642024020009855858526f81c02006000281e070080141a090380802006000341e0c0080141a070600400066
  | 6, 2, 0 => 0x2f8701207008a981a092700400926068240e010a231858fb0481c02006480340e010005d83807008002e1561603402fa0004d8580d0880400f960380400060aa4981a09038d400a36160700607008019080d2901c02146160244801002dd83809038040036614824484500801858520380400156
  | 6, 2, 1 => 0x50240e010004d81a07008002e8260003412210088141a090380400ff606824fefe008019fa0d0481c020060682418010004d8142d0481c020065a82812070080181a2d04830020060682812010004d8585404804001361601c02007e0558580d04804000e66b0340e010006181a090393400926
  | 6, 2, 2 => 0x68240e010040581a090380401006160349c010005d9080a0481c02ba6148244801002498585f038045406606824fe01001c58580d049ec02006160341e010004d8500d03804000661615c76010004d8000a0481c0214506824e6a4008819080d0483002ba606870c407008018000d0483002145
  | 6, 2, 3 => 0x4f83412070085181a090380466006049020c07008018580d03a80001768283412070080181a1c0181c020060480400130aa49858220489002006820341207008019080d0495402006160340e010040d838090380401026421501207008018585f0181c02006069fc02000985d8580d038040c146
  | 6, 2, 4 => 0x2583412010004da100d03804000664203402000304d81a0903804000e6068248a01000818582912004001764215c7607008018140903804009261603412070400181a520380428926068241801002499b0090380400156069740e7f008019080d0481c030760682418300080181a1c2901c02006
  | 6, 2, 5 => 0x50240e01002e98580d0600400176068261807008518580d049cc02716068241801002e981a090380616006160341207850519080d03804005b6068240e010023d9080d2d01c02006000981207008014585f0480454136164247607008018500d04804001361600400130b855908090380400596
  | 6, 2, 6 => 0x2a0240e0100249858280481c022a606884ba070080181a1c1181c02006049fc0200100558580d3100400136420341e0700ae9a1e0903804001561637c1207008018580d03804001864801c0200030559140d0483002006870341207008018580a03804001764f83406070080181a0903804010d6
  | 6, 2, 7 => 0x4d83412010004d8580d0180400136068240e015d23d81a091081c0200606824e67f0088181a520380428a36000243a07008015080d0481c02146068240e357a001858090380401106068240ea70a28d8521c0481c020064217c1207008a99085e0481c020064201c02000b8558581a0481c02006
  | 6, 2, 8 => 0x68240e450085185854038040017606804000609a4996a0d0481c0214642034c40700801a260d04804001360481c02b900055a241c0481c02006160881207008518580d2901c031165a97c1207008a981a0f03804009262b8ec0e01002498580d29004001361e0341207008018580d2901c6a146
  | 6, 2, 9 => 0x160248001000819080d2901c0200606970127f00801858093980440156140341207008a99080d0181c020061283412070080194c0d049fc020060681c18010005d858096300401166068280e010005da2a0d0481c020068a03412010004d8580d6a81c021464802402000985581a1c0080026176
  | 6, 2, 10 => 0x160340e010046da340d04830020060002812070080141a7f008000c20600034120c008016320d0481c02006160340f180005d8580d048062eb66160e812010004d8000903804003252f8240e011524980e010005c2a9260481cfe010a05581adc0380400066068240e01002318380900800264a6
  | 6, 2, 11 => 0x680c0e010024981a0903804284f6161500e11008019140d0481c021461647412070080181a093f80400f86068481207008018aed31d81c020061617c0e011505d8500d0380400176160340e9e000618580d1f81c021461603412073580181a6203804009268d0281207008018580d03934011c6
  | 6, 2, 12 => 0xf834120c00801a400d0481c0200616034123400801820090380400156068e812010004d858092001c02146068240e01001a58580d04804011f6069480e010024981a0903a84020065303412010a04d8f20903804008f60681c02b9000198591e0481c020060e02582070080181a1c049cc02206
  | 6, 2, 13 => 0x160341207850018580d398040c206068701202008018580a04830020062a49012070080181a090380401236068240ebd008019080d0080026176068240e1e0080181a1b04830020061d0240e010004d852090391402006080247607008019340d5681c021469107012070080181a090380429216
  | 6, 2, 14 => 0x6824f6010023d92007008002e1560e17012070080181a0900ae400136160240e010049981a073f934001760681cfe01030518580d0481e4a006420241801000559ca0d04804001361602448010009d9a60d0481c021460481c8a01000a994c09038040015604a900e01000558141b0481c02006
  | 6, 2, 15 => 0x16034a4071a80181a0906004000660686d0a1100801858ef0380400066069492a07008518140903804003261603526070085190a0903804001566b0340e010005d81a520380400a360e0247607008519200d0481c02146068240e01004a18380903804281561603412070038da4e0d0481c02146
  | 6, 3, 0 => 0x50240e0c008018585f04938022a61603412079500185807268002e156068240e080023d8580700818281560681cfe010002d8583b03ca402006418240e010024981a0903804288265a83412070080181a0a048300200616088120700801936260481c02006050240e0100019844093f80400206
  | 6, 3, 1 => 0x16034c44e008019080d049cc022060681cfe01000618200d0380400066530e812010004d8520903804004f6164b0760700801a0a090380400156160281e07008018580d07830020060680400130ba4981a093f80428136421c812070080181a070080256066160341207268518580d0493802146
  | 6, 3, 2 => 0x1608812730088193607008000c1561601c02000585594c0d0380400066050240e240080181a1b3f8440200606a900e0100019814093981c020060481c02001513d81a095f01c02006160a412240085183409039fc020060682418240080181a0939830020064203c0e010005581a090380400d26
  | 6, 3, 3 => 0x68700e010305185809038065cb161601c02000c0558580d0483002146140281207008019080d3a01c02006160341221008818580d0481ddc006050240e010008181a09274b402006420280e010001981a0906004002060481c02000aa3d9080d06004000661602402140985581207008011a156
  | 6, 3, 4 => 0x160366007008019080d0480400786420240e010a055858c50481c02006450341207008018581b0880400156160a406240080181a8503804000660683c0e0c00801a5e1c0481c020060803412010004d838090181c02006069fc02001005d8580a0481c02146068281e070080181a1c0393400176
  | 6, 3, 5 => 0x8487076070080181a950481c02146068700e010002d8580d0480441336530341201004c99080a04804001360681c02b90005d858092001c02006068b40e7f0081981a093980440926068240e01004c58380903804010761617c12070089d94c0d0480400136048840e010005581a095200400136
  | 6, 3, 6 => 0x1a1c0480428136160340e01001198003a0481c02005161501207008519c80d0481c02006
  | 7, 0, 0 => 0x160a41207008002ae2c06948120700801c592f068240e010038b01a1b0380400177000340e7f008000cc84068240e2400801c00d3068240e010030b01a099a81c020071603412070080268e0d0481cfe1100801d302c0481c02000aba101a093981c020071615c1a07008000ce2c068240e010023dc1a09039fc0200153a6c580d0380400067
  | 7, 0, 1 => 0x160341207008026ee2c06824420700801d340d0e0240e010038b012070080054157420b01a090380428ee216034120700801c580d0481c020083b8b0521c0481c02007164d81a090380400e0d0481c484500801c001c048ec0e0100303438090380400177068240e010001924e00480341207008019080d0481c020010380038090380400156
  | 7, 0, 2 => 0x163b01207008002ae0d049cc0e0100249d300d0e0240e01003a68580d03804000671603412070085026e0006824fe010004d8580d168240e010a3800580d0481c9a006000b01a092700400c2c2b83412010004dc002c0380400060ab0b0380903804002a7160255a07008002ae00068240e0100209858090384402000ab8b044090380400207
  | 7, 0, 3 => 0x16034120700c5c00e2c069cc7e0700801c580d0d81c22010038b01a090380400e07068240e010008124e2c2f8240e01000a9c580d0481c0200463800582904890020064215c1a090380400e2906870120700801c580d0481c020099b8b01a099c81c020071603434090380400e2c9c034120700801c58292f8240e0100383412071200400927
  | 7, 0, 4 => 0xb01a520380428c00068700e01000199342c06824020009b8b0520d0380400067000b01a090600400c0d0e0240e1100801c593b068240e010038b01a07120040017716034e607008002ee2c0682402000985dc580d0481c02144938b2120d0481c020070687012070080054e0016024020009855a740d0481cfe01003a60580d0380400067
  | 7, 0, 5 => 0x1603412070085146e57068240e0100249d3484068240e01003a60580d0480400137420341207008002ee2c0681c02000bcf1c00840481c02000ab0b01a09038057414714a7c1a090380400e2c0681c020015019d000d0481cfe01003a281a09038040020716024e6400380400e9642034120700801c580d0380400200bb800580a0481c02006
  | 7, 0, 6 => 0xb01a010001826c000681cfe010005d8580d04ab4020009b8b01a0908804001379e8b01a090380400e00160341e07008018002c2b8ec0e010030b0ae0d03804001774c2101a090380400e2c0682402001504dc000d0481c18010030001a0a0481c02006400b01207008002ae000687012010004d8002c2a0240e010030b0520d0480400137
  | 7, 0, 7 => 0x2101a07008000ccb516034120700801e802c068240e01003a101a095681c02007160341207008016ee84068240e1100801c581b2a0240e01003a681a090380400927164fc1a090380400e84068240e01000a9c580d5a0240e010038341207008002e927160367c090380400e2c068240e01002c5c0009038040015493210520d0481c02007
  | 7, 0, 8 => 0x160240e7f008002ae5f08034120700801c520d0481c0200493a00580d0380400067000b01a620380400c2c06824020009b25c58bc068240e010a3a601a0903804009274d0b01a07008002ee5769834120700801c002c2f8240e01153000500d0481c020064003438090380400eb5068240e01000a9c002c0380400170ab2a4580d0481c02147
  | 7, 0, 9 => 0x343807008002ec2c06825800700801c58290681c02000bb8b01a1b0481c02147000340e010001924c2c068258c0700801c1a09038440200493800580d2901c020060026c1a090380400c001603406070080181a0903804002a493a60580d0380400177160881a090380400e0d048840e7f00801c008406824020009b0b11c0d0480400137
  | 7, 0, 10 => 0x1603412079480400e2c0481c02000ab39c1a09039fc02000a3834123b039fc020071603684090380400e0d0481cfe0100055c5941068240e01003a98580d04804001371603412240080040e2c06824e60100081c580d03804002a0bba00580d0480400137450b01a090380400e2c06825580700851c580d0481c021468380120090380400156
  | 7, 0, 11 => 0x160701207008002ae2c06b2812010004dd080d0483c0e010038b0123b0380400157160340e7f008000ce2c06cb0120700801c580da30240e010038b01a090380401457160341207008519ee2c068240e01003e5c580da20240e01003a01080d0481c020070003412010004d24c2c068240e010050dc580d0481c02060a38b01a090380400b67
  | 7, 0, 12 => 0x1603412070088028e2c068240e0100061c000d049fc02001032a4580d0481c020071603412070080104e2c068240e2400851c580d049cc0e010a38b01a0903804004a75303412070080026e2c06824800700801c581c048ec0e01003800580d00800261762f83412073f80400e9016034120700801e6c0d0e0240e010038b012070080028157
  | 7, 0, 13 => 0x4203412073f80400e2c06d20120700801e8e2c068240e010038343809038040014700034120700ae400c0d0e024760700801c1a1c0481c02000ab8b1780d0481c020071617c123b0380400f1a16034120700801c585f0481c02000aba001a09038040092716034120700cb800e00420340e010005d8580d049fc020009b8b01a07008002f1c7
  | 7, 0, 14 => 0x16034120700801a0e2c0481c02000aabdc580da50240e0100383412073f804001371615c1a090380428e2c068240e4e00801c1a2d0481cfe010038b01a07008000c147160343807008000ce2c06d24120700801c002c06824e6011032101a0903804008f7160367207008000ce2c0681c020003055e120d0e0240e01003a00580d0380400177
  | 7, 0, 15 => 0x1603438090080026e2c0481c020009855c585f0681c02000338b05a09038040015716034123b0080026e2c06824020009855c580d0481c020013b8b052090389002007160a41a091200400ee242034120700801d082c0481c02000ab8b01207008002ab172f83438090380400e2c06825580700801c000d0380400174930001a09039fc02146
  | 7, 1, 0 => 0x4203438090380400e2c0681cfe010005dc580da58240e01003a101a091d81c02007000401a090380400c84068240e0100055d342c068240e010a38b01a090383002007160341207008502ee2c068240e010033dc580d050240e010038b01a090380429117000b01207008502ac2c0682403170004dc58090389002001538b01a090080028137
  | 7, 1, 1 => 0x160a41a090380428e2c0481c02005d055c1a1c0481c020009ba10580d0380400067068705a090380400e0042028120700801858096301c02000ab801080d048300200616034a8090380400e9816034120700851c1a090380400929bb8014c0d0481c020061617c1a090080026e000682548070080185809038040015493a101a090380400147
  | 7, 1, 2 => 0x682476070080124e2c068240f4d00801c580d04ab40e010a38b01a090384402147160340e010001826e2c068240e01002fdc1a090380400154938b01a2d0380400067160341207008a828e0006a141207008019085f068240e010038b0ae0d1d81c02007164fc1a07008000ce2c14034120700801e982c068240e010038001a1c0481c02146
  | 7, 1, 3 => 0x686d0a090380400e2c0681c020003249c00840683c0e010030b0be0d0481c022a7160340e010005c2ae9b16034120700801c580d0481c02007538b01a090380400367420b01a090080026e2c14834060700801c594f068240e0100383412070080028927068240e010024918e00160340e4d0005d8002c0681c02060a30b01a09a701c02007
  | 7, 1, 4 => 0x68240e010005146e004c0701207008018002c0681c02000c30b01a0700801740671603412010004e64e00068240e010023d8002c06824021409b17c1a090380400927000341207008011ac004d8340e01000199202c0481c02000ab800580d03804000b6160341207008022ce2c068b412010004dc580d0380400140bb8b01a1c0380400177
  | 7, 1, 5 => 0x480341207008002ae0d049cd480700801c1a1b0481cfe010038001a091081c02006002101a090380428c2c06824020009a49c00290e0240e01003000580d0d844020061617c1a07008002ee84068240e010004dc5809038065c000ab800581a0481c020061603412071a80028e84068b4120700801d2c2c068240e010038b01a090380401027
  | 7, 1, 6 => 0x4203412070080174e2c06824020009ad9c580d049fc02001038345a0903804009270003412070080118c0d0481cfe0100019c002c068b40e010330b0360903804001571603412070080196e8016034120700851d080d0481c0200493801000d049fc02006160341201002e826e2ca8034120700801c580d0481c0200643800380903804002a6
  | 7, 1, 7 => 0x68240e7f1200400e0d049cc0e7f00801c002c0681c02140bb0b0be0d0493802007160240e01000182ae2c0681c02000985dc580d0481c020038b8b01a2d038040017706d2c12073f80400e00000281207008014580d0481dfc01003800000d0483002005890b01a090380400e00068240e010a2499082c0681c02000bb83412070080026927
  | 7, 1, 8 => 0x1602476071200400e2c068240f5200801c58090389002000ab8b012730380400157160343607008000ce2c068240e0100379c002c068240e350a30b01a07008002e9271603412073f80428e0d0481c020049545c000d0481c021451b03412073f804002071603412010004c94e0d0e06c120700801c580d760240e010038013e0d0481c02006
  | 7, 1, 9 => 0x3412072280400c2c0686c12010004dc00b5068240e0100300058220481c02006910b01a090380400e57068240e7f00801c580d049cc0e011038b2740d0481c020078d2101a090380400e2c06825820700801c580d0481c02008e38b11c0d0481c02007160240e01000802ae2c0681c02005d05dc580d290240e010a383438090380400067
  | 7, 1, 10 => 0x240e7f008002ac2c06824760700851d082c050240e010038b01a0903804281570687012070080040e840686c120700801c58570481c02000ab83412070080124827420b01a090600400e2c06970120700801c580da98240e01003a98580d0481c020070687012071200400e0d0e024e60700801c0084068240e015d30b01a07008002f437
  | 7, 1, 11 => 0x160240e010005c2ae00450341207008018580d0481c02007c3a101a0903804000671603594090380400e2c0681c02000b861c002c068fc0e010030b01a07008000c2074d03412073f80400e2c0681c480100019c580d0e0240e010a38b01a7303804000671603412010001826e0d0481cfe010005dc58090380400158b38a01a1c0481c02007
  | 7, 1, 12 => 0x420b01a0f0380400e29068240e7f00801c1a1b0481c020049380058092001c020062b83438090380400e9a160240e0100055c580d04890020009ba101a0903830020074d0b034090380400e2c06824e6010004dc580d2901c02000a38014c0d04804001361617c1a090380428e8406828120700801d300d0481cfe010038001a0903804004f6
  | 7, 1, 13 => 0x1603412071a8018580d0481c02005138b01a09008004013716034120700802a8e2c2f834c40700801c009a06ab40e010030001a090380400a36
  | 8, 0, 0 => 0x1603412070080040e2c068240e2400801c580d049cc0e010038b01a0903804000671603436090380400e2c068240e01002e9c580d0481c0200493800580d0481c021461603412070080026e2c068b4120700801d082c068240e010038b0be0d0481c020071603412070080028e2c06870120700801c580d048ec0e010038b01a090380400157
  | 8, 0, 1 => 0x3412070080124c8016034120700801c0084068240e01003000580d0480400136000b01a07008000cc2c068255a0700801c580d0481c22010038b01a0903804002a70003438090380400c2c14834120700801d302c068240e01003a68580d0481c02007160341207008002ee00160240e01000558000d0481cfe010030b0ae0d0481c02007
  | 8, 0, 2 => 0x580d0481cfe01003800580d0380400176
  | 9, 0, 0 => 0x580d0481c02006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc3c4f2f5e7965ac80826004822c00000fbffb7df7ffc082601f822c0fc08f601f826c0c3c4229444925a3370c8d996c51ccbcc26944cb2da
  | 0, 1 => 0xfc08ff004822c03c3b0d0bbb6da5ffff0401fff880c3c4f2f444925a37f7d9ffb7dd3fffff04004cb080fc08ff01f827e03370c8d9b7cd3d
  | 0, 2 => 0x3f700fe07d81fc3c4f2f444965a0000fbfe00077f3433d96bb34d253c3b0d0a1869a5ffccfff44cb2dac000f201e00640ffff2694000000
  | 0, 3 => 0xfffff6f5fffadac3c40000449000cbcc04004cb080ffff0400000000ffccfff5ffb7faffff0401f82080ffff04005cf88003c4009404901a
  | 0, 4 => 0xcbcc26944cb2daffff0400482080fffff6f44cb2dac3c40001e79000fc0826004822c0ffff2695fffadacbccf6f44cb2dac3c4229444925a
  | 0, 5 => 0xfc0804fff8209ffc08f601f822c0ffccff95fcb7fafffffffe0000000808d461ab2480cbcc04004cb080fffff6f5fffedaffff26944cb2da
  | 0, 6 => 0xffcc04004cb0803433fbffb34f7f3773d9fbb7cd3dc3c4f2f5e7925acbcc2695efb6da0000fbffb34f7fffccfff5fcb7fac000f200400240
  | 0, 7 => 0xc808f601e826c0c3c4f2f41869a5ffff0400082080ffffff004cb2c0fc080401f82080ffff04001868803c3bf6f4186edacbcc26944cb2da
  | 0, 8 => 0xc3c4f29444925a03f700fe04901ac3c40000000000ffff04004cb080f7f72b9e54db7fcbcc04004820800000fbffe7977fcbcc0401efb080
  | 0, 9 => 0xfbffffffffc3c42295e7925a33f7c8ff97dd1fcbccdd6a4cb5a5ffff0d0a1869a53c3b04001868800000d96bb34d253c3bdd6bbb6da5
  | 0, 10 => 0xffffff01ffffe0ffff26944cb2dac3c4f2f5e4965affcc0401ffb080ffff2694000000fc3bff6bfb6fe5fc08ff01f826c03773d9fa048018
  | 0, 11 => 0xffff2695fffadaffff0401efb080c808f6004822c0ffccf6f5ffb6da03f700ffb7dd3ffc08ff01fb6fe50000fbfe00025affff040000077f
  | 0, 12 => 0xfc080400482080c033f20be04e45c3c4090be79125fc3bff6a4822c003f709fe07d93ffc082601f822c0ffff0400182080cbcc2695b34d25
  | 0, 13 => 0xfffff6f5efb6dac80826004822c0ffcc0401fcb080fc08ff0007d81f3370c9db96c53dfc08f601e826c03433090bb34d25ffffff01fcb7e0
  | 0, 14 => 0xffcc04004cb080c808f601e826c037f7d9fe04901afc08ff01f822c0cbccf6f5efb6daffff0401fcb0803c3bdd6bbb6da5c83b266a4b6ac5
  | 0, 15 => 0xc3c4f2f400000034332295b34a5afc08ff01e826c0c8082601fb6fe5c3c4f2f5f7df7f3433fbffb34f7fffff0401fffda53c3b0d0a082080
  | 1, 0 => 0xd96a000525fffffffe00065affccfff4000000fffffffe4cb2daffff0401fffeda00000001e7965ac3c4f2f4449000ffffffffe7965a
  | 1, 1 => 0x1b34d25ffff0d0bfff9a53c3b0d0bffffff00000001fff8803c3b0401fff880fffffffe44925affff04004490003773c9db96cd3d
  | 1, 2 => 0xffff040bfff885fffffffffcb7fafc3bff6a000000fffffffe186ffffc08ff61fb27e000000001ffffff03f7009407d81afffffffe00077f
  | 1, 3 => 0xfffff6f400000033f4c8dd96d51efffffffe18688000000001a30400fffffffe4822c0fffffffff827e0c3c4f295e7965afffffffffff880
  | 1, 4 => 0x3773d9fb96c51cfffffffe1869a50033fbfe004f7fcbccf6f40000003433d96a0000000000d96a000525c3c4f2f400065a33f7c8d997dd1c
  | 1, 5 => 0xfb0000076034330000000000fc08ff00000000f7f7fbfff7df7f3433fbfe104f7f3370c8ff96c51fffffffffb34d2500000001efb6da
  | 1, 6 => 0x90a00012508080400082080fffffffe4cb080ffcc0401fcb080fc08ff0bf827e5ffff26004822c00000229400025afc3bff01fb6fe0
  | 1, 7 => 0xcbcc26944822c0c3c4fbfe00077fc3c4f2f4400240ffffdd6bfffda53400d901b00520cbcc2694000000cbcc2695ffffffcbccf6f4000000
  | 1, 8 => 0xfffffffe4cb2dac3c4fbffe7977fffff0495fff89a3770d9d9b6c53cc3c4fbfe000000fffffffe4cb2c0cbccf6f5efb6dacbcc2695efb2da
  | 1, 9 => 0x34330001b348000000fbfe0000003373c8db96cd1d0000f2f5e7965a0033006a034805fc3bff0bf86fe53c080d001821a03c3bfffe186fff
  | 1, 10 => 0x3370c8d997dd1ffffffffe04901afc3bff6bf827e0fffffffe4cb2daffffff0000000000000001b7dd3fffcc0401f820800000d061a30400
  | 1, 11 => 0xfc3b0401fb6880000000fe00001fc3c42295e7965acbccf6f44822c0c3c4fbffe7977f0000f2f400065a3773c8d9b7cd1cfffffffe00025a
  | 1, 12 => 0xfbfe07df7fcbccf6f44cb080fffffffe5cfbfffffffffe08208003c4009404901affffffffefb6dacbcc0401fff8800000000007d81f
  | 1, 13 => 0xcbcc0401efb08033f4c8fd97d51e3c3b0401bb6880fc08fffff827fffffffffe00001f000000001869a5ffccfff44cb2da3c3b0400186880
  | 1, 14 => 0xfc08ff01f82080fc3bff0bf86fe5fffffffe0048053773d9fa0000000000fbf400077afffffffe449000ffff0401ffb08000000001b34800
  | 1, 15 => 0x1fffedac3c4f295e4965afffffffe000125c808ff004827e0ffff0401fff89ffc082f005823e00033000a004805cbcc269444925a
  | 2, 0 => 0xcbcc26944cb080cbcc0400000000fffffffe4cb7fffffffffe00052503c400f407901a0000000000077f00000001ffffe000000001bb6da5
  | 2, 1 => 0xfffffffe000760ffffff944cb2da00000001fffadaf7f7fbfe000000cbcc2695fffada3370d8f9b7c51cffffff01f827e0ffff2600000000
  | 2, 2 => 0xffff2f9e5cfbff0000f2f400065affff269444925affff0d0a000000fffffffe1821a0fffffffffffeda3400d901b005200000fbfe000760
  | 2, 3 => 0x3c3bdd6a186da5ffff0d0bfff9a5ffcc0401ffb08003c400f407901a03f700f407d81afffffffffffadafffffffe10492533f7c8ff96c51c
  | 2, 4 => 0xffffdd6a000000c3c4fbfe44977f3370d9fb96c53dffcc040000000000000001e79000fffffffff820800000d060000000fffff6f44cb2da
  | 2, 5 => 0xfffff601fffec0cbccfffe4cb7ffc3c42294000000ffccff01ffb7e0c8082601ffffff3373c8fb97cd1dc3c4f201e7964000000001b34f7f
  | 2, 6 => 0x4cb2dafffff6f5e7965acbccf695ecb6dacbcc26004cb2c03433090a1049253c3b0d0a00000000000001ffb7fafc08ff6bf827e5
  | 2, 7 => 0xffff2601fffac0ffccff944cb2daffffffffe7900003f700fe000000fffff6f5fffedafffff6f5fff880cbccf6f5efb6daffff2695fff880
  | 2, 8 => 0xffffffffe00640ffccfff5ffb7fac3c40000449000ffff0401e7900003f7000007d800ffcc2695fcb2daffffff95fffffaffffffffffffe0
  | 2, 9 => 0xffffff01fff880cbccf6f5e7965ac3c4f2f5e00640ffffffffffb7faffccfff5f827e0ffccfff5e7965affccff95fcb7faffccff95f827e0
  | 2, 10 => 0xcbcc26944cb2daffccff01fcb7e0c3c4f2f5e7900000000001f827e0fffffff5fffffa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a2f0e1e706109a006f80dc07f000006f9e00fffffe00f081fc0610fe00f081fc0610e7a2f0e1e70610bb70e8d9dec71c9a5d6f9edcffff
  | 0, 1 => 0xfe00ff81fc07f0185d0f1e18f9efffff9061fff800e7a2f0e1e7061065ff907f23f80fffff9061fff800fe00ff81fc07f0bb70e8d9dec71c
  | 0, 2 => 0x1ff007e03f80fe7a2f0e1e7061000006f9e0007ff65a29061230000185d0f1e18f9efffa2ffe1ff07f0e600f081e40610ffffffff230000
  | 0, 3 => 0xfffff0e1fffe10e7a29061e70000ffff9061fff800ffff9061230000ffa2ffe1ff07f0ffff9061ff0000ffff9061fff800005d001e00f80f
  | 0, 4 => 0x9a5d6080dcfe10ffff9061ff0000fffff0e1fffe10e7a29061e70000fe00ff81fc07f0fffff0e1fffe10ffffffffffffff82006080c40610
  | 0, 5 => 0xfe00901ffc000ffe00f081fc0610fe5dff9ffcffffffffffff2300007dff9f7f3bf9ef9a5d0000dcf800fffff0e1fffe10ffffffffffffff
  | 0, 6 => 0xffff9061fff80065a2ffff2307fffff2f8f9ffc71ce7a2f0e1e706109a5d6f9edcffff00006f9e0007ffffa2ffe1ff07f0e600f081e40610
  | 0, 7 => 0xfe00ff81fc07f0e7a2f0e13bf9efffff90613bf800ffffffe1fffff0fe009001fc0000ffff90613bf800185d608018fe10ffffffffffffff
  | 0, 8 => 0xe7a2f0e1e7061001ff007e03f80fe7a29061230000ffff9061ff000082006080c40610ffa29061ff000000006f9ec407ffffff9061fff800
  | 0, 9 => 0x6f9edcffffe7a2f0e1e70610bbffe8ffdfff1f9a5d0000dcf800ffff9f7f3bf9ef185d000018f80000000000000000185d0f1e18f9ef
  | 0, 10 => 0xffffffe1fffff0fffff0e1fffe10e7a2f0e1e70610ffa29061ff0000fffff0e1230000ffa2ffe1ff07f0fe00ff81fc0610fff2f8f9ffc71c
  | 0, 11 => 0xffffffffffffffffff9061fff800fe00ff81fc07f0ffa2f0e1ff061001ff007e03f80ffe00ff81fc07f000006f9e0007ffffff90612307ff
  | 0, 12 => 0xfe009001fc0000e65df09fe4fe1fe7a29f7fe701efffa2ffe1ff07f001ff0f7e03f9effe00ff81fc07f0ffff90613b00009a5d6f9e000000
  | 0, 13 => 0xfffff0e1fffe109a006080dc0610ffa29061ff0000fe00ff8120f80fbb70efdfdec7fffe00f081fc061000000000000000ffffffe1fffff0
  | 0, 14 => 0xffa29061ff0000fe00f081fc061065ff907f23f80ffe00ff81fc07f0ffffffffffffffffff9061fff8007dff9f7f3bf9ef9ba26fe0df07f0
  | 0, 15 => 0xe7a2f0e123000065a2ffff2307fffe00ff81fc07f09a006f80dc07f0e7a2f0e1e7061000006f9e0007ffffff9061fff800185d0f1e18f9ef
  | 1, 0 => 0xf1e0001efffffffff230610ffa2ffe1230000ffffffffffffffffff9061fffe1000000000c40610e7a2f0e1e70000ffffffffe70610
  | 1, 1 => 0xffff9f7ffff9ef185d0f1edcffff00000000dcf800185d0000dcf800ffffffffe70610ffff9061e70000bb70e8d9dec71c
  | 1, 2 => 0xffff907ffff80fffffffffffffffffa2ffe1230000ffffffff3bffffffa2ffe1ff07f000000000dcffff01ff007e03f80fffffffff2307ff
  | 1, 3 => 0xfffff0e1230000bb7de8dfdeff1fffffffff3bf80000000000000000ffffffffff07f0ffffffffff07f0e7a2f0e1e70610fffffffffff800
  | 1, 4 => 0xfff2f8f9ffc71cffffffff3bf9ef005d6f9e00ffffffffffff23000065a2906123000000000000000000e7a2f0e1230610bbffe8f9dfff1c
  | 1, 5 => 0x6f800007f065a29061230000fe00ff81200000e7a2f0e1e7061000006f9e0007ffbb70e8dfdec71fffffffff23000000000000dcffff
  | 1, 6 => 0xf1e0001ef185d0f1e18f9effffffffffff800fe5d9001fcf800fe00ff9ffc07ffffffffe1ff07f000006f9e0007ffffa2ffe1ff07f0
  | 1, 7 => 0x9a5d6f9edc07f0e7a2ffff2307ffe7a2f0e1e70610ffff9061fff800fe00f881fc07109a5d6f9e0000009a5d6f9edcffffffa2ffe1230000
  | 1, 8 => 0xfffffffffffe10e7a2ffffe707ffffff907ffff80fff70f8d9fec71ce7a2ffff230000fffffffffffff0fffff0e1fffe10ffffffffffffff
  | 1, 9 => 0x65a2906123000000006f9e000000bb7de8dfdeff1f00006080c4061001a20060030000fe5dff9ffcffff18000f001801e0185d6f9e18ffff
  | 1, 10 => 0xbb70e8d9deff1fffffffff23f80fffa2ffe1ff07f0ffffffffff07f0ffffffe12300000000000000f80fffa29061ff000065a29061230000
  | 1, 11 => 0xffa29061ff00000000001e00000f82006080c40610ffa2ffe1ff07f0e7a2f0e1e7061000006f9e0007fffff2f8f9ffc71cffffffff2307ff
  | 1, 12 => 0x6f9e00fffffffff0e1fff800ffffffffffffffffffffff3bf9ef9a5d689edcff1fffffffffffffff9a5d0000dcf8000000000000f80f
  | 1, 13 => 0xffa29061ff0000bbf2e8f9dfc71c7dff90613bf800fe00ff9ffc07ffffffffff23000f0000000018f9efffffffffffffff185d0f1e18f9ef
  | 1, 14 => 0xfe00ff81fc0000fe00ff81fc07f0ffffffff23f80ffff2f8f923000000006f800007f0ffffffffe70000ffff9061ff000000000000000000
  | 1, 15 => 0xdcfe10e600f081e40610ffffffff2301ef9a006f80dc07f0ffff9061fff80f9a006f80dc07f0005d001e00f80f9a5d6f9ec40610
  | 2, 0 => 0x9a5d6f9edcf800ffff9061230000ffffffffffffffffffffff23000001ff007e03f80f000000000007ff00000000dcfff00000000018f9ef
  | 2, 1 => 0xffffffff2307f0ffffffffffffff00000000dcffffe7a2f0e12300009a5d6f9edcfffffff2f8f9ffc71cffffffe1ff07f0ffffffe1230000
  | 2, 2 => 0x9a5d6f9edcffff00006080000610fffff0e1e70610ffff9f7f230000ffffffff3b01e0fffffffffffe106400900120000000006f9e0007f0
  | 2, 3 => 0x185d0f1e18f9efffff9061fff800ffff9061fff80001a2006003000001ff006003f800ffffffffffffffffffffff230000bbffe8ffdfc71c
  | 2, 4 => 0xffff906123000082006f9ec407ffbb70e8d9dec71cffa2906123000000000000c40000ffffffffff000065a29061230000ffffffffffffff
  | 2, 5 => 0xfffff0e1fffe109a5d6f9edcffffe7a2f0e1230000ffa2ffe1ff07f09a006f80dcffffbbf2e8f9dfc71ce7a2f0e1e70610000000000007ff
  | 2, 6 => 0xdcfffffffff0e1e70610fe5dff9ffcffff9a5d6f80dcfff000000000000000185d0f1e00000000000000dc07f0fe00ff81fc07f0
  | 2, 7 => 0xffffffe1fffff0fe5dff9ffcffffffffffffe7000001ff007e030000fffffffffffffffffff0e1fff800ffa2ffe1ff07f0fffffffffff800
  | 2, 8 => 0xffffffffe70610ffffffffffffff82000000c40000ffff9061e7000001ff006003f800fe5dff9ffcfffffffffffffffffffffffffffffff0
  | 2, 9 => 0xffffffe1fff800ffffffffe70610e7a2f0e1e70610ffffffffff07f0ffa2ffe1ff07f0ffa2ffe1e70610fe00ff81fc07f0fe5dff9ffc07f0
  | 2, 10 => 0x9a006f80dc07f0fe5dff81fcfff0e7a2f0e1e7000000000000dc07f0ffffffe1fffff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 341 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 341 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 341 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 341 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 182
  | 6 => 700
  | 7 => 395
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb335a0fd2440e28b10d451a84480c5777517c5e5cb198221a3fbc7b
  | 5, 0 => 0x5eea4d4a5d46d30159f62ecd579029f6549e80d25465ca985438e135540980d154057b075396d19b535e1b6152437ab14d66c50c4cf657854a5c529d49e465f44953c2da48dcb6bd4835048d4715615b460db2244512dac84021e1f53e5668b33cfcaa893bd8e7183b4370403a3bc1093982c0dd38a74605387b11a636736479361b9980356bb54234d5542d32f8e9c531e12fcb3172f1983057fc7a2f497d57271bd03a24450902227aa8221bcd8fc61b4ff0311b16e15c1ac5e08f1967acfe16119e5d1453106e134b6137134a55da0ffb5e390faab5420ea3060b0dcb7d420ced77070be5c7d00add17b30ab4cfed06c6df18067f5af40242f70d01c9d899
  | 5, 1 => 0xbaf63f0eb810fce2b7f6d048b7d14908b6c999d1b3ea2e51af025008ad8daeeead0d6565ab676687aafde70aaa65c2f3a72b56c6a4425592a1601455a0d90b86a058651ea001d0ad9fd266b59fd15c4f9de8b6f699f3b52d93881724901131aa8e8893b389daa4488735bac686250ddd85fa2807837f249a82bbc3d18277756381b4149a814fdd1d80ccf06f7f18ddf37efd48447ddd14967cd5655f792f7f6f77d437b676cc887f75ec841c7580819e74e77fca74e4d4e572aa66687283124d7253b1e9725017557222c2bc717b6316714c02b270f56e416f7e68096dfbffb46bbd5c9369187311652a4fbe65258592641dd65b638593796383096a60e0008f
  | 5, 2 => 0xff901634ff463186fed9ad01fe8866fdfdd1fdcaf635c8b9f608df56f556e34df52e1982f4609387f1de1684f0119fa3efcd684feec5b918eb50e635eab6e20ee914bfe0e80d10a9e80c2f9ce7db45c3e712394de7048065e58f0209e5365c41e145e51ce128e9d1dcfde9bfdb821f62da7a702bd7eb97a1d083b3c8d0236437cf7c0491cd9a8106cb1cf39acaf7782bcad7c2d7ca6d096dca668925ca154463c9efc8f4c95ed9eec91b2ebfc8f4f198c6998a2dc591daf6c54cd174c496309bc445223dc2c2f644c01295a7bd64d7adbcfdcc08bc5d2876
  | 6, 0 => 0x1c1794b01b6fde2d1b4ff0311b30be7f19f58fc019ae27241918886318e348b818917f9417e671351788ef501750dc9c1746a36f16a36f1716838c3916492d6515eebda815bf7e52154a76851509151f150114e61453106e13e23a6c13b13c8e138fa7f91363b0d5134b613712d68f33126c23b3126ac44111c5989e119abe8811193236108dfb00105d603110009c120f856abc0ea7c1f50dc576640d7be6840d5e83790d3112a60c7aa9730c76b2fc0c5be1980b97aadc092816c208c071760784074c071ebcc60712996a0685ff1b067c581505fcd06d05ecc2ee04eb4c56047724df047100080306fda902c59ed502b1ce0c0253055d017efcb000506146
  | 6, 1 => 0x37fd4b9237745536371fff3137157c7a36d7820f3634c259361efbd635e23bea342a77dd340c055d33c6beda339cc8f93385f826336d7660331fce8c32a33c3531fcf7e430f029d230bf5dbd30b6f38d30880bf63003045b2fe2e0532f97151c2f89bd162f3679eb2da362162d1319052cbd4d3e2b7ac2912b096d5b2a4abc0b298caa25298b72ea293ada3d293a4a23291b645528f8263928e2725928c348fd27abdf5f27184a1d2709515426aab89b2675e9362652e821264c5fbc25da1d6023ac012f2363ffac231cdf25228dce74226fc5be2207657121e938f620d3d9321fe205301f9c44651f4a28031f21d40d1dd2e05f1db27cd61d2df3421caacd9f
  | 6, 2 => 0x4efc5add4eccc47a4ec717c44ea6441f4e944b3c4e6058c64e5cb6584df4aba64d99e14d4d0123ee4ccd68b54ca2cc974c4ad1124c030bc04bfbcd8a4b3060ba4b0b2c6f4ae1d1054ada94f34ad794c24a871b3f4a8192c1492e513d4926b51048fee26948bfad1f483c27d64817ca0d47bd7b98475821f2471c669146c1b2c846b5cc6145c9271445701e22453591d2445c83f343db51b443a4ce57434e492e4324c1c3431c26fb42d567a8421efd3341814761417c5d42410c4d1b40d7902040a741a84016fef03f88e7723ebf5c103e52e78f3e51fe3b3e075cca3dded5823d4b38583d16a4d53d0545823c3ea6853aae8b973a34dc653a24acdc39b36bea
  | 6, 3 => 0x651f5e41650679ec64dc58746459d16f62b2a5c462acb986621fa6cd6206c70a61f2c2326175c9e860b26f87609dc393605b9c49604db8a76013ce125fc4a3aa5f1c71525e5102c15e3446a55dfbdfca5da62f275d5362385d44c9795c9f21005c7968775c72d0875c24a47f5b9160315b33ec8a5ad6ec4f5ad137305a746a2f5a2cc3f45a1c4015596e2d07591490de5893c35258814a3c585b3350578562665773bdf3570b3617565e82d556370cfd561a93475556d39e5532c42f552f5dc654f4c9c454d09d0354b65dcd5415eae5530ffe6d52552df251ed605e51ba10ae519f63b85172d85e5152275e510f3df750c083ea50042a014fb228fb4f852c6d
  | 6, 4 => 0x7cb2af917c19277f7bdf05b87b5c396f7b54edb07abcaace7a96b02c7a1a3cad79b4fb97799ea954796125a878fafe3178f4340478ca8fc978b944807891b1e4785bebab77f6313b77cd893a77488a42770f68ad76eb3c567692210f75cd0a4574d370f6736c3eab73410ce372c682047253b1e971cb2376715da114714c02b271347e7f712d46227049df856ffef7bb6ff442ca6fb5b6716fa458616e8e9c7b6e309df16dee3cc76d19a2926d175cc66cd464836c7da07b6c79fe0d6c5d56036c375dea6c11f35b6b5f24f46acde8f06a9532b669904ec9689eda766892a2e86785dc5d677a474e672e7b7c66910ee566347f7e65cca1a365c050c66539ae46
  | 6, 5 => 0x97942172974ff87c9745c7a59708476996e7d77e96793360964768b9952cb06294e7081e9498c0aa940c7cb4933784ad9298bfd392378418920ca6d89191109c915e5498913a604290fb2869905cc0438f1d7bc08e88ad718e6a85208e039fd48df473898de381ce8ddf52758d371b668c9ec0b28c1bec3a8be73fa38b7c4cda8b34a47b8b01a6878af1ac388a7a9db88a7a9a9d88b703e688b27a6b88593baf881390418757434186b551a7866dfa31861497468575342882771924824324248224dd4481938fef809712b680240ebf801009e77f5b88137f0b838f7e78e3fe7e6b005c7de64f3c7dc04a107d9ce5e07d937e807d76b7087d71eebb7d3ab3ae
  | 6, 6 => 0xaf0110c7aeee63a6aec12565aebd7528ae7a07f8adb5c5f1ad81abe0ac5700a0abeba3f6abd72b8daa939139aa53f1fbaa34fef1aa2e768caa192adfa99d8786a8db366ea8b460e8a89a1b07a85bc329a75e531ca750f76aa727568ba70aed3fa7045125a6cff7bda6c4227aa6768364a5e97c41a5d0888ea558c36da483cfd5a4379c81a3f8013fa3c9c88fa336334da292d4c7a1f8ea5aa19493a6a172db3aa0f13b23a08ce46f9f51f4fd9f4d72d69e9842f79e5b2f2f9dccd3d09d1ecbc39c86972a9bfc04949bdd91c59b5700159af4555d9acff7469a6cd13e9a59886c99fc4d6d99ae8cb89983b6e3992c8d5598eb2bef985f075a98357de097bbf109
  | 6, 7 => 0xc4ee63ebc4d78a53c45d74e5c430c904c406c3f6c3409628c33a4fc1c3074c67c234fe5fc19cda02c12d4f28c0eb8503c0c5fa01c0b2911dc09075edbfb1db5bbf43bd34bec45462beaa2c24be90a267be4dee63be45c8a2be407ec0be06c3acbd939b8fbd6f3cb2bc8bec58bc5e719abc354baebc34e820bc2067d6bbf07120bba6d0a2ba2545faba16d929ba0abab5b9719e2ab9348e05b91b911cb906c6e1b9030b7eb8f80f83b8a2345fb79c7334b78f7c73b70873a4b62fce1db5630f5ab4be85ccb4990a5db4892d2eb41b34c2b4081b57b33365aab32b761bb2f56b3fb2a179deb1c834c8b1b8b9ebb194ccd3b03b1c5fafe43ba3afbab229af81c9c5
  | 6, 8 => 0xd8bdf00cd8b2b3d3d898749dd89751a7d83420ded8078597d7f801b5d6fa91a8d6f4d57fd6985041d692535fd66c3649d636b048d5dcd35bd5b44c55d58a9b5ad454066cd43a869fd3ce8f10d3ca8f6fd3943fcbd373bf28d2edcde6d2c027f3d2b65212d22f499ed228ce82d1e2be24d1adc1ced0cd6720cf2de79dcf104267cf0466b0ce766a17ce00b126ccd7abf8cc43ba15cc3c097fcc1e3ea6cb9f62becb8d4fa0cb1a440dcab2707aca7e41f6ca7a9f88ca1294d6ca0bef32c9804007c8d94f75c8bad58ec85246a6c84bbe41c841c69dc7d0e849c7c050a8c7432dfdc7305ffec6fa342cc6efaa1ec6aebb1ec69f7bf1c5867703c572457ac513df5a
  | 6, 9 => 0xef413bc4ef33182cee596b47ee12c54dee091bd4ecc60c94ebf6128debf5ef64ebb11d6beb6474eceafc481dea3b865be9c4540fe95836c5e93545f6e932f617e931a866e9017511e8f24db3e87b3f33e74e08bce6deae5ee6c44f8fe6b31be6e631d771e60d6599e54da7b3e4948657e458c67ce30baba0e2ce85b5e2331991e2031b5ce14c5bb8e126e049e0cece21e095f143e08137d0e077ba9fe052679fe0524614df737701df4a96dddf4a8428dec71495de3a34dcde24b03ade10ab62dcddf9a0dcc8f24bdcb029fddcadea1cdc75da22dc71239adc3d4a20dc240b61db7c3992dad02734da1b3b71da19c8fad96efa81d96a2915d95e8a0bd90b1697
  | 6, 10 => 0xff4427feff3a2dc7ff0cdf9efef0c093fe9e7f85fe6faf54fe3b97bafdeac2f9fd90beb6fd728515fd6e64c1fd524168fd210eb2fce313c2fbd8480bfa99b34efa9321d7fa7437dffa5a91d5f9fa5aa8f9e348d9f9de3340f9997546f98701f4f93f6b66f8d8d194f8d098c1f80fa0d3f7fceee8f794c018f6cffb88f6b5bc52f65e2a99f635c8b9f61649e1f615496af5bc9284f5ad2c0ef52e1982f517d95df4e878f9f4897dfef43ebc84f3e3d454f3c7c120f32d51ddf322257ff2c8c289f2962ebaf270b34bf1dfc445f1b18780f14e522ff0f42ecaf07657baefe61ae5ef8cabc4ef8bcdfbef6b2279ef4b19af
  | 7, 0 => 0x25b2886d2563fe192538d78525029ba324f1d90e24c4815c24bad1af23bebf212385f93e21f40ce0219525c61ed943511e08fcca1dbf2e791db36f6a1daf03d91c91f0b51acafc5219b15e6819728323196926bf194d07b418bc18ae1877a31717a9689617948f0e178b0996169ead13167ebc1d159b56a6158f01941579d6e914c25be714445611141f8fdd141a2b1713b478a213a260fd122bc8a911f546a61147c85c108cbea20f88aeee0f52f7e70e49fc2e0de1f81f0db6ae630d31a8270c6530d70b8bbf6b09d69a7108a31ba2081c4a2e07540f080626d89105a02dba0402104d03d6c52b03490f6b0346c6ec020c3b2301c0cf2f0122554d00f26ece
  | 7, 1 => 0x509f8ca350556e95502df8bd4fdd6dec4def43ed4de5a5bd4d2f3c8a4d2885244cfebf194cccf8674c50a0f34b8b4c2a4b36c4a049c137dd4905654b48f3469d48e4421347e56217479295b94740c42c46f3f1d646d9577146cd9c50461afaa9452bb7f64456d8f14433319843cfd02241b4675840fd5c894027bccd400015073ff13d583fd89f2f3f1911403eca17bc3e22f7d83d628f123d084ce73c05e1c63bcc4b8e3bb392b23b9517d93b458d6a376a4f693746e7ae3661bf2535958136356e0b5e33e1e4f433ac494933513a6031c32ec3315f0dca2faf50962ebcdb922e33593e2d8044ba2d6782ad2cf45da32cc710002b5379482a82788c26f479f9
  | 7, 2 => 0x767595fd75d4877f75a33707739f2b39737a786472c2fd627244f78c71e3fb2171631f67704ba8336ff5e8216f36b6b86e13b8366dee3cc76d5d4dc16ca48b736c96dad26c8deaf36c66751b6c4a9da96bf88c416bee9c076be2999a6b4091ec69904ec9686021f66843961067d73bec6722ad0067108e526608c413655e0be1652bc2fb6438425e63ff7f4763d8096f62a0b64a62125aeb608a602b5fc170aa5eec2d245dece3b65dc93dfe5d12d4cb5bf5441b5bcd8fcd5ac80da457c8fa5857854950575dd37856b41d97563d6c9d563a363755e7a0d6559741d6555e780a53c6b36c538ed0be5310cae8526f455b51b439c4518ab04a51529dc450d632f7
  | 7, 3 => 0xa768100ea5312b42a42a80b8a3dc3944a3ac4ce7a31fb0d5a2bb5a21a286dad0a1d0719d9ee8d9bc9de491ff9dd97e959d22cb0f9ce2885c9ca6bdbc9befd61a9bea8a5f9b8b7f669b2c66e999cced099941b916993e76f19839f57d97941ecf95f2f054956af0e4955b050b9492ddb2935864a69353153f93494f8992c42ceb92953efd91aceac491869cbe8f0950aa8c6c5e0d8c0b847c8b9a7c8c8b3625d88b02f4388ac1d3288a713de3895dd9a188831a078875e2ba85db428985b3ccb1859d96c683490ab0831991368130b34b812fe8bb80cb92078077f7197ff4ae5b7f2d59fd7dd7bdf57dcd42aa7db0481d7b3302f579ff8fe977d5519e773a3b4c
  | 7, 4 => 0xd0bc3a17d03a22d3cff609b7cfe49c9cce16f6e3cdef810bcd52d7cdcb78c448ca94fea2c972257ac90dcec6c87c4895c7abb727c69023d5c66c1ee5c629c73fc58557c3c5234e7bc5112fcdc4ecdd46c4cca2acc3d35428c3753fb4c35ead5cc3101f35c238e3d9c0d8a1d6c09467eac08ae272c088584ac0425ccabfb0bb14bf95a982bf75efa6bf27a43abb5f66ffbb318130b9a8c71bb95ca379b8b93da7b8285278b7c3fbc4b7794bf6b5e0fc76b401a675b37b151bb29ef262b22b6cb2b19e29acb158ad0fb14a7c74b0bd8805afe37ca7af99e6ccaf359018af0a244eaa7319c3aa6baa8baa51426ea99d0106a9536d8da888922ba7d65a1ba77550a7
  | 7, 5 => 0xf9eb2bdaf7e1aeb9f75c8f34f6a51432f687dafdf6270e5cf3d7fef1f38a0ecff29bf981f2937f2df1dccc71f071128bf05ab396f02cb479efc4b06aefb5a3deef2e9b0fecdb2a90ec58a0dbec4ae460ec23b66cec01c0ebebf3dd49ebb952bcea5d0618ea0c25f7e9877a69e8c274a3e8a202a5e78c552be75e7b1ce7311744e72b167be3a3877ae3412cc1e1f09bdde183f5d5e149ac2be0f4eb9be010dfbadfd75aebde7c5035ddb2f137dd44ebefdd3b2710dd21c15adccedae9dc5b1b28db4ac3addabcacbbda5e734ed982c8fbd916e5cfd7fdd228d71460e3d5e14379d56cc71ad3c303add3bf84bcd2c7c583d2b37aa2d24ac501d175aa0ed111535a
  | 7, 6 => 0xffb3f673ff33d146ff18459fff123350ff118974fee73185fdf4a2a0fd1304b1fce97b37fcd4c3e5fba0a51c
  | 8, 0 => 0xf9554771f92dd199eab44034c0a94172ba47a138b749d50aa0e18795992c8d5569904ec962a89ff75d017f5144efaef6448b58423ef2c930154a7685
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3188a90060000614c8310c00006402c861800014c5110130000034a22026000063109420c0000a62908098000195320c4300001908a1886000052144404c0000c6202031800018c454063000032a861806000065504100c00000d2988098000145531013000028aa22026000026544404c0000c620240180001844048030000308a0a1860000068d4214c0000c4a988098000000000c81010030286180600006214c404c03b0809a842a003709951101400e29908a188800dc2154440500190c2282862003719541080400
  | 1 => 0x29aa22026000060544404c000062a9880980000c55110130000302861906000036095008c0000861a842980000d81548030000218a418a6000063101320c000064288809800010c3200630000000000000020036141410c00006c10a821800019541080300001b042900600003054c404c00008a1a842980000c15110130000190a21826000063101008c0000c220201180001814104030000192861906000061101038c0000c620205180001844040a300001b04aa08600005254c404c0000a4a8880980000d951101300
  | 2 => 0x8618040000000000284000000228011000000050504200000322a0246000036085008c000084a988098000109511013000031062a1860000430c8008c0000c62024098000145430c830000312861906000063101104c000040a88809800004151101300003188090a60000460d4214c000042a888098000118304c83000030aa62026000065101214c000064a9880980000c9511013000030a64208600006054c404c00006c10a091800010135085300001b04280c60000460c9320c0000c421a861800014d53101300
  | 3 => 0x8a18a4000000080008800000029080900000000080a200000004a804400000008502880000002120910000000405002000000080900400000010102880000002082010000000450c4200000008a98040000000d51008000000004091000000021412200000008a18240000000d4048800000010003100000000180a2000000040900400000010103880000000000000000000531012000000082a0840000000552008000000288809000000042501200000004a81c40000000060488000000218011000000000000002
  | 4 => 0x8619040000001150388000000218071000000005406200000008210040000000c103880000001280310000000450c9200000008a90040000000020388000000202031000000032402200000006a08240000001150188000000182821000000025406200000000b218400000011510080000001000910000000425082000000080804400000000a048800000020801100000005150120000000a0a18400000009410480000000822010000000324c820000000848144000000104038800000002a091000000035085200
  | 5 => 0x60990400000014c424800000021803100000004350c200000000a01440000000c1018800000018a821000000005901200000000100c4000000016410800000000001080000003200e20000000861004000000149404800000012a621000000030480200000000b10a400000000603880000001a80510000000314c4200000006420840000000c1430800000022842900000002040220000000208044000000104018800000028860900000002000e20000000a4a184000000054048800000010a011000000045041200
  | 6 => 0x80a1840000000c5028800000010a82100000003240e200000006282440000000852008000000192821000000053501200000008098a4000000101410800000019009100000003140620000000860144000000095410800000020264100000003040a2000000062900400000014831480000001aa4010000000520c1200000006400c40000000c1048800000018260100000000280e20000000848044000000095100800000002a071000000003812200000008201440000000c5038800000020260900000003150c200
  | 7 => 0xa010a40000001094308000000192051000000040481200000008088240000000c9048800000019001100000004048520000000a299040000001090388000000102031000000010406200000000b1004000000101048800000010a0310000000214842000000084a08400000010132480000000824010000000320c4200000006480c400000010c2048000000218209000000030402200000008610a40000000c9200800000010207100000001040e2000000064a1840000000850388000000102821000000010504200
  | 8 => 0x8008000000000c11000000000192200000000020440000000002008000000000c41000000000024200000000041440000000004008000000001081000000000108200000000010440000000004288000000000c0100000000020820000000004304000000000628800000000101100000000021a20000000003204000000000030800000000109100000000001c2000000109018800000010205100000001040a200000004082440000000410488000000212401000000031402200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa04018080200
  | 5, 0 => 0xf88410200f8783a140e06c34190c05c2c150a04c2408088401e0e06830160a048200e06
  | 5, 1 => 0x198c84c310c8343e1f0585818300a0a05e2e168b0562a148a01027038984a240c88c2c22
  | 5, 2 => 0x120c084410a9007e3e1e8f0323b11858740d098e4160c090e010110d8dc64361a8706815
  | 5, 3 => 0x250504c49240206e472305038110701c1a25060e08a241d050161f2206c6e07218a84a29
  | 5, 4 => 0x415c3e320a8642c1f0682c18562a8a8a8532914452500e0a02226279389a4c1d0649616
  | 5, 5 => 0x1a321283048130f96c242608968b2581d0dc54292786c504d
  | 6, 0 => 0x391c4665e38180de60371b4d86b301a8c0693419ccc6032990c06331184c0602f978ba5c
  | 6, 1 => 0x4120500603f980fc7d3e1ecf4683c9a4ca653c1dcd276341a06633349d4ca60199d0e669
  | 6, 2 => 0x34a01246048a40cc3347a391a8c45a29128843a18ee3319a150869199750669301a0d265
  | 6, 3 => 0x4f9ecc09e4e9bccc334e1e0c09b4d0cd32983ea5c66963a18ce6954a1c8c08c2e9a52660
  | 6, 4 => 0x32a3cc08e55aa866a93d98150a7430ccc260302994a33341c548a332a894260492094060
  | 6, 5 => 0x340cd6860301ed6665421a4c0b2402c4c08c58180ba0857ab86693568ccfc60342495860
  | 6, 6 => 0x301a0b8655e1a576ba19ae4d0684f9953c654eae16eb6352d4e89b4f9d92e334c1a4fa33
  | 6, 7 => 0x33980c0c4349a5806d61b08be603ea1182a14f9714c655282116c0342fd48be512f46680
  | 6, 8 => 0x5e1a9026830180c07119ad4d0c9439ed66c830194dc7d3b9a55c6063b191e082e31466ac
  | 6, 9 => 0x699951ad2689a0d085329eda0cf5ea5cc080671fcc07e4a9a4f8696698198cb343019465
  | 6, 10 => 0x64a910ec8300ccee6234994c03319b5188084ba01366d618cd4a7d420cd3c5d349fcd269
  | 6, 11 => 0x30368ead94bb39529504021b0a534280f065662e0666c301d0c0d76b1cd66726a9f4d272
  | 6, 12 => 0x4f9f51e8e349a0d0dc3299502db300cc66332f1a13cb332b4c66bd46a2cd6693b1a9047b
  | 6, 13 => 0x36b8930683619466873017866e14522410e02eb7cd2604bb792660438cd0c6242a0924dd
  | 6, 14 => 0x52a90de6830288c0a932b9866d23b9d8c07572a58109f72279a49d34b8c6633621dd3660
  | 6, 15 => 0x308cdd269429ad589f343a0ca6964b013a68739f4ca9234b38c6a034204ca9569a98c060
  | 6, 16 => 0x779e1dc6035980fc60769a0d27b59994666946ab11489762751add548cd9880571a5d6ea
  | 6, 17 => 0x7aae16e6837bd16c975e8cd00f3791806633301896a693e9a1e2974b0cde05d71020d460
  | 6, 18 => 0x73bf116607db0188f0342f8cafa4d9d8dac37cae0c0925e18176a07c1a5ee657b1a4bebe
  | 6, 19 => 0x373fcd6c4301c0d269300cc667e7f1a592da5219d0ec87e9a4667732981525f30184c05c
  | 6, 20 => 0x46a1970b7349a114b63dbc4ca974bbcd30cc19a54d208819c6047d30404666080180c069
  | 6, 21 => 0x45a4d6ab5603c1f0685f0ce0c602e994ff055e1f176ce82278deb33027da660
  | 7, 0 => 0x8a44e250c5ac44c1108743c666087434bc698642616338541cd26019c24c06919c20c107
  | 7, 1 => 0x2f45c6660848cc666088c24c1153041e1917349a56a695aad4d31587438c10f839a62d15
  | 7, 2 => 0x8cc1cc1173498212608bc60c1125a8ccd30f87c322c335ac1e1d1587c30bc698a426190f
  | 7, 3 => 0x8d43a1d1b19c54bd183043e1e60349a56b0e8a97a2f0a84c5cbd078b9a4c05e871823507
  | 7, 4 => 0x8641e1309198ce1908304322a5e83980d2338ac561c6034980c1098e0cc666034c3c6660
  | 7, 5 => 0x8b8cd6b078ac52271c86c32211734ad4d30919c32190e199821b1a34c56230b5ac38670a
  | 7, 6 => 0x3045866b589ad60f0734c24c11a86438bc5e83c30c06987c3e17095ac5e3b17878ccc05e
  | 7, 7 => 0x88980663383c562b152f43c66608ac4e3b0e8ec38c11787c44d260872d63717894663869
  | 7, 8 => 0x8c2d6245e8ac386633864322d098742a2b0c84978663330426123319ad61f0983c44c11c
  | 7, 9 => 0x8ac321b1c5aad6125e3045e2e6084c56386988ad61d0c19c662f0a8bc1e2a69301806660
  | 7, 10 => 0x8bc20c1198bc30bc33838ce31128443c66693045cd233300ce0f0c87c32370830428bc5e
  | 7, 11 => 0x8ec3a2b1487c4e210f34c5e36603043a1a692f1a4d31b300cc670b5aad4bd098841e3460
  | 7, 12 => 0x438d3182f454670734c3c6669
  | 8, 0 => 0x1a4d269349a4d269349a4d269349a4d269
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 219 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 219 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 869 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 864 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 869 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 471 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 471 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 34 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 34 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (15589924837933091338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126460__k10_aux

theorem PEqualNP.Outside.V_meta_126460__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15589924837933091338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15589924837933091338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126460__k10_aux.upper, PEqualNP.Outside.V_meta_126460__k10_aux.lower⟩
