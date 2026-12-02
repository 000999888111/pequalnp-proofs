import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126180__k10_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f3333
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1f1f13131f1f13131f1f13131f1f13131f1f13131f1f13131f1f13131f1f1313
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xd3d3d3d313131313d3d3d3d313131313d3d3d3d313131313d3d3d3d313131313
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3f3ff3f33f3f33333f3ff3f33f3f33333f3ff3f33f3f33333f3ff3f33f3f3333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf3f03330f3f03330f3f03330f3f03330f3f03330f3f03330f3f03330f3f0333
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc3f3c3f303330333c3f3c3f303330333c3f3c3f303330333c3f3c3f303330333
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf1f03130f1f03130f1f03130f1f03130f1f03130f1f03130f1f03130f1f0313
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc3d3c3d303130313c3d3c3d303130313c3d3c3d303130313c3d3c3d303130313
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1f1fd3d31f1f13131f1fd3d31f1f13131f1fd3d31f1f13131f1fd3d31f1f1313
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf3fc3f30f3f03330f3fc3f30f3f03330f3fc3f30f3f03330f3fc3f30f3f0333
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf1fc3d30f1f03130f1fc3d30f1f03130f1fc3d30f1f03130f1fc3d30f1f0313
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (2, 18), (6, 4), (22, 18), (22, 20)]
def r1sG : List Nat := [2, 2, 6, 22, 22]
def r2sG : List Nat := [0, 18, 4, 18, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x639f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (5, 1), (2, 18), (3, 19), (5, 4), (6, 4), (21, 17), (22, 18), (23, 19), (21, 20), (22, 20)]
def r1sG : List Nat := [2, 3, 5, 2, 3, 5, 6, 21, 22, 23, 21, 22]
def r2sG : List Nat := [0, 1, 1, 18, 19, 4, 4, 17, 18, 19, 20, 20]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd24543f7
  | 4, 0 => 0xa7c90e05a628c35d947df1398a1670c0435130c235f802e9
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000faa00aa0000fff000f0ee00eeff0000e000e0cc00cc
  | 0, 1 => 0x330033ff00f0cc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x246a49406440864206744065424304
  | 5, 0, 0 => 0x24064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1b6b607ffe4ffff80fe4b5b
  | 0, 1 => 0x4a4fe4b00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39f296067c6039ef98000318
  | 0, 1 => 0xce7ff8318
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f587f6a35c5adfae01
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (5, 1), (5, 4), (6, 4), (6, 38), (7, 39), (34, 32), (35, 33), (37, 33), (34, 38), (35, 39), (37, 36), (37, 39)]
def r1sG : List Nat := [2, 3, 5, 5, 6, 6, 7, 34, 35, 37, 34, 35, 37, 37]
def r2sG : List Nat := [0, 1, 1, 4, 4, 38, 39, 32, 33, 33, 38, 39, 36, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3c88714f1b0ef470
  | 4, 0 => 0xbac9b47cb6f5a4a5b2f4a1b5a71197399b5b931976e5fe7b4c934d074bb5933c3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0aa000000aa00000000ffff00000000e0000000e0f000000000cc000000cca0000000a0
  | 0, 1 => 0xf0000000f33000000335500000055ee000000eecc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43132103
  | 4, 0, 0 => 0x72164416c447104476b4471a447164479147186471654
  | 5, 0, 0 => 0x47164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc9f3b4e01fff80c9f320037cf24c
  | 0, 1 => 0xd83c8304b1fffcd80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1e2b46007ffe0b183c60b182840
  | 0, 1 => 0x3874e7d4b9bd9ac60
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (2, 18), (6, 4), (6, 38), (22, 18), (22, 20), (34, 32), (34, 38), (34, 50), (54, 38), (54, 50), (54, 52)]
def r1sG : List Nat := [2, 2, 6, 6, 22, 22, 34, 34, 34, 54, 54, 54]
def r2sG : List Nat := [0, 18, 4, 38, 18, 20, 32, 38, 50, 38, 50, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 13
  | 4 => 70
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfacecd89e15ab1bbd915c251d76872c0981351e896ad2ef8952377688916e7154560e6f42af8c4862999de4a1921f4a5159e8c3b
  | 4, 0 => 0xe5cc79c8ded8652bde134d33dbe56324d53b8531d27dd8cdd19745bbc9e3a111c3bbf3bebd9da288bd9bbd5cb52fa6edb48ed837b48bc33caed72e57ace2c8b7aa26c36ba4c63fa0a3d5e392a0ba4f2196ad2ef895d3ea548ddb47cf8cc7052f8ac6d6b38957e2dc813190c9804afdb77d22532a741388d972ae942070300df8699b9118661374c7633f7b386182df8b60fb71765d04aa765a48b5da59976d4f58da7b67580e1842516f361040b6416b3fcfae593d61d528378c4db8359d7af431c084d23099d3e62bcb378429a7630828c0cff62107902d1f8ba60d1d2b5b901c86f6fc15e9732b159a02200bd5797009f8b1ca05db203b055195bd026300be
  | 4, 1 => 0xfd7caa52fac611f5f5222b96ed5e1815e9d5afa4e64005b4
  | 5, 0 => 0xff2f4bbff5222b96e8206d5cde134d33d27dd8cdd19745bbcf0cd7f9b2cf278fa56c3aed9f7c71e19f2d00d69ac8fd7986e9c2f85d3dccc23eaa60193870716c359d7af4165a03e50ee9ea8c0b24ce3b0784a33b05db203b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa002200aa002300010001000102000200020000055000000550000a000a00080000140014001400002200220022002244000000440000
  | 0, 1 => 0xaa000000ab40010001400000000220000002205000500050055aa000000aa00a1400140014001408800880088008d5005500000000
  | 0, 2 => 0xa800a800a800a954011001540112a802a8022000050005000000000a0008000a0008140014001000102a8028002a800050000000500000
  | 0, 3 => 0xa200a200a200a354015400140016a802a80088008800000005000502a002a002a002a14001400140016a80000022000055005500550000
  | 0, 4 => 0xaa000000015000000150000220022002200004000400000000088008800000000100010001000108802a8008802a80000000550055
  | 0, 5 => 0x154015401400142a802a8022002200000000440044aa00a000aa00a000000000000156a8022002a800055005500500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1140130813cc4381320634c3040310204c404c32ca04c4089320718c4045310304c20403
  | 4, 0, 0 => 0x294040410a05c420405b4604046420118f411405a4219281460a04f444428142045c6421610645442814114046420a04042044c142044814
  | 4, 0, 1 => 0x20408141011a04207289410a509420a04d4201006411440142813e042047c9478405a460a040460405a420168f4216280474428142042894
  | 4, 0, 2 => 0x2047c141011a4420425a410a081400408131018c642810204204189454a04042818cf4604289420a24f41016a0420101a4204062420a0614
  | 4, 0, 3 => 0x22b401410a06a42040464a442814a042814604281420a04f42813e74226281410a26042818c04604081420a0094207281410a06541018da4
  | 4, 0, 4 => 0x29404f410a06c420405a410a8c9478428147442894
  | 5, 0, 0 => 0x204281014010a501460810a0548117281521610a054810a04f500810a052e20428150042818d0810a401500810a250810a0495004281812d204281522b10a054020a0404
  | 5, 0, 1 => 0x204281694020405a42042811940204046401810a050020a04f4
  | 6, 0, 0 => 0x2042814
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe30e3ce30e30e30e30fffe30
  | 0, 1 => 0x1cfe301cf1cfe3ce3c000fc0
  | 0, 2 => 0xffffffff0e00e3ce3ce30e30
  | 0, 3 => 0xe3cfc3fc003c1c31c3e30ff0
  | 0, 4 => 0x1c0e30ff0e00fc01c31cf03f
  | 0, 5 => 0xffcfff03fe3c00fff0ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd77288288d32a88aa879a512
  | 0, 1 => 0x2cdaa8288557d36aac865fc8
  | 0, 2 => 0xfbefbafdaa88aa8a88fba820
  | 0, 3 => 0xaedfdbfed024d77553d12ffa
  | 0, 4 => 0x2c8d3279a288788512aed037
  | 0, 5 => 0xfecfda012fbe005fbafe8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 15
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe228e26bdef490b1db6e22deb2cf278f9317425986e9c2f87fec2af27f361e4e7f16113077ab52a24d9cb5653eaa60192d33b64321c0a5700ee9ea8c
  | 5, 0 => 0xe1d84cac9f5e475985bd89af1198c239
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

def isoMv_30 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_46 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_46

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 4, 5)] (by decide +kernel) (by decide +kernel) low_54

def isoMv_62 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (5, 1), (2, 18), (3, 19), (5, 4), (6, 4), (12, 4), (6, 38), (7, 39), (10, 8), (12, 8), (11, 9), (13, 9), (10, 26), (11, 27), (14, 46), (15, 47), (21, 17), (22, 18), (23, 19), (21, 20), (22, 20), (28, 20), (28, 24), (29, 25), (30, 26), (31, 27), (34, 32), (35, 33), (37, 33), (34, 38), (34, 50), (35, 39), (35, 51), (37, 36), (44, 36), (37, 39), (54, 38), (55, 39), (42, 40), (44, 40), (43, 41), (45, 41), (42, 46), (42, 58), (43, 47), (43, 59), (44, 46), (45, 47), (62, 46), (63, 47), (53, 49), (54, 50), (55, 51), (53, 52), (54, 52), (60, 52), (60, 56), (61, 57), (62, 58), (63, 59)]
def r1sG : List Nat := [2, 3, 5, 2, 3, 5, 6, 12, 6, 7, 10, 12, 11, 13, 10, 11, 14, 15, 21, 22, 23, 21, 22, 28, 28, 29, 30, 31, 34, 35, 37, 34, 34, 35, 35, 37, 44, 37, 54, 55, 42, 44, 43, 45, 42, 42, 43, 43, 44, 45, 62, 63, 53, 54, 55, 53, 54, 60, 60, 61, 62, 63]
def r2sG : List Nat := [0, 1, 1, 18, 19, 4, 4, 4, 38, 39, 8, 8, 9, 9, 26, 27, 46, 47, 17, 18, 19, 20, 20, 20, 24, 25, 26, 27, 32, 33, 33, 38, 50, 39, 51, 36, 36, 39, 38, 39, 40, 40, 41, 41, 46, 58, 47, 59, 46, 47, 46, 47, 49, 50, 51, 52, 52, 52, 56, 57, 58, 59]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 1
  | 3 => 25
  | 4 => 164
  | 5 => 463
  | 6 => 520
  | 7 => 190
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe10ba855
  | 3, 0 => 0xfa3b208feeb7a918eb3548e9e9907981e4fb7c2cdb5429e2c9bfef91b18fd54fa992176ca6756c599e2c117797fde6768b1ca9797efcac0b7b3b36e46fb7bf6d53eccde548bfd93c43c206be328feba4277582ae1d2bfb2216fdd021098ce0b209366408
  | 4, 0 => 0x5c5da5e55aacbe8a58eab7e057b1f34b55bf407154030f3153c0f4f052e150515178e8a75144706e4fdbeb8b4df0c03e4d87b7614cd7e23c4c56e3af4a924bc8485e2ec346ee1ac84678feb646641dd44594794a426d4e6b40c4072e3fdde5553c28084e3c0e6ae53bec9b583b5e95c039e6acd533bed88430a490d72fae6d902e77587529d1e09a294f8a0a2947f53a2942c1c12667c94c24a5ceaa2105612a1f1c14d61eb777a41e3521141e18682c1b1f491b1aa67da419ea9669199b16d918e7f0f218d042ad1593fd811468a83312a4a0601296d9861100018b0f8c14ae0f89732c0b08d6940835874b06a897d6066894360458026a03f1b029018224ce
  | 4, 1 => 0xbaec8503b923dd34b43e7a3cb2f5b233b2c4f9aeb2152489b03eb120ae87baf5ac96ceadabe6f988ab6e3f04ab6489f8a8926f5ea847dee5a786a926a38de46a9ff0725c9cf681ec9c0331af99d0590297e7da9d969413d6967bd33c963302a1956e066d9560a6f894ebafdd9396efdb9259a4808fd41f1b8f8f31d38f3fdb6c8f2449f68ebd84dc8e7d8d6f8b1c8e978aaf8b2a8aacc0fb88cfd9da872235658450a7a483a0d27f7d0da9707b3cecf079df9b0576fc4802727d2bda71fad54a718a31f9700e0d076a35329466f9b46366775dd36585bcb4653a416c64f334ae642986a261bb4f226145392460e68b475f76d9225f18e2e15edb5de65c8544d6
  | 4, 2 => 0xfff347e9ffce3120fc0d931bfadb84def9946463f64bf59ff60b61d3f08a1ba4eda9f89ded9f9f2ced07bb75eb3548e9e850e237e75bd221e6cdeeb8e4b7bb4ee44d9a17de58d7c8ddd7a377dda902a3dd269c6ed7a8f736d6fe23ebd6b1dcf6d4706879d302f8dcd24486c3ce9b4943cde04ed6cb92621dca7783b9c2481c03c1cfecebc101e487c07f8df7bd6a637e
  | 5, 0 => 0x1c6b3d541b6d89651b0787f01a8af9391a3fdbbf19b87e87189ec4b5186863011839c22d182226781800ff161780bb2b1766700d15bce37d15749367154f5e8114efe09b1422abd7137c408e12d2741711f23338115e873a1159aa56111652b9110d9da31105690e1029e5e80fbd7b7f0fa78f580f6fa1910f4361eb0f226ded0f0bb17a0f0128030ef1a26a0e41895e0d650d250d5f97140ca487d20ca3b5de0bd461e20bb8667b0b42be500b0be0500b0053cc0a07f9d7093856a40911acbd087b0a6208710e6007f8938707edc3a3062d14a6062a74f6051e50ee05098e49044a2d5c03fd27a5037adf6f0354975a02f114170211143101c5ba750013e07d
  | 5, 1 => 0x41b9915941b057e14131aaac40c4072e40be3e3240b1e1ca401d5a1a3f5fdbff3eab708f3e78fe293dfa7ada3dbf0de43dbaba703d74b0d23d31084c3cf604e93c392c6d3bcf0b363bc3865d3b4821b8385b533b36af9e0e35914b1035591496352a73c234d602a433dfbcaf332e904e32ac39be32a4780432770363326bcc0a3180e01c3155ab042ff34e572f88ba3a2e31becd2cd104042bf1d99829cdfc7e29cb43cf283a3bd827fc91e52600d63d259c7260256a8d352561bff52469f1cf243c96bc240542c323bc603d2398e97322d7d3b6229073b02266703321ab051f2090660d2089ea30200793a01feadab81eb66c0a1e260c3f1d73bafa1cf1bba7
  | 5, 2 => 0x5e57b7625e3018715d8454555d818e725d7701c05d74804e5c6d37475bed6e655abd2a6c5a9b689a58c5e09e58a927b65774b90856e4671556d3ab2056558ff255b008a555a749e45593677c54b3c2dd546fcc5453fc0f52534b5b3352c3148a527994cd51b65f7a51ae5e1751a562565153e97c50d0ce4b50d06e445085838f50284f5d5024bd0b4fd5ae6a4fc332ca4ef3e8414eaa54c84e7191b14e326cfd4e29563b4dd8c2b64dcd66be4c4b69cc4c35012d4bddb90b4b8c73f84b4504274ac2ad974a544dd948e3603b48c08d5448797c60483690604811113547e3cf52472fdb3a46edba1946a242ca456b1a99443fc0f742c5e70c4201006c41c81ba2
  | 5, 3 => 0x83fd658d836b4d1f83129ad7822557cc817eda52809d8ffa804e81737fd8ea8e7e2834727e0d72e77d3180627d0f5f7c7c9c6b0e7c08eebc7c03e22c7beb450e7bb20d917aa9b8347a6ea4df7910a73978dcc7b875ef554a75b692337599d94b74c78439744f9e6673cd47d6738a2e1872b6381872a9bf0872a0ba3a71e07f9370dc26516fb3c61f6f7cc38b6efadaee6d3cc97f6d3487d06d156ea06c07a5206b9b065d6b6a56f36aa8acf26a7ef10d68cc26ef689bf7686849d05f68380d9a67ec2243670cb3f866c4bf4065fbf92e655560f4653c2bf26435f97763abd0286302cf7962af75e261f5f3c761bff33d613c09076130728c5f6353795eda6d80
  | 5, 4 => 0xa5c3cb31a56056f6a459535ba3d854cea2b55f3ea17520caa16c683ea1081d5d9ee73dc99e6f8be79e6774e79e3b45ed9dd5a43b9d156f1c9ad1584f99eebf8a994bd6d49948ff829930cecf98668662984e45c8983dfc019805752d97d314cb975f56749733198496fe350d96ee656f9674a9bc95b9a3279569a8a79331582d92eed3fb92e006df9161a45f91124df890f6bc82908ff7688fdfacc48f7217f98f419fb38dd608cc8dad57588cef01238caab37e8c81fdb68c7f33878c285cee8beb8c838ba8940c8ad8e4d18aa24c668a6cab158a568e4188f4a7f18860e7e0878b5034872fdeaf86edad4e86e7a339861574068573450b85638a0d853fd1d8
  | 5, 5 => 0xca1ff15dc9867bb9c9042529c8373744c697a63bc5ad4e21c4b7773ac4b0dd16c34be2cdc2d45713c2520083c1e071c9c1b430cac143b459c13f73fabfab86e4bf210bf9bf033df9beeb0191be9e9576be923ba8be319209bdf8cef2bd341965bd2438cfbd14f6e1bcbef78fbc98de16bc609750bc4f9a2cbc21a962b9925ee6b7a5871fb75ada5ab690a71bb67b7d72b553c1ebb4f626c2b4c824bfb3df1704b36be25fb29e986ab239c1a8b1ef7fb8b18bdf93b14742a8b0ea88dcb0c436f4afe0c163afaf7a08ae8ebb98addbc322adb96c14ac221a53abe4beedab5c19a0aa64e1eaa972af4ba9591bb2a951d19aa8d208b8a78002eda75d5caaa707a6ec
  | 5, 6 => 0xf4000b18f2acf1fff235880af14f4843ef7211b8ef25ee7fee1584f5ed3c5280ed07bb75e97a481de92e44ade73e7fbce7297a88e710a2f2e6dd6efae6d3b2f9e6a9b1a6e68a2ddae62d99d5e6200ca3e557abdbe3b46f09e3232ee8e29dffb6e2773ddfe230fc49e1f4e74fe18744a7e0f5dd72e07bbd60e05bc065dfec69b1dfaa1603df7b752fde392865de1ea3f4dd98a1a7dc14763ddbf80af4dbc30604db22439edaa5c01ed97b69c2d8d09677d8307247d7d3c175d642db05d4fd0591d4f1d4fcd4d218add4381d3bd3cefa47d24d9352d124d360d09de9e2cfb2c162cf06ae7dcec419a8ce4c3616cd513bdacb7f6d2dcaeb06a3caaedcc0caae1b51
  | 5, 7 => 0xffce3120ffcbfb55ff1e5bfbfed881aafe8ff905fdd57ae8fb104d81fb0f5589f81e682bf7ddd45ff79bae2bf652cbe2f5e14cb9f4b3c82af43035aa
  | 6, 0 => 0x15ead3ea146dd678146a4426137e1a431372f12613115dd912bf75f812159f3b1212edd911f2333810de240610288a3b0fbc3ec70f8177000f47b66e0f1f3e670ef2d1730d9262770d444d860cd408630cd2c6580bb0829c0b7562550b74a59d0b1419d90b0c5a5d0b0a84660ae7c9e50a32a2b609e1b02109bb32c7094d4079092ae0d4090d50b208a6ca080850928707ff873207914ab0070b6e27068d807406468787060da2bd05ff187405c54fb805928f5a052c9e5f05098e4904f2ef5804c386a304948dc60465ecf20462e135036ae5f90366300c02f0f7aa02ef67e5026b36ca01e4402401ba37ed01add9cb013cc8f900f0ce87007eb38800149251
  | 6, 1 => 0x359f394035591496350102da347eac4a344b932d33c697f132aa6249315af5bb2f4487b42eae7dc12cb51e9e2b6416d629c4b9f829947d752950e641292d130828d4d032286557322835cf092736849926f4fcfd26b03238266c866b263b7ae226057a58256b5bff24f038c72488cd1423a8da94237d77ab23756ee4231ff49b22e58f6022cb4d0d21bc88db214154ad20a6bdaa20988ae320185a361f90bdff1f4e175d1e9e8b601da84f1d1d0b67b91d08dfee1ceeaed11c85a6d91c2f411c1bba40231b9f4d361b736f301a8c330b1a4ac66f19f58fc019f4990419ecd0ff19532db7188b0b5618729be31841966d178f56091721d10d16e22eb015eae971
  | 6, 2 => 0x4b7565ca4b6eb71a4b3334694b2e94d74b2d2a544a4beeec49e383c149b641de49a91128499c71044934df2e48ec210c47b0d43a475821f2473d8d2545c4616d45911356457461f344f20b6344e3171544de9d77441e71a943a0e3cd439cf8a64376f62342f49f9342ca2c3241f9bbd44177077d404b70b5404969474030cc293f85771b3ec877753eb42bfa3e18b5bc3e12c7723d95f8e93d893c783cf1310f3c50e7d03c3495843becaf2f3be9c10c3b0a8bd73a34dc6539fc194e39df606639af1b853976586e392e1cf8390d0b54382324883800332837cfb53337bcebda377ddc983768731e3710c81936fbbf3336e6415536dd88dd36a875303600ca7c
  | 6, 3 => 0x6877fa8568580983681ddbe967848dec672cccea670e9e7e6702d39666fae659669acfa4668d229965baa7e565b1ef59654da47864e8dfbe64d542056381bd9862b5130262a704046281c4eb6280cd0862273b22621b800f60d53557601e143f5f6479c05f34ce835f16df6a5e8ea5795e69a3685e3446a55e0ca0b25dae85c55d915def5c83831c5ba4dd8f5ba1930d5b33ec8a5b1f3c7d59af2fc25937e8bd58b6d9a15883ec0b57617b26575be67c574d6c7457258dfa569fcd1a566b57df5646187256423ee0559f2d5c54c6494b5443f2bb542533df53b79f14534e971c51daa47e51a820f650e906c74eb232304d879c684ca66efb4c7630174c353949
  | 6, 4 => 0x85893b74857bb0c284fc105f841d7e7f83f10dff839cad99836b4d1f834fa1b78335432c833088ac831a903482e41c9182ae6abb82a1d0bf82771924823e560d818c6686815a7dfc80de653180ab32448095214780656147804ccd2a804368db7f41e4057dd7e6017cedbf847c839e4d7c666b1c7ba061757b9318147ad62e367a705b1e7a2baed6799949067835d2f678249e1f77b1697a7786c47376e41f8576409e7375e392a375a78b3675300ff774adaa8d73f5012373de60047394cc8b735c09747313cdfe7288f90f72214a3d71f8a71c7128844370780bc86f66c22e6f3ec59c6d5274cc6ba2e3c56b4d2e076a0a8026692a38ba689eda76689731cc
  | 6, 5 => 0xa2441eb6a1f9d73fa1de28c2a09c8554a059fd58a03d920f9f9282549f82cc3f9f67cab99eeb47399ed83a349e70cfc79e26dade9b5240979b03415b9a8d244599428cac99179fc898d0a79998c092df98c01ef498b1ba3c98294c1f97e3c06d979436cb95a5611e956a5a7b9569a8a794e370fd94777608938ec8f2934c35989309a0c39291bd3192822b7992481e8091a9f3b0919d96c19176913490f21ce390857e2090651db38fa87b588f7fc9e48f308dbe8ef463db8e81f9d58e6578788e1fa6ba8dbdff0f8db69eb28d7584e38d3448228c5773c389f2d53c88fcfe5587ca9a1787b9eaef879169e886f13d85868394a98625f8e4861aea4f86013e19
  | 6, 6 => 0xcdfcef1cccd172f8ccb6957bcc334abecaaedcc0ca803becca0eb196c963d809c951cb5cc88fb477c866c856c842aec0c7e471c6c754f571c72a1d05c67c4c0dc4596798c31e08c5c23d5120c147a1c2bf6d9362bf55d49cbf54dca4bee75f3bbe82db32bcea61a0bc326ffebab7881fba26d3d4b96ac102b875bcc5b8738e65b8459233b6ed7bdab5f8a341b594cf5eb502ff91b40c3434b36b759ab35e5673b35e521fb25b0c10adf48cdfadbfcf38adb73179ad56c740ab562a0dab193a14aaadd755aa5dbcceaa396b70aa2b80c5a93605c1a779e463a768b603a6e386d1a6768364a5cccbc2a53b648da4c1447ba4a14780a358b39da32ab2c5a2642b0f
  | 6, 7 => 0xf96ffaddf6b15325f6863ab6f333c4dbf2cb8d32f27745e8f26422c5f19b755bf03760b3ee7fa62cee303acbee138399ed58a291ecca8132ec421900ebbcd487eb556a1aeb545fb1e9e1f97be9aeecdde9a74710e92bafd7e8821dd7e6757e77e626366ee55779ebe50de672e449b06be3f261dee3c759dbe3232ee8e2f1e31ae15240b6e1025bb3e0ead649e0b0c46fdf66c5ccde8562daddfe05a2dcadea1cdc8122f7dc7f4948dc468631daa352a1da6d916bd86832f2d59f3171d55324bed54af029d403029ad39e8957d3839377d346af1ed1aa9440d1a51e2fd18ef497d124d360d0ea0eedd019e8fdcf51676bcf15b66bce935fdbce63ae1cce2bf56e
  | 6, 8 => 0xff8da8d3ff2fb899fd453c50fca0da56fc1b1976fb02fc3cfaf52529f99e9bb1
  | 7, 0 => 0x46e757da45d1eda144aae8624488eff643876b204133469f40c9256840abf2373fd89f2f3eb5e2393c0c48d03bcc4b8e3a2919be3a0064ae36ce802a35c89bc9356e0b5e34e84a7e34bd92e333ac494931bd3e1b319de3932ce9fef52c9d909e2ad2a9b42ac299d129cd3e3229381049292e66d9288a2e3426c74c0625db464a237a559e22e30d8e22d42c9422af2a83225227cd21f40ce021ad3bed1d7d6fd81d1de2b21b92f38f1b70b2791ae5543519e4b477197346a917941e37107ac0640ff4ff840f741bf20dfc83ae0de1f81f0d7a66490d7862cc0d31a8270afd53600ad13d3309d69a710934282e08b1d19e0621f9fe04d4576d02e9db24002f4827
  | 7, 1 => 0xa3ac4ce7a0c6aa129f10faf19ee8d9bc9eb318869e6318dc98bbf83698a953c097e4107295d47bb2956a5a7b92a93537924276378ef463db8ec5c3078cac4f718c29f8e18b9a7c8c8ac1d3288682d83b858d28dd83d56e5683b31a7d812fe8bb80aa27db8077f7197efd0f3a7db0481d7b3302f57aad42157a3e2a5c794886ac78c2c5cc719c4e5b6ef35e706ecdfb846e7107e06e6a20686d7b8cdc6bbf6b7e679e3ab86689a5d163d8096f63b2ef38626c61f95ed2ab605cf741575c7fe52f5c6ed33a5b92ecf359af2fc258bcfd2356c7b29454aaa4ce52c780f052652dd5509cfade4c1021324b36c4a04a4a298a49dab08a49c137dd47b0d43a46f3f1d6
  | 7, 2 => 0xfdf4a2a0fdbbdf89fd73a413fc68aba3fbe2eac3fbadfa39f99e9bb1f7d78d15f38a0ecff3044deff2f404dcf0faa5b9ec7b5624ebf59544eb7c0bb4e7baf5ffe72b167be45de151e1edd638e18b0173e0cb2df4dfb8f64bdb27b5cbd7c3a15ed7b87841d65b2656d189d4a1cff609b7cf51e178cecc2098ce00b9e2cd52d7cdcbd6d1cbca5b3b4dc9d81675c972257ac7abb727c6b0bde5c629c73fc5825014c3753fb4c18ac36bc060a091bf488357ba4600f1b7794bf6b5e0fc76b2c52d47b275c1e6b19e29acb110084daf99e6ccadf473f8ad7136f2aabb0592a99d0106a9536d8da837e8f9a768b603a7376a35a51206f1a4aa9c84
  | 8, 0 => 0xf92dd199ee12c54de5f2c308d43a869fc02871debc1d1430b749d50ab03b1c5fa5d0888ea54ac7ae9311a7b36356820c62a89ff75d017f51481af57144efaef63ef2c9303d084ce72f71dd06
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeee000000000000cccc0000ccccffeeffeeffeeffeef0f0f0f0f0f03030ffffffffffff3333f0e0f0e0f0e0f0e0ffff3333ffff3333f0e0f0e0f0e03020
  | 0, 1 => 0xcccccccccccccccccccccccc00000000ffff0000ffff0000cccccccc0c0c0c0cffffffff000000000f1f0f1f0f1f0f1ff0f0f0f000000000f0e0f0e000000000
  | 0, 2 => 0xffffffffffff0000ffffffff333333330000cccc00000000ffeeffeeffee3322f0f0f0f0f0f0f0f0ffeeffee0000000000000000ffffffffffff0000fffff0f0
  | 0, 3 => 0xffeeffeeffee0000cccc0000fcfcf0f0fefe0000fefe0000ffaaffaaffaaffaa3c3c3c3c3c3c3c3cffee0000ffee0000ffccffcc00000000ffff0000fffff0e0
  | 0, 4 => 0xffe0ffe0ffe0ffe00011001100110011f0e0f0e0f0e00000ffeaffeaffeaffea0000333300003333ffcc0000ffcc00003333333333333333fffcfffc00000000
  | 0, 5 => 0xffccffccffcc3300aaaaaaaaaaaaaaaaffffccccffffcccccccc0000cccc0000fcfc0000fcfc0000fffff0f000000000ffffffff0f1f0f1fffffffee00000000
  | 0, 6 => 0xccdd0011ccdd0011ffffeeee00000000eeee0000eeee0000ff00ff00ff00ff00eeeeeeeeeeeeeeeeffee3322ffee3322ffff0000eeee0000ccddccdd00110011
  | 0, 7 => 0xffffcccc0000000000000000eeeeeeee00000000ccccccccc3c3c3c3c3c3c3c3ffff0000cccc0000ffccffccffcc0000cccccccccccc00000000ffff0000ffff
  | 0, 8 => 0xffff00000f0fffffeeeeffff0000ffff0000ffffc0c0ffff0033ffff003300000000f0f0f0f0f0e0f0e0f0e0f0a00f0f0f0f0f0f0f0f0000ffcc0000ffcc
  | 0, 9 => 0xffffffeeffff0000ffeeffee33223322ffffccccffff0000fcfcfcfc00000000ffff0000ffee0000ffffffff00110011fcfcfcfcfcfcfcfcffffffff11111111
  | 0, 10 => 0xfffff0f0ffff0000f0f0f0f0f0f00000fffff0e00000000000000000f0e0f0e0fffff0e0ffff0000000000000000ffffcccc0000ccccc0c000000000ffeeffee
  | 0, 11 => 0xf0f0c0c0f0f00000f0f0f0f030303030c0c0c0c000000000ffff0011ffff00110000ffee0000ffeeffffffff0f0f0f0ffffefffe00000000fffe0000fffe0000
  | 0, 12 => 0xfffff0e0fffff0e0fffff0f0fffff0f0f0c0f0c0f0c0f0c0ffffffff0c0c0c0c000000000000f0f0ffe0ffe000000000ffafffafffafffaffaeafaeafaeafaea
  | 0, 13 => 0xffffffff3f3f3f3fffccffccffccffccfffefffefffefffeffffeeeeffffeeeec0c0c0c0c0c0c0c000000000ffffccccffffffff30303030ffeeffeaffeeffea
  | 0, 14 => 0xf0f1f0f1f0f1f0f1ffff00000f0f00000515051505150515ffffffffffccffcce0e0e0e000000000f3f3f3f3f3f3f3f33030303030303030ffff0000ffffcccc
  | 0, 15 => 0xffff0000ccccffffffeeffffffee0033003300330033cfcfcfcf0f0f0f0fccccc0c0cccc0000fffffffff0f0f0f0ffeaffea00000000f3f3f3f333333333
  | 1, 0 => 0xf0e0f0e0f0e0f0ecfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cffeeffeef0e0f0e0ffaeffaeffaeffaefffffffff0e0f0e0c0c0c0c0c0c00000ffff3030ffff3030
  | 1, 1 => 0x10001000100010fefefefefefefefe3f3f3f3f3f3f3f3fffc0ffc0ffc0ffc0dddd1111dddd1111cfcfcfcf00000000ffefffefffefffefffffffffffff0f0f
  | 1, 2 => 0x150015001500151111111111111111ffaaffaaffafffafffffffffcccccccceaeaeaeaeaeaeaeaffaaffafffaaffafffffffffffeeffeeff00ffccff00ffcc
  | 1, 3 => 0xfffffffffffff0f0f3f3f3f3000000000303030303030303ffffffff03030303ffffffffffffccccf0f0f0f0f0e0f0e0000000000000ccccffeeffeeffeeffaa
  | 1, 4 => 0xffeefaeaffeefaea0f0f0f0f0f0fffff00000f0f0000ffffffffffff00003333000033330000ffffcfcf0000cfcf0000ffff0303ffff0303dddddddd11111111
  | 1, 5 => 0xffffffff00000f0f0000fcfc0000fcfc00000000fcfcfcfc333333333333ffffffeeffeefaeafaeaf0f0f0e0f0f0f0e0ffeeffeeffeaffeaffabffabffabffab
  | 1, 6 => 0xc0c0c0c0ffaaffeeffaaffeeeaeaeaea00000000fcfcfcfcfcfc0000ffff0000ffff3333ffaaffaaffeeffee00000000fffff0f0ffeef0e0ffeef0e0
  | 1, 7 => 0xaaaaafafaaaaafafeeeeeeeeeaeaeaea00300030003000300000000033333333afafafafafafafafffffffccffff0000003f003f003f003fccccc0c0ccccc0c0
  | 1, 8 => 0xf0f0c0c0f0f0c0c0aaaaaaaaeeeeeeeeffccffccf0c0f0c0ffff0f0fffff0f0fff0fff0fff0fff0faaaaaaaaafafafafeeeeeeeeeeee0000fffffcfcfffffcfc
  | 1, 9 => 0xffcfffcfffcfffcfffffffff00330033fffcfffcfffcfffc0f3f0f3f0f3f0f3fe0e0e0e0e0e0e0e0ff0cff0cff0cff0cf0f0f0f0c0c0c0c0eeeeeeeeeeeeaaaa
  | 1, 10 => 0xffffffffc0c0c0c000000f0f00000f0fefefefefefefefefffffc0c0ffffc0c0ffccffc0ffccffc0f0c0f0c000000000ccccccccc0c0c0c0abababababababab
  | 1, 11 => 0xfffffffffcfcfcfc000000000f0f0f0fffff1111ffff11110000eeee0000eeeeaaaaeeeeaaaaeeeeeeeee0e0eeeee0e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1002
  | 3, 0, 0 => 0x902063010208301020730d0c0a301141330112023010211310020f3020e0630d020c30b010a301090230208063020706301050430301023
  | 3, 0, 1 => 0x120206302061130b0102318020f31701023160102301020e30b0a0630206153
  | 4, 0, 0 => 0xb01271340513070640b020f0640b13260640d02250f40b24130640b0d022342209020f40d1c042140301051340d20020f40d1f020f41c130f1e40b1d020f40b0d1c1b41a19020f4
  | 4, 0, 1 => 0x134043340b2d0d0a40b0f2c0a40105130940b32130f40b31020f40d13300f40b2202214012f132e42d0d0902409020f2c40b2b020f42a0d020f40b220f0a4290d020f4280d020f4
  | 4, 0, 2 => 0xb0d1c3c40b3b020f40b0f0a3840d3a020f40d05130c40d0902214101c130f40d020f3941202350f40d090f0a40b010233409020f3840b13370f4360d020f402350f1140b022c214
  | 4, 0, 3 => 0xd020f434170d420f40207350f40b01054141005130f40b01130241a09020f40b020f4040b010d0240b05020643f0d020f40d020f3e40b0d210a40b02213840d020f3d405130e064
  | 4, 0, 4 => 0x10513114480d020f4000b020632d0d02114020f2c1141c0f414740b1a022140b0532134460d020f4451c130f4290d0f0a40b0d420f4011c133940208350f40b1a0f0a40b44020f4
  | 4, 0, 5 => 0x12020f38402070f2c4101c132140d4c020f40d022111402350f0e40b4b020f44a0d020f40d0f0a114020f381140105121340d49020e42d3f0d0240b32132142d0d1202412020f2c4
  | 4, 0, 6 => 0x11c040f41c130f5141a020f1140105130740b27130640b01020f40d020f5040d12022142d0d020844f0d020f402080f2c40b01241340d4e132140d120f0a44d0d020f42d0d02074
  | 4, 0, 7 => 0xb02330640d02082140d020f5440d02072140d080f0a402080f3840d050c414530d020f40d070f0a402070f384101c0f414051306154160d020f4051309064121a020f40d020f524
  | 4, 0, 8 => 0x1601051340d59020f40b58020f40b0541064570d020f40b13020640b01050240b32133340d56020f40105130e41a02080f40b01321340d1c040f42d0d020e4020f0e2c4550d020f4
  | 4, 0, 9 => 0x170d0f0a4160d022141a020f0e4051306114011c042140b5c020f40b0105134000b010230d420f3940b020f5b41701051340d020e2140b01022140d0f0e0a45a0d020f4020f0e384
  | 4, 0, 10 => 0x170d022140b0d0f0a40512130641c130f474
  | 5, 0, 0 => 0xd051f130f50d1c13562150b2260130f5011c130f115000b0d022140b051d130f50d1c135f0f51034130f2e50d1c135e2151c130f5d3850d050f0e415051a19130f5170d02330f516013413335170d0513215160d1c0f415
  | 5, 0, 1 => 0xb660d020f5570d1c132150d05190f4150b13652e065011c1309215640d1c0f415161c132c2150b0d343c2e50d1c130f635170134133350d1913020f50d1c135d215170b0d020f50d2005130f50d2762130f50d61090f415
  | 5, 0, 2 => 0xb1302350f50d1c496b5d50b610f413850b0d05132350b013413335052213090f55a1c130f3850b0d05496b50d1c130f6a5030d1c132150b2d0d27135690d1c130f50b27130f2c50d13070f2650b0d68130f50b670d020f5
  | 5, 0, 3 => 0xb0d1c72715280d05130f5170d13020f50b0d6121415700d1c130f56f0d1c130f50b05350f4155a0d1c132151c130e213850d6e020f0e51c0f0e2c415000b1a020f40b05130f0650b0d6d020f5341333061150b6c0d020f5
  | 5, 0, 4 => 0x5a761c0f4150d05020f115013413392e50d6e19020f50b0522132150b0d130f7550d2713090f5740b0d020f56e132e061552d0d05130950513090f2c50b052b130f5170d050f4150d2713730f56e13092e0652a0d05130f5
  | 5, 0, 5 => 0xb05132c2154a0d130f265030134133350d0512020f50d1c78130f50b27130f385570d1c0f415161c1321385340f2e414750b3105130f50d1c0f5d4154534130f2e50b1c492c6b50d6e0c2e4150d1c560f4150b0d770f265
  | 5, 0, 6 => 0xd1c0e214150b011c214150b0d020f7d50d1c7c0f4150d1c49096b50d1c130f7b5360d05130f55a0d1c0f4151c0f0e413857a0b0d020f50b0d27132150b2d0d023350b02330f2c50d2479130f50513350f1150b1c136b065
  | 5, 0, 7 => 0xb801c132150d05130f3950d130f0e26500101c130f4016e130e2e50d61130f0e50b1c130f7f50d24130f0e51c13090f0650b7e0d020f5051213350f50b01051333534133307065101c130f4350513090f385000d020f114
  | 5, 0, 8 => 0xb13020f2c55a0d050f4150b0d830f4150b3b05130f5000d12020f40d053a130f50b0d49020f50b0d020f2651c2b13090f5820b0d020f50d1c0f0c4150d0902330f50d0513092150b1c496b3850d1c130f8151c130f06155
  | 5, 0, 9 => 0xb0d1c868550b1c13210650b02330f3850d05130f3e50b2d0d054150b0513213850b050f2c415013413093350d05130f3d50b0d020f0a5160d1c214150d0502070f5016e19132e50b6e2e410650b0d84130f50b2d0d13025
  | 5, 0, 10 => 0x2a0d1c13215011c1321115051a13090f50b05130f4050b6e22020f50d1c8a0f4150b010d051351034132e2150d0502080f50b0d89130f53f0d05130f5880d1c130f50d610f411150b0d050f8750b0d270f4150b0d330f0a5
  | 5, 0, 11 => 0xb4405130f50d05130f4350b018c132e50d1309020f5690d1c132150b34138b0f5170d130f265170d61130f5051307350f5170d24130f51c13092c2150b1c2b13215170d1c214150b0d02332150b6e13330650b13350f265
  | 5, 0, 12 => 0xb13020f3850b051a13215910b0d020f5460d05130f50b901333065000d02070f40134040f2e50b0d130f8f50b0d8e020f51c130f2c3d5011c130f0e50b1c492b6b534130f512e50d05090f4150b0d1c498d55a1c0f2c415
  | 5, 0, 13 => 0xb34139306510340f2e4153413330e0650b0d13022150d0513080f50b0d92130f50b1c0f41065000b05130640b050f41385000d02080f40d27130f1150d3413330c52d0d05131150b0d130f0a505130f2c1150b1a02330f5
  | 5, 0, 14 => 0x2d3f0d05135103413330f50d1c13392150b0d95130f50d24130f5d51c1309213851c090f2c4150b1c2b0f415940d1c133952d0d05121350512130f2c516011c130f51c130f2c4350b0d05214152a0d1c0f415480d05130f5
  | 5, 0, 15 => 0xb051a0f4150b011c130f55a0d1c214150b0d130f9750b3b1c132150d1c496b1150b1a13020f51c130f383d50b3413960650d05020f0e517011c130f50d0549130e50b0134334150b0d05770f55a1c0f413850d1c7813215
  | 5, 1, 0 => 0xb0d020f4150b61130f2c50b2d0d241350b4b05130f53f0d1c132150b24130f2c54a0d05130f50b011c137155a0d61130f50b1c2c214151c130f061150d1c13213d50d34040f2e505130f381150d1c130f9950d98130f395
  | 5, 1, 1 => 0xd2713070f51c090f413854d0d05130f52d0d05130750512130f3850513070f2c51c130f384351c2b130f1150b0113652e50b2d0d020f50d02330f1150d054c130f50b2d0d132650d0513211150513350f0e50b130f2c265
  | 5, 1, 2 => 0x9c0d1c130f5170d05020f50d1202330f50b0105130f50d05130f5059b0d1c133950d0512132150b5c130f2650d1c0f394154f0d05130f5000d020f0e40d1c1321435013413331150b0d059a0f5160d1c130f50b0502350f5
  | 5, 1, 3 => 0xd13020f1150d05130f5250b1c21413850d1c0f413d5640d1c130f51c4c130f2c503011c130f51c132c211150d13090f2650b3b1c0f4150d6113090f50d1c9e13215051a130f1150d2413090f50b0d1c6b9d50d1c0921415
  | 5, 1, 4 => 0xb0d6113215011c130e2150b0d24132159f0d1c560f50513070f385000b02350f4940b0d020f50d610f0e415160d05130f50d050f4111505121a130f50b130f263850b61130f3850b24130f3853f0d1c0f415100d1c130f5
  | 5, 1, 5 => 0xb0d24496b5a40d1c130f50d1c135e0f50d49650e2e50d1c130fa350d05120f4150d0513072150d1c0f414350b011c136b50b1ca20f41500170d020f40134042e2150b0d020f2150d1213020f50ba11c130f50d3413a00f5
  | 5, 1, 6 => 0x34130f2e4750b0d05aa0f5161c130f2c51c4c130f3850b0da9130f51c1321381151c0f2c411150b0da8130f50b0da7130f50d1c130fa650b0513330650d1c130fa550b0d890f415880d1c0f4150d0208330f55a761c130f5
  | 5, 1, 7 => 0x4d0d1c132150b2d0d050250b05020f2c50b0d342e1b5170d610f4150d1c4c132150d1c130fad50d27130f0e5030d1c130f52d0d05130e505130f0e2c50d1c130fac50b1a130f26516011c132150b0dab130f5011c13090f5
  | 5, 1, 8 => 0xb0db0130f5af0d1c130f50d1302080f50d34042e2150d05130f5d50b011c132150d1c137c0f50d0513560f50b1c130fae50d1c494c6b57a0d1c560f50b0d0f412650b0d240f41517011c132155a0d1c130f534130f1e2e5
  | 5, 1, 9 => 0x5a0d05130f505130f0e3850b0d83130f50d1c13215251c4c2b130f5161c130f3850d1c130f0c50d0509020f51c0f41381150d1c490e6b50d5905130f50b5805130f50db2130f3d50b016e13335570d05130f50d1c130fb15
  | 5, 1, 10 => 0xd61130f1150d05130e2150b05020f3850b0105132150d24130f1150d2413b50f5160d1c132150d1c4c0f415000b2d0d0240d1c2141115000b020f2c40d1c49560f51c130f0e0650d1cb4130f50bb31c130f5170d27130f5
  | 5, 1, 11 => 0xb801c130f50d12130f2655a0d610f4150d1c130fb750b5c05130f503011c132150b011c0f4150b0d0502215000b01051341c2b130f0e50b05130f5b50bb6130f0650d130f261154d0d1c0f4150b0d050f0a51c130f2c5d5
  | 5, 1, 12 => 0xb0d0f0a40d13020f0e5000b020f3840b761c0f4150b051a020f50b0d98130f51c130e2c2150d1c0f41525160d0513215051a130f0e5170d98130f50b610f2c415170d1c496b5000d09020f45a1c130f2c5
  | 6, 0, 0 => 0x170d0513330f65a0d3413330f63413330f0e3860b34130f2e7f6ba0d6e130f2e6940b0d1c0f4163413090f2e0660b0d130f2eb96000b1c130f0650b0d1c130fb861034130f2e4360d6e132e211169f0b0d1c130f6000b05130f3850d340e2e214160b01342e21416
  | 6, 0, 1 => 0xb0d02330f50b0d1c0f214160d3413090f9660b0d0513020f6000b0d05132150d1c494c130f60b34496b2e3864d0d6e130f2e60d34130f812e634130f2e061560b8034132e2160b3413930f3860b0d1c130fbc60d1c130f6b116001034130f2e50b0d6e130fbb6
  | 6, 0, 2 => 0xd341333c10f60b016e130f2e6170d1c13560f60b0d341393216170b0d05130f60bc00d1c130f6342b13090f2e60d3413330e2160b0d34130fbf6001c13090f2c50b013413332160d340f0c2e4160b0d3413be0f60b0d130f2ebd600170d1c0f4150d8c130f0e2e6
  | 6, 0, 3 => 0xb0d3449936b60b0d34862e8560b34132e210660b0d1c13560f60d1c49130f0e60b34130f963860b0d61130fbb62d3f0d1c130f6160d342e21416000b0134133350b660d05130f60d130f0e2e7d60b0d6e330f4160b0dc3130fbb60b0d34130fc2634130933350f6
  | 6, 0, 4 => 0x170d342e214160d19130f2e7d6177a0d1c130f60d6e130f2e5260b0dc3330f4162a0d34132e2160d056e130f0e60134132e21116000b051a130f50dc3130f0e2e60b0dc5130f2e60d348a0f2e4160b0d6d05130f60b6c0d05130f60bc40d1c130f6880d34130f2e6
  | 6, 0, 5 => 0xd1c130f211160b0dca130f2e6690d34132e216000b0d13020f50b0d056e020f60b341333352160b0d1c13c90f6160d6e130f2e60d3413c80f3960d6e0f2e411160b0d1c13c70f63413092c2e216160d3413332160b342b132e216000b1c132c2150d34130fc63d6
  | 6, 0, 6 => 0x6e22130f0e2e60d34330f0e416001c13090f385940b3b1c130f634130f2c2e3d6170d3413332160d341307cb0f60134130f0e2e60b34492b6b2e60d056e19130f6000b0d050f415170d8c130f2e60b0d34492e8d6740b0d05130f65a0b0d1c130f65a340f2c2e416
  | 6, 0, 7 => 0xb0d61130f416005a0d1c0f4150b2d0d05133360b0513330f2c66e1922130f2e6170dc3130f2e60b0dcd650f2e60b340f2e41066000d1c1309215170d1c49130f6000d1c130f395170d130f2e7d60b0d34930f4160d6e13330f1160b0d130f2ecc60dc30f2e41116
  | 6, 0, 8 => 0xb1c1321385000b1c0f2c415000d1c130f3d5940d3413392e6660d1c13090f62d0d6e130e2e6160134130f2e60b0d3413332366e130f0e2c2e60b010d1c132160b0d340f9641634130f2c2e4362a0d340f2e4160b0d2713330f67a0b0d05130f60b0d3449336b6
  | 6, 0, 9 => 0xb0d6e13cb0f6000d05130f1150d3413392e216ce0d130f2e7d60b0d34130fd060b0d05130f7d60b3433350f4160b0dcf130f2e60b3413330f0660b0d24130f6b6ce0d6e130f2e6160b0d1c132160d13650f0e2e63413092e2138634090f2c2e4160b342b0f2e416
  | 6, 0, 10 => 0x170b0d1c132162d0d341309336341309330f2c60d34496b2e1160d6e13560f2e634130f2e383d6170d34330f4160d3413930f1162d0d6e19132e66e19130f2c2e60d8c130f5d2e60d341393b50f6170134130f2e60b7e0d05130f65a340f2e413860d3478132e216
  | 6, 0, 11 => 0xb342c2e21416570d6e130f2e634130f2e061167a0b1c130f2c60d34132e213d6000d0512130f50b0d0549130f60b0d05130f2660d34130f2e9960b660d1c13216000d1c130f4350b0d1c130fd160b0134130f2e65a0d342e214160d051309330f60b3b34132e216
  | 6, 0, 12 => 0x170d13650f2e60b056e22130f60b0d1c130f7160b2d0d8c132e60b8c130f2c2e634130f2e38436342b130f2e116001c130f2c1150d6e1333070f60b0513330f3860d34130f961163f0d34132e2160d1365d20f2e60b0134132e7160b22130f2e7d6000d1c090f415
  | 6, 0, 13 => 0x9c0d34130f2e69b0d3413392e60d340f392e4160b2d0d132e7d60d34132e214360b130f2c2e7d6160d34130f2e62d0d1c130f0e60b0d0513332160b0d61c30f416341333350f1160b0dd3130f2e60d1c130f0e41634090f2e41386000b1c0f413850b3413332c216
  | 6, 0, 14 => 0xb3b340f2e416000b0d130f265170b0d1c0f4160d349e132e216000b0d61130f5341309330f386000b0d24130f56e19130f2e3865a0dc3130f2e60d1c130f0e6b60b0d346b2e9d6662a0d1c130f60b1c49130f2c60d34092e214160bd40d1c130f6000b0d1c21415
  | 6, 0, 15 => 0xb0d0513650f67a0b1c130f3860d340f2e413d60b0d34d50f4160d6e19132e216000d0513070f50d8c13090f2e6640d34130f2e60d3413330f3960b660d1c0f416344c130f2c2e6030134130f2e634132c2e211160b0d1c49136b60b0d058e130f60bc3130f2c2e6
  | 6, 1, 0 => 0xb34330f2c4160d3413330f3d6170d1c130f4169f0d34560f2e60b0d1302330f60d1c4913090f6001c130f381157a0b0d1c132165a0d34330f4160b341335cb0f63f0d340f2e416100d34130f2e60b051a13330f60d341309332160b342e2141386910b0d05130f6
  | 6, 1, 1 => 0x170d1c130f6b60b0dc30fbb4160d34130f2ea360b010d34133360d340f2e414360b0134136b2e6000d1c13211150b34a20f2e4160dc313090f2e60b0d1c130fd660b0d05330f4160ba134130f2e60d3413330f3e60134130e2e2160b2d0d34334160b34133321386
  | 6, 1, 2 => 0xbc40d1c0f4160d34130f2ea660d34130f2ea560bc3130f2e386880d340f2e416660d1c130f1160b0d8c13930f60b0d1c72130f6170d1c130f3965a7634130f2e60d1c130f0e2160b011c130f216004d0d1c130f5a40d34130f2e60b1c49130f3860d34135e0f2e6
  | 6, 1, 3 => 0x160134132e2160b0d1c130f3960b0d6e13930f60d6e190f2e416013413090f2e60d6e13330f0e6000b011c130f50b0d49650f2e60dc30f0e2e4161634130f2c2e60d3413330f436344c130f2e3860b0d1c13860f60b0d1c491321634132e2138116340f2c2e41116
  | 6, 1, 4 => 0x5a0b0d1c0f4160b0d05130f4162d0d3413331160b0dca0f2e4163413330f2c1167a0b0d1c0f4160d344c132e2160d34130f2ead6d70b0d1c130f60b0dc3132e216030d34130f2e60b0d1c130f8560b2d0d13652e60d34130f2eac60d3409330f4160b13650f2c2e6
  | 6, 1, 5 => 0xd34494c6b2e67a0d34560f2e617940d1c130f60b0d6e130f966170d3413c80f60b0d3413d80f60b0d2413930f6000b3413330650b34330f41386000d1c130f5250b2d0d05130f60d0513330f116170134132e2165a0d34130f2e6160d1c130f2164d0d34132e216
  | 6, 1, 6 => 0xd34130f2eb16af0d34130f2e6000d05130f0e50b6e1333350f60d1309650f2e60d1c130f6b5d6170d1c130f2160b0d3413c80f60b0d3433214160b0d05130f6b60b0134132e21600160d1c130f50d34137c0f2e6000d1c0f411150b34130fd90660b34130f2eae6
  | 6, 1, 7 => 0xb1c130f2c4160d344913330e6344c2b130f2e62d3f0d34133361634130f2e3860d34130f0c2e60b0d1c490f416000b0d05020f5340f2e41381160d34490e6b2e6170d6e13330f6170dc30f2e4165a0d1c130f4160b0d6013650f60d051213330f60b1c492b130f6
  | 6, 1, 8 => 0xb2d0d1c136b63413330f381160b0d13652e2160b1c130f2c6b60b0d1c130f2360b0d1c490f6b6160d34132e2160d344c0f2e4160d342e21411160d3449560f2e634130f0e2e0660d34b4130f2e60bb334130f2e60b0d1c13217160b13650f2e3860d34132e21526
  | 6, 1, 9 => 0xb8034130f2e62d0d1c13090f69b170d1c130f60d34130f2eb760d1c13090f41600170d05130f5030134132e2160b0d13330f2660b0d05130f2160b01340f2e416000b0513350f5342b130f0e2e6940b0d05130f6001c130f0e2c54d0d340f2e41634130f2c5d2e6
  | 6, 1, 10 => 0x160d340f2e4160b76340f2e416940b1c130f2c600570d1c130f50b1c130f4138634130e2c2e2160d340f2e415260b3413330fda60dc3130f2e1160d1c13090f6b69b0b0d1c130f6000d1c13560f5170d34496b2e60d1c49130f1165a34130f2c2e600000b0d020f4
  | 6, 1, 11 => 0xb0d1c7213216000b0d610f4150d3413562e2160134130f2e116005a0d1c130f5001c130f0e3855a0dc30f2e4160d34135f0f2e60bdb34130f9660d34135e2e2160b2d0d1c1321634130f5d2e3860b1c130f2c2160b1c130f6b3860b0d650f2e4160b0d1c1321416
  | 6, 1, 12 => 0x30d34132e216690d34130f2e60b0d1c130f9d60b446e130f2e6570d34132e216013413092e216640d340f2e416000d1c130e215000b011c132151634132c2e2160d34130f2e6360d34135d2e2160b2d0d6e133360b6e13330f2c60b0d1c136b2160bc30f2c2e416
  | 6, 1, 13 => 0xd6e1309330f60d13650f2e1160dc3090f2e4160b0d34722e716940b1c130f386700d34130f2e66f0d34130f2e65a0d34132e2160b0d1c130fdc634130e2e21386340f0e2c2e4160d1c13090f216660d1c130f0e60d34496b5d2e65a34130f2e3860d34130f2e6a6
  | 6, 1, 14 => 0xbc30f2e413860b0d1c0f6b4160b34492c6b2e60b010d1c130f60d34560f2e4160b0d1c130f5265a76340f2e416940b0d1c13216000b0d27130f50b2d0d1c0f4160b1c130f21386000b2d0d051350b0d1c130f8d6000b05130f2c500160d1c13215170d1c130f526
  | 6, 1, 15 => 0x340f0e2e413860b34136b2e066000d0513090f5dd0b0d1c130f60b0d6e13332160d3478130f2e60b0dc32e214160b0d1c0f41856570d340f2e416000d1c0f0e415160b0d1c130f61634132e213860b0d1c860f41600170d1c132150d340f5d2e4160b6e13330f386
  | 6, 2, 0 => 0xd347c0f2e4162d0d1c130f1160d1c130f411160d3449096b2e6000b0d1c496b59f170d1c130f60d34130f7b2e65a0d340f2e416
  | 7, 0, 0 => 0xb0d1c0f4157a0b34130f2c2e7000d6e130f0e2e60b660d34132e217000d34130f2e4360b0dc3130f2e4170b0d34130fd12e7000b0d0513330f60b0d6e130f6b2e7170b0d34132e217000b2d0d3413336000b3413330f2c60b0d8c130f6b2e70b2d0d6e130f2e70b0d6e130f2e417160b0d34132e217
  | 7, 0, 1 => 0xd34130f0e6b2e7940b0d6e130f2e7662a0d34130f2e70b3449130f2c2e70bd40d34130f2e7000b0d342e21416007a0b0d1c130f62d0d34130f0e2e70b0d3413330f9670d34130f0e2e417000d341309330f6000b340f2e413860b0d34130f2e717000d6e19130f2e60034130f2c2e116000d34090f2e416
  | 7, 0, 2 => 0xd344913090f2e7000b0d1c49130f60034130f2e381167a0b0d34132e217170b0d3413330f7000b0d130f2e7d6000b0d3413332167a0b34130f2e3870b660d340f2e417000b0d8c130f2e600000d1c130f11500170d6e130f2e60b0d3449136b2e70b0d6e130f2e217170b0d340f2e417000b3413330f386
  | 7, 0, 3 => 0xb0d3449132e2170bc40d340f2e417660d34130f2e1170b0d3472130f2e7170d34130f392e70d34130f0e2e2170b0134130f2e217004d0d34130f2e60b3449130f2e387170d34130f6b2e70b6c0d3413330f7000d34132e211160b0d34130f2ed67000b0dc3130f2e6170d34130f2e4170b660d3413330f7
  | 7, 0, 4 => 0x170d34130f2e2177a0b0d3413330f700160d34130f2e6000d340f2e4111617940d34130f2e7000d34130f2e526160d34130f2e2175a0b0d340f2e4177a0b0d340f2e417d70b0d34130f2e70b0d34130f2e857000b6e22130f2e6000b0d34330f4160b0d34130f392e7000b0134130f2e60b0d3413860f2e7
  | 7, 0, 5 => 0xb0d1c130f4160034130f0e2c2e60b2d0d34136b2e70b0d344913330f70b34130f2c6b2e70b0dcd6e130f2e70b0d34130f2e2370b0d34490f6b2e70b0d34132e217170b34130f2c2e4170b0d34490f2e417000d3413330f1165a0d34130f2e4170b34492b130f2e70d34130f6b5d2e7000b0d13650f2e6
  | 7, 0, 6 => 0xb34130f2c2e2170b34130f6b2e3870b0d34132e21417940b34130f2c2e700570d34130f2e600000d1c130f0e50b34130f2e413870d3413090f6b2e7000b0d1c130f6b69b0b0d34130f2e7000d3413560f2e60d3449130f2e1172d0d3413090f2e7000b2d0d1c130f69b170d34130f2e70d3413090f2e417
  | 7, 0, 7 => 0x940b34130f2e3870b0d34130f2edc70000170d1c130f50d3413090f2e217660d34130f0e2e7000b0d1c130f21600940b0d1c130f6740b0d6e130f2e70b0d34130f2e9d7000d34130e2e216000b0134132e2160b0d34136b2e2170b0d3472132e217005a0d34130f2e60034130f0e2e3860b2d0d34132e217
  | 7, 0, 8 => 0xb0d340f2e41857000d340f0e2e416160b0d34130f2e70b0d34860f2e41700170d34132e2160b0d340f6b2e4170b010d34130f2e70b0d34130f2e527940b0d34132e2170b2d0d340f2e4170b34130f2e213870b0d34130f2e8d700160d34132e216170d34130f2e527000b0d6e13330f6000b0dc30f2e416
  | 7, 0, 9 => 0x170d340f2e4160b0d340f2e214170d34494c130f2e70b0d341333cb0f70b0d34130f2ebc70d34130f6b2e117940b0d340f2e417000b34130f2e0660b0d34130fb82e79f0b0d34130f2e72d0d34130f2e1170d34130f2e41117000b0d34496b2e69f170d34130f2e700000b0d05130f5dd0b0d34130f2e7
  | 7, 0, 10 => 0x940b3b34130f2e75a0b0d34130f2e70d34130f2e211170b0d3413c90f2e70b0d3413c70f2e700000d1c13090f5000b34132c2e216177a0d34130f2e70bc40d34130f2e70b0d3413560f2e70d3449130f0e2e72d3f0d34130f2e7170d3413560f2e70bc00d34130f2e7003413090f2c2e600000b1c130f2c5
  | 7, 0, 11 => 0xb34132e21386000b340f2c2e416000d34130f2e3d6660d3413090f2e7000b660d1c130f60b010d34132e217005a0d340f2e41600170b0d1c130f6000d3413092e21600000b0d1c13215170d3449130f2e7000d34130f392e6003413090f2e38600000b1c130f385
  | 8, 0, 0 => 0xb0d340f2e4160b660d34130f2e7170b0d34130f2e7000b0d34132e216000b34130f2e386000d3413090f2e600000b0d1c130f5000b34130f2c2e600170d34130f2e60b0d34130f2e217940b0d34130f2e7000d34130f0e2e60b0d34130f6b2e70b2d0d34130f2e70b0d34130f2e417000b0d6e130f2e6
  | 8, 0, 1 => 0xb0d3449130f2e7000d34130f2e1167a0b0d34130f2e7
  | 9, 0, 0 => 0xb0d34130f2e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7fbf7bfc0000000000f507b003d75bfffffffffffffffffff0af84ffc28a4fffffffffff0a293fff0af84fff2be4fffc2be13ff0a293fff0af84ffc28a4
  | 0, 1 => 0xc5b3d71ef16f5d6f16cf5c7b0000000fff003003ff0000316cf5c7b000d41bffffffffc0000000000f507b000d41bfffc2be100000003fff0af840000000
  | 0, 2 => 0xfffffffffff00003ffffffff3a428a40003d41ec0000003ffffffffffc28a4fffc2be13ffcaf93ffffffff0000000000000003fffffffffc00c00fff2be4
  | 0, 3 => 0xfffffffffff0000316c00c00fff2be4fff003003ff00003edfffbe6fb7feb63a4ffcffce93f2ffffc00c00ffc0000fdbfff5ec0000003ffc00c00fff2be4
  | 0, 4 => 0xffffffe13fffff90000000000000000fffc2be13ff00003ffffffe6ffffff6000c28e10000a293f6c00c00fd800003a4c28e10e90a293ffffffff0000000
  | 0, 5 => 0xfdbfff5eff60a2028daccae6a36b236fff3d71effff5d6f16c00c00c580000fff003003ff00003fff0af840000000ffffffffc003506fffffffff0000000
  | 0, 6 => 0xc5b0030031600003ffefdeff0000000e7f0030039f00003e0fff100f83fc80e7fbf7bff9ffddfffff0af84ffc28a4fff0030039f0000316cf5c7b0000000
  | 0, 7 => 0xfff3d71ec000000000000000e7ff77f00000000316f5d6f16c00c00c5b0340fff0030031600003f6fffd7bfd80000c5b3d71ef1600000003ff3ff003ffff
  | 0, 8 => 0xffcffc003506fffefdeffffc0000fff003003ffc0d03ffc00e84ffc0024000000003ffcaf93fff0af84fff2aa40003d41ec003506c003ff17b003ffdb
  | 0, 9 => 0xfffffffffff00003ffffffff3a428a4fff3d71efff00003ffffffff0000000fff003003ff00003ffffffff0000000ffffffffffffffffffffffff1800880
  | 0, 10 => 0xfffc2be13ff00003fff0af84ffc0000fffc2be10000000000000000fff2be4fffc2be13ff0000000000000003ffffc5b00300316c0d0000000000fffffff
  | 0, 11 => 0xfff003003ff00003fff0af843a428a4c5b0030000000003ffc00c00ffc0000000ffcffc00fffffffffffff000d41bffffffffc0000003ffc00c00ffc0000
  | 0, 12 => 0xfffc2be13ffcaf93fff0af84fff2be4fdbc2b403f6caf03ffffffff000d41b00000000000caf93ffffff840000000fb7ffefffedffafffffcefe6fffbbf6
  | 0, 13 => 0xffffffffce93f2fff6fffd7bfdbffdbffffffffffffffffffefdeffffff77fc5b00300316c0d0000000000fffd75bffffffffce90a293ffffffe6ffffff6
  | 0, 14 => 0xfffc2be13ffcaf93ffc00c0000000000000c40640011027fffffffffdbffdbe7f823a100000003fff0af84fff2be43a4c28e10e90a293ffc00c00fffd75b
  | 0, 15 => 0xffcffc00f5d6ffffffffffffffff024000a10090009316cf5c7b000d41bc5b0030031600003fffffffffff2be4fffffff980000003fff0af843a428a4
  | 1, 0 => 0x3d41ec003506f16cf5c7bc5bd75b0003d41ec003506ffffffffffff2be4fb7ffefffedffafffffffffffff2be4c5b0030031600003fff0af84ffc28a4
  | 1, 1 => 0x3fffffffffffffff3a4ffcffce93f2fff6fffd00fdbffc0ddb40b403760220316cf5c7b0000000ffffffffffffffffffffffffffcd41b
  | 1, 2 => 0x640000024601021001800880fb7ffef9bedffaffffffffffc5bd75be7fb33b9b9fecddbedfffbfffb7febfffffffffffffffffe0fff17bf83ffdb
  | 1, 3 => 0xfffffffffffcaf93fff0af8400000000000000000000003ffffffff0000000ffffffffffff5d6ffff0af84fff2be400000000000f5d6fffffffffffffeb6
  | 1, 4 => 0xffff3bf9bffeefd8000f507b003ffff0003d41ec00fffffffffffff00028a4000c28e1000fffff16c00c00c580000fff003003ff0000376df7d7b1800880
  | 1, 5 => 0xffffffffc003506c003ff3ff003ffff000000003ffffffce930a3843a7fffffffffffffffeefdbfff0af84fff2be4ffffffffffffffdbedfffbe6fb7feb6
  | 1, 6 => 0x316c0d03edfffbfffb7ffffe7fb33b980000003ffffffffffc0000fff003003ff0a293edfffbe6fffffff000000003ffcaf93fff0af84fff2be4
  | 1, 7 => 0xa36bf6bfe8dbd8ff9fefdeffe7fb376024000a100900090000000003a428a4a36bf6bfe8dbd8fffffffd7bffc0000024000bfc09000ff16c00c00c5b0340
  | 1, 8 => 0xfff003003ffc0d028daccae6e7ff77ffdbfff5eff6caf03ffcf5c7bffcd41bf83ffc5efe0ff26e8daccae6a36f63fe7fbf7bff9f00003fffffffffffffff
  | 1, 9 => 0xfdbfff5eff6fff6fffffffff0240024fffffffffffffffc090f52ff024d43fe7f823a139fc8d93e0fff17bf83fc9bfffc2be1316c0d039fefdeffe7eb236
  | 1, 10 => 0xfffffffff16c0d00000f507b000d41be7fbf7bff9ffddffffc00c00fff0340fdbfff403f6fff03f6f0ad000000000c5b3d71ef16c0d028daccae6a36b236
  | 1, 11 => 0xfffffffffffffffc00000000000d41bfff40b403ff02200002fd2ff003f77fa36bf6bfe8dfddff9fe08e84e7f2364
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1fff39f800c0c0000f50e280030300f1ffff9fbc7ffc7838f50fa80e303e0fffffffffffffffc00f50e280030300ffc2bc75fff3f3fc00f50e280030300
  | 0, 1 => 0xc1bfc39e306f0c6306ff0e780030300ffc280143ff3006306ff0e78c1bc318ffffffffc00c0c03ff0af1d7ffcfcff0e3d43ea000c0c0000f50e280030300
  | 0, 2 => 0xffffffffffff0c63ffffffff3e73fe7003d438a000c0c03c7fffe7ef1fff1e0e3d43ea038c0f83c7fffe7e0030300000000003ff3f3ffff0a0050ffcc0f8
  | 0, 3 => 0xf1ffff9fbc7f0c63060a0050cf8c0f8efc280143bf30063c5fffa66f17fe16cf82807433e303e3c70a0050f1cc018f1bfff9e000c0c03ff0a0050ffcc018
  | 0, 4 => 0xf03fff8a3c0ffc00380001810e000e1003d438a000c0c03c5fffe6ef17ff1600003c61c000f39fc60a0050f18c0183e403c61cf90f39ffefffff80030300
  | 0, 5 => 0xf1bfff9e3c6ffc6285acca66a16b216ffffc39e3fff0c63060a0050c18c018cf82801433e30063ffff0ff80030300fffffffffffffffffffffe7e0030300
  | 0, 6 => 0xcf82807473e303e7ffffce7e0030300e1c2801438730063c0fff000f03fc00e1fff39fb87fcc7bc70af056f1cfc1effc28014387300633eff0ff90e303e1
  | 0, 7 => 0xffffc39e000c0c0000000000e1cf01e0000000030630060c1f5fe2f3073f07ffc2801430630063c6fffe78f1bc318c1bfc39e306f0c6000f5ffaf0033fe7
  | 0, 8 => 0x3d7febc00cfc1fffffce7efffc318ffc280143ff30063ff0a01d7ffcc0ff000000000380038000f50e280030300f1c2bc15fc73f07c00f5fe280033f00
  | 0, 9 => 0xffffff9fbfff0c63c7fffe7e3073f06ffffc39e3fff0c633eff0ff80030300ffc280143c730063ffffffff0e303e1cfbfc3fe33ef0fe3ffffffff1e30fe1
  | 0, 10 => 0xffffc3fe3fff0c6038f50fa80e30300ffffc39e000c0c00000000000000000ffffc39e3fff0c60000000000003ce7c18280143063006000000000f1cfc1e
  | 0, 11 => 0xe3d438a038c0c0038f50fa80e303e0003d438a000c0c03ff0a01d1ffcc0f9003d7f8b800cfc1bfffffffff1fff1fffffffff800c0c03ff0a0050ffcc018
  | 0, 12 => 0xffffc39e3fff0c63ffff0ff8fffc3f8003d438a000c0c03ffffffffc1bc3180000000000000383c0fffe280030300f1fffe9dfc7ff87e85fdce6ea17b316
  | 0, 13 => 0xffffffffffffffffc6fffe78f1bff18ffffffffbffffffbffffce7effff31e003d438a000c0c0000000000ffcc018ffffffffc38c0f83c7fffe7ef1fff1e
  | 0, 14 => 0xe3d43ea438c0f87ff0a0050f1cc0185e808c6457a133a7fffffffff1bff18003d438a000c0c00f9f5ffaf3e73fe70e00006003800383ff0a0050ffcc018
  | 0, 15 => 0x3d7febc00c0c03fffffe7efffff1e0e400061c390039fc7fffe7ff1fff1fc1bfc39e306f0c63ffffffff0e303e0f17fff9b800c0c00f9f5ffaf3e73fe7
  | 1, 0 => 0xf1c2bc15bc73f07bc7fffe7ff1fff1fc182801430630063c7fffe7e0030300f1fffe9dbc7ff87bffffffff0030300003d438a000c0c03ff0a01d0ffcc0f8
  | 1, 1 => 0xe00006003800383bfffcffeefff3feffc2bc75fff3f3ffc0fffe28f03ff00df828c7477e333e7c7fffe7f0030300f1ffff9ffc7ffc7ffffffffffffff1f
  | 1, 2 => 0xe80006443a003a4780031811e00ce1f17ffe99bc7ff87fffffffffc1bc318a17f739ba85ecc5bc5fffa67f17fe17fffffffffc7ffc7bc0fffe28f03ff00
  | 1, 3 => 0xffffffffffff0fe0f9f5ffaf003030030403c01cc10f01fffffffff3073f07ffffffffffff0c6038f50fa800303000000000000000003c7fffe7ef1fff1e
  | 1, 4 => 0xf1fff39fbc7fcc7bc70af057f1cfcff00003c01c000f39fffffffff0033fe700003c61c000f39fc70a0050f1cc018ffc2bc15fff3f07f7eff3ff91e30fe1
  | 1, 5 => 0xffffffffc00cfc1c00f50fa800303e00000000033e303e0f900f1873e43ce7f1ffff9fa85ecc5838f50e280e30300f1ffff9fbc5ffc5bc5fffa67f17fe17
  | 1, 6 => 0x3c5fffe6ef17ff16a17f739b800c0c033eff0ff8cfbc318ffc280143ff3f3ffc5fffa66f1ffe1e000000003ff303e3c7ff0e78f1fc318
  | 1, 7 => 0xa16b3e99e85af85f87ffce7ea17b3160e00006003800380000000003e43ce7f1ebbe9dfc7bf87ffffffe78fffc3180fc00075c3f003ff06ff0e78c1bc318
  | 1, 8 => 0xe3d438a038c0c0285acca66e1ef21ef1bfff9e000c0c03ff0af057ffcfc1ff1fffc15fc7ff07e85acca66f1efe1fe1fff39fb87f0c63ffff0ff8fffc3f8
  | 1, 9 => 0xf1ffff9ffc7ffc7fffffffff0e703e7ffbffffe3fefffe3ff0af1d7ffcfcff003d438a000c0c03c6fff050f1bfc180e3d43ea000c0c0387ffce7ee1ff31e
  | 1, 10 => 0xffffffffc00c0c000000f0070003c07f1ffff9ffc7ffc7fffff0e78fffc318f1bfff9e3c6ffc6000f50e280030300c1bfc39e000c0c02c5acfa67b16be17
  | 1, 11 => 0xfffffffff3ef0fe000000000f1cfc1fffc28c747ff333e400f5ce2e0033306a17f739ba85ecc5b87ff0e78e1fc318
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 222 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 222 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 222 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 222 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 71
  | 5 => 393
  | 6 => 684
  | 7 => 340
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6a353294
  | 4, 0 => 0xe2773ddfe1f4e74fdf109aa8de6d2571dc3d7122dbc7c0b9dbbb1a92d85539ffd625c9cdd4c410efd07b20c6cae9fc06c8a89a48c381c25ac0e8fbc3b8738e65b5cd688cb239c1a8ac221a53abd9f111a97b459ea5e84d9696fe350d9568be888a42d1128a089384896007bb7fd50342760377ba75cf39b0751b3814728dbf666f455ed26c07a5206b6a56f368f93ced653c2bf2644fe49e63592efc53c3fa9a524d87b34de295f44c1a72f544a01e3f41846aa53eb053483cf604e93b52c817376266c537012ce5362120062c498b2329c93cf029220b7526767f7e26292e221efee7751e0f86c117239fe81346fab01146ee6e0bf896c90a79dbfe062d14a6
  | 4, 1 => 0xff1e5bfbfbbcdb32f8e48f3ef73f02c5f4b3c82ae5055abde3d598d5
  | 5, 0 => 0x21cc63de215c1686214154ad2118d0691f961a471f8f9d7f1ea108541e9d6ae01e884d8f1d7817fb1cbf17051c85a6d91bdb2fb21a8b128b18f612741887619c187c2f4e182763d318067b7c17353134164bda1c151a423c15196d3c14cc00e914ca639c142c7e7713b6086013a84b7e1322d8df131960fa1292a1871265ba111250859c118de1ed1149748410d752011012be480ff4ff840e4b56730dcb09550d9794f80d9141f70d4ed9ab0c9992d30c4c4e8a0a1ae8ad092ae0d40839bc4707ff873207f26f58068c5ff40629084b054a906e04b5d4b803c5b8fc03bd6eb203ad01df026b36ca022eff0201acb94b016255b500f632fa00f0ce870047c6b0
  | 5, 1 => 0x47ee1b16461200a5450a9b8844dd7cf744055cee4356dd3142e80bf342d935ab4271323e417088c63f007dad3ec877753e1ba9b73d75434b3d07f0793c86cbdc3c1983173bca7d00394e24383934d951392e1cf838be6b1538805f2237f39292377cbc18375abb713710b6f336f546fc36920bc7364d9abc351009d734e83c9b34d648d33449746f340426f133914f0c33754ec8333c8bb131f3d84831cfc24f31c5479230c31f843098fd133014826c2f70bc862f28c6902e9c7c162d8b87542d644e782d4326d92cb51e9e2b939f042b527a1c2af47e012ac109a429cd3e3228eef9d32898c53e27894477275893be274a084e2684ccef24f038c72211faf5
  | 5, 2 => 0x76383828741d8417735fec347350673c72dbe178713d615870b1df906fcb81366f883c5e6d4923c06d456cb06cc316206acbaf79683a47ad6835da2d67d17ada6767818b670e9e7e66a587f965e0ea146561fbb9645f9e17637a07e862273b2261fb4d1d616294fc60d535576066163d5f02fac55e1a09ba5be8e5a65bb4e96f5b4ac8385a62605456f40f6b56dcb7c956b8ce185636778855f3428855936e4954d4d19854a630c454992c98544cafc3541ffa3f53e28e8c533e4c5152556f515081bfac5066005d4fc95d2e4fb508804ec073e44dece5814d7a5a4e4d6c97ec4d3df7184c3539494b6d969a4a713bc14a6f992a4934df2e4838870d47f46094
  | 5, 3 => 0xa30b8ce3a2a4a1d5a19b976ba1400e84a0f4272b9f4362059f10faf19dac3b869d8f84719bc889ae9a1af45c98d0a7999897c56f98201ad6981cee579755b7b495bc970d95324f359503e3f794aa585d942e49d493e1279f93d2ee9292f9252c92b1d5e9918f896190f21ce390382d388fcc930d8f7adaaf8f467a4a8eedc77e8dca15898dae656a8da291258c912ba28c78edf389ec8acc87ce15ed86ab327f86410e4e8528f1f6843e72e883d56e5682f0602181a775ce816d1e31808cfd138041ea407f81f6fb7ed8d4a27df0d8ca7dc45ae97d5ce6247d5246967c666b1c7c1a2b197bd38bcb7bb009e27b2c3cc278d9973b78a59b0477a1ac3c76f0760a
  | 5, 4 => 0xcc0605e5cbf29a5acb83af55cb6301bccac2a90dca7b0cd4c9d3b15ac9699023c8a12598c89253dbc760bbfbc743ba3ac710dd5bc430e917c3d5105dc39c4d46c35411d0c31dcbc0c31138b2c147a1c2c035018fbfb4f880bf7f096ebf1bc00cbe02be16bd525a0fbc6cd6b1bc34139abbebd824bab7881fba4600f1ba09e8ccb9e6769db96a7c8cb8738e65b8495fa1b816cfc2b79fdb18b6db1376b5e65ba0b5115e9db40c3434b33cacb9b25bc3e1b20242e0b1c335d9b0608a45aff39674af72d9caae23bb46adf48cdfab4db82aaaf38a35a9a4d1bba9842adea8e32e7ea881e4eca84a1ea3a8496c15a7bac022a6ab9bb1a5e7c406a4796be5a39be414
  | 5, 5 => 0xf7511547f6e7e261f69cb4bff6863ab6f5692cdbf335c6f4f3044deff05e2816efc4c731efbbdcacef701e27ef551dacecba060debf59544eb490ab2eac8faace951d77ce8ad2401e7d47a9de768e097e6d7cd49e5a80b61e50f3df5e449b06be43a5207e438e109e4346bcfe4163c0ee3c759dbe18b0173e0e30d34e0c5c1f2e06c40f1dfaac837dedcaa92de429030de0fe3aedd8d8d1edd748bf4dd43e340dc652a04dc0fb6afdb67ebabda90a216da27ac8bd9e8373dd9cfbe36d95d8846d93ff75ed7f83c59d7bd176ed75a76bad70feb49d65b2e21d64dcc91d60c5248d5dbbbefd35ad406d1dc9406d18ef497cef2f475cecc2098cd3b48caccd172f8
  | 5, 6 => 0xff242648fd8f4dbefb5decf0fab701cafa9e00a0fa447f9ff9770065f9117551f853b404
  | 6, 0 => 0xff03ee00ec214200e90fa4a0e2f5f650dfc83ae0dfb632e0d7a66490c39e7af0c2c6f8b0bc2450c0b830a520b486ca20afd53600aefa1750ad01cb30a9569180a5bb03809edd585099008e7097f42550951203c095022a3092dccd208b1d19e0846175407f6826407f41da007cc472207a5d4d507779c77071ebcc606b6b95906932982065f9305063edf000630c5f60629e3f6061d596405cd84f704d336ed04a8471c0477425c03f696900383f1d90367e307034cf78d034592de02fa5b7102e8baa402941cc6027804e10254cb96021add380186cbf8017c10db00ea61a600cc52f700abf507009fa69c0037e295001d03d10010041b0007614b00069134
  | 6, 1 => 0x21f0559321ceb61d2158e5ff2142aef32120d40820b52d1320171dae1fa1798d1f0bd8fc1ee17fc71ea7e76f1e58e5ba1dfbed141d9058311d75fab81d699e501d3e6eba1c7283ac1c1798851b7a5ef31b79b3621b5c06b71b544f891b4bbe1f1afe55331a7bfea31a2016841a0b4c3a19df9ff9196d6a1c18f0e8f3187f11591878147118336cd517bfc33b1783d36c17304e8517148583167725a016405c341618ec33160aab6c156da1a914c746c714c6440914ab87781499c1e2148d80f21445457c14382c9d13bcaf26139a66fe13546c341344081b1305faff12ef247d121323f512126c6c11e2304810dc7c0c108dfb00107ac06410703d1a10449474
  | 6, 2 => 0x365e1bb1365cc136364194093638e94d34f766ab34636cc3343b3fb93417c6da33eeb11b33c5541133b7a2b032e939ee32c927a132b581183136c64d30c3dbaa30ac81b4307de0e0306d7cc7305acc432fd925c42f71dd062f0560702ed5f3992e70df342e373bf22db4e5622db1341a2d7eac952d72b6812cd5684e2ccbb72d2c65c7912c2b8b702c1701f52bfba65a2bba6ef62b5037722b14ecb92b061a072a5586bb2a1cd322296c5440294322302936efc92923ecdd28890db427bf8f03274a53c7274546b6267de7d62640d43825d039b9256443ad25225b3724ae661523ca24ee239de05b2346ce1022f8594f22e1ed0e2279c581225a76ca225101ac
  | 6, 3 => 0x4ba780e14ba07d3a4b9e38904b73b6ca4af0b99a4ade5a0e4a6634b24a411a744a0af999492e3a004920d3dc4883fa03482f8eb3481af57147d60db247a1542c47796f67474638504735e73c47224d9e465dfdcd45c5d11345b2a54c4566044d44d5527b4487715b4437be49442c67f544105ccd43a5743a4341bd364319ad1e428db85941dc336a4197cdb1415aa69f40c7550740abf237408a44084073c63d4070d2e340542ba6401912e63fb8988a3f4b285f3f07ecda3eadb04d3e825aab3dfa01e23de08a373dc4fae23d9603653cb324d43c0af4733bae98823a7dbf433a0064ae38f1ac3e37a8ce4a37a5734f378c998b377c3572375b1e0137227854
  | 6, 4 => 0x5f8b3d6e5f136fd05ded75b25dd275755d8c21fd5d0a04985cf5fb7e5cf3a6c15cde0a555cb5c7f85c7fe52f5bd7dc905bb6873f5a86b4fa5a7bc2d35979a75e590678d358f21570589b9a1a5873d0ef5798a8b85795981957498f28573eac4756bc2ec1564e6dab558c480d55097668547db453546ce70754130ac753c061ca539bf889533aa0ea5336b8fd53334e99526a0ed9525925f85239350251ed12b951ea1f5f51e8184051a15219518ce16f5189dbc450ac0bd550365a5f4fdef5c44fb9d9364f99b7914f4cccda4f3e475e4ef32f4b4ed7b4394eb4e2dd4de6418e4ddb20e94d8440ef4d4b7dd84d24b39b4d0342624ce69ba94bff68454be0cdb6
  | 6, 5 => 0x78c2c5cc77f3c7e0775c79d377469ede7698d5da761b8a1c75f9eb4d75c2091b758c4baf755c7fad74ad09897497227b74737558744dd90474391d8f74165b0272d75d44723b9cf97183ab2f714ffa1b713341337086eda06fa389086f4e97626eddc44e6edad0f46eb350706e1eae1c6dc9b1f96dab05176d51290c6cf754a16cdcdeb46cc76c076c2ef8f36c0945676bb0f64b6b7beadb6ae4ac306a74f2846a2d4b216a0cba3969fdfe6a69904ec96936f00d68992a6e67e16b2f67346e45673243d56723bc8666ea28f0657ca70f6539ae4664c6bf476448bc9f63d2ec816356820c62ef45bf61e3211861b265a160dc76eb60d29ffb60bd1488600a5eb3
  | 6, 6 => 0x8ce6acb38cd7daf68cd157c58c67368e8bb388238b5be9dd8a7a9db88a41daa18a1b5aae89f99f2b899002fd88b602fc8887714c8832e13c8813d626880b19d887eff1838756bfcd87160def86eeafff862496c9862038cb8608df9b860737a185f13fee85c29f1a858d28dd84ffe6e4844d3132841f6512834d0e9e82c946978293d05681fd81ed8197e12a80fc612d801009e77fedaa7d7f96cd757efd0f3a7eae54f27ea0a5ef7e9efdf57e2bfdb87d9e80da7d80a0d17d2a42c77cb7d56e7c8a04f07c5a03997c17df1e7bbeeb737bba7e4c7b64dd517a9548417a8eee8f7a2be2bb7a1f4dd279b52c9b798a33f97956e5b8791d07f77901513c78c7ae98
  | 6, 7 => 0xa4aa9c84a46af719a43a431da42e9affa41a194fa38c120da3128110a2e68249a2cb0737a2a4a1d5a202566ba1a60776a168999ca0500c759ff2bb439feb31429fb9f82c9f8c13999f09bd099ee5778f9ed629319e6592169e6318dc9e2dbe589d8f84719d533dd29d00bb7c9c6e691e9c029e899bd7c99e9b9ffdd59b94a72a9b5572649a21430a9a1af45c9a1159a59a08f3cf9a006161994153ca9802c9d4978f09999740728996a7d59f9679336096221b2195df6b1495d47bb29579b6f8955c595e955ada6d951631b99485ee7f9311a7b392b2bab091b83e629180cfe5916d35cd90980c4890795ce3903b90868f648a5d8e796ec78d721ecb8d2051f0
  | 6, 8 => 0xc1580fabc0d031b2c05331efbfd733debfd530a2bfbbb8ccbfb4a83cbfa3740bbf0e3f56bdbc8780bdad99f8bd5d0f49bd525a0fbd40be0abce36cd8bc3331b5bc086732bb969c62bb41b51abb2d697cba4600f1b9aeb3f6b99236dab97e40a8b88558bfb83becbbb7ab172ab7a605aab75d7ca4b749d50ab7328aa2b65db502b5db5e72b4a3af31b3f3330ab3b7a3e8b38fca83b2e361a3b1c89de4b03b1c5faf59a41eaf56e536af0e81c7ae7a07f8ad975e97ad44c3afac8af95eac152940abd330c5aa3e8a83a9c2095aa93ece11a927efafa9052acfa882d43fa87e6824a85bc329a84c9b72a80ce460a76b4f4da62fb271a5d0888ea54ac7aea4fbcb6d
  | 6, 9 => 0xe5a19da1e55e5784e48b5f46e4163c0ee3dba162e398f155e388e274e2e68f6fe2a5168de23f74c0e0cb2df4e0af1d1ee04363fce00f67c5ddc0e347dd7ca69bdccce8b7dc26343adbe34481dad98777da916137da138bc9d9af728cd8a87ec5d8a72e19d7fb8f7bd7d4e0efd7c80a07d6d828a2d6bbab86d6960cb7d66233bdd4fc31fbd4d48bd6d43a869fd31212cad304d31ed25d976dd1dd1c13d1dc9406d19460c6d0ba5a04d04d5697cdba55ecccbb0196cc37f673cbe7d3f1caace7bec93e9decc8fb5bd3c89a3f4dc89253dbc802f5cdc7cc841ac6b0bde5c64ebd8bc5eec53dc5ac48ebc5a7dcd0c57a171ec5160014c4fd95f5c4e0e495c341ea60
  | 6, 10 => 0xff86bb18fd93ab53fd73a413fd6afd41fd03f230fba0428cfb8080f8fb4af460fad792e2fa9321d7f95590f2f916e5cff8d3f616f8cfd012f7d6d627f7bad5e3f79921f5f78212ccf7511547f7365fcef7043d5ef615496af60aceadf5eca838f5a91e06f51faf6af4a392dbf3e2bab4f29aa565f1d10e6ff19739bdf145984ef0faa5b9ef980137ef0690bfee12c54ded3e082cecde4c59eb9e1ad9eb490ab2e9abb32be894147be7620d44e5bbc887
  | 7, 0 => 0x1a28899f19c3701b19b15e6818b98c2017802805169ead131681b18016811ae0167ebc1d14c25be714b7efae147be17a147387c8144456111435991e141f8fdd1412925b140ddc3213ec0a3313b478a2132f5a02131d3b54122bc8a911f546a611c9fc59116ab8e31044ef600fff73020fb8102d0ecd7e060e62c7b30db3a33c0d359d660cbae5ae0bacb27f0b8bbf6b0ae213d90a6ce67f0a4a180909c8d28f09ab8b680801277907852a5a07540f0806d9735906d33f7405a02dba059994e1050e9fe504e466b60499b2c10460bdd004338c780430991e0402104d038f05d202cb099502c7e1c602b51b8801c0cf2f0184c11d00f8abef00f26ece007bfa2a
  | 7, 1 => 0x4004728e3f17d1843eca17bc3e518b853da2639c3d628f123d084ce73cc117773c394efb3c2af9bb3bec8b093b8c25f93a9cdd1a3a5193973922a46038b8fc733818317e376a4f6935efa54335db239335958136358261573578c84e356a86a3350fc05634c9c58c3463105d340528fa325683a631c32ec331b30d7c313507a62f70bc862f55b7b22ee5f83b2c2bbc8a2b53794829a772d928a5bcb42862de562818739c280882da26f8d6fa26f479f92521fe0625029ba324f1d90e23ca24ee2358f6eb2315feea2232fccd212bd5321f97a2cb1eb180c41df0a8231dbf2e791d4bffee1d0c61251cdca4e31c4478291c1d526b1c02e4e51a93f4c61a2efa08
  | 7, 2 => 0x694152886874221a6722ad0067108e5266ea28f06525ac4a6438425e6430b85d63ff7f4762a89ff7618d5a7e60c081b7608a602b606aaea560546a1f6013f4555fecffb25f10dd595e4e7aea5db7a25f5a535e1f5a24f22f59bf3e1359a57c0a595bb8d456713ef95656782a55fdc57d55a96084556cf3eb552cfc08551180f653fe5b6452bef5e2529686345239350251f33a384ef3597f4ddb20e94cfebf194cccf8674cae6cf64c50a0f34b5b950a48bfad1f48be36e948bd6fe848a30f484864ec2d47f73761479da6ee479295b94788a667470ecdb246f3721746d957714541e848452bb7f64433319843cfd02242ea7fa942a809fe40fd5c89409f8ab4
  | 7, 3 => 0x9a31aaa69941b91698d247e098a6ec6897aa93c096d1d90596221b2194ffe11f9492ddb2947f4d4591ffdd0790943691902d5b0c8fe353b78ef731fc8e82677f8e6cadf98e29be408dfd48df8d8425078cd7daf68c97eb368c5a05888c1ee6088a1d4ea28a0e83c689bf9e39895dd9a185b3ccb1859d96c684013fe78293d056824f20f68197e12a8128f3f380cb9207804dee4d7f017b557dd7bdf57dc3c7c37cc8e7197c3a52057a98c06579fc07f677fd2b0377e48d2577d5519e77b25d087588641f7437449d739f2b397316ab7172c1bc447278be207239d8cd71e3fb21719204c5705ab05b6ef5715c6ee55b736e84119e6e0cb12c6a75398c69904ec9
  | 7, 4 => 0xe5f93c5de59e6d1ae2760958e1d16d94e183f5d5ddb2f137dcef9f1bdc9c007adc5b1b28dabcacbbda5e734ed7dfee19d0bc3a17cf352890cedaf033cd7353edcc3c097fcc39a4bbcbb3e3dbcb3762b2ca62e07fc9ad816cc66c1ee5c58557c3c47d69b0c026c9e4bf42ed9bbe769f18bdb86e86bd15572dbb969c62b9eea521b9653685b8e919f6b7254df1b6e02c80b40dd47bb40c0b47b319f043b1838f47ae46b11dacd99b96ac911da0ac840cc0aba7945fab7128a0aa014fa2a85bc329a7de7870a737f872a6ea9da8a64e8b36a2c6670da14d2a6ca022680c9f57d0349f1f0e929cee05e09ccd64a19b94a72a9b2c66e99b0132a19aa7bad89a7f96a9
  | 7, 5 => 0xfd373359fba0a51cfaa3a2ccfa1c8771f85d4df5f80adb2cf75ba0adf50962c5f31b7ab4f071128bee9b0dd6edacebaced6973f8eac36ef1ea15c0d4e9c2af31e9a9cac8e8f3ed30e78c552be73de06a
  | 8, 0 => 0xfe971ab2f9554771ba47a138a0e187959437159c8ff96af68302b3d677cbd18269904ec9608d2adc4e31041e46d95771448b58423e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0b486ca2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61081048c040188354413020043548104c000148350413000062041410c000000244022030061009300c075458024024010031548104c000041410c9303000000430080c00000400a2030046144024c040188534413040052114104c000150324403030010010028c0c0000000000050062141134c0800981041230000000d010080c00002000420300260d5104c100144324023030051091300c0c00c5410c930300260d5104c080000104402030062141134c100188354413040026041018c0270411500e400
  | 1 => 0xc001a510093010000006048804004135406300000014113481000003050420200000c102880800001040a20300000d5104810000035441202000014810480000000080620300000090088040000244c0203000001210080c000030485204000000001040c0000214c020300000000000180000104c4203000000203880c00003050820400000d100880c00002040e2010026041038c000108520413000031148104c000016410c93030041504324c0c0000204042030024440008c0c00951400e303
  | 2 => 0x202880c00090500e301000004101880c000030080203000010432480c000030505204000005100880c014445009301000009010480c0000305042040000145304810000003812201000010532480c00003050920400000c400880c00001000e2030000081018804018402500301000000000001c0000304062020010454038c0000d915012301000000000841c00000180e20300000c10188100000000061080000048410800000020002203000004100880c0000048c920300000c104880800005044d202
  | 3 => 0xc51048000000324c5203000008500880c00003000620300000c900880c00c1510093010030144024c040000534412040000000000024000002500201000014402480400003540620000000950188040000214c4203000014910080400001400220300510d4024c0400003045020200000c000880c00003440620300000c002880c00001040e203000000001840c0000244c4203000010430480c0000410812030000081048804010d51009301000000020040c00d502402301000000010040c00003040a204
  | 4 => 0x6214d104c08000030484202000008001880c00000400e2030000009434804000000002103000010032480c00003100a203000008503880c00d510406300000001001880c0000104c020300000c520080c00000590d20100000c910080c000034041203000004112080000415100930100000c142480800d92501230000000140388040000214062030051145024c0400003108020300000c901880c00580240e30100000d021480c00004000e20100000093008040000300402030041144024c04000030412204
  | 5 => 0x10001880400000004d102000000001840400000000a102000000021440c00004340220100000003044080000000000000000000048408000002406201000008141080400000280e2030000002048804000010002203000004120080c00001000a2030000009304804000031406203000008130080400004100e20100000c410080c00000180a203000008003880c00003100620300000c0048804000020440203000005003880c000020040203000000000002000003140220300000c502880c000032441203
  | 6 => 0xc501880400001044020100000c40488000000000c1104000000041040000000000000200000000000100000058412000000148434800000000009101000010400880400000000000100000000184100000000c0101000011431480400005010d201000000031040000004200a200000000001840800000000a104000000030040c00000580920100000020188040000450852000000000104408000000081103000010d104804000025012200000000031040c000002412201000000010440c000000041104
  | 7 => 0xc504880400001040620000000c9410800000041006200000000032440c0000350092010000104300804000000050102000010d01880400000540a20000000d500880400005048420000001150288000000000c11030000104038800000000104104000000000840400000180a2000000114104800000000012104000000002840c00004350520100000d540080400000080e20100000c00188040000050122010000104310800000035508200000008541080000000280e200000000003840c000045406201
  | 8 => 0x2104000000420c4200000010d0288000000104022010000145434804000015402201000000042440800001500e200000000003840400001040e201000000a048800000021484200000001643480000000240e201000004141080000001050420100001003008040000414c02010000009410804000000108104000010402880000000004d104000010d01880000003550420000000c12108100000104c0201000011501880000000181220000000c00088040000454022010000100008804000003812200
  | 9 => 0x41424800000010508200000005400880400001048520000001491048000000104c5200000004131080000003240620000000c1414808000010412201000000603880000003100a200000005404880000004140620100000c9420800000000012101000010801880000005110d20000000004104080000000c5103000010803880000001040620100000d4104804000031006200000000931480400000180e2010000105008804000035041200000004143480000004140e2010000104018804000015012201
  | 10 => 0x21440000000010910000000004144000000000c91000000000404404000000012100000000010440000000004010100000003144000000000c110100000001044040000000c51010000000028400000000105101000000003840000000010d100000000043440400000010810000000004004040000000061000000000410404000030485202000014d10480800001040e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xa850261208800200f01834040e01834180b0500c04090400c0e060281004030180c0401
  | 4, 1 => 0xb8941a240188c062209084162001880061f0f074380d09848361a0585426190c05c1a16
  | 4, 2 => 0x9c0603068981a0d
  | 5, 0 => 0x151007e291f0f4783b1d06872381b8d86a34198a8641a188c05e2d170b4582b150a45001
  | 5, 1 => 0x271306a4d260a474480192c0847251086e410d0a49248239187645220fc5443210ec8212
  | 5, 2 => 0x2d84c7e2a23980be4c2b178ba5c1f8fcb65a2c960ac572b154825429948a247259409e2b
  | 5, 3 => 0x349848e5b341547e4c3019ccc650a16cc8391790472632693008372e13018621c91c5461
  | 5, 4 => 0xd1b8743f2b1586869361ac946d1d868c069269807e401c8dc1a6c358e4d06a15134062d
  | 5, 5 => 0x2b104ac7e3e9f08e2b3d8a4f4793c00c6e473b9d8ea29019d0c073301c8e246381bc8e6d
  | 5, 6 => 0x440a4c01443a190a470205054844020c548220a04082d018d5005636a00344c301f0fe7b
  | 5, 7 => 0x49a00b20d23911243f1fa44d2764823c727b06a211c6216a1cc28d402311656450a91241
  | 5, 8 => 0x401446a3b360d9322a26a6c52982898934394c96d06404c25c9a1a152592a78221592860
  | 5, 9 => 0x5329548351f8ecda1a2395946a222034be9d4e0fcac2a50a80d81a4fa78be9d4e0a8ca0b
  | 5, 10 => 0x1a0fc06ab1d8ed523f4d16c524d1fa00a2aa1f9e10056402a034a92b294984c5429cc073
  | 5, 11 => 0x238e434b51d2d1664c06ac962592b151342a26ac0683f20100f6af2f8a95c3956ab080aa
  | 5, 12 => 0x321b8e876b4159586c3f
  | 6, 0 => 0x65b2992c81a8e98ec662b1186c230ab06ac034b0580bf3baf8d2bd5e2ed74b95c2dd6c69
  | 6, 1 => 0x6f1cdbadc6db2db4d96c31daeb86b0b4c2606aaf5a8546034d72d26893454d067b399acc
  | 6, 2 => 0x5f3b1d6cc63b01728b4f3a9d2da74331c2e7731e066567298d78e17238dc4e159af1c0df
  | 6, 3 => 0x3a3edb8b84d35d66c07d3e5f07563bdce8f65cbd5e8f3790d5c2f1783c1deb86111ddced
  | 6, 4 => 0x80ae5a6f5803185a63263fd24fe7db7134cc7eb9172cc6e3707eb95e98c82dc79301f8ed
  | 6, 5 => 0x3030decc069c18d2b9828b5966182301805679bc5d70363b098edc812bd06ed1eae4e8be
  | 6, 6 => 0x6e135d8dc75bc1a10d86131d90285c28e8dc81301870926ab170f039b7210f07e26a0e74
  | 6, 7 => 0x89bd07ef669c487f111db820b0c75a1134ba3b8e5d91087c3a18dc16addc2fb85350ead5
  | 6, 8 => 0x7937230da26ae62e3369b31971631c1500c08ab50809a7db7170b96a3a1ce2d73451b90a
  | 6, 9 => 0x6a37172d43b481f6d8603ae3f1e31c749adc6e18e38d98d8fe35197dae582cb781a6230c
  | 6, 10 => 0x7dc30d28b61c9d9726780ee4ad492395983b1fa9dd923699a5863a49489dede6e3d11b21
  | 6, 11 => 0x5e93606b926badae9a9532da9246e4297861603c1922a184a47f235b331d6d86d0b650cb
  | 6, 12 => 0x983edb44197ae4770c31aedc2ec6a4b93439722e65adc5dcb1f67486405ea3f6d2e6569b
  | 6, 13 => 0x69b65f874812ce6b346accce6c25cbedec4c7dbc1b93279bed76e179bc619312a2e57247
  | 6, 14 => 0x763c0d2ca2d3116e3f203d535386d11d9b371fae8a4e8539a5b8cc61bece8e99b0aa04c0
  | 6, 15 => 0x39cb124dc6ea68809a23ae4c33b1ab348e60304ea72696d415deec1fc099c74763ade0ef
  | 6, 16 => 0x31b35c2b9153527c546e30e18ee6d4f5c23a9615a17029e2bd070c6d0f612e25cab1a839
  | 6, 17 => 0x6e268c669a0981872d60b66309a26af0c1406e3661abc6b4b500dc64b50c6c18a2ce7ec6
  | 6, 18 => 0x5cbac7ac375ace5ab95e50898dc19c3172c320b6586dc6c8fdb31e1fc4a18dc81c757cfe
  | 6, 19 => 0x66b6934b96691df72d6e3a1a63b31b2cd2eb5ba69345669a69c28065b65ab285ba0218b9
  | 6, 20 => 0x34b7218d370b31b83f34b35e12c6e2e572fb26364809a783c16e541cb65a69a5b37072dc
  | 6, 21 => 0x65af1b4c666b34d2fb5e34e1869
  | 7, 0 => 0xa4afa8ebc6a35a94d46cbbe614977b65b2c0a44c19b446b3657147a33668b441fb6a2f43
  | 7, 1 => 0x5ed46a1306cb698ed68bd129eeca4d119f4d6b4c1a94ea3b65b4ef5ed21b34da652e8949
  | 7, 2 => 0x1fd1d7ad6a5d46a4db968fea3466cb697abd6cd15b4b867d2e8ed96cd328ad46952db545
  | 7, 3 => 0x6cb6e6147983697b496d5463edaa42e580d9a3bbe9f5286529b3476e33e914ba354e974b
  | 7, 4 => 0xaac31b4dca4b3da9306d5519ad95c4c29b486d51e86daa334ddf305bd49b5446952db4da
  | 7, 5 => 0x5e365ded36d349a6d9663be8b4ba9d0ea317a5b49b344a4365b5446cb51b6d9a1b587edc
  | 7, 6 => 0x8bb6999436cb59d8d9a3c5ea5496d50e18d2a8b1db23fa2d597cefa44b5814478349b4d4
  | 7, 7 => 0xa836a8b4aa28fdb4da66d41b3306d36d814e1f8fe8eb76caf47ec06b33db2efabb6598b9
  | 7, 8 => 0x6d36aa8daa3d1a90bca2366a6d25e511b2da69d25b2bda2b3d7154783b28cefa33b1b54d
  | 7, 9 => 0x6a36696db6d34eacb95c369b4f077b6598da6d431b94b96c5e9d446d4c2874969365b2d9
  | 7, 10 => 0x6cb65983f6d365a8f06cb699abd6cb69b23f6cb696ed9
  | 8, 0 => 0x1b4d96a369a8d96a2e1a8b86a369a8d46a351a8d46cae1b2b8
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 5 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 6 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 7 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 8 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 9 => checkCutEntry dom_23 roots_23 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 25 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 25 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 164 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 160 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 164 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160))))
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 463 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 463 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_512 : ∀ i, 512 ≤ i → i < 520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 512 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 520 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))))))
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
private theorem z7_176 : ∀ i, 176 ≤ i → i < 190 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 176 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 190 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (1089804946106155795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126180__k10_aux

theorem PEqualNP.Outside.V_meta_126180__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089804946106155795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089804946106155795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126180__k10_aux.upper, PEqualNP.Outside.V_meta_126180__k10_aux.lower⟩
