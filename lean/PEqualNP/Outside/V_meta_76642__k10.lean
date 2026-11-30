import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76642__k10_aux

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

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfaaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e8a0a0a0a0e8e8e8e8a0a0a0a0e8e8e8e8a0a0a0a0e8e8e8e8a0a0a0a0
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfeaaeca0feaaeca0feaaeca0feaaeca0feaaeca0feaaeca0feaaeca0feaaeca0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xece8ece8eca0eca0ece8ece8eca0eca0ece8ece8eca0eca0ece8ece8eca0eca0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaeae8e8aaaaa0a0eaeae8e8aaaaa0a0eaeae8e8aaaaa0a0eaeae8e8aaaaa0a0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcc0ccc0fc00cc00fcc0ccc0fc00cc00fcc0ccc0fc00cc00fcc0ccc0fc00cc00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeeaece8feaaeca0feeaece8feaaeca0feeaece8feaaeca0feeaece8feaaeca0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (4, 5), (9, 13), (9, 25), (12, 13), (12, 28), (16, 17), (20, 21), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [1, 1, 4, 9, 9, 12, 12, 16, 20, 20, 24, 24]
def r2sG : List Nat := [5, 17, 5, 13, 25, 13, 28, 17, 21, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [13233198731525, 22029090424081]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000000000000000000000000000000000000000000000000000000003300330000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000000022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000000000000000000000000000000000000000000000000000c780000000000000000000000000000000000000000000000000000000000000364000000000000000000000000000000000000000000000000000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd20000000000000000000000000000000000000000000000000000000000000e780000000000000000000000000000000000000000000000000000000000000b6d00000000000000000000000000000000000000000000000000000000000005bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 35), (4, 5), (6, 7), (6, 38), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [1, 3, 3, 4, 6, 6, 33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [5, 7, 35, 5, 7, 38, 35, 37, 35, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6610527593221]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8caa6272
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000000000000000000000000000000000000000000000000000000000000003360000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40000000000000000000000000000000000000000000000000000000000000b760000000000000000000000000000000000000000000000000000000000000ebb0000000000000000000000000000000000000000000000000000000000000b6400000000000000000000000000000000000000000000000000000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 2, 10)] (by decide +kernel) (by decide +kernel) low_39

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_39

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 10), (6, 14), (6, 38), (8, 10), (12, 14), (12, 28), (18, 26), (20, 28), (22, 30), (22, 54), (24, 26), (24, 28), (34, 38), (34, 42), (36, 38), (40, 42), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 6, 6, 8, 12, 12, 18, 20, 22, 22, 24, 24, 34, 34, 36, 40, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [10, 14, 38, 10, 14, 28, 26, 28, 30, 54, 26, 28, 38, 42, 38, 42, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61668015348746, 55165501311526, 61667981789724]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38c3800000000000000000000000000000000000000000000000000000000003343b600000000000000000000000000000000000000000000000000000000000c3347
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff2040000000000000000000000000000000000000000000000000000000000fe0fe00000000000000000000000000000000000000000000000000000000000ebadfb0000000000000000000000000000000000000000000000000000000000b75bb600000000000000000000000000000000000000000000000000000000005df75f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (2, 10), (3, 7), (3, 11), (3, 19), (3, 35), (4, 5), (6, 7), (6, 14), (6, 38), (8, 10), (9, 11), (9, 13), (9, 25), (12, 13), (12, 14), (12, 28), (16, 17), (18, 19), (18, 26), (20, 21), (20, 28), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (24, 28), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (34, 42), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 1, 2, 3, 3, 3, 3, 4, 6, 6, 6, 8, 9, 9, 9, 12, 12, 12, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 24, 33, 33, 33, 34, 34, 34, 36, 36, 40, 41, 41, 41, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [5, 17, 10, 7, 11, 19, 35, 5, 7, 14, 38, 10, 11, 13, 25, 13, 14, 28, 17, 19, 26, 21, 28, 23, 30, 54, 25, 26, 28, 35, 37, 49, 35, 38, 42, 37, 38, 42, 43, 45, 57, 45, 46, 60, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [61749484848401, 3513654838563, 55152549960714, 61667981789724, 48473052351004, 48555546646797, 55070123296038, 45175206053137, 9990970287626, 55165501311526, 3393865523973, 61762318697756, 3513654841635, 3475504503818, 13233635595013, 61668015348746, 6610797080837, 55164931546122, 48555446637317, 45175308423429, 61787771116554, 55152615688739]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 63
  | 6 => 460
  | 7 => 485
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf82b4db3
  | 4, 0 => 0xd3b9a6e1b665aab542e54bfe
  | 5, 0 => 0xfc1c4d68f1a37ec8eb8c7528eb52a033eb1b0908d38cf75ccbda7acdcba49ca0c78d0ae8c66f661bc5e870d5bf0fb709bb797406ba346190b8578035b64b198ab434601db1ea3fa8ab23472da7363a67a550e02ea4a7d29da2ff17439b4545519aaa204799bd0b2a97b3debb977a09c68f4176b68c2d6b907969820f7846a56676d402af72e0c4c96a0153b26727883d659dbdac59df37c555a3ecc4556a17cf54f83f6d52a7bc6050cf3c304c33a1ee46ba89b3457a83134454830d436cc18c4234676a377c4b01312dcdb52590eba22467c0ff1770fcd211ffacb50ebf4a390d68386a0d213aee0ca3b5de072ad31907093d2d03f511c2011fa900
  | 6, 0 => 0x1cdca4e31cb356241c7301d21c05c4e21bcdde601b4bbe1f1af080381ae554351a4583ac190d0e0418917f94185ae1601841966d1783d36c173fcca6146dd67813a474e1138f3c1d1257c2521212edd912126c6c1182c6e91149d8ca10fafe6d10fa9004108dfb000f60152e0f3c20c30ebf4a390e5c2def0d7598e50c95bc360c8b4e210c76b2fc0c119f5e0b91239a0b6304830b0a29180aa6be96097f42550979a5d3089a0a2808497536082a1dbb07f0940f07e346f3074d7544070b6e2706b6b959063a013b0630c5f605fcd06d0573298d032dcf4702f2e5b202d338cd026aed2800e71d0200cc52f700a0b27c007eb388007d1f4100412c3d0010041b
  | 6, 1 => 0x453591d2441e71a9440ac51543cfd022433fa33f42b0a47341f44f35417ae7e7404296163fa021c53f4b285f3ecb2bcb3e26d9273bcd60b43bc2caa439fd9ac73899aedb38118b6a37bc732035fdbf99358231293580382335389f9734c501bc34bd92e333eeb11b33b0f4e3338a1e1932998b1f306b06c73002663c2fe2e0532f3679eb2f16dd022e9f17e82e70df342d7eac952cfd4cb22c07334a2baf016a2b6d0f582b4cdf8429ea1d3829d53e9629676491285367de27bf8f0326b8bfe5266a576824ec15a824df4c9e22a81639229cb979225a76ca21f40ce021bc88db21377717212acd6b20a75a51204765261f4a28031ed2190f1de8e6291d5f696b
  | 6, 2 => 0x67fda5b66785dc5d66236516661766a56606f81565ff6a2e65c1b7ce6539ae4664ef0a7e64a4619a6387727963593cf1632c349262d8cb5d622643676218058a60c081b7602bb2d35ff8b1ac5f16df6a5e7f55035d915def5d6eca4c5d03b9ec5bbbdd605b7342755b45a6f85ad711ff5936445e58bcfd2356d85873559b0952557784d654d7e45d5457b0ed52f4fcfe52b340a8529e82285270e9b8514834bb50fcb6f250cf3c305091a75550069d8a4f8a3cb44f5a6fd74ecd1a174de987784d3c625a4d28a2c64cf60ef94ce69ba94cd391e84c272b804aa6e2144a993d91496afadf4926b5104894832748391d8047a3798546d407a545eb319d45d63c98
  | 6, 3 => 0x8c0b847c8bea21d78b34a47b8af4dc708ab4ed368a7a9db88a58178c89f99f2b88fcfe5588b56b868786dcb985b9eee28577d88584fccbd1847494ec844f74c1840206a982f7a9aa82e41c9182771924819b4b0881414c058103242c80e23d5280a8685d805460df7fefa5537e75824a7e6b005c7dbbec7d7d97a0a27d384bf87c63c31b7c4862047c2a65757bdfce387bba2dba7ba061757a98c0657976ef1676ad33d2760b20f2747a456a74391d8f72d87a347212583371e260cc6fec2f566fc54aba6e02eec26c77889e6c76c0d66c1c3b6c6bf75fd76ba2e3c56b7bc1826ae3ca936acc82b86a962b246974934769627b62689eda766821124f681ddbe9
  | 6, 4 => 0xb2110892b1fdac51b083ff86aff5a17bafedb434afa33976ae7a07f8adbef010ad708793aba8a25fab3644bea995ce54a977c481a9629ffba8fc3611a8fa3d0ba8cc5a0fa83da742a8255610a7ed6f8ea76b4f4da6e386d1a6768364a667881fa5da4240a4a7d29da3351181a2dee76ea2b12677a059fd58a01537359f67cab99e6365479e3f865d9e31fd9a9e2dbe589dd91c739d47d3639d1f82229c7675b69c029e899b5bb1f19b52b2589b4636559b27740c9aac9e129a4ac63a9a4a83089a3c860298aadf4f96e7d77e956457209522500392f9ae4291d7069f9180cfe590d037819095bddc8f40cfbb8ec5c3078e26e5f78d7ea7078d77fb498c8a602e
  | 6, 5 => 0xd2355385d1793065d02ede41d02c02fdcdcc8220cdb5173bcb593777cb1f6282cb1a9116cad7f953ca53a6a9c99b1d97c8bf4a13c896cc9fc879566ac85246a6c803b5f7c711fdfbc68395dfc67ef0fac5eaeea0c5d354fcc45ac750c4598d20c4596798c406c3f6c3a85e1ec36aab86c33ab815c3248b03c2d474bfc1fd94bec1e22041c1c5ae3cc1438dfbc0a2a7aec0079a52bffb0bc0bfcbde74bfb4dfb5be3bf042bcf80b4bbce4ffc7bc90b0a3bc886154bbed3c4abb218c32bab03b5eba1e1526b9a1b450b8bd25c9b80a3c48b800ff14b792a617b6c22164b6600f06b64a478cb5ed3c51b533f09fb3d88913b2c52d47b2a00218b2831dfdb257ffdd
  | 6, 6 => 0xf96ffaddf914bcf6f8ab1084f713a9b3f6b5bc52f60aceadf6019973f4d0135ff497c0def4693521f35752b0f111a58af081ce62efb44acbefa703a7efa50aa1ef1eccc2ee138399ed0f2146ec41d777eb9e1ad9eb1a9bc8ea4e0797ea04d650e9d685d0e9d672bde8f88385e8ad481ae80e929ae7b2821ee67b3ab7e6352adae542f83be4c1186ee3879866e34774a9e1896a18e017b384dd580b4fdccce8b7dcbc9009dc7f4948dc0d1a39da383ba1d9f7d577d9a4b253d99a9c38d96efa81d7d5d77dd7744917d6d828a2d666a11bd5ba5b61d55324bed5348835d51552b6d4a0f089d45ab438d43a869fd403029ad32d5babd2b65212d29d8d76d23889eb
  | 6, 7 => 0xff0d80a2fe6faf54fdf4a2a0fdaefc54fd93ab53fd6e64c1fd380cd7fc2e071dfc02cecffb2f6e18fad792e2facfb439
  | 7, 0 => 0x21f40ce0216845b4213fea0120bd10b41eb180c41d7d6fd81d0c61251cdca4e31c1160c61c02e4e51b9b06e31b92f38f1ae554351a2efa081a28899f19e4b47719b15e681983ef5b196939d218b98c20184d71d417c2485d1780280516ed244d169ad4dc1658ec5615dadce115303b88147ef837147be17a14445611141f8fdd141a2b17140ddc3213b478a2134220d911f546a611c9fc5911b98b45106602d20ecd7e060eccb7400de1f81f0db6ae630b8bbf6b0b5d6d290b19a1d30b198ec00a5133e10a4a180909d69a71093db6800801277907f908f707852a5a06d33f740451cc9a02fbbdeb02c7e1c602b51b8801dd076b01c0cf2f00f8abef00f26ece
  | 7, 1 => 0x3eca17bc3e51fe3b3d9f9c853d7b1e3a3d4337b83d084ce73cc117773c394efb3bcc4b8e3ba453603aefec363a9cdd1a3a2919be39fd9ac73889bf72386dc675376a4f6936a016f7363bc04335db2393358f846f35895b0434bd92e333ac49493387c5c4335a9b0e332ee49d31c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a331313002663c2ff00c9c2fd35fd92f55b7b22f474c872ee5f83b2eb8b4e82e00a7792dadaeb82d6782ad2d54bb612cfda1512ceb381e2c9d909e2c4d451b2bdf030a2b5379482b3beed92ad2a9b42aa95048292e66d928a5bcb42862de56273fec7026c74c0624f1d90e242a74e0241a19e7225227cd2232fccd
  | 7, 2 => 0x67103ec56640f86d655e0be164bb1a68644d15206438425e63ff7f4763d8096f619f6a45618d5a7e60c081b7608a602b6013f4555fecffb25b40b6ca5b1760205a910ab55a0f56b159af2fc2592b668a58bcfd235656782a55fdc57d555e780a54bb1162545907f85391b86c537f76e652b2351452652dd551e678cd509f8ca3509cfade50429db54f2308104f1c75a54eb1e7524d2885244cd3f7294cae6cf64c8d80f44b0d465449d837ae492e513d48be36e948a30f484864ec2d481af57147c09368477294e646f3f1d646e757da46cd9c5045d1eda14541e84844aae86243cfd02242a809fe409f8ab4408d44063fe16c1f3fd89f2f3ef2c9303ecd8cab
  | 7, 3 => 0x895dd9a188c8f86088ad1ada872633628704d3d1861a5c8185e77d9d85b3ccb1859d96c6857f377784fccbd184d2c175847494ec84135e9584013fe783b31a7d83490ab082adecd8824f20f6824ebd76813bcdaf8128f3f38077f719804dee4d7db0481d7d55c27b7c3a52057b7c8fb07a98c0657a5ac633795af53878e4f5a278ba6f2e77fd2b0377cbd182773a3b4c770282c076abcfae764d3db575a3370774289a00739f2b3972c1bc447278be207212583371e3fb2171cfa26f711403f86f36b6b86ee55b736e84119e6e160c566d7b8cdc6afb3f026ad542766a75398c69da458569904ec9697c398369415288690b0d39686021f6679e3ab86722ad00
  | 7, 4 => 0xa888922ba7de7870a77db8c7a768b603a6bea662a64e8b36a5ef21d7a5157678a3ac4ce7a32c9765a2c6670da1f4e361a1eb8460a0c6aa12a039bc459fb89e4d9eb318869e9b8e0a9e86591b9deb9d439cee05e09ce2885c9c31e4e49c26fc249c0a3ca09bca85189b4c7f429b0132a19aa7bad89a31aaa69972845b98d247e097e4107296221b2195feb81b95d47bb2956af0e495546bd094ea215094dbd1b494acc9529353153f92c42ceb9291ef9690dec3a290943691902d5b0c8fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e9d72eb8e6a85208dbaa4a18d8425078cbedd858cac4f718c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d328
  | 7, 5 => 0xc93ee6dcc82a4e78c7abb727c66c1ee5c5eaeea0c5ca4838c58557c3c5825014c47d69b0c4782d84c3753fb4c3254894c2d474bfc2157f87c18ac36bc11b76cfc0a2a7aec060a091c02871dec026c9e4bf75efa6bebd2cbbbe769f18be620e8cbd15572dbc1d1430bc0e880fbbc01f92baf4e799bab4727aba47a138ba427f45ba11faf3b9653685b8db3bf4b7f96484b7794bf6b749d50ab68d3f41b5e0fc76b5c668b8b4659c05b40748eeb2c52d47b1d8d9dfb19e29acb1838f47b1447d4bb0b62913b0b06ff8b03b1c5faf99e6ccaf359018ae08364cadcd7c31ad7136f2acd99b96abf80939aba7945fa99d0106a9536d8da8fc3611a8fa3d0ba8aceb64
  | 7, 6 => 0xeab44034ea5d0618e9a376e3e9877a69e8a202a5e7f44a52e7c6b1e2e7baf5ffe78c552be6527f1ce604fcffe5f2c308e55c65b4e4e004dee44b50b2e33f4fa2e2760958e2295a12e1f09bdde1edd638e17cf3aae173acfedf1b03fdde53bb01ddb2f137dd44ebefdd3b2710dcf66048dc851221dc64a835db2c04c2db27b5cbdae1e332dab6ff36d7c3a15ed7b87841d7a32b09d77ae2dbd65b2656d6363344d4b5a9d7d4a0f089d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed11892ced111535ad0bc3a17cff609b7cedaf033ce16f6e3cdef810bcdef7705cd52d7cdcbd6d1cbcb78c448cb5387c3cad8ea57cad7f953c98e47ff
  | 7, 7 => 0xff123350ff0a3806fee14d72fdf4a2a0fd76da79fd73a413fc4e4806fb6d2ecffab21684faa3a2ccfa359d84f92dd199f8ec2452f85d4df5f7f3cd67f77c0b91f62f2c48f61649e1f542c7dcf50962c5f46969daf3d51d2df3caa704f1dccc71f111a58af04782b3ef2e9b0fee18b783ee12c54dedacebaced6973f8ece046c1ec663512ec4ae460eb406b8feade399aeac36ef1
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xecececececa0eca0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaacc88ffaacc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa
  | 0, 1 => 0xfafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fafafafafafafafa
  | 0, 2 => 0xececececec00ec00000000000000000000000000000000000000000000000000ff00ff00f000f00000000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000003333333333ff33ff00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3
  | 0, 3 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000eecceeccaa00aa00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000000033003300ff00ff000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000cc33cc33cc33cc330000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000eeeeeeeeee00ee00
  | 0, 4 => 0xfcccfcccf000f000000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a50000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000cccccccccc80cc80000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 0, 5 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ececececa0a0a0a0000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f0000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff00000000ffff00000000000000000000000000000000000000000000000000003333000033ff000000000000000000000000000000000000000000000000fff0fff0fff0fff0
  | 0, 6 => 0x55005500550055000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000ffaa0000ffaa00000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000f00ff00ff00ff00f
  | 0, 7 => 0xffffffffff00ff000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ffeeccccffaa0000
  | 0, 8 => 0xff000000ff00000000000000000000000000000000000000000000000000000000003f3f00003f3f00000000000000000000000000000000000000000000000000005f5f00005f5f000000000000000000000000000000000000000000000000ffffffccff00ff0000000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000000000003333333333333333
  | 0, 9 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffff00ffffff00
  | 0, 10 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ccccffff0000ffff000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffffccccffff00000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 0, 11 => 0xffccffcc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000003333333333003300000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000001155115511551155000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 0, 12 => 0xffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000
  | 0, 13 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffffffff1111111100000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 0, 14 => 0xffffffffaaaa00000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00ffffffff0000000000000000000000000000000000000000000000001111333311113333000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 0, 15 => 0xffffffffa0a0a0a000000000000000000000000000000000000000000000000000cc00cc00000000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000001313131313131313000000000000000000000000000000000000000000000000ffffffffffa0ffa0000000000000000000000000000000000000000000000000fffafffaff00ff00
  | 1, 0 => 0xff03ff03ff03ff03000000000000000000000000000000000000000000000000ffff00f0ffff00f0000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f00
  | 1, 1 => 0x55005500ff00ff000000000000000000000000000000000000000000000000cf0fcf0fcf0fcf0f0000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e000000000000000000000000000000000000000000000000005050f0f05050f0f000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000000033330000ffff
  | 1, 2 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ffffffff222222220000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 1, 3 => 0xf0f0f0f000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000afaf0f0fafaf0f0f000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 1, 4 => 0xfcfcfcfc000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000ffffffff00330033
  | 1, 5 => 0xffff000000000000000000000000000000000000000000000000000000005f5f5f5f000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ff00ff00ffccffcc000000000000000000000000000000000000000000000000005f005f005f005f
  | 1, 6 => 0x55555555000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 1, 7 => 0xafafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ffccccccff000000000000000000000000000000000000000000000000000000ffffffff55005500
  | 1, 8 => 0xffff0505ffff0505000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000f0f0c0c0f0f0000000000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000fffffffff0a0f0a0000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000ffffffff05050505
  | 1, 9 => 0x5555ffff00000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa0000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000fffcfffcff00ff00
  | 1, 10 => 0xfafafafafa00fa00000000000000000000000000000000000000000000000000ffffe0e0ffffe0e000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000000055ff55ff000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ffffffff333300000000000000000000000000000000000000000000000000000033003300330033
  | 1, 11 => 0xfaaafaaafaaafaaa00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33003300000000000000000000000000000000000000000000000000ff0f0000ff0f0000
  | 1, 12 => 0xf0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 1, 13 => 0x5050505050505050000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000fffffafafffffafa0000000000000000000000000000000000000000000000003030303030303030
  | 1, 14 => 0xeecceecceecceecc00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee
  | 1, 15 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000fff0fff0f0f0f0f000000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000f000f000f000f0
  | 2, 0 => 0x33330000333300000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 2, 1 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 2, 2 => 0xaa00aa00aa00aa000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ffffffccffffffcc0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0000000000000000000000000000000000000000000000000000000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x502410074010040c0540200c02004
  | 5, 0, 0 => 0x50043a050e286c1201030154220a008680aa0a03014321350500c02060aa82806010c035414090085c0aa0a0b0040c0550502402060aa82802050a04d42209008480aa11050242005502024020002a8241e0e068314140b008180aa04018040c055
  | 5, 0, 1 => 0x48040c0514a81002060284d41428138340aa11048041a2650500c02000328104a01030154220a0483448a0a048042a145048040c1511a81012060286541422008840aa0a018040c055050803a050ca828120803031414090f8340aa0a018043c0d5
  | 5, 0, 2 => 0x5080021d0aa8441409008c946209008180aa11050c01a0550500c020617a828120817035414090301432a11048b41a055050040c1509a82802060a8b1414090083456a0a018040a145018040c0511a8a812010681541422008180aa0a048182a195
  | 5, 0, 3 => 0x28123903015414090081c0aa0a0481428195048180a1911a8e012010681541401030146ea09070040c05508828020d1b282402050a08d41403008d40ca0a008180a2c50202402060aa82806060286541434008340aa03198040c055
  | 6, 0, 0 => 0x449c09068149ac0026028124b068158000a2502c020d02b000920a048040c056000449047008342ac0008824020d0291980011048041a0522b000220a04034181360004444010681446c00220281201068158000a048340a430cb000220a049081a1560002812410290032c001f82812011a8f9800111e824780d02b00076091d0340a236
  | 6, 0, 1 => 0x28ae01069040ac000882806012b1018000a01824020602b0007e04048041a056000240255069040ac002a0281201030158000a01804821d02b000120106854465360004414220081480c0005024021e06815800110502c020d0ab0002209040381a0c600044a409008342ac000508006010681580009008340a2328b00022092813c0a236
  | 6, 0, 2 => 0xfc14090290032c0005024020d0a9718003f0502402052db000b40a0481480196000281601069040ac00088041a150988d8001105024020d2cb0001409250041a156000fc14010301426c000502402152014d8005805024020602b00090470083482056000001409008182aa00050240205201458000a048040c050cb0007e090681432236
  | 6, 0, 3 => 0x281201069042ac003402802410284d8003f0519c020d02b000cc090083482646000281201329040ac000083482050988d8000a078041a0509b00022090681432236000284009008180ac00050040a400997180011050042a4009b000220900834c86360002812620681432c0030980120d028658000a048041a052fb000220a049780a5d6
  | 6, 0, 4 => 0x4414220681432c0008828dc01029018003f29024020d02b0001401068148613600028126d008180ac000500482052004d80011050240a400cb000d80a048040a40600044146b0681432c0035028120106815800110502402052db000120f070041a0560004414010301426c00088cc1201029018000a048041a0534b0007e0a048e41a056
  | 6, 0, 5 => 0x4462090081480c0008824020d029d98001104804ea0511b000b40a048041a15600028120d0a864a6c0024824020d3a08d80009008340c0511b000220a048e41a056000281201000180ac00050241a050c94580073048041a0511b000220a048040a7260004414030695832c00051c4120106855800112c024e0050cb000226f048340a196
  | 6, 0, 6 => 0x1f414090681432c00089f006010681580020048041a0511b000140d02864265c600044140d0a86426c001f82802052004d8000a141ec1a0529b0007e04048040c05600024020d0288ca6c002d02802052004d800110502402053d3000f20a048041a0560004414250081480c00051e01201068158003f05024020d0ab000ee0a048040a406
  | 6, 0, 7 => 0x1fc14090081480c00048041a0511a0d8000a14080020d02b000220a008148013600028060106958a6c00088280642068158003b05025040d02b000220a00834ac37600028440106814a6c0008829020d02a018000a069040a1909b0001420048040a406001fc12010681446c00050041a05099f980011198241a050cb000000a048040c055
  | 6, 0, 8 => 0x4414090681514c00050041a05099458003f05024028902b000220a2813c0a136001dc14090681432c00088c4120d0286580009008348205443000220a438041a056000450c010681426c00088241c010290180011378041a0509b0001428048040c0560021412010681446c001f8280601068558003b050e81a0509b000220a420740a196
  | 6, 0, 9 => 0x4412011a8f846c0005024100d208318000a04804820546b0001409008340a1c600028128c069040ac00088281275028658003f050340a1909b000ee58048041a056001241409069d032c00000280601030154000405024020602b0001409068180a1960004414250681432c00050041a150994d8001105025160d02b0001473048340a196
  | 6, 0, 10 => 0x44140d0286426c0008824020d02a518000a04820020602b000220a0493c0a9360002812410e81432c00490281201068158009105024020d0ab0001201480340a2360002840090681432c0008828020d02a3d8001105024028902b000220a04a381a056000fc1409008182ac00050241a050c94d8003b05024960d02b0006609008340a536
  | 6, 0, 11 => 0xfc14090403418c00088281201030558009a05024020d02b0002209070340a1960026414090081480c0018824020d0294d8004c05024020602b000223d04a600a406001a01409009042ac00050240206028318000900834821511b0007e0a4b8041a05600028120f008342ac0005258020d029458007f050241a050cb0012a0a048040a406
  | 6, 0, 12 => 0x28e6010681426c00088c4020d0284d8000a04804960602b0001409009d40a5360004412010681510c001f8293a010681580085050241a050cb0001409008180a2f60002812010685486c0008828120d4e0158000a048048215203000223d04a6c1a056000284a0106814a6c00088240a400c88d8003f052581a050cb00014090681432836
  | 6, 0, 13 => 0x148120d2081432c00428284a01068158005a050240215203000220a510041a0560004414570081480c00508281201068158000a008340a1329b000220a048d47c196000fc12010685446c00500281201068158001105004ea0509b00014091d0340a9f6001241401069d026c001f8280601068158000a008340c0509b000149e048041a056
  | 6, 0, 14 => 0x1fc14010681426c004c828120d0286580009250041a0511b0001201029004653600184c009008342ac00088281601029018000a04a401a050cb000000a048040a1450000012010301446a00050254a012081580009070041a0529b001480a048040c0560004490470081480c001f82812010a9018000a100041a0509b001460a048340a196
  | 6, 0, 15 => 0x4414090085480c00089f0120d0286580011330240264203000220a008340aa860002812011a8180ac00088040a400988d8001105140164f02b00014010681426836000281201068154ec00050244e01068158000a0483482150cb000f20a110041a0560004414283d8342ac0008824020d0a88d8003f05024020602b0001409009d54c056
  | 6, 1, 0 => 0x1c412010681446c0008828ae0d02865800ac0502402052030001409008342a5160004414092813c2ac0008828f60d02aad800112c02402700ab00022094c0340aaa600044de09008342ac001e8281201030158000a141ec1a4102b0001201069040a236000ec14091d0342ac0042828020d0284d8000a54824020d02b000c20a048040c056
  | 6, 1, 1 => 0x88296009040041ae00290041a410284d800110502c1a050cb000c009008340aaf600044a4090681432c000500c020d20959800112c15c020d02b0001409008340aae6000f4129806814a6c00089208e0d0286580011050046a3e09b0007e0a018040c0560002812080783418c001f828120d0a8658000a110041a4102b0007e0a048055a056
  | 6, 1, 2 => 0x441409590340ac001f828d6010681580011330241a640cb000220a049940a196000441a050c84c46c0005024940d028658000a04814801929b0009252048041a056000446609008342ac0000028120602865400b105024020602b0001401480340a136001f41409008342ac002d024020d0288d8000a008342a132e3000120d0286446536
  | 6, 1, 3 => 0xfc14092813c0ac0008828120d02ad98000a04ad4020d02b000220a142d01a056000441484008742ac0019824020d208158001105014801909b0007e6f048041a056000fc1422008340ac00520281201068bd8000a048041a0559b000220a018040c05600028120d02864b8c00050041a410a84d80011050241a150cb0007e0a048040a406
  | 6, 1, 4 => 0x281201068182ac00088284a01068558003f018041a0511b000140b008340a53600028e609008342ac0008aec120106815800ba050241a050cb000760a048040c056000297209008340ac005c02812010685580048238041a0529b001580a048340a19600028120d2081432c0005024020d3a2dd8000a2b8041a0529b000140900a240a516
  | 6, 1, 5 => 0x4414094601480c000502402650294d8000106814262329b0001409008340a516000c41201069040ac002902402bd068158003f0500c02052030002252008340a13600028e2090681432c0008824100d0608d8001143024020d02b000220a04af01a196000fc14010685426c001f828020d0a8b18000a42024020602b000a420048041a056
  | 6, 1, 6 => 0x4414010681588c006182812010681580000050040c0509a8001409009d482056000fc14090681432c00050801201068558001161024020d0ab000140900b041a0560016814090681432c0008828120806101800c005024020d02b00014250083482056000281201170340ac0008828120d5faf98000a048041a1529b000cc0900834c8536
  | 6, 1, 7 => 0x2812010685506c000882812ca068158001104838020d0ab000220a0494192056000299009008340ac0008b1c1201068158003f0502402050a30007e09008180a236000fc140900b180ac0008828020d0a84d8a40900b141a4102b8001409280040c0560002894010681426c000502402410e8558003f0500c020d17b00014010290026536
  | 6, 1, 8 => 0x28e60106814a2c000500c020d029458006804804820511b001220a048040a406002141409008342ac0005024020d02b35800111e894020d02b000120f008340a23600028020d2081426c00088f412cc0681580011050241a050cb000d80a048041a056000fc6209008340ac000882402152008d8000a048041a0565b0007e0a4b0041a156
  | 6, 1, 9 => 0x281a050c84ca6c003e828060106815800d1050240205203000225804a301a056000001420008740aa00051c4020d0284d80011050043a0568300012010681486236000fc14030681432c000480482052008d8000a048041a0567b000220a008340ace6000241c01069040ac001f82812013a8158003f018cc020d02b0002209008180a236
  | 6, 1, 10 => 0xfc14090301432c002d02402052008d8009905024020d0ab000223d04a601a15600044120138015aac00050240290068558000002024020602a8001409008340ad4600028120103014a2c00050240206028558000a04804cad302b0001409008601a056000fc140900b480ac001f82806011a83580052048041a410ab000b40a008340a136
  | 6, 1, 11 => 0x241a410286446c00050241e0d028658000a04a301a0529b0446609040041a0570004414090a90032c001e825300d20815800113e024020d0ab0007e0a008340a376001981409008180ac0008b60120d0286580091050241a050cb0001420048041a0560002812d7008340ac0008b5812010681580011048342a1911b0007e090081480236
  | 6, 1, 12 => 0x28120106815bcc0008828507b0290180011048040a4011b000220a0483418dd600370140906815b6c000882812060286580011358041a0511b0001403008340c056000441409008f9b4c006c828120102901800680502482050cb00014090403418536
  | 7, 0, 0 => 0x124220a048041a15700384220a048041a05700184220a048040a40700045c00a048041a057000441409008d40a407000447a09238041a05700028120106814ac537000447a09008340a237000441428008340a1370004414096f8041a057001842209008340a2370019814090083482057000441409008340ab77000fc220a048040a407000010a0a048041a0560004412011a8340a237
  | 7, 0, 1 => 0x12414090083482057000281208008340a53700044b00a048041a157000449058048041a05700044140900814c8407000441409008342a19700000a4090083482056000441403048041a15700044900a048340a19700000220a048046a3e6000447a0a048040a4070004414010681426e37000441409069040a197000441409710041a057000fc1409008340a517000fc1409008340a157
  | 7, 0, 2 => 0x441409008349e157000441428009ec1a057000441409008340a517000281201068141853700001320a048041a05600044140900b9c1a05700000223d04a601a056000441409008340add7000441409730041a05700000140900a401a056000fccc0a048041a05700045ca0a048041a057000447a66048041a0570002812014c0340a537000441409009ec0a407000441409720041a057
  | 7, 0, 3 => 0x220a0481480196000441208070041a05700000227c048041a0560004414010681418137000fc220a048340a197001601409008348205700045d20a048041a0570000014090083482156000441408008340a1370004414090681432137000441409008342a537000281201069040a19700000220906814322360002806090083482057000441409008357e057000441409008340ae87
  | 7, 0, 4 => 0x1507e0a048041a05700000220a049081a056000441409068740a197001842258048041a057000447a0a048340a197000441409008342aea7000441409280049e057001201409008340a5370002840090083482057000fc920a048041a05700184220a048340a1970004414091a8340a19700044cc0a048041a05700044140106814265c700044de0a048041a057000ec1409008e81a057
  | 7, 0, 5 => 0x2248238041a056000fcb00a048041a057000007e0a048041a15600045d60a048041a057000fc1409008340c05700184920a048041a057000447a58048041a05700044140906814c8197000fc1409008340a19700000220a2b8041a0560002812015e83482057000441401069040a137000fc1403048041a05700044140900af01a057000441497048041a057000ec2209008340a237
  | 7, 0, 6 => 0x441409008342a407000fc1409008349e057000fc1409008340a3e7000281201068142653700124220a048041a05700044149d048041a0570000012010681446536000ec220a048040a40700000220a058041a05600044b009008340a647000002252048041a056001a0220a048041a1570004414094b0340a197000450809008340a2370004414093d8340a197003b0220a048041a057
  | 7, 0, 7 => 0x2812011a8340a53700000220a048041a156088281247040041a058000002266048041a64600000220a04804ca056000441409008340a1970000022010681426236000001409250041a0560000014090081480536000441403048041a057001dc220a048041a05700150220a048041a057000441409008340aaa700000000a048040c055000fc1409008340a537000441484048040a407
  | 7, 0, 8 => 0x44620a048041a057000441409768041a057000441409009781a057000441409280040a4070004414011a8340a137000449c0a048340a1970004412011d0340a237000f41409008340a53700000220a00814801360004414090681432807001841409008340a537000fc220a008340a137000fc1409008340a747000441250008340a23700044b00a048041a057000001409008340a5c6
  | 7, 0, 9 => 0xec220a048340a197001fc220a048041a05700044140900af41a057000441409008342aef7000fcd00a048041a057000441409528041a057000441409660041a057000447a0a008340a137000441428048041a1570002812013d8340a537000441420048041a05700001580a048041a05600028120106814c853700184220a008340a1370002812ee00834820570000014090083482056
  | 7, 0, 10 => 0x441409008342af37000441409008340aab700000b40a048041a056000ec920a048041a057000001409068143253600028500900834820570004412010681446f27000441484048340a19700044140900b241a057000fc1409008340a407000001471048041a0560004414b0048041a05700045e20a048041a05700370220a048340a19700000220a04805780d60004414f0048041a057
  | 7, 0, 11 => 0x2812011aa401a057000441409008340af67000441409238040a40700044140900a601a157000441409040041a1570004414090081480237000441409069c00a197000441409280340a197088280609040041a058000281201069040a56700000220a0681432136003d4220a048041a057000441201068142a237000441481048340a197000007e0a048041a0560004414f4048041a057
  | 7, 0, 12 => 0x290809008340a53700044140900814808d70002812014c034820570002812080083482057000441409008340ad57003e4220a048041a05700044cc09008340a237000ec1409008340a537000441409770041a05700000220a048041a056000fc1428048041a0570004414091d0340a1970004414010681426f8700044140900bdc1a0570004414090081480e87000441409008142a407
  | 7, 0, 13 => 0x441409008f01a0570014814090083482057000441428048041a057000441484008340a137000441422048041a0570004414090081480fb700000220a048201a0c6000441409008348215700000220a04a301a0560004412010681446fa7000281201069040a0c7000ec220a008340a137000007e0a018041a05600044cc0a048040a40700044146b048041a05700264220a048041a057
  | 7, 0, 14 => 0x124220a048040a4070012014090083482057000440609008340a237000441409238340a197000fc1409040041a0570004414090681432237003f8220a048041a057000447a0900a601a057000281250008340a537000447a0a048201a057001242209008340a2370004412010681446fd70000014010681426536000441409008340aef70004414fc048041a05700044900a048041a157
  | 7, 0, 15 => 0x441403048040a407000fc220a048041a15700001220a048041a05600044140900a081a057001307e0a048041a057000441409008342a137000fc1409008340a0c7000441450008340a13700044b009008340a237000441409008342a2c7000002209008342a23600044140906afc0a197000007e0a048040c056000441409068142a197000441460048340a1970004412010681432237
  | 7, 1, 0 => 0x441409040041a057000441409008d41a15700044cc0a048340a197000001201069040a236000441428018041a057000001409078041a056000fc14090092c1a0570004412010681446537000fc1409008340a2f700044b00a048040a40700000220a048042a4060004412010693c0a237000441201068147c2370004414011d0340a1370004414ff048041a0570004414090081480197
  | 7, 1, 1 => 0x441409008340a937000001409008340a43600046020a048041a057000001409009040a406000441409008343a15700130220a048041a057000447a0a048041a15700044120106814e8237000441409210041a057000441409009d41a05700000220a048040c056000fc1409008348205700184220a048041a15700028120106814a700700000d00a0480482056000281201069040a137
  | 7, 1, 2 => 0xf414090083482057000441428049401a057000441409280046a057000281201068142a53700028120106814a7057000441409820041a057000441409818041a057000281247008340a5370004414090092c1a0570004414094b0041a157000441409009ec1a1570002812010681446537001841409008348205700044140900c081a05700044a40a048041a0570002812011a83482057
  | 7, 1, 3 => 0x441508048041a0570004414090081481077000441409008340ada700000b40a048040a406000441409008340b067000441403048340a197000441401068142a1370002812013d83482057001a02209008340a237000440633048041a057000281201069040a647002b0220a048041a057000007e09008340a236000441409008340a9f700124220a048340a197002907e0a048041a057
  | 7, 1, 4 => 0x220a141ec1a05600044cc0a008340a137000002209008340a2360004414090693c0a197000441409068147c19700290220a048041a057001847e0a048041a057000441409008340aaf700000c260048041a056000fc1409008d41a0570004414090681432db700044b00a048340a197000441201068148023700000220a048342a196000007e0a048040a406001981409008340a537
  | 7, 1, 5 => 0x1241409008340a53700000760a048e81a05600044140906814e819700046160a048041a05700428220a048041a05700000220a048040a40600000220a358041a05600044140906814325d700044140900c241a057000281208078041a057000fc220a048041a057000001409069040a196000fc7a0a048041a0570004414092f0340a1970004414090681432537000441403048046a0d7
  | 7, 1, 6 => 0x1409008340a51600000220a049409e056000447a0a048041a057000280609008340a537000441484048041a15700000220a018041a566000445009008340a237000441409008340a37700000225804804e005600184220a048041a05700000226f048041a05600000220a110041a05600044900a018041a057000ec220a048041a157000441409008d41a05700044b00a128041a057
  | 7, 1, 7 => 0x2908090083482057000441403008340a137001a0220a048340a197000461a0a048041a057000007e0a048340a19600044140900ad01a057000441428048040a40700430220a048041a057000ec14090083482057002c47e0a048041a057001601409008340a537000441450058041a057000001409008342a53600124220a008340a13700028120106814325370004414090681432be7
  | 7, 1, 8 => 0x4414010693c0a137000002233048041a056000441401068147c13700044140900814ac407000461c0a048041a05700044140906814324d700044140900834e0157000441409280041a15700000fa0a048041a0560004414090681480197000281250250041a05700044b00a008340a13700000140106814265c6000fc220a018041a05700000220a008342a1360004414010681432137
  | 7, 1, 9 => 0x441201068141823700044140106814e813700044140900c441a0570002812500083482057000fc760a048041a057000441403008343a057001610a0a048041a057000441208008340a237000290871048041a057000001401069040a13600000220a048340a1960004414010681426537000441409008e81a157002c4220a048041a05700028120106814a710700044150f048041a057
  | 7, 1, 10 => 0x441428048340a19700000ee0a048041a056000441409008141840700044140900a6c1a057000002231048041a05600244220a048041a057000441409040041a0c700046240a048041a05700044140900a600a407000441409040040a407000fc220a048040c057000441409460041a057000441409008340af87000fc1484048041a05700000220a420043a056000449c0a048041a057
  | 7, 1, 11 => 0x441484048041a057000441409008342b147000441513048041a057001a0220a008340a137000441409009941a05700000220a04804ea056000007e0a008340a13600370220a048041a057000441201069040a23700000920a048041a746000441467048041a057000ec220a048041a057000001409008340c05600000220a128041a05600044b00a048046a057000001473048041a056
  | 7, 1, 12 => 0x1409009043a0560004414098b0041a05700044900a048040a407000001420048041a056000fc1409008e81a0570004414010681480137000441460048041a157000001409008340a53600044140906814ac1970004412010681447067000441409008340ad07000441409238041a157000462a0a048041a057000441409008342a237000fc1409280041a05700028120106814a6f67
  | 7, 1, 13 => 0x1409008340a836000285009008340a537000002209070041a056000fc2209008340a2370004414094c0340a197000441409040340a197000441409280041a05700044cc0a048041a157001841409008e81a057000281201069040a15700000fe0a048041a056000281247008348205700000220a008340a136000441481048041a057000281201069040a2370004414010681427177
  | 7, 1, 14 => 0x4414090081480137000441409008340a63700044140906814181970000022090081480236000007e0a4b0041a056
  | 8, 0, 0 => 0xfc1409008340ac1105024020d029d1c000a048041a4102b0441409008340a5370882812010693c0ae1105024020d028f9c225805024020d02b800220a048041a1560882812010681432e110500c120106815c921105024020d02b844cc0a048041a057088281201068142ae1105180120106815c220a0491c020d02b8441409008340a237
  | 8, 0, 1 => 0x308441409008340ae1105024023506815c00110502402052030fc220a048041a0570882812010681426e0008824020d0288d8224805024020d02b844140900834820570882812010681418e1105024029806815c220a04820020d02b8441409008340a567088285009008340ae00088281201068158220a048041a052039a0220a048041a057
  | 8, 0, 2 => 0x441409008e81a057088281201069c00ae1105024a00106815c0011050041a0509b0001409008340a536088290809008340ae3b08828120106815c0011050241a050cb04414094b0041a0570882812013d8340ae1105024020d02991c220a048041a1d02b8447a0a048041a057
  | 9, 0, 0 => 0x220a048041a056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe007000000000000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000000001c0e000707b000000000000000000000000000000000000000000000000003ff0071ffc000000000000000000000000000000000000000000000000000000380fe0fc03f87b000000000000000000000000000000000000000000000000003800001c00000000000000000000000000000000000000000000000000000000070e1803e387800000000000000000000000000000000000000000000000000000e1c7e000707b
  | 0, 1 => 0x70fd8e00000000000000000000000000000000000000000000000000000000007000003e000000000000000000000000000000000000000000000000000000000e0070398077c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000038000000000000000000000000000000000000000000000000000003ff0001ffc000000000000000000000000000000000000000000000000000000380fe01c03f80000000000000000000000000000000000000000000000000000070fd8e3e3f7fb
  | 0, 2 => 0xe0070000000000000000000000000000000000000000000000000000000000380fe000038000000000000000000000000000000000000000000000000000003ffe3f1fff8f84000000000000000000000000000000000000000000000000003f1ff8ffffffff0000000000000000000000000000000000000000000000000007f01fe3fc07ff0000000000000000000000000000000000000000000000000000eff8e39bf883000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003811e0ff847f03
  | 0, 3 => 0x70e181c1c787f0000000000000000000000000000000000000000000000000000e1c700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071018e3fc07ff000000000000000000000000000000000000000000000000003ff0001c00000000000000000000000000000000000000000000000000000000071018e06400830000000000000000000000000000000000000000000000000038f1e7fc1c787f0000000000000000000000000000000000000000000000000000e1c7e0007000
  | 0, 4 => 0xee070003800000000000000000000000000000000000000000000000000000000e3f00038f84000000000000000000000000000000000000000000000000003800001c0000000000000000000000000000000000000000000000000000000038f0271c1c080400000000000000000000000000000000000000000000000000000fffe003ffff00000000000000000000000000000000000000000000000000380fe01c03f8000000000000000000000000000000000000000000000000000000e007000000000000000000000000000000000000000000000000000000000038efe71c03f800
  | 0, 5 => 0x1c0e00070000000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000000701e7e3e0787f00000000000000000000000000000000000000000000000000380e201c038800000000000000000000000000000000000000000000000000000001c0ffff8f84000000000000000000000000000000000000000000000000003ff0000003ffff00000000000000000000000000000000000000000000000000000ff8e003ffff000000000000000000000000000000000000000000000000003f0ff81fe3ff80
  | 0, 6 => 0x7f01f03fc07840000000000000000000000000000000000000000000000000007f1df03fc77840000000000000000000000000000000000000000000000000000e1c7e398777f00000000000000000000000000000000000000000000000000380fe003fc07ff000000000000000000000000000000000000000000000000003800001c000000000000000000000000000000000000000000000000000000003f1e381c6788f8000000000000000000000000000000000000000000000000003ff0001ffc00000000000000000000000000000000000000000000000000000000fe07e01f807f
  | 0, 7 => 0x3ffffffc03f8000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000003ffe181fff87800000000000000000000000000000000000000000000000000007000003e00000000000000000000000000000000000000000000000000000003fffffe3e3878000000000000000000000000000000000000000000000000000070e180000000000000000000000000000000000000000000000000000000000070e18000380000000000000000000000000000000000000000000000000000038e0071c000000
  | 0, 8 => 0x3800001c00000000000000000000000000000000000000000000000000000000000fffe003f8ff00000000000000000000000000000000000000000000000000000fffe003ffff000000000000000000000000000000000000000000000000003fffe71c03f800000000000000000000000000000000000000000000000000003f1ff8ffffffff00000000000000000000000000000000000000000000000000070e1803e387800000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000003f1ff8fc67f883
  | 0, 9 => 0x3800700000000000000000000000000000000000000000000000000003ff1e7fffc787f0000000000000000000000000000000000000000000000000038f0001c1c0000000000000000000000000000000000000000000000000000003fffffffe3ff8000000000000000000000000000000000000000000000000000070e18000380000000000000000000000000000000000000000000000000000007ee1f00000000000000000000000000000000000000000000000000000000003fffffe000707b000000000000000000000000000000000000000000000000003fffe01ffff800
  | 0, 10 => 0x380fe01c03f800000000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000000000efffe003ffff000000000000000000000000000000000000000000000000003ffffffffff800000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000003ff0071ffc00000000000000000000000000000000000000000000000000000000000003fc07ff0000000000000000000000000000000000000000000000000007ee1f03fb87fc
  | 0, 11 => 0x1f9bff7c0000000000000000000000000000000000000000000000000038f1e7ff9c7f7f0000000000000000000000000000000000000000000000000000e0070018007c0000000000000000000000000000000000000000000000000007f01fe0000000000000000000000000000000000000000000000000000000003f1ff8fc03f800000000000000000000000000000000000000000000000000003ffffffc67f883000000000000000000000000000000000000000000000000003ffe3f1fff8f84000000000000000000000000000000000000000000000000003ff0071ffc077c
  | 0, 12 => 0x380fe01f83ff00000000000000000000000000000000000000000000000000003ff1c0fffc707b0000000000000000000000000000000000000000000000000000e0070398077c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3f00038f840000000000000000000000000000000000000000000000000038f1e7e0000000000000000000000000000000000000000000000000000000003ffffffffc0000000000000000000000000000000000000000000000000000003ff00000000000
  | 0, 13 => 0x3ff0001ffc070000000000000000000000000000000000000000000000000000380fe0fc03f8030000000000000000000000000000000000000000000000000007ee1f03e38780000000000000000000000000000000000000000000000000003fffffe063808000000000000000000000000000000000000000000000000000380fe0fc03f800000000000000000000000000000000000000000000000000003ffffffc6788800000000000000000000000000000000000000000000000000000000003e3f7fb000000000000000000000000000000000000000000000000003fffffe398077c
  | 0, 14 => 0x3fffffe000000000000000000000000000000000000000000000000000000000000fe0e003f87b0000000000000000000000000000000000000000000000000000e0070398077c000000000000000000000000000000000000000000000000000001c0e000000000000000000000000000000000000000000000000000000000380fe01fffffff000000000000000000000000000000000000000000000000003f1ff8fc67f8830000000000000000000000000000000000000000000000000038efe7000000000000000000000000000000000000000000000000000000000000e00003980000
  | 0, 15 => 0x3fffffe00000000000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003ff0001ffc000000000000000000000000000000000000000000000000000000000e0000038000000000000000000000000000000000000000000000000000003f1ff8fc67f883000000000000000000000000000000000000000000000000003ffffffc03f800000000000000000000000000000000000000000000000000003f0ff8fc03f800
  | 1, 0 => 0x381fe0fc07f803000000000000000000000000000000000000000000000000003ff0181ffc0780000000000000000000000000000000000000000000000000003ff007000000000000000000000000000000000000000000000000000000000038efe71f9bff7c000000000000000000000000000000000000000000000000000000000398077c00000000000000000000000000000000000000000000000000070e18000000000000000000000000000000000000000000000000000000000038ffe7fc1ff87f000000000000000000000000000000000000000000000000003801e01c007800
  | 1, 1 => 0x7f01f03fc07ff0000000000000000000000000000000000000000000000000038f1e7fc1c787f00000000000000000000000000000000000000000000000000380fe01c03f80000000000000000000000000000000000000000000000000000070e1803e3878000000000000000000000000000000000000000000000000000000e00038387000000000000000000000000000000000000000000000000000038f1e7fc1c787f0000000000000000000000000000000000000000000000000000e00703fc07ff00000000000000000000000000000000000000000000000000000ff8e003ffff
  | 1, 2 => 0x380fe01c03f87800000000000000000000000000000000000000000000000000380fe000000000000000000000000000000000000000000000000000000000003fffffe000700300000000000000000000000000000000000000000000000000000fd8e003f7fb000000000000000000000000000000000000000000000000003811e0fc047803000000000000000000000000000000000000000000000000003ffffffc047803000000000000000000000000000000000000000000000000003ffffffc0000000000000000000000000000000000000000000000000000000000e1c7e0000000
  | 1, 3 => 0x1c1c787f0000000000000000000000000000000000000000000000000038efe7fc03f80000000000000000000000000000000000000000000000000000380fe0e000707b0000000000000000000000000000000000000000000000000038f1e7fc1c787f0000000000000000000000000000000000000000000000000007000003e00700000000000000000000000000000000000000000000000000003ff0071c000000000000000000000000000000000000000000000000000000003fffffe00380000000000000000000000000000000000000000000000000000007000003e00000
  | 1, 4 => 0x3fb87fc0000000000000000000000000000000000000000000000000000e007000000000000000000000000000000000000000000000000000000000007e00703f8077c000000000000000000000000000000000000000000000000003ffffffc03f87b000000000000000000000000000000000000000000000000003ffffffc1c000000000000000000000000000000000000000000000000000000380ff8fc03f883000000000000000000000000000000000000000000000000003fffffe003f883000000000000000000000000000000000000000000000000003fffffe0640083
  | 1, 5 => 0x3ffff000000000000000000000000000000000000000000000000000000001fffffff0000000000000000000000000000000000000000000000000000e00703800700000000000000000000000000000000000000000000000000003fffffe00070000000000000000000000000000000000000000000000000000000f007e01c007f000000000000000000000000000000000000000000000000000001e7e000787f00000000000000000000000000000000000000000000000000380fe01f9bff7c0000000000000000000000000000000000000000000000000007f01fe3fc07ff
  | 1, 6 => 0x1fff8f840000000000000000000000000000000000000000000000000038f1e7fc1c787f0000000000000000000000000000000000000000000000000007ee1f0003800000000000000000000000000000000000000000000000000000000e0000038000000000000000000000000000000000000000000000000000000000001ffc7fff0000000000000000000000000000000000000000000000000007000003e00700000000000000000000000000000000000000000000000000003fffffff9bff7c000000000000000000000000000000000000000000000000003801c0fc00707b
  | 1, 7 => 0x38f1e7fc1c787f000000000000000000000000000000000000000000000000000001c0e000707b0000000000000000000000000000000000000000000000000000e1c7e000707b000000000000000000000000000000000000000000000000000001c0e000707b000000000000000000000000000000000000000000000000003ff01f1ffc0784000000000000000000000000000000000000000000000000003ffffffc0078000000000000000000000000000000000000000000000000000038e0071c000000000000000000000000000000000000000000000000000000003ffffffc038800
  | 1, 8 => 0x3ff0271ffc08040000000000000000000000000000000000000000000000000000e007000000780000000000000000000000000000000000000000000000000007000003e000000000000000000000000000000000000000000000000000000007f00703fc077c000000000000000000000000000000000000000000000000003fffffe0038000000000000000000000000000000000000000000000000000003ff0071ffc07040000000000000000000000000000000000000000000000000000e00700000000000000000000000000000000000000000000000000000000003ffffffc1c0804
  | 1, 9 => 0x1fffffff0000000000000000000000000000000000000000000000000007e01f03f807fc000000000000000000000000000000000000000000000000000000001ffc077c000000000000000000000000000000000000000000000000000701c0e3e0707b0000000000000000000000000000000000000000000000000000000003ffffff00000000000000000000000000000000000000000000000000070e1803e000000000000000000000000000000000000000000000000000000000000003800700000000000000000000000000000000000000000000000000003fefff1c03f800
  | 1, 10 => 0x70fd8e003f000000000000000000000000000000000000000000000000000003ff0001ffc070000000000000000000000000000000000000000000000000000000ff8e003f883000000000000000000000000000000000000000000000000000000001fff8fff0000000000000000000000000000000000000000000000000000e007000000000000000000000000000000000000000000000000000000000000e00703980000000000000000000000000000000000000000000000000000003ffffffc64000000000000000000000000000000000000000000000000000000071018e0640083
  | 1, 11 => 0xfc0e003f07b000000000000000000000000000000000000000000000000000000000398777f0000000000000000000000000000000000000000000000000038f0271c1c0804000000000000000000000000000000000000000000000000003ffffffc1c787f0000000000000000000000000000000000000000000000000038f1e7e0000000000000000000000000000000000000000000000000000000003f1e381c678880000000000000000000000000000000000000000000000000003ffffffc03f8000000000000000000000000000000000000000000000000000038f0001c1c0000
  | 1, 12 => 0xe000383870000000000000000000000000000000000000000000000000000070fd803e3f780000000000000000000000000000000000000000000000000003ff1c0fffc00000000000000000000000000000000000000000000000000000007efdfe3fbf7ff0000000000000000000000000000000000000000000000000000e0070398077c00000000000000000000000000000000000000000000000000070fd8e000707b000000000000000000000000000000000000000000000000003fffffe3e3f7fb000000000000000000000000000000000000000000000000003ffe1803e38780
  | 1, 13 => 0x70e1803e387800000000000000000000000000000000000000000000000000007ee1f03e3878000000000000000000000000000000000000000000000000000070e1803e387f8000000000000000000000000000000000000000000000000003fffffe3e00000000000000000000000000000000000000000000000000000003ff0001ffc0078000000000000000000000000000000000000000000000000003ffe3f00000000000000000000000000000000000000000000000000000000003fffd8fffff7fb00000000000000000000000000000000000000000000000000070e1800638080
  | 1, 14 => 0xe1c70398777c0000000000000000000000000000000000000000000000000000000003e38780000000000000000000000000000000000000000000000000003fffffe398777f000000000000000000000000000000000000000000000000003f0ff8ffe3fffb000000000000000000000000000000000000000000000000003ff0001ffc000000000000000000000000000000000000000000000000000000000fffe0000000000000000000000000000000000000000000000000000000003fffe0fffff87b0000000000000000000000000000000000000000000000000038efe7ff9bff7f
  | 1, 15 => 0x3f0ff81c03f800000000000000000000000000000000000000000000000000003ffffffffc077c000000000000000000000000000000000000000000000000000001c0e000707b000000000000000000000000000000000000000000000000003f0ff803e38780000000000000000000000000000000000000000000000000000001c0e0007003000000000000000000000000000000000000000000000000000000070000077c000000000000000000000000000000000000000000000000003ffffffffc707b0000000000000000000000000000000000000000000000000007001803e00780
  | 2, 0 => 0x3f10001c64000000000000000000000000000000000000000000000000000000000e1800038780000000000000000000000000000000000000000000000000000000001ffc00000000000000000000000000000000000000000000000000000000ee07039b877c00000000000000000000000000000000000000000000000000070fd8e3e38780000000000000000000000000000000000000000000000000000001c0e380777b000000000000000000000000000000000000000000000000003ff1c0e000707b000000000000000000000000000000000000000000000000000000000000707b
  | 2, 1 => 0x38e0071f98077c000000000000000000000000000000000000000000000000003ffe1f1fff87fc000000000000000000000000000000000000000000000000003ff1c7fffc777f000000000000000000000000000000000000000000000000003fffffffff8780000000000000000000000000000000000000000000000000003ffff81fffff80000000000000000000000000000000000000000000000000003fffffe3fb87fc0000000000000000000000000000000000000000000000000000e1c0e398707b000000000000000000000000000000000000000000000000003fefff1ffbfffc
  | 2, 2 => 0xe000007b0000000000000000000000000000000000000000000000000007ee1803fb8780000000000000000000000000000000000000000000000000003fffe71fffff7c0000000000000000000000000000000000000000000000000000e00703980704000000000000000000000000000000000000000000000000003f0e181fe38780000000000000000000000000000000000000000000000000003ffe181ffc000000000000000000000000000000000000000000000000000000070e1803e00000000000000000000000000000000000000000000000000000000000001c03f800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x13e6ff6bb1bfdd0000000000000000000000000000000000000000000000000012e4772b111e54000000000000000000000000000000000000000000000000000933c9e4acf1fb000000000000000000000000000000000000000000000000003ffd77bfff5e76000000000000000000000000000000000000000000000000003dbfedfdfffbff000000000000000000000000000000000000000000000000003dbd65bdff5a7600000000000000000000000000000000000000000000000000274e9a53e3a789000000000000000000000000000000000000000000000000001bf7ffefbdffff
  | 0, 1 => 0x2f7fdbe2000440000000000000000000000000000000000000000000000000002f790097ee40220000000000000000000000000000000000000000000000000012e4772b991f7c0000000000000000000000000000000000000000000000000001028840a0a18900000000000000000000000000000000000000000000000000348ee41953ba14000000000000000000000000000000000000000000000000003ff9009ffe4022000000000000000000000000000000000000000000000000003c8fe41d53fa14000000000000000000000000000000000000000000000000002f7fdbf7eff7fb
  | 0, 2 => 0x13e6ff6b11be54000000000000000000000000000000000000000000000000003c8fe41143a2000000000000000000000000000000000000000000000000000036cc361b530e04000000000000000000000000000000000000000000000000002d1b88d4eee1ab0000000000000000000000000000000000000000000000000003701be2ac05eb0000000000000000000000000000000000000000000000000012e2884b98a0a1000000000000000000000000000000000000000000000000003fffffe2000440000000000000000000000000000000000000000000000000000a55128785470a
  | 0, 3 => 0x274e9a4e1c5c36000000000000000000000000000000000000000000000000001ae7f72600f4500000000000000000000000000000000000000000000000000010846409111a1400000000000000000000000000000000000000000000000000011008c0ac01ab000000000000000000000000000000000000000000000000003ff9009ffe40220000000000000000000000000000000000000000000000000011946cc9351a970000000000000000000000000000000000000000000000000018b165ac1c5876000000000000000000000000000000000000000000000000001bf7ffef11fe54
  | 0, 4 => 0x36eef73343a6400000000000000000000000000000000000000000000000000009353684ad4e26000000000000000000000000000000000000000000000000003c8d641d535a14000000000000000000000000000000000000000000000000001182ac48b0a98d000000000000000000000000000000000000000000000000000006ff6001bfdd000000000000000000000000000000000000000000000000003d8fec5df3fb9d0000000000000000000000000000000000000000000000000012e4772b911f5c000000000000000000000000000000000000000000000000003eeff73f53fe54
  | 0, 5 => 0x933c9e400f0500000000000000000000000000000000000000000000000000013e6ff62a0a5c90000000000000000000000000000000000000000000000000027486533e2185400000000000000000000000000000000000000000000000000348c2419530a04000000000000000000000000000000000000000000000000000933c9f9530a44000000000000000000000000000000000000000000000000003ff9008201bb9d000000000000000000000000000000000000000000000000000002884000a189000000000000000000000000000000000000000000000000003fcffe5ff3ff9d
  | 0, 6 => 0x2401202000400000000000000000000000000000000000000000000000000000a43d20600f410000000000000000000000000000000000000000000000000001bf7ffefbdffff000000000000000000000000000000000000000000000000003c8fe400ac01ab000000000000000000000000000000000000000000000000003db9009dfe40220000000000000000000000000000000000000000000000000024284130ca1178000000000000000000000000000000000000000000000000003ffb88dffee1ab00000000000000000000000000000000000000000000000000243e81b14fa262
  | 0, 7 => 0x3fffffff53fe540000000000000000000000000000000000000000000000000000204120881178000000000000000000000000000000000000000000000000003fff9adfffe7ab00000000000000000000000000000000000000000000000000274a8853e2a189000000000000000000000000000000000000000000000000003ffffff3e3a7c900000000000000000000000000000000000000000000000000274e9a4200040000000000000000000000000000000000000000000000000000274e9a53e3a789000000000000000000000000000000000000000000000000003ffd77bffe4462
  | 0, 8 => 0x3c89001d524000000000000000000000000000000000000000000000000000000002ed6000b8d50000000000000000000000000000000000000000000000000000047720011e54000000000000000000000000000000000000000000000000003ffff7bf53fe54000000000000000000000000000000000000000000000000002d1b88ddfffbbf0000000000000000000000000000000000000000000000000037cefe5bf3bf9d0000000000000000000000000000000000000000000000000012e47722000440000000000000000000000000000000000000000000000000002d1b88d466e083
  | 0, 9 => 0x2441203810708000000000000000000000000000000000000000000000000003ff965bffe58760000000000000000000000000000000000000000000000000018b1008c1c4022000000000000000000000000000000000000000000000000003ffffffff3ffdd00000000000000000000000000000000000000000000000000274e9a5343a6000000000000000000000000000000000000000000000000000037eeff62000440000000000000000000000000000000000000000000000000003fffffe6acf5fb000000000000000000000000000000000000000000000000003fffe49ffffa36
  | 0, 10 => 0x3dbfe49dfffa36000000000000000000000000000000000000000000000000000803c00400f0100000000000000000000000000000000000000000000000000012e6ff6201bfdd000000000000000000000000000000000000000000000000003ffffffffffe76000000000000000000000000000000000000000000000000000000001dfffbbf000000000000000000000000000000000000000000000000003ffd77bffe44620000000000000000000000000000000000000000000000000000000000ac01ab0000000000000000000000000000000000000000000000000037eeff7bfbbffd
  | 0, 11 => 0x1ddbfb3c000000000000000000000000000000000000000000000000001af577af9d5f7e0000000000000000000000000000000000000000000000000010a065281818740000000000000000000000000000000000000000000000000003701be2000440000000000000000000000000000000000000000000000000002d1b88d442e000000000000000000000000000000000000000000000000000003ffffff666e4c30000000000000000000000000000000000000000000000000026481212420400000000000000000000000000000000000000000000000000003ffd77bfff5f7e
  | 0, 12 => 0x3ecff61fd3ff1c000000000000000000000000000000000000000000000000003ffbc9fffef1fb000000000000000000000000000000000000000000000000001bf577afbd5f7e0000000000000000000000000000000000000000000000000009310084ac40220000000000000000000000000000000000000000000000000000043600010e04000000000000000000000000000000000000000000000000001af577a2000440000000000000000000000000000000000000000000000000003ffffffffe4462000000000000000000000000000000000000000000000000003ff90082000000
  | 0, 13 => 0x3ffd129fff472a000000000000000000000000000000000000000000000000003d9fecdd77fa970000000000000000000000000000000000000000000000000037eeff7bf3bfdd000000000000000000000000000000000000000000000000003ffffff262a4c1000000000000000000000000000000000000000000000000003dbfedfd53fa54000000000000000000000000000000000000000000000000003ffffff24204400000000000000000000000000000000000000000000000000000000015eff3bb000000000000000000000000000000000000000000000000003fffffeb991f7c
  | 0, 14 => 0x3fffffe6ac4462000000000000000000000000000000000000000000000000000006ed6001bbdd0000000000000000000000000000000000000000000000000013e6ff6bb9bffd000000000000000000000000000000000000000000000000000933c9e0000040000000000000000000000000000000000000000000000000003c8fe41dfffbbf00000000000000000000000000000000000000000000000000240a885042a081000000000000000000000000000000000000000000000000003eeff7220004400000000000000000000000000000000000000000000000000012e0000b980020
  | 0, 15 => 0x3fffffe2a0a5c90000000000000000000000000000000000000000000000000002601322000440000000000000000000000000000000000000000000000000003fffffeb111e54000000000000000000000000000000000000000000000000003ffd649fff5a3600000000000000000000000000000000000000000000000000240e801143a200000000000000000000000000000000000000000000000000002c190094464002000000000000000000000000000000000000000000000000003ffffffff3ffdd000000000000000000000000000000000000000000000000003fffffff53fe54
  | 1, 0 => 0x3c9fe49d57fa16000000000000000000000000000000000000000000000000003ff91adffe45ab000000000000000000000000000000000000000000000000003ffd77a2000440000000000000000000000000000000000000000000000000003eeff73fdbff7c0000000000000000000000000000000000000000000000000000000009991b3c00000000000000000000000000000000000000000000000000274e9a42a0a589000000000000000000000000000000000000000000000000003cbfe5bd5ffa76000000000000000000000000000000000000000000000000001881640c105814
  | 1, 1 => 0x2401202ac05ab0000000000000000000000000000000000000000000000000018b565ad1d5a76000000000000000000000000000000000000000000000000002c0b801442e000000000000000000000000000000000000000000000000000002f7f9ad7efe7ab00000000000000000000000000000000000000000000000000274e9a53e3a78900000000000000000000000000000000000000000000000000108065281018540000000000000000000000000000000000000000000000000012e4772bbd1fff000000000000000000000000000000000000000000000000000002884001bb9d
  | 1, 2 => 0x3cafe53ddbfb7c000000000000000000000000000000000000000000000000003c8fe400000000000000000000000000000000000000000000000000000000003fffffe624e4c3000000000000000000000000000000000000000000000000000006db6001b7d90000000000000000000000000000000000000000000000000008110084044002000000000000000000000000000000000000000000000000003fffffe6044442000000000000000000000000000000000000000000000000003fffffff524440000000000000000000000000000000000000000000000000001bf7ffe2000440
  | 1, 3 => 0xc1c5836000000000000000000000000000000000000000000000000003fffffff53fe54000000000000000000000000000000000000000000000000003dbfede4acf1fb0000000000000000000000000000000000000000000000000019b165acbc587600000000000000000000000000000000000000000000000000274c1213e30708000000000000000000000000000000000000000000000000003ffd77bf535e54000000000000000000000000000000000000000000000000003ffffff343a6400000000000000000000000000000000000000000000000000027480013e20000
  | 1, 4 => 0x19fbbbbd0000000000000000000000000000000000000000000000000013e6ff620004400000000000000000000000000000000000000000000000000037ec773bfb1f7c000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffee1c4462000000000000000000000000000000000000000000000000003c8fec5d53fa95000000000000000000000000000000000000000000000000003fffffe200a4c1000000000000000000000000000000000000000000000000003fffffe22404c3
  | 1, 5 => 0x1bb9d000000000000000000000000000000000000000000000000000000001d5f5a360000000000000000000000000000000000000000000000000012e4772b911f5c000000000000000000000000000000000000000000000000003fffffe600f45000000000000000000000000000000000000000000000000000003001a00c00620000000000000000000000000000000000000000000000000000006520001854000000000000000000000000000000000000000000000000003c8fe41ddbfb3c00000000000000000000000000000000000000000000000000027013a20c0462
  | 1, 6 => 0x19530a0400000000000000000000000000000000000000000000000000083101a40c40620000000000000000000000000000000000000000000000000037eeff7b53be5400000000000000000000000000000000000000000000000000250e8851e3a389000000000000000000000000000000000000000000000000000000000cbc59bf00000000000000000000000000000000000000000000000000274e9a53e3a789000000000000000000000000000000000000000000000000003fffffffdbff7c000000000000000000000000000000000000000000000000003dbbc9fdfef1fb
  | 1, 7 => 0x19b3edecbcf9ff00000000000000000000000000000000000000000000000000083141a40c5072000000000000000000000000000000000000000000000000001bf7ffe6acf5fb0000000000000000000000000000000000000000000000000019b7ededbdfbff000000000000000000000000000000000000000000000000003ff9129ffe4422000000000000000000000000000000000000000000000000003fffffee105c54000000000000000000000000000000000000000000000000003eed773f524440000000000000000000000000000000000000000000000000003ffffffb530e44
  | 1, 8 => 0x3ff9249ffe48260000000000000000000000000000000000000000000000000012e4772b991f7c00000000000000000000000000000000000000000000000000274c1213e2040000000000000000000000000000000000000000000000000000037013a2ac056a000000000000000000000000000000000000000000000000003ffffff3e3a7c9000000000000000000000000000000000000000000000000003ffd369fff4e26000000000000000000000000000000000000000000000000001bf577a6ac4462000000000000000000000000000000000000000000000000003fffffea100c44
  | 1, 9 => 0x1953bb9d0000000000000000000000000000000000000000000000000003601b62a805e9000000000000000000000000000000000000000000000000000000001dff5b3e000000000000000000000000000000000000000000000000002f7bc9f7eef1fb0000000000000000000000000000000000000000000000000000000000adbbbf00000000000000000000000000000000000000000000000000274e9a53e2a5890000000000000000000000000000000000000000000000000003469a43a1a789000000000000000000000000000000000000000000000000003fefff7f53fe54
  | 1, 10 => 0x2f7fdbf743f650000000000000000000000000000000000000000000000000003fff9adfffe7ab000000000000000000000000000000000000000000000000000002884000a0810000000000000000000000000000000000000000000000000000000019ff0baf000000000000000000000000000000000000000000000000001bf577a20004400000000000000000000000000000000000000000000000000012e4772b991e74000000000000000000000000000000000000000000000000003ffffff666444200000000000000000000000000000000000000000000000000011008c0240083
  | 1, 11 => 0x2d3fc9f5eff3fb000000000000000000000000000000000000000000000000000000000dbdfbbf0000000000000000000000000000000000000000000000000010802408100804000000000000000000000000000000000000000000000000003fffffee1c5c760000000000000000000000000000000000000000000000000018b165a00000400000000000000000000000000000000000000000000000000024080010420000000000000000000000000000000000000000000000000000003ffffff642e440000000000000000000000000000000000000000000000000003cb9009d5e4022
  | 1, 12 => 0x264e9213c3a708000000000000000000000000000000000000000000000000002f4fda57e3f799000000000000000000000000000000000000000000000000003ffbc9fffe4062000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000002601322880568000000000000000000000000000000000000000000000000002f7fdbe6acf5fb000000000000000000000000000000000000000000000000003ffffff7eff7fb000000000000000000000000000000000000000000000000003fff9ad3e3a789
  | 1, 13 => 0x264c12134306000000000000000000000000000000000000000000000000000037eeff73e3a7c900000000000000000000000000000000000000000000000000276edb73ebb7f9000000000000000000000000000000000000000000000000003ffffff3e20440000000000000000000000000000000000000000000000000003ff941bffe517a0000000000000000000000000000000000000000000000000036cc3602000400000000000000000000000000000000000000000000000000003fffdbfffff7fb00000000000000000000000000000000000000000000000000250a885062a081
  | 1, 14 => 0x1ae7f72f99ff7c0000000000000000000000000000000000000000000000000000000011e3a389000000000000000000000000000000000000000000000000003fffffefbdffff000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000036c8001b520000000000000000000000000000000000000000000000000000000006ff60000440000000000000000000000000000000000000000000000000003fffedfffffbff000000000000000000000000000000000000000000000000003fffffffffffff
  | 1, 15 => 0x3fcffe5f53fe14000000000000000000000000000000000000000000000000003fffffffff5f7e000000000000000000000000000000000000000000000000000002c96000b1d9000000000000000000000000000000000000000000000000003fcffe53e3a78900000000000000000000000000000000000000000000000000091388c424e0830000000000000000000000000000000000000000000000000000047720011f5c000000000000000000000000000000000000000000000000003ffffffffef5fb0000000000000000000000000000000000000000000000000003401a42a00589
  | 2, 0 => 0x2d1900946640020000000000000000000000000000000000000000000000000000069a4001a789000000000000000000000000000000000000000000000000000000001dfe40220000000000000000000000000000000000000000000000000036eef73bdbbf7c000000000000000000000000000000000000000000000000002f7fdbf3e3a7c9000000000000000000000000000000000000000000000000000b77dbe7adf7fb000000000000000000000000000000000000000000000000003ffbc9e6acf1fb0000000000000000000000000000000000000000000000000000000004acf1bb
  | 2, 1 => 0x3eed773fdb5f7c000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffe7eb000000000000000000000000000000000000000000000000003ffffedfffffbf000000000000000000000000000000000000000000000000003ffffffbfbbffd000000000000000000000000000000000000000000000000001bf3c9efbcf1fb000000000000000000000000000000000000000000000000003fefff7ffbfffd
  | 2, 2 => 0x13009e0ac01eb0000000000000000000000000000000000000000000000000037ee9a5bfba7a9000000000000000000000000000000000000000000000000003ffff7bfffff7e0000000000000000000000000000000000000000000000000012c4360b110e04000000000000000000000000000000000000000000000000003fcf9a5ff3e789000000000000000000000000000000000000000000000000003fff9adffe442200000000000000000000000000000000000000000000000000274e9a53e20400000000000000000000000000000000000000000000000000000000001d53fa14
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 280 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 280 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 280 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 42
  | 6 => 426
  | 7 => 332
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdb92cd96
  | 5, 0 => 0xfb2fe5cfeeadb1cbea4e0797e7ed7403e1896a18d6259841cf2c7871c9df941cc68395dfc335d006b54d50dcb30f7acfab27ffeca6c20c1aa3d81e59a185decca01afe04993905508f2a78b98ea85e138c7bd40d8934b05786fa8b3f82737e708123751180e23d5280a8685d792d3014739ceaab61ac930a5741e7cb421620ee3a52abc939fd9ac73132aa222c254f33283437ae13e3ec9a0de86a380d2e6375039c309b0077eb97
  | 6, 0 => 0x281d34a226aab89b264570c0262f9faf25382dc523a8da9422a9ae1b226fc5be223769d321d6d258213fea012014b8841e9e501c1df000af1d8f6b0b1d7550671ba8fd461a99516319b9c86819264f941914119e18daa2e4184d71d4178028051746a36f1736d9ea1658ec56162c9eb5155cfaf415459a96153315f214f8a440149a449b13b13c8e12f0520212ded9d71274662d1204e72a11fe555911b98b45112e07290ff0cdce0f323d150eccb7400d8687440d8147990ce8d0e80c5be1980b0b4f750a69a9b209c80e5009309006071ebcc606057a0605eb79380567fa51045182dd0446c5820438fa7d02c256eb01eb76ea01766d8100f8abef00ae9518
  | 6, 1 => 0x45ba5e4844e317154421a80f43df8d0243a5743a4396e0ce431499bb41dc42dd4197cdb1417c5d4240d7902040c032964090fe9340710ef03f8b2cfe3f313b653ecd8cab3ebf5c103eb076c03e51fe3b3d7b1e3a3d4cb9023d4337b83d3209773cc117773c394efb3bcc4b8e3b2a790d3b0fb5c53a7feac33a75cc833a4ffc3c395f96ae3952b44c38650d42371fff31344e166f340c055d33c6beda3387c5c4334f6f943342c8b8332ff082332ee49d3315ebf5316c6b9a30f8d5e330711f752f2b863b2ef39fb92e717f782e00a7792d6ecb4f2cd85ddb2c41083f2c05dd8b2bf0eb492bdf030a2b8ad2742ae6e8e629c9f84529c5e2c3298caa2528d427a8
  | 6, 2 => 0x74ab750f7490922e74289a00736c3eab7289d0a07273e69971c71b6c714ed3936ff442ca6fa458616f6f1e626ef970426eaf552a6cef22496cd020406c5e9d6669f194fb69904ec9698d9ae06624a08365d9020164f83f64641272976377836d62c7ad3b628562b16066b6f45ffff2a65fc0b0f55fae7b465f734c1e5f7311865ef83f6a5dd275755d9e8de65b40b6ca5a75721d5a2cc3f459cbf0e059af2fc2586d653b55e273725574e661547db4535391b86c536fffd451e678cd509b8e21506927074fce462c4eb232304e7421054c9e5ede4b3676fe4b3060ba4b2d2a54499b5245492e513d48ea4972481af5714813697147a969a64798997146f8474e
  | 6, 3 => 0xa14b3ead9f9fff0e9eeb47399ed629319eaa44479e5b2f2f9dccd3d09d7ab9039ccbcd469c8fa0169b9ffdd59a992eb798914663988f9e29977621a496f81bce96221b2195d47bb295acd284958d3b069588eb7e9517e5e994a90c63934f2dc49347c9399309a0c392db9ffa92c42ceb91168d709081cf048fd91ed38fc4b2748f7d1bab8e6a85208d66d5738d5a4cea8d52ba738ce835058ce6acb38c8712ec8b4eeeb38a2f0bc189f2d53c89e9d6fb89befd4b8990c85b88dd4a2e88d6051288ad1ada87f329e787428a3186b551a785eecf4985785a4183ee054e81c5f90d80e86ade805b18457b113dd27a32935a7a2269da79e207807998894b764d3db5
  | 6, 4 => 0xc2c8facfc2c2898fc13bbc25c060a091bebd2cbbbde10f89bd73b301bd31a824bd15572dbcb5f9c4bc2067d6bc0e880fbbf93119bbf07120bbc01f92bb9554cdbad36796b9b6ab6ab9720104b9695cedb9653685b95247afb92f5c87b864fe22b7b15b21b749d50ab6eb0984b68d3f41b63ea31cb623d16eb6187b80b6142983b574c2ceb53b688ab1d2b0c0b0b62913b06d94bcb061798eb03b1c5fb03a9b5baf81c9c5af47659caec5bf2eaeb1faadadc5e519ad975e97acd99b96ab84b865aa939139aa4ba25ea99d6bb8a97bfd23a89a1b07a77709d8a768b603a70aed3fa5c26085a4d36ceca4a447efa406231da2669114a24f97f8a1eb8460a1ea4d8d
  | 6, 5 => 0xe7a0eca9e72b8cd8e6ec081be6a6f0d6e6882431e6527f1ce5a19da1e59a4bdce55c65b4e4e004dee4db98e8e458c67ce3dba162e3b3e221e33f4fa2e2295a12e17cf3aae0b0c46fde6c73e5de3480bcdcc9e4eedc2b4731dc240b61db2c04c2d9a8cf76d96a2915d947d6bcd9084f52d8f58235d76d37a2d6c8ee69d6a61754d6906cdfd668ef51d5b44c55d45296d2d1592998d11892ced000bef7cf85ba7fcf6ae6fbcf57e870cf0466b0ce5092a5ce46ef54ce0223a2cdef7705cd9720e3ccdc6cc3cc3dbb03cbebf870cb7a0fdfcb5387c3ca9741c3ca011952c9e6e84dc9c932d0c9c2936fc89d7b8fc87f2059c87d0e7ec6fa342cc52d6e65c3822ec6
  | 6, 6 => 0xffe602bdffca90a9ff4be028feff5658fd76da79fd73a413fd03f230fb6d2ecffad3ffe0fa9321d7f9f0e2f7f9963cc4f77c0b91f760f6a9f75d89f6f7235527f65e2a99f61649e1f5d67a05f4b1393ef49b75c0f3d51d2df389f601f36d449cf2cd7906f25dce30ef8bcdfbee8b42baee39e296ee12c54ded575de8ed41d198ed1d96d0ec6f887bebb11d6bea72c138e9c4540fe95e0499e9378b9ce811d19ee7f44a52e7c6b1e2
  | 7, 0 => 0x28f2496d26b60929257200952563fe19250869ae25029ba324c4815c23bebf21237a559e2358f6eb2315feea22f2b3902222d26421da3c20212bd5321dbf2e791c91f0b51c7f660e1b96e86119728323196926bf19570811194d07b418bc18ae189246be186b8f5c17a485a0168319a4167ebc1d161ad833159b56a614c25be7147387c813ec0a33131d3b54129b1125122bc8a9108cbea20f88aeee0f52f7e70e62c7b30db3a33c0d359d660d31a8270c23ba7d0c11c00d0c0c577e0b0770120ae68dfb09c8d28f0954eda1082f241e07cb403407540f080626d89105a02dba0544cdf60499b2c1046cf47e0402104d0346c6ec02f5fddb0122554d002f4827
  | 7, 1 => 0x5b8b47325ab5abb15a24f22f59bf3e13595bb8d458871ddb57c4634856713ef9563d6c9d563a3637560409b255e7a0d6538ed0be5310cae852c780f0526f455b5164663951529dc450d632f750c1bb7d4f85907a4e31041e4def43ed4d2f3c8a4cfebf194c9baf514c50a0f34c1021324b8b4c2a4b550f714b36c4a049c137dd47e56217479295b9470ecdb246d95771452bb7f644efaef6448b58424488eff644333198417604ab4133469f40fd5c89400015073f1911403e22f7d83cd4cbae3c5cd0913c05e1c63b9517d93b8c25f938495668375c328c36c151b13661bf253578c84e34d1c21a33513a6030a941483092a0e22cf45da32cc710002cbbaac6
  | 7, 2 => 0x94ffe11f9492ddb29437159c92a935379244de839242763791ffdd0791869cbe911bcb618ff96af68a713de388ac1915878389bf8695eaf1868acfaf85db428985cf5b4385a3bc0f84613cd4831991368302b3d682f7f5b381a9d2f78130b34b80b185227f2d59fd7dd7bdf57dc3c7c37ac3e10879ff8fe979fc07f67858dcaa7547f2db74b31bd76f1f7e7a6cb455396c96dad26bf88c416bee9c076bbf6b7e6a801d696986998d68f8c50e6874221a67e36ec2679b211f67108e52664a2e4d6608c4136430b85d62a89ff762a0b64a62615f4b62125aeb61b0ce8d603fd0126001d5a75faaa4325eec2d245e4f53365e4e7aea5db7a25f5d017f515bcd8fcd
  | 7, 3 => 0xc3827a75c3101f35c169a7a0c0a94172c09467eac08ae272c088584abfb0bb14bb5f66ffba2b822db8e919f6b8b93da7b83b37d1b7aa7e56b6e02c80b5ec2866b37b151bb275c1e6b259a973b158ad0fb14a7c74b0bd8805b0316723afe37ca7af0a244eadf473f8ac584a90ab7128a0aabb0592aa7319c3aa6baa8ba8ff6b76a837e8f9a6ea9da8a5dd0329a5937c4ea42a80b8a4234630a3dc3944a3bebdf8a3091510a304b735a0e18795a07a6a93a022680c9f33e81a9f1f0e929e60f45a9de491ff9dd97e959ca6bdbc9bea8a5f9b2df4969b0e758499d4553f98fd6fd79839f57d97eea95497941ecf976de83c96f519d9967edfc8966e67f095d3ae31
  | 7, 4 => 0xf7e1aeb9f75ba0adf303c3f4f29bf981f071128bf05ab396efb5a3deeee8ad45eeca28f2ee9b0dd6ec58a0dbec01c0ebebf3dd49eb05af72eace13c6eaac3b0be9e3dfc4e9430aa7e8f3ed30e7311744e72b167be666e665e5f93c5de50d18f3e45de151e4386609e3412cc1e1d16d94e183f5d5e010dfbade7c5035dd21c15adccedae9dc5b1b28dc06615adb7c6105db4ac3addabcacbbda5e734eda067d68d982c8fbd916e5cfd80e38fad7fdd228d7dfee19d71460e3d6a4388cd5f72ec6d2b37aa2ced40b9ccdc8ba32cd7353edca94fea2c9d81675c9ad816cc972257ac90dcec6c87c4895c8357a45c708d5a6c68acfd0c629c73fc4cca2acc43bc065
  | 7, 5 => 0xffb3f673ff33d146fee73185febb539efe971ab2fd1304b1fcd4c3e5fbadfa39fba0a51cfb1c975df9554771f8037aa5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc4100
  | 5, 0 => 0xc410000000000c410000000000000010000000104102000000010410200000000c410000000000c410000000001041020000000104102000000000000000000000000010000000000000000000000000100000000000010000000104102000000000000100000000c4100000000010410200000000c4100000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000c4100000000010410200000000c410000000000c410000000000000010000000000001
  | 5, 1 => 0x10000000104102000000000000100000000c41000000000104102000000000000100000000000010000000104102000000010410200000000c4100
  | 6, 0 => 0x2000000000000200000000000010000000000002000000000000500000000000000000000000004000000000000500000000000020000000000001000000000000500000000000020000000000001000000000000000000000000040000000000001000000000000100000000000010000000000000000000000000100000000000030000000000004000000000000000000000000010000000000001000000000000500000000000050000000000005000000000000400000000000040000000000000
  | 6, 1 => 0x1000000000000000000001041020000000000002000000000000100000000000040000000000002000000000000300000000000000000000000002000000000000500000000000010000000000005000000000000200000000000020000000000001000000000000300000000000050000000000003000000000000400000000000010000000000002000000000000300000000000010000000000002000000000000400000000000010000000000001000000000000400000000000020000000000001
  | 6, 2 => 0x1000000000000000000000000040000000000003000000000000100000000000040000000000002000000000000500000000000020000000000005000000000000400000000000010000000000004000000000000100000000000010000000000000000000000000000000000000000000000000005000000000000100000000000030000000000001000000000000200000000000040000000000002000000000000000000000000010000000000003000000000000500000000000010000000000003
  | 6, 3 => 0x1000000000000100000000000000000000000004000000000000500000000000020000000000001000000000000100000000000010000000000002000000000000400000000000010000000000001000000000000200000000000020000000000003000000000000200000000000020000000000005000000000000500000000000050000000000004000000000000500000000000030000000000000000000000000400000000000010000000000003000000000000400000000c410000000000000050000000000001
  | 6, 4 => 0x5000000000000000000000000020000000000002000000000000200000000000040000000000001000000000000000000000000040000000000001000000000000100000000000040000000104102000000000000200000000000040000000000003000000000000200000000000010000000000001000000000000100000000000040000000000001000000000000100000000000000000000000005000000000000500000000000040000000000005000000000000500000000000050000000000003
  | 6, 5 => 0x300000000c410000000000000050000000000005000000000000000000000000040000000000003000000000000100000000000040000000000004000000000000400000000000010000000000000000000000000000000000000030000000000002000000000000400000000000050000000000001000000000000300000000000000000000000004000000000000100000000000000000000000005000000000000000000000c410000000000000050000000000004000000000000100000000000020000000000001
  | 6, 6 => 0x50000000000004000000000000100000000000020000000000002000000000000100000000000010000000000001000000000000500000000000040000000000001000000000000100000000000030000000000003000000000000400000000000030000000000002000000000000000000000000030000000000004000000000000100000000000000000000000003000000010410200000000000010000000104102000000010410200000000000000000000000002000000000000400000000000010000000000005
  | 6, 7 => 0x100000000000010000000000001000000000000400000000000050000000000005000000000000500000000000020000000104102000000000000200000000000010000000000001000000000000000000000000010000000104102000000010410200000000000040000000000001000000000000100000001041020000000000003000000000000400000000c4100000000000000100000000000040000000000001000000000000200000000000010000000104102000000000000500000000000000000000000002
  | 6, 8 => 0x30000000000002000000000000100000000000020000000000002000000000000100000000000030000000000005000000000000400000000000040000000000000000000000000100000000000020000000000004000000000000300000001041020000000000002000000000000500000000000030000000000004000000000000100000000000010000000000001000000000000400000000000010000000000002000000000000100000000000000000000000002000000000000500000000000000000000000005
  | 6, 9 => 0x2000000000000000000000000010000000000005000000000000400000000000010000000000002000000000000300000000000050000000000004000000000000100000000000030000000000004000000000000500000000000010000000000003000000000000100000000000030000000000004000000000000400000000000040000000000002000000000000200000000000040000000000001000000000000500000000000050000000000005000000010410200000000000050000000000005
  | 6, 10 => 0x20000000000001000000000000200000000000020000000000000000000000000300000000000050000000000004000000000000100000000000030000000000001000000000000500000000000040000000000004000000000000200000000000020000000000002000000000000500000000000010000000000003000000000000200000000000040000000000000000000000000100000000000000000000000001000000000000300000000000050000000000005000000000000200000000000010000000000002
  | 6, 11 => 0x1000000000000200000000c4100000000010410200000000c4100000000000000500000000000010000000000003000000000000100000000000020000000000004000000000000300000000000010000000000001000000000000400000000000050000000000005000000000000100000000000020000000000004000000000000400000001041020000000000001000000000000200000000000010000000000001000000000000000000000000030000000000002000000000000400000000000050000000000004
  | 6, 12 => 0x50000000000004000000000000500000000000000000000000002000000000000100000000000010000000000002000000000000200000000000050000000000004000000010410200000000000020000000000003000000000000400000000000010000000000004000000010410200000000000050000000000004000000000000100000000000040000000000000000000000000400000000000040000000000002000000000000100000000000020000000000003000000010410200000000000050000000000002
  | 6, 13 => 0x4000000000000100000001041020000000000004000000000000200000000000010000000000001000000000000300000000000050000000000001
  | 7, 0 => 0x30000000000005000000000000300000000000050000000000004000000000000100000000000020000000000004000000000000100000000000000000000000000000000000000100000000000050000000000005000000000000300000000000000000000000003000000000000500000000000020000000000000000000000000000000000000000000000000001000000000000400000000000050000000000001000000000000000000000000020000000000002000000000000500000000000040000000000001
  | 7, 1 => 0x50000000000001000000000000000000000000040000000000002000000000000400000000000020000000000002000000000000100000000000030000000000001000000000000500000000000050000000000003000000000000200000000000030000000000005000000000000000000000000000000000000001000000000000500000000000030000000000005000000000000100000000000050000000000003000000000000200000000000010000000000003000000000000300000000000010000000000001
  | 7, 2 => 0x20000000000004000000000000100000000000040000000000001000000000000100000000000050000000000001000000000000400000000000050000000000001000000000000400000000000030000000000004000000000000100000000000050000000000005000000000000400000000000030000000000001000000000000000000000000030000000000002000000000000100000000000030000000000005000000000000200000000000000000000000005000000000000100000000000010000000000004
  | 7, 3 => 0x5000000000000300000000000040000000000003000000000000300000000000050000000000005000000000000400000000000010000000000000000000000000400000000000020000000000002000000000000100000000000040000000000005000000000000200000000000030000000000000000000000000500000000000050000000000002000000000000200000000000040000000000001000000000000100000000000010000000000004000000000000300000000000010000000000001
  | 7, 4 => 0x20000000000002000000000000400000000000050000000000002000000000000200000000000040000000000001000000000000400000000000030000000000005000000000000100000000000050000000000005000000000000100000000000050000000000002000000000000300000000000010000000000005000000000000200000000000050000000000003000000000000300000000000030000000000001000000000000200000000000030000000000003000000000000100000000000010000000000004
  | 7, 5 => 0x40000000000001000000000000500000000000010000000000001000000000000100000000000030000000000002000000000000300000000000030000000000004000000000000500000000000000000000000002000000000000100000000000000000000000003000000000000300000000000030000000000004000000000000500000000000020000000000000000000000000100000000000050000000000005000000000000100000000000030000000000005000000000000200000000000000000000000002
  | 7, 6 => 0x10000000000003000000000000000000000000040000000000002000000000000000000000000050000000000003000000000000200000000000000000000000004000000000000500000000000020000000000001000000000000400000000000000000000000002000000000000400000000000010000000000001000000000000500000000000050000000000005000000000000500000000000010000000000005000000000000400000000000010000000000003000000000000100000000000020000000000000
  | 7, 7 => 0x30000000000004000000000000500000000000020000000000003000000000000500000000000040000000000004000000000000200000000000010000000000004000000000000200000000000020000000000003000000000000400000000000000000000000002000000000000100000000000020000000000002000000000000200000000000020000000000003000000000000500000000000020000000000001000000000000400000000000010000000000001000000000000500000000000050000000000002
  | 7, 8 => 0x20000000000002000000000000200000000000020000000000005000000000000100000000000040000000000005000000000000200000000000050000000000005000000000000200000000000010000000000003000000000000300000000000000000000000004000000000000500000000000030000000000004000000000000200000000000010000000000000000000000000100000000000010000000000004000000000000500000000000020000000000002000000000000100000000000020000000000005
  | 7, 9 => 0x40000000000005000000000000200000000000050000000000004000000000000400000000000050000000000004000000000000200000000000010000000000005000000000000200000000000020000000000000000000000000000000000000030000000000005000000000000000000000000040000000000004000000000000100000000000050000000000005000000000000000000000000010000000000001000000000000400000000000040000000000001000000000000200000000000020000000000004
  | 7, 10 => 0x100000000000020000000000002000000000000500000000000040000000000001000000000000200000000000010000000000003000000000000400000000000030000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 460 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 460 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 485 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 485 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18368754515633171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_76642__k10_aux

theorem PEqualNP.Outside.V_meta_76642__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368754515633171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368754515633171616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76642__k10_aux.upper, PEqualNP.Outside.V_meta_76642__k10_aux.lower⟩
