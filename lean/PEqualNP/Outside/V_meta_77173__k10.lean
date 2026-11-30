import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77173__k10_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8a0a080e8a0a080e8a0a080e8a0a080e8a0a080e8a0a080e8a0a080e8a0a080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a888e8a0a080e8a8a888e8a0a080e8a8a888e8a0a080e8a8a888e8a0a080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 13), (5, 21), (6, 7), (9, 13), (11, 15), (11, 27), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 5, 5, 6, 9, 11, 11, 12, 14, 14, 17, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [7, 7, 13, 21, 7, 13, 15, 27, 13, 15, 30, 21, 23, 27, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [5545223982343]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061c71e000000000000000000000000000000000000000000000000000000000019b6d100000000000000000000000000000000000000000000000000000000000638ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc8800000000000000000000000000000000000000000000000000000000007f27e4000000000000000000000000000000000000000000000000000000000075df7f00000000000000000000000000000000000000000000000000000000005bb6d300000000000000000000000000000000000000000000000000000000002efbff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 13), (5, 21), (6, 7), (9, 13), (11, 15), (11, 27), (11, 43), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 5, 6, 9, 11, 11, 11, 12, 14, 14, 17, 19, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 35, 7, 13, 21, 7, 13, 15, 27, 43, 13, 15, 30, 21, 23, 27, 51, 21, 23, 30, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [40880406664461, 40730132944135, 28635322786587, 27570018788123, 66220764368158, 5545762038535, 20938587704603, 40914632181525, 40880507325703, 63969429227294, 62870706332429, 21140736975643, 40914632183061, 5558597727501, 12340063176475, 5545762566919, 3458406747399, 66203247511326, 12293171452679, 40729495406349, 40764493204743]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 99
  | 6 => 671
  | 7 => 550
  | 8 => 36
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcebdc361552836c04affe0b840b473bc
  | 5, 0 => 0x99bd0b2a97599805971fa0b38f4176b688cc35f6881d8a71875e654f871d2eb87e20caeb7bef518878f95c1f77bb07e36eb124dd6bef7e7c6b66317b6b006ef06a0153b2686d9fcd684e487f677ef21a6663bc58640e433d5def06025c1d2cfc5bce231659df37c558b4d59657e9caf256975955541f25c84db5585c4d0bc2944a279e144620119a457a8313407261223cf59fa73a3606e2394b9e7838c90184389265da37b9bc98355d1cd434de5e1d3420ed103345b60632a9cc70327d5f702e6e64012c79a9c227d59ad1202215df201294251efd07ca1d1a7d271a077bf218bfb0671062f1460e82cfb60d213aee0ca3b5de0c8f111a07093d2d03970a53
  | 5, 1 => 0xfc7f7e85f5b0c4ecf0ebdb4eed3afeafe22d262ae20ae290e1461f4edff948f9de56981fdd1a5b1cd8a19c4cd7c182b5d5a86685d2b7c76bd214e2d1cc4c8453c8373744c7c7e975c77a450ec74ae4fdc4f4d7a6bb54bfbdb5a82bdcb4e03a77b434601db09f8979ac882e07ac12ec11aa5e1026a7fed1d9a4bde303a2ff17439d6059709ac9f35e9aad70ea
  | 6, 0 => 0x1113b36110fafe6d10d6ef0210d22585108dfb0010770cab0feca8e60f892d350f3c20c30f39231c0f0a2ca10ed5b3350ed48efb0eccb7400ea563de0e3592780dc576640d8687440d15d59f0cf9e6b40ce919930cdced490c76b2fc0ae213d90a762c270a4b7ec00a3edfed0a0d2c480a077844097f42550962d24b095e84ee093f465f08e5298e08c0717608a714d308497536079816f4071ebcc6070b6e2706b6b9590630c5f60573298d0567fa510544534b05406e200524aa2c04547ac40438fa7d03e8417902f5b12502d338cd02a877cd027b432e0240b0b9022760e602249c440104b42a00cc52f70084b00c007eb388004776160024af720010041b
  | 6, 1 => 0x20d3d93220b4a5ca2039fdd72014b8841fe205301fa3d4321f154dd91ed2190f1ec054711ea65d111e2957a11df565bf1de8e6291daf23d21d815c911d7550671d62fcac1ceeaed11cdca4e31cc1c7601cb356241c05c4e21bdc203c1b8989a61b4bbe1f1af080381ae554351a9137701a3d0b5f19b9c86819b22bfc1932068f18a1f77718917f9418667dc9185e1bcc185ae160184ec8a0184d71d41841966d1840c5c1182d023217e5a7ad178f9dc81783d36c178028051763a33b173fcca6170095b5167b58e8153315f2148feb9a146dd678145e7f4914498cb913e889c513e23a6c13b13c8e126c23b31212edd912126c6c11e343ee1184e4d21182c6e9
  | 6, 2 => 0x3628707535f050a63582312935389f9734d6594234bd92e3344e166f340c055d33eeb11b3395cf3033888b013387c5c43385f8263342c8b8329818b03268995b32008a2931cf9c5931be316231747fcf314fc4ae30d6f4ba30b17a1b3020be7a2f4894ad2f364e4c2ee5b6912ee197fb2eaac7592e7df5f42e7596672e70df342e5a07312e346ced2d7eac952cfd4cb22c9221e72c05dd8b2baf016a2b1b09a12ad82ba32a6538b32a410c03298caa2529676491285367de27bf8f0327a2b1ad26c80b1626057a5825c57df725b515bc23a8da9422b577c822a81639228dce74225a76ca222f74ff21f40ce021d6d25821bc88db219084bb212acd6b20de48f3
  | 6, 3 => 0x4947355048ef7a5e480017ee47ac8bfa47a969a647a379854798997147623978458feefb453591d244e31715441e71a943d5dff243cfd02243a4ce57436b52c0433fa33f4323f83b42d567a842a5c751421efd3341f44f354197cdb141814761417c5d424103154f40f1111b409f53bf407261223fd129013f4b285f3f313b653f12d8e73ebf5c103e8136503e51fe3b3e26d9273e12c7723df392da3d7b1e3a3d3209773d1009e13ccba3f23cc117773c904c443c153f903bcc4b8e3bc9815f3bc2caa43b8728983b3a508c3b1c0a203ae2a9193a728eb63a60712939f45ca439df606639a6d15b39955ad53980deed396b594f395f96ae394fcac637a5ab2f
  | 6, 4 => 0x5df3c6e45dd275755da62f275d9e8de65d915def5d6eca4c5d03b9ec5cf2b5ff5c8e153c5bbb23a85b4dc5895b3a8c005b0f4bc15a85e43759d2d77959cc583a59af2fc258d7e68458bcfd23589b9a1a58814a3c57be80f7578562665745e0fb5723a7df56f5484356d858735697767c5630c6f755e63f97559b0952557f5c91557784d654d7e45d547db453544d5c36541f25c853b79f1453ac12f052e1023b522cd75c518ce16f50fcb6f24fd63c634fce462c4ed591294ecd1a174eb4e2dd4eb232304e740dbe4e4076434cad02654c9e5ede4c3ac3c24be7f4694b3060ba4b2d2a544b225d2b4a993d914a974fec4a19e0d64a0e520d49534563494d6eaf
  | 6, 5 => 0x760b20f27603a2dd75d13e92758c4baf74391d8f742c02fe7356bdfb71fe05ed71c71b6c715da1147086eda0706fc19e6ff14a9a6f2dc9df6e87a2866e13b8366df384186d5d4dc16cd020406c5e9d666ba2e3c56ae3ca936a962b246a3b0f48698d9ae06907c708689eda76681ddbe96817ae0e6740b07266e4cb6d66cfa9b5667b89e2664ccf856624a0836539ae4664ef0a7e6452eb0d6437af456412729763877279632c349262d8cb5d628562b1622643676218058a61ede05661b265a1617feb5d6130f73c6117005560e1902460cdeb92605cf992602bb2d360253dbf6014a9d05fe924465f734c1e5f3c4a0f5f16df6a5ef83f6a5ecd39a25e71f8f6
  | 6, 6 => 0x8f648a5d8f40cfbb8ec5c3078eaae5848e26e5f78d7ea7078d5a4cea8d2c30e48ce6acb38c0b847c8b047cde8ae435ad8a7a9db88a16205689f2d53c89f0de6989cec5d1892cc57588fcfe5588b3a7e488ad1ada888a4536880cdd5b8786dcb9862eae4f85a4a1268577d88584fccbd1849fcae683a54d4683a276fb8341e6cc82e41c9182771924819b4b08816e57908103242c80f382ad807da9b37fa1e4517f5d02fb7eed42a27e6b005c7de64f3c7dd241b97d9e80da7d73adbe7d6b27ea7c2a65757c1d2c577bbdeb377a92b2b77a1a3cad797ec6d17976ef16796125a87900588178d9184b78b54dc17891b1e4784a37a477c76e4b772d50a8764d3db5
  | 6, 7 => 0xa898adeca801fc3aa76b4f4da768b603a714e07ba6e386d1a6ddc8e7a6bf7766a6768364a4bc745ba406231da296fa28a1745b98a13a62f5a09a887ca059fd589f6861d19f67cab99f2bfd249f18498f9eeb47399e950e899e78ef7e9c7675b69c72a3fe9c6e691e9bd345fc9bc6cc179b9ffdd59b5bb1f19b27740c9aa6da719a6cd13e99e91fd0998bcfd1992c9f8b98b5e8a798a9cde6988f9e29988d0e0396c57ec896bc370a95d47bb295ce122595b99e2f9582637995225003946f1f6a943e93bf938c990d934f2dc4934c35989309a0c39237841891d7069f918b20139180cfe59129b3919124d90190fb286990f92fdc8f8431c68f7d1bab8f6a7ab5
  | 6, 8 => 0xc6efaa1ec484c5f5c4596798c430c904c406c3f6c3a85e1ec33ab815c3248b03c2d474bfc28ba3fdc1438dfbc0f3e5dac0c5fa01c0c020cbc0aefa8cc060a091c00bab3abf7ce44dbddaacddbd15572dbcf879d7bcecec10bc8b9d4cbbdddb3ebb9554cdba7e3122b93e8312b7edea51b792a617b749d50ab71d2d87b6b24ed4b64a478cb5a0c1abb533f09fb46b1603b4081b57b388245db34b2de9b31acafcb2c52d47b2aa4fc4b2a179deb2a00218b2295fe2b06b403fb03b1c5fb0167aacafa76697af5aa227ae158a96adce3011ad2c0b55acbd3eedac142108ab42051eab3644beaa9b5389aa939139aa4ba25ea99d6bb8a940276aa8fc3611a8c7d6e7
  | 6, 9 => 0xedf3b601ed5e15c5ed575de8ed2e695fec4e94caebf5ef64ebed4b1aebd12c0feb1a9bc8e978fceae96cba81e7e9b955e7d82b47e69cad5ce5d562d3e5a19da1e407548fe3fc82ace3dba162e3963e6de3879866e2923d9de244b903e1d78511e1909ee4e0b13948e0b0c46fe03ecf96dd8b140bdd580b4fdc240b61db18e957dae5b725d9c1ea4bd854acfdd8078597d666a11bd63d5bf9d43a869fd403029ad2fb1f89d29d8d76d25267c8d2355385d214e2d1d1ea4df1d03db7cad000bef7cffd159fcf6ae6fbce978d00ce4103fecc98182ccc68b3bfcc43ba15cc3dbb03cbebf870cb5b9707ca77f1c2ca2c216cc89b3aa8c8897092c80b3e80c802f5cd
  | 6, 10 => 0xff7df0b5ff2ee50eff0d80a2fdaefc54fd93ab53fd73a413fd03f230fc7d7b9efc5a5f55fc02cecffba0428cfad792e2fad3ffe0facfb439f93770f2f914bcf6f7d668baf794c018f77c0b91f6b5bc52f6815d28f61b6f81f3c7c120f35752b0f3498f0ef2ab5983f1dfc445f0ffaaaef0c1c55bef959e75eeb6c0ae
  | 7, 0 => 0x168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a147387c814445611141f8fdd141a2b17140ddc3213ec0a3313b478a2132809e3131d3b5411f546a611c9fc591113b361108cbea2106602d20feca8e60edcd7070ed48efb0ecd7e060eccb7400e62c7b30e50224f0de1f81f0db6ae630db3a33c0d359d660d31a8270c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0ae213d90a5133e10a4a180909c8d28f093db6800801277907852a5a07540f0806c8af810626d8910544cdf60499b2c1046cf47e0451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c602b51b8801dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x292e66d928f2496d28f185fd28a5bcb42880e0ed2862de56280c08152572009524f1d90e24c4815c24bad1af242a74e0241a19e7237a559e2358f6eb2315feea22f2b390225227cd2232fccd2222d26421f40ce021da3c20212bd53220bd10b42070a6002039fdd7201138cd1ed943511eb180c41dbf2e791d7d6fd81d0c61251cf1298c1cdca4e31cc9b3b41c1160c61c02e4e51bd38e271b9b06e31b96e8611b92f38f1b6588df1af782c81ae554351a28899f19e4b47719c2d80519b22bfc19b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a485a01780280516ed244d169ad4dc
  | 7, 2 => 0x3fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73d0508da3cf2ea2c3cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3b8c25f93b4067bb3aefec363a9cdd1a3a2919be3a1a9e383913ae5c3889bf72386dc67538495668376a4f69375c328c36c151b13661bf2535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac49493387c5c433513a6031c32ec331b30d7c315f0dca313507a630cd8a4230c2219f30b17a1b30a941483092a0e22ffd69612f1086872ee5f83b2de5fa242dadaeb82d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482ad82ba32ad2a9b42aa95048
  | 7, 3 => 0x58bcfd2357c4634856713ef95656782a563a3637560409b255bf66c7555e780a54bb1162538ed0be537f76e65310cae852e1023b52c780f052b2351452652dd551d26b815164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54d2885244cae6cf64c8d80f44c8364a34c50a0f34c1021324b550f714b36c4a049d837ae48a30f484864ec2d481af571480017ee47c656fb47c09368477294e646f3f1d646e757da4621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd02243a4ce57436b52c04323f83b42a809fe424b4c73417604ab4133469f4027bccd400015073ff9d5ab
  | 7, 4 => 0x764d3db575a337077547f2db748bed8272c1bc4471e3fb2171cce63970f150466f36b6b86ee55b736e84119e6e160c566e13b8366d7b8cdc6d5d4dc16bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d69415288690b0d3968f8c50e688b91116874221a686021f668273a5d679e3ab8679b211f6722ad0067103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e6430b85d63d8096f62a89ff762615f4b62125aeb61ede05661b0ce8d618d5a7e60a42f02608a602b6014a9d06013f4555faaa4325ed2ab605e4f53365e4e7aea5db7a25f5d017f515ab5abb15a910ab559af2fc2595bb8d4592b668a
  | 7, 5 => 0x94acc9529492ddb29437159c941af691935864a69353153f92a935379291ef969244de839242763791869cbe90943691902d5b0c8ff96af68fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e6a85208d8425078d2c30e48c0b847c8b9a7c8c8b3625d88ae474e18ac1d3288a7a9a9d88c8f86088ad1ada8726336286c3604986448212861a5c8185cf5b4385a3bc0f8507f4ca84fccbd184d2c17584135e9583b31a7d83490ab08302b3d682adecd882843189824f20f6824ebd7680b18522809d616c8077f7197f2d59fd7db0481d7c3a52057b7c8fb07ac3e1087a5ac63379ff8fe979fc07f678e4f5a278ba6f2e77cbd182773a3b4c76abcfae768e6365
  | 7, 6 => 0xb46b1603b4659c05b40748eeb3954d11b34b2de9b32747c9b2c52d47b275c1e6b19e29acb1838f47b03b1c5fb0049811af99e6ccaf359018adcd7c31acd99b96aba7945fab7128a0aabb0592aa6baa8ba9536d8da8fc3611a8aceb64a888922ba837e8f9a77db8c7a768b603a6ea9da8a6bea662a69e95f1a54349f0a4234630a3dc3944a3ac4ce7a37ea8d1a32c9765a304b735a10a5eb9a0c6aa12a039bc45a022680c9f33e81a9ec6680a9e950e899deb9d439cee05e09ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b67b39d9a7f96a99a31aaa698d247e097e4107296f519d9967edfc896221b2195d47bb2956af0e495546bd094dbd1b4
  | 7, 7 => 0xe3963e6de1f09bdde183f5d5e173acfedf1b03fdde7c5035dde38353dd44ebefdc5b1b28db27b5cbdb152e11dae5b725dabcacbbd7b87841d7a32b09d5f72ec6d4b5a9d7d43a869fd358ca24d24ac501d0c9d227d0657b73cea8ef3bcdef810bcdc8ba32cd52d7cdcbd6d1cbca2c216cc9d81675c972257ac90dcec6c8e27018c8357a45c7bf284bc7abb727c47d69b0c4628c2dc3cb5e91c3827a75c2d474bfc18ac36bc169a7a0c11b76cfc0a94172c060a091bead66f1be620e8cbd15572dbbaec883bb5f66ffbab4727aba47a138ba2b822dba11faf3b9653685b95ca379b8f04debb8db3bf4b7f96484b7d2f7b7b7aa7e56b7794bf6b749d50ab5e0fc76
  | 7, 8 => 0xff33d146fee14d72fd73a413fd1304b1fa359d84f92dd199f7f3cd67f7d668baf77c0b91f75ba0adf62f2c48f56a71faf3c7c120f3498f0ef303e5cdf29f8f19f1dccc71efb5a3deee9b0dd6ee82c328ee12c54dec663512ec58a0dbec4ae460ebed4b1aeac36ef1ea5d0618e9e3dfc4e9a376e3e8dba282e836ca65e7baf5ffe72b167be6527f1ce5f93c5de5f2c308e45de151e4386609
  | 8, 0 => 0xfe971ab2f92dd199f56a71faee12c54de5f2c308d43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec962a89ff75d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000e8e8e8e8e0e0e0e00000000000000000000000000000000000000000000000008888888888888888
  | 0, 1 => 0xfafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ccccccccccc0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000fa00fa00fa00fa00
  | 0, 2 => 0xffff0f0fffff0000000000000000000000000000000000000000000000000000ff0fff0fff00ff000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 0, 3 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a80000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 4 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000c8c8c8c8000000000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f000000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 5 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fcfc0000fcfc00000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0
  | 0, 6 => 0x3333cccc3333cccc000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f0000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0
  | 0, 7 => 0xeeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 8 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 9 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a00000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ffccffccf0c0f0c0
  | 0, 10 => 0xffff0000ffff00000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000f0f0f000f0f0f0000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff00000000ffff
  | 0, 11 => 0x70707070f0f0f0f000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a000000000000000000000000000000000000000000000000055aa55aa55aa55aa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffaaaaaaff0000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 0, 12 => 0xcccccccc33333333000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000aaaaaaaaaaa0a0a0000000000000000000000000000000000000000000000000c8c88888c8c888880000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c
  | 0, 13 => 0xffffffff0000f0f000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 0, 14 => 0xff00aa00ff00aa000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000fc00f000fc00f000
  | 0, 15 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff00ccffff00cc000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000cccccc88cccccc88
  | 1, 0 => 0x88888888000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffffff44444444
  | 1, 1 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffff222222220000000000000000000000000000000000000000000000000303ffff0303ffff00000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffff33333333
  | 1, 2 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffff0f0fffff0f000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 3 => 0x5555ffff5555ffff000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffff77777777000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 4 => 0xfffffffff0000000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000000fffff000fffff
  | 1, 5 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000bbbbbbbb333333330000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000fffffffff0f0000000000000000000000000000000000000000000000000000000000000fafafafa
  | 1, 6 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000ff33ff00ff33ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cc00ff00cc00ff00
  | 1, 7 => 0xffffffffaaaaaaaa0000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 1, 8 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000fffffffff0f0c0c0000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ffffffffaa000000
  | 1, 9 => 0xccff0000ccff0000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ea00ea00ea00ea00
  | 1, 10 => 0xee00aa00ee00aa000000000000000000000000000000000000000000000000000f0fffff0f0fffff00000000000000000000000000000000000000000000000044444444cccccccc000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000ff00ffccff00ffcc000000000000000000000000000000000000000000000000ccccccccc0c00000
  | 1, 11 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 1, 12 => 0xff00ff0000000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000fffffffff0f0a0a0000000000000000000000000000000000000000000000000eccceccceccceccc0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050
  | 1, 13 => 0xf0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000ff003300ff003300000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5
  | 1, 14 => 0xffffffff03030303000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000fffffffffcfcfcfc
  | 1, 15 => 0xfffffffff5f5f5f5000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000fcfcccccf0f000000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 2, 0 => 0xffff0000ffaa00000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000ffff1111ffff1111
  | 2, 1 => 0x30303030f0f0f0f000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000f0f0f0f0fcfcfcfc
  | 2, 2 => 0xfff00000fff0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000aaaaaaaa80808080
  | 2, 3 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000f0f0f0f0fafafafa00000000000000000000000000000000000000000000000000000000fcfcfcfc0000000000000000000000000000000000000000000000003322332233223322
  | 2, 4 => 0xff00a000ff00a000000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ffffffffff00f000000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000dddddddd555555550000000000000000000000000000000000000000000000000000fcfc0000fcfc00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fffff000fffff000
  | 2, 5 => 0xfffffffff3f3f3f3000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000333333333f3f3f3f0000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000000000005f5f5f5f
  | 2, 6 => 0xc0c0c0c0cccccccc0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000ffff0000ff000000
  | 2, 7 => 0x5454545454545454000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fffffffff0a0f0a0000000000000000000000000000000000000000000000000ffff0f0f00000000000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffccccccff000000000000000000000000000000000000000000000000000000fffffffffff0f0f0
  | 2, 8 => 0xcccccccc80808080000000000000000000000000000000000000000000000000cc888888cc888888000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000ececececa0a0a0a0000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ccccffff00000000000000000000000000000000000000000000000000000000555555555f5f5f5f
  | 2, 9 => 0xffffff000000000000000000000000000000000000000000000000dddddddddddddddd00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000c0c0c0c00000000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f000000000000000000000000000000000000000000000000fffffffff0f0f000
  | 2, 10 => 0x22222222aaaaaaaa000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000cccc8888000000000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000050505050f0f0f0f0000000000000000000000000000000000000000000000008888888880808080000000000000000000000000000000000000000000000000ccccddddccccdddd
  | 2, 11 => 0x111111111111111100000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000dddddddd00000000000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0aaaaaaaa
  | 2, 12 => 0xcccccc00cccccc00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000000000033333333
  | 2, 13 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 2, 14 => 0x3333ffff3333ffff0000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0
  | 2, 15 => 0xaaaa0000aaaa000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 3, 0 => 0xfcfcccccfcfccccc000000000000000000000000000000000000000000000000f0f0fffff0f0ffff0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa
  | 3, 1 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee
  | 3, 2 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000055ff55ff55ff55ff
  | 3, 3 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 3, 4 => 0xcccccccc8888888800000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000ffccccccffcccccc0000000000000000000000000000000000000000000000000055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180812064018200e064018080a0440180802004
  | 5, 0, 0 => 0x1808122606a84c06020c095406240608c14a13110300e0a5018840e0a10280c04180f80140602060783aa13018080e1c50980836040d286406020c00142e16038282aa1301030280a50980c041205280c040c088414040f0701c1aa0301030160a5
  | 5, 0, 1 => 0x1b0086a071a284c06020d8cd406021901c14a130180830005098080e0a18a80c600c038bd406021701414a03010845a00501808580708284c042b0d811426030101054a03010840e04509808521800280c480c038a1406020f8241aa03138200e0a5
  | 5, 0, 2 => 0x9808180722a84c182922001406021081c86a42010303c0a5018200e4006a90406020c001406020d90008a03010307e0051f00c041b02284c0602038f54263c060ec5ea131d0300e3950180836041c284c060204835406080601c20a130103014375
  | 5, 0, 3 => 0x1808180729280c0421048294a2020601c20a50010300e0a50113c0e4027284c0602049354824c2581c14a1301060001a501808581e05280c044a0381140602078241aa4101808120d5010ac181e05280c9207200bd406480611c14a130180800465
  | 5, 0, 4 => 0x1808180908280c0418000e1426030117400a13018300e5c52d968180705284c060206165406020f86c08a13010d4b0345018084e0905280c040c0f0114260c03828aea03011583604509808aa07052904745403829426020483434a030106000535
  | 5, 0, 5 => 0x1808d01800280c040c338294cc03010241aa03010841465501808124006a84c0608048354260301030c8a03010241a3850980c040d31a80c040c0398942603011841aa13018083604501808304000284c0602051814060203828bea030106c085e5
  | 5, 0, 6 => 0x4c746a03829482030106c08a03011a40e065
  | 6, 0, 0 => 0x19806023481c1ac000980c040c3882980013019c0180705300026033481c1a206001bc06020601c14c0009808182d148018004101808580705300006023481c800d60000c040c0f028cac0001808180a329b9800030101c146d0ab0002603348200e0d60000c041f051942ac00018081807021798006c01808180705300082023581c141a6
  | 6, 0, 1 => 0xc0407050402ac00099e4184f038298001301808187805300026030601c147760004c06740601c86c0001808183f038298004101808d60a32b00026021706c141a60004cec0203828eac0001958e80c03829800132d8e8180721b00026730601c5e1a60000c044a038281ac00018084e4b038298001301808180739300026021a81c14346
  | 6, 0, 2 => 0xd806020616014c000980d040c052058008001808180705300082033f8300e0a60004cfc020601c14c00019f4040c0382980013019cc182f32b0002603010300e0460000818070514c34c000980c040c3e001800133d808180705300026170101c141560000818681481c14c00010300e430d0e18004c010300e1f053000267a0601c14206
  | 6, 0, 3 => 0xc04270601c14c0001808ac0c0390d800020601c80430d30008203011500e0a60000c040c2199470c002080c040c2c02980013018086a070530008203010600e0a60016c740c0387c14c000980c048603829800030601c148510300006020601c140660021006020601c14c000980c040c168018001301808581b0530002683010300e0a6
  | 6, 0, 4 => 0xd8060c0382840c000980c04070511980092018300e0a1030012203120300e0a60004c0602480291ec004700c040c0382980013010300e0a46b000260c149100e0a60004c060c0382918c000980d16070522980013018300e0a44b001100301028ca1560000ce80c0387c14c000180818070521d8000301030145332b000260c0390c401a6
  | 6, 0, 5 => 0xc1e080601c14c000980c1843328818001301a5c180721b0010803010300e4060004c040c038d13ac004e00c040c038298009b01808180705300006024d01c141560004cb60c03a6414c0001808940c0390d8000301030804332b00026984b8300e346002592a02038282ac0009a50044f038298004101820180705300006020601c14936
  | 6, 0, 6 => 0x4c06a50611c14c0009808560c0519580003010300e1f21b00006020601c86a460028c060c0f82840c004c00818070f8d18001301a88180705300026030106014006000300e1f0508034c000183c180705081800130101c14150d30014203010300e0a60004c040c0382940c0009a60040c03a7d80041018300e0a1030013c03010300e0a6
  | 6, 0, 7 => 0x4c0602062bc14c000180818ae05195800130183088070530010803010300ead60004c06ac0601c14c0001808180a55995800030101c3c0a0ab000263c0103014656002a806020601c14c005480818070506980003010300e101a30000602038282a6e60000c040c0382950c005380c040c0382980013019e4180721b0002603530300e0a6
  | 6, 0, 8 => 0xd6c020601c14c00098085c2b0d82980013018316a07053001520301030146560004c06021702854c000980d680c05195800030601c146d10300026035992c0e0a60000c181f0519440c0001a5c18070f829800130180814650ab00026820611c141a6002c8060206028cac0020808180a32869800b1018081807053000260c03ac0141a6
  | 6, 0, 9 => 0x180818075c02820e000980c042c03835800030101c86151c30017e020601c801a60004c0602060297cc000980d7a0c0382980013018097807053000060c03828202060004c98020601c14c004900c184b0382980084010300e430d3000260301031760a60004c0673038bc2ac0001ae8040c0390d800135c809700a0ab00006020390c2ab76
  | 6, 0, 10 => 0x4c040c1481c86c006180c040c038298001301808920721b00006020601c804e60021006020610ccac001b00c043503829800132d8e81807053000060c03b08142060004c780c038285ec000980c0409050358001301b041807053000040c038296e1a60030006020601c14c002080c040c03811800030101c14530ab0011003010300e436
  | 6, 0, 11 => 0x4c060c6401c14c0001808180a32add800130181c861510300006c72581c143860000c04072010c2ac00010300e0a0d0e180013013189e070530017e03010308065600220060c0519440c000980c04c50383580041018086a0705300026033a0300e0a60004c040c2c02834c006200c480c0382980013010600e0a0d30008203010305a006
  | 6, 0, 12 => 0x4c7802038282ac000180892070f829800ce01808180705300082940113c0e0a60004c06020606c08c000982018070506980003010300e0a66b0007c020601c141a60004c042b038282ac000980c04180519580003010300e0a6630003203010300e0a60000c0407658282ac004b2541807050818001301808180a65300026032581c14c96
  | 6, 0, 13 => 0xc040c03829aac006a00c18070534d800410101c14150d30002603010300e43600198040c0382834c000980c040c03b498001301b4418070530002698010300e3460004ca2020601c14c000180818076802980013010319e07053000260c03828401a60000d8e4b0382880c00010300e0a20069800030103014651c3000040c1481c3e0a6
  | 6, 0, 14 => 0xce60c038bc70c0001808180a201958001301808183b21b00152030101c141560004c06020602486c002080c04da03829800b901031700a1c3000260304030146560004c060c03b65b0c001f00c040c05195800030601c3c0a10300026030635c0e0a60000026030106000a00018300e0a101b9800030387c141510300026940101c14d66
  | 6, 0, 15 => 0x4c040c03829c4c005c80818b80510180003010300e0a5230000602060244c0a60004c06027081dc0c006f808180705069800136f00818076eb00006dc0103014656001040602051942ac003300c040c0519580003010b8360a1c3000040c0382834db600104060c2201c14c000980c180a328818001301a5c18070530000602250300e0a6
  | 6, 1, 0 => 0x37c060206028cac0020930040c0382980084018080e430ab0002603013a00e0a60000c040c0f8ec14c00018085c1b0510180003010303e09053001880373830146560000c040c05195b6c0009809cc4f038298001301b94180705300006730601c802f6000f806021706c14c007200c040c038298006f010300e0a0d3000260301031c60a6
  | 6, 1, 1 => 0x4c040c1680034c0001808d2070f835800b96f80818b8053000825b1d0300e0a6000002603010241aa00010ac1807050e180003010300e0a7630000602038282ab760000c040c03bac86c0009808180702069800bf018080e400ab0002603061101400600248b63a0601c14c00019cdb80c038bd8001301809d4070530002603748300e0a6
  | 6, 1, 2 => 0x22006020601c14c000980c18f223829800030101c14151c3000260301030086560004c0602063c414c000109c1807050698001301808b00a0ab00006020601d0a4360010406740601c14c007800c040c0f0298004101809de0705300026021a81c141a60004c040c5c029dcc00018081807053b58003c010300e0a1c300108020601c141a6
  | 6, 1, 3 => 0xf80602038282ac000980c040c03be180013018086a0a32b000263c0601c14206003dc06020601c14c004900c040c0390d80002061a00e0a0d300078020601c1440600210060206028cac00098ac1807050818001301808360d0030002603013d80e0a600008560c0382880c000980c04f50d829800027a0300e0a0d30000602063cc14656
  | 6, 1, 4 => 0x4c0602248ec14c006e0f0040c03829800414c00818071a300006027a0301465600104a2020601c14c00208300e0a1006980013010300e0a7db0000602060788e0a60000c0407051002ac0001809f40c038298009b01b1c96070530006c03010300e4360004c06020d829f2c004d808180705069800030109c180a32b00026030401c14156
  | 6, 1, 5 => 0x4e00020601c14c007f80c040c0390d800130131418071a300026940113c146560028c06020607c86c0001b70040705055800fe0180818070830000602061a0146560000818070f90c34c00018081e0c0390d80003738300e0a7eb000263a0601c14fc6001980602038282ac004700c040c051958004101808180721b0002603010b836046
  | 6, 1, 6 => 0x4c060c22028cac000980c040c04829800138280818071a3000260306410150360037c0602038282ac00018081807219b580003010303e4332b0000602171280e0a60000c040c0fc0814c0001808182d0014d8001301028ca150d30000602038282adb60004c05010601c14c002080d2e0c0382980013061100e0a0d30002603011740e0a6
  | 6, 1, 7 => 0x43006020601c14c0009c2c18070542980013848e8180705300026030101c081560000c046b0382948c000180a100c0382980003010300e1021b00026c72612c0e0a60004e0e020601c14c00018081858050e180013010ac180702300006020c01c143860004c06023501c14c000980c04070541980003010840e0a003000260301030760a6
  | 6, 1, 8 => 0x22006020610ccac002080c040c78829800030109c0e0a0ab00006020601c151060004c0602348241ac004200c04070505580013018085a000ab000260306160142060000c040c0382a1ec0009c38740c038298000301030b00a203000264c01030146560000c100c0382870c0001808300705101800130180a1a070530002603011a40e0d6
  | 6, 1, 9 => 0x8ac0c0382834c000103014650d0e1800964a808180721b0008203010300ef860000c0468038282ac000980c051403835800130144c180705300006080601c144060044806020601c86c000980c040c038cd800132d8e8180a32b0002603888300e0a60000c04f4038282ac000980c040c0387580013018080e1b02300006020601dd60a6
  | 6, 1, 10 => 0x8180a2019434c000180818070f10d80003010300e0a8cb0002e02038282ab760024806020601c14c000980c040c0546180003010300e4337300006020387c861560000db80c0382840c0009838100c038298001301b1c960721b00026020601c861a60004c040c0382a2ec00018084e070d829801160180818070530002715010300e0a6
  | 6, 1, 11 => 0xc040c0381070c0001b1c96070f829800020601c3e0a0d3000040c0382834a460010406023581c86c006f80c1807050818001301c7818470530008203010300e0a60004e3a020602a38c000980c040c219958001301c6c180705300026032201c141560004c180a3288034c00011281807050698000301158180a32b00006028d0300e0a6
  | 6, 1, 12 => 0xc040c9181c86c000000c04210382940003010305a001c300026020601c152260000c042e2b06c14c00018081e0c04829800135c80818b821b001fe03010300e0a60004c044f0382a42c000980c042d0c0018000301128180a32b00027201d0300e0a60010406020602414c00098e818070547d800bf01808180708300026790601c141a6
  | 6, 1, 13 => 0x4c07270601c14c002080c04690383580002038282ab70d3000262b3a0300e0a60000c04680c01c14c00018085c0c0f02980003010300f2605300006020601ca64360049406790601c14c000180818072001180003010303e0a32b0024803010300e0a60000c040c0519548c000993004070505580013018085c1b21b00006021a81c14386
  | 6, 1, 14 => 0x4c072b0601c14c000101c14150d0e1800410180a540705300027290113c0e0a60000c042e0f86c14c000180818070504180003010300e1000300006020601c152860004c06350382840c000980dd20c05195800032d008180705300006021a81c14406002e4040c0fae014c000996c74070505580003011a41e0706b0000602060b480006
  | 6, 1, 15 => 0x104040c0390c34c009700c040c0382980013038282a200d3001100301030146560000c040c0382a5ac0001808ac0705055800418a80818070530000407051002a1a60000c040a3285470c00018308807050e1800134a13c0e0a1030002603220600e0a60004c040c0382a58c002080c040c038758000301028ca155bb00110020601c141a6
  | 6, 2, 0 => 0x10406020610ccac00260081807050e180003011280e0a0ab000060205100ca1560004c06020d82808c005480c040c0390d80003061100e0a20300006020601c153360000c040c0382a64c008900c040c03829800132d8300e0a98b0002603011a40e4d60025a60020601c14c000980c040c0c00180013018080e430ab0025e03010300e0a6
  | 6, 2, 1 => 0xe72020601c14c000980c1007050358005b1d0300e0a1c300006020601c3c0a60004c040c0482834c009c00c040c0382980003010300e0a37300006020601e6e0a60000c04070f8282ac00018080e0a0aa918001301808181105300006020601c813660004c06732481c5ec00018081807054d580013010300e0a0d30002603064d00e2f6
  | 6, 2, 2 => 0xc053e0601c14c000180819230382980003010300e0505300026b901031700a60000c040c0390d6ec000980c040c048358005b1d0300e0a2030003203010600e0a60000c040c169a000c009e80c0449038298013c018080e0a0ab00006029d8300e0a60004e74020601c14c000980c040c051958000318008180705300098020601c14406
  | 6, 2, 3 => 0x4c06970616014c00098f004490382980088018080e0a0ab0002603010328c0a60004c060234834cac00a280c040c038298000301032880705300026030101e874260000c040c0390c70c00010328207050698000c03828401a1c300006020601c154060004d30020616068c000980c040c03cfd8001301808300721b0002603010b8360a6
  | 6, 2, 4 => 0xc04070505698c000980c040ca5d2980013018080e0aa4b0000602139a40e0a60010406020390c2ac00a400c040c038298001301830760a17b000cc03010300e4360000c040c03d1c14c000980c040c038e580003010600e1f05300006020601c80436000300e0a2008034c000980c100c0390d8003e01808180721b0002642010300e0a6
  | 6, 2, 5 => 0x104060206028cac0001808180705545800130180819500530002603010241415600248060206028cac002080c040c0882980013018080e0a0ab0016403010300e0a60000c040c03ab814c000180818070553d80003040300e1f05300006020601c86db60000026030106c08a00018081807052ad8000301030148532b0002603010329d4d6
  | 6, 2, 6 => 0xc040c0f02800c002080c042e0d8298000301030146d32b0010803010300e43600490060206028cac00098e818540382980003010300e0aabb0010003010300e4360000c04f40382948c0020ae4040c5c029800130180aac0aaab000060206162a80a60000c04560601c08c000980c18470554d800030103c180a32b00006020601c15526
  | 6, 2, 7 => 0x27806020601c86c000180819590382980003010305a1f0030000602038290a1560000c040c05040cac000980c040c30829800130180830070530002603010600e0060000c040c3401c86c0001808d20c0384180003010300e1f02300006027a0300e4360004c0602063d400c0001808180705561800030109c180721b0011003010303e0a6
  | 6, 2, 8 => 0xc040f038282ac002080c04070505580013018201809053000cc03010300e0a60004c0602219942ac009780c040c05195800030101c1415aeb0002603040300e0a6002480602038282ac001f00c040c03829800130180ab807053000060206024143860004c060206028c6c0001808195b0390d8015a01808180705300026030103228006
  | 6, 2, 9 => 0x980c04070483580013018080e0ab2300006020601c156360004c060203836c4c00b080c0407052dd80003010300e0a6db00006020607c156060028c06020607814c0001808420c0382980013018081800afb001100301030155e60028c06020f8282ac000980c040c1689580003011a40e0d1c300006020602414406
  | 7, 0, 0 => 0x4c06020601ece0a70004c0766010300e0a70004c060206028cb5e70004e4003010300e0a70004c06c70601c142070004c06023c8300e0a70000d8e020601c144070004c0602b28300e0a70004c06020601c151f70025826020601c141a70026006020601c3e0a70004c06020601c15367003102603010301465700001be03010300e0a60004c040c1681c141a70022026030103014657
  | 7, 0, 1 => 0x4c040c2581c141a70004c06020601c3c0a70004c06020601c146e70004c043a0601c143470004c06020387c141570004c0602b50300e0a70004c040c03828681a7000002603010300e046002fc2603010300e437003f82603010300e0a70004c06020601c156970004ed003010300e0a70004c0602060b4146570000c040c038285e3870004c040c0391c141a70004c06020386c140d7
  | 7, 0, 2 => 0x2580695010300e0a70004c060206028686570004c06020601c86157000000602138300e0a60004c0602b58300e0a70004c0673010300e437000002603010d40e0a60000c040c03828802f7000010803010300e0a60004cb6030101c14157000002603010305a0060004c06020611c14657001040682010300e0a70004d280301030146570004c060c03828410370004c04e70601c141a7
  | 7, 0, 3 => 0x5bc2603010300e0a70004c06020601c141a7000000602061a00e0a60004c0730010300e0a70004c06020601c154d70004edc03010300e0a70004c060273830146570000c040c2781c143870004e16020601c141a70004c06020612c146570004c0602b68300e0a7002fc06020601c3e0a70000c04690601c143870004c06020601c156c70004d7203010300e4370000006027a0300e0a6
  | 7, 0, 4 => 0x4c06020601c364370004c06c70612c0e0a70004c06020601c760a70004c06020601c14fd70004c06020601c144370004c06020601c004370004c06020601c120a70000c040c038281a3870004d30020601c143470004c06020601c15727000013603010300e0a60004c0602065c40e0a70004c06021d0300e0a70000026940113c0e0a60004c06020601c156270004c0602b80300e0a7
  | 7, 0, 5 => 0x10406020601d700a70000006020601c3e436001040602170300e0a70004c06690601c142070004c0602038282a2070000c040c2781c144070004c06020601c863870004ee603010300e0a70000c040c0387c141570000c04690601c144070010406020601c14107000002602038282a1a60004c06020601e860a70004c06020601c155570004c0669040300e0a70000082030601c14206
  | 7, 0, 6 => 0x4c06020601c804370004ef003010300e0a7001040602061ac0e0a70019806020601c140d700000260301028ca1560004c06020601c157770004c06020601c157670004c060c038281a207001040602120300e0a7000002603061100e0a60000c040c03828800d70004c060c0391c142f70031026030101c141570004c040cba81c141a7002e406020601c3e0a70004ee803010300e0a7
  | 7, 0, 7 => 0x4c060217030360a70004c06020601c154a70004c0602062e0140070016c06020601c143870000c040cbd81c144070000ef4020601c3e0a70000c044a0601c144070004c0779010300e0a70004c06021681c14157003502603010300e0a70004c060c2581c142f70004d3003010300e0a70004c060c0382840d370000c040c0387c360a70004d720301031700a70000c040c0387c14007
  | 7, 0, 8 => 0x4c06020601c142570016c06020601c144070004c0673011240e0a70004c06020382868157003f88203010300e0a70000c040cbf01c3e0a70004c060c0387c142070004c0602064d00e0a70004c06020601c157d70004c06a5010300e0a70004c077c010300e0a70010426020601c141a70004c06020391c1415700000264c010300e0a60004d28030101c141570004c06020601c86ad7
  | 7, 0, 9 => 0x2fc2603010300e0a70004c0780010300e0a70004c0602158300e0a70004c06020601c157f700000040c038283438600104260301030146570000026033a0300e0a60004c06020601c150a70028c2603010300e4370004c06027381c141570004d04020601c141a70004c06022581c141570010406020601c3c0a7002a42603010300e0a700000265b1d0300e0a60004cb6030601c14207
  | 7, 0, 10 => 0x60206028ca3860028c06020601c3e0a70010406021d0300e0a70060c2603010300e0a7006082603010300e0a70004c06020601c152170010406020601c141a70004d8e4c010300e0a70031006020601c143870004c068201030146570004f0203010300e0a70004c06020601c866570004c063c010300e0a70024806021d0300e0a70004c06020601e040a70000c040c0382840387
  | 7, 0, 11 => 0x31006020601c144070004c042e0601c141a70004d7203010300e0a70000c040c1681c14387000002603010300e4360004c06020601f080a7000002698010300e3460000c040c03828802070004c06020601c141570010406020601c14437001040695010300e0a700000260c03828401a60004c0602168600e0a7002102603010300e4370000006022b0300e0a600000040c03828801a6
  | 7, 0, 12 => 0x2606c03010300e0a70004c06020601c360a70025006020601c143870004c06020601c140070004c0602ab0300e0a700000260306028ca2060000026034b8300e0a6000000602250300e0a600000060206028806560004c0602038282b8570980c043a0601c140d80004dbc03010300e4370000c040c0387c146570004c067301030760a70004c040c03ae0141a70004cb6030601c8e0a7
  | 7, 0, 13 => 0x4c0602c30300e0a70004c06020601c148f70004c077a010300e0a70025826030601c142070000c04270601c3e0a70000006020601c3e0a60000006020601c14a46001053003010300e0a70004e5203010300e0a70004c0602160300e0a70004c0602062400e0a70004c060217030146570000c040c1681c144070004cec030101c141570004c040c3581c141a70000c040c0391c14387
  | 7, 0, 14 => 0x4c06022781c140d70004c06023481c140d70004c068b0601c142070004c060c03828682070004c0788010300e0a70010426030101c14157001982603010300e0a70004c0602708300e4370004c0602065f80e0a70004c06020601c86e070004c0602c38300e0a70004d28030601c142070004c06c7010300e4370000c040c0391c144070004c0602061ac14657000f82603010300e0a7
  | 7, 0, 15 => 0x602038282a3860004c06020601c5e4370004c06020601c154270000d8e020601c3e0a70004c06020601c14db70004c0602061500e0a70031026030612c0e0a70004c06820101c141570004c0602060600e0a70004c06e70601c142070004c0705010300e0a70004c060c2581c14207000000602038282ab760022006020601c146570004f1203010300e0a70058426030101c14157
  | 7, 1, 0 => 0xc040c0387c142f70010406020601c141570063c2603010300e0a700000060203828801560004c040c03828861a7006382603010300e0a70004c042e158300e0a70004c043a0601c141a70004c078d010300e0a70004c078c010300e0a70028c2603010300e0a70004c06020601c158b70004c06020601c86dd7000011003010300e0a60004c078a010300e0a7001057e03010300e0a7
  | 7, 1, 1 => 0x4c060206028866570000c040c169a00e0a70004c06020601c159270004c06020601c159170004c060c03b64142070004c06021d030146570004c06020613c0e4370004c0602348300e4370004c060206028ca1a70004c06020601c147570004c06021701c141570004c06020601c146570004c060c2581c8e0a70004c06020601c15907000008203010300e4360004c0602070300e0a7
  | 7, 1, 2 => 0x4c06021701c360a7006502603010300e0a70004d30020601c141a70010406020601c143870004c0602138300e0a7000002603010300e0a60004c06020601f260a70004c06023581c141570004c060c03828408a70004c06020601c1a4370010406020601c360a70004d72020601d700a70004c0602063c80e0a70010406020601c140070004c060206028cb557002102603010300e0a7
  | 7, 1, 3 => 0x2603011a40e0d60004c06020601c3e4370026c06020612c0e0a70004c06020606c140070000c040c0387c140d70004d300301030146570010406020601c144070004c060c169100e0a70000d04020601c143870004c060206028cb7670000c040c2781c3e0a70000c04690601c3e0a700000260301030760a60004c06020601c1595700000260301030120a60004c06c70112c0e0a7
  | 7, 1, 4 => 0x1054603010300e0a7006582603010300e0a70004c0602065380e4370000c042e0601c14387002fc26020601c141a70004c040c03828357f70004c0602708300e0a70004c06020601c14e070004c0673010300e2f70004c040c03828350a70004cb603010300e4370004c0602060d40e0a70004c06c7010300e0a70004c06820601c142070004c060206028cb4a70000d04020601c14407
  | 7, 1, 5 => 0x10406020601c146570004c06020601c862070004c06020601c14dd70004c0797010300e0a70000c042e0601c144070000026020601c861a60004c060203d0c141570004c060203828861570004c040c038282a1a7002fc260301030146570004c06020601c142f70016c06020601c3e0a70000006020601c148560004ce6020601c141a70004c06021d01c141570004c06020601c144e7
  | 7, 1, 6 => 0x4c0602060b40e4370004d30030101c1415700000040c0387c141a6000000602078300e0a60004c040c0382834387000008203010300e0a600000260301030866560004c040c0386c141a70004c040c03828001a70004c0798010300e0a70004c060206028ca157000006c03010300e0a6003102603010300e437000012403010300e0a60004c0602063680e0a70004d72021d0300e0a7
  | 7, 1, 7 => 0x4c0602cc8300e0a70004c060206028ca3870004c06020601c140d70004c06020601c1a0070004c060234830120a70004c0602063d40e0a70004c06020606c146570031006020601c3e0a70004c060206028006570004c0602ab030146570004c06020601c153170000c040c03828706e7000014603010303e0a60004c06020613c0e0a70000c040c0387c142070004c0602348300e0a7
  | 7, 1, 8 => 0xc043a0601c143870004c0602063bc0e0a70004c060206028806570004c0602738300e4370010406c7010300e0a70004c0602170300e0470004c0602064500e0a70000c040c1681c3e0a70004c06020601c14f970004cb6031d0300e0a70004c06020601e960a70000006020601c146d60000006020607c146560004c06020601c8e437002442603010300e0a70004c040c03828801a7
  | 7, 1, 9 => 0x4c06020601c159b70028c26020601c141a70000c043a0601c144070004ce63c010300e0a70004c060c03828401a7005b806020601c144070004c06020601c14a47002fc26030101c141570004c0602cd0300e0a70000c040c0387c8e0a70000c040c03828005370000006020601c141060000c040c03828863870000c040c03828717270004c0602065ec0e0a70004c0602250300e0a7
  | 7, 1, 10 => 0x4c0602038282ab770004c078c01030146570028c260301030146570004c0602065380e0a70004c040c03828ca1a70000026030101c861560026006020601c143870004c079e010300e0a70004c06020601c142a70004c06020601c155f700001100301030146560067426020601c141a70004c06020601c159c70010406020601c142f70000c040c03828804370004cb603010300e0a7
  | 7, 1, 11 => 0x6020601c3c0a60000c0469078300e0a7003102603010300e0a70010406020613c0e0a70000006020601c146e6001040602348300e0a70000006020387c14156002202603010300e0a70004c06024801c141570004c0602038282a3870000026020601c141a60026006020601c144070004c06020386c141570004c06020382800157002598803010300e0a7000012c95010300e0a6
  | 7, 1, 12 => 0xc040c038282ab770004c0602064100e0a7001042603010300e4370004c0602060b40e0a70004c0602060b40e007002fc06020601c14387000008203011ac0e0a60004c063a0612c0e0a7002448203010300e0a70004c060203828801570004f3e03010300e0a70010406020601c140d70004c06020601c14d67003c02603010300e0a700000260301030146560004c0602038282a8f7
  | 7, 1, 13 => 0x4c06020601c144d700104b603010300e0a70028c26030101c141570010406020601c3e0a70010406020601c14a470000006020601c145360004c0602060a40e0a70000006020601c863860000c040c038282a387002fc06020601c144070004c0602038282b4270004c06020601c8e0a7000002603010b8360a60021006020601c144370004c06020601c15a070000026b901031700a6
  | 7, 1, 14 => 0xd04ba010300e0a70000026030101c141560004c0602061ac0e4370004c07a1010300e0a70000c040c0386c144070000c040c0382880007000f806020601c360a70004c0602170300e4370004c070b010300e0a70004c060203828ca1570000c042e2b0300e0a70000006020601c804360004c06020601c156070000c040c0386c143870000c040c03828003870000c040c0382880157
  | 7, 1, 15 => 0x10803010300e4360004c0602060281a6570028c06020601c14387002482603010300e0a70004c0602348300e0d70004c06020668c0e0a7001040602060b40e0a70004c060234830146570004c06020601f440a70004cec03010300e0a7003c08203010300e0a700000820301030146560000c040c0382870db70000c042e0601c3e0a7003108203010300e0a70004c06020601c14fc7
  | 7, 2, 0 => 0x4c06020601c15a470004e1c03010300e0a7000002603010600e0a60000c040c03828719170004c06020601c874d70004c0602060b4140070004c06b3010300e0a70028c06020601c144070000006020601c14b76005842603010300e0a70000c040c03828ca387000017e03010300e4060004c06020601c14047001042603010300e0a70004c0602064a80e0a70004c06020652c14657
  | 7, 2, 1 => 0xc040c0387c144370000082030101c1415600000cc03010300e0a60004c06020601c141070000c043a0601c3e0a70000006020601c14406000002603040300e0a6000007c03010300e0a60980c043a0601c360a80980c043a0601c140080004cb60301030146570004c06020601c15a570004c06020607c146570000c040c03828806570000006020601c143860004c06021d0300e437
  | 7, 2, 2 => 0x4c06020601d320a70004c0602038281a1570000006020601c14db60004c06020601f4c0a70004c06023481c141570004c0602170300e0a7
  | 8, 0, 0 => 0x980c040c03828caea30980c040c03829c2603010300e0a20380006020601c3e0a60980c040c0382870e130180818070d829c2603010300e0a00384d7203010300e0a70004c06020601c86c1301808180705055d7e1301808180705384d3003010300e0a70980c040c0382886e1301a54040c03829c2603010e8180705384c06020601c141a7
  | 8, 0, 1 => 0x2084c06020601c14e000980c04070505582603010300e4705384c0602060b40e0a70004c060206028cacc40980c040c03829c0013010300e0a0d304cb603010300e0a70980c040c0387c14e1301808180705035c2603010309e0705384c0602348300e0a70010406020601c14c13018081807050bdc26036380818070538002603010300e0a6
  | 8, 0, 2 => 0x980c040c3581c14e13018085c0c03829c0003010300e0a20300006020601c14386
  | 9, 0, 0 => 0x2603010300e0a6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xcd3488cddba3000000000000000000000000000000000000000000000000000000007000001c00000000000000000000000000000000000000000000000000000c30800c1820000000000000000000000000000000000000000000000000000000007001c39f0000000000000000000000000000000000000000000000000003ffc003ffe0000000000000000000000000000000000000000000000000000003f03f03f01fc000000000000000000000000000000000000000000000000000000c30f00c183c000000000000000000000000000000000000000000000000000000000001c383
  | 0, 1 => 0x33efbf400000000000000000000000000000000000000000000000000000000033ec0033fe000000000000000000000000000000000000000000000000000000000007000001c00000000000000000000000000000000000000000000000000030e38f30e1c3c0000000000000000000000000000000000000000000000000000cd3488cc1820000000000000000000000000000000000000000000000000000030c37431e3df00000000000000000000000000000000000000000000000000000c30800ddba30000000000000000000000000000000000000000000000000003303b03301fc0
  | 0, 2 => 0x3ffc70fffe0000000000000000000000000000000000000000000000000000003f1ff0ff01fc00000000000000000000000000000000000000000000000000000f1c70cf1e3c30000000000000000000000000000000000000000000000000000cd0b74cdc45c0000000000000000000000000000000000000000000000000003fffffc00000000000000000000000000000000000000000000000000000000003cf3843c38600000000000000000000000000000000000000000000000000000cd34880ddba3000000000000000000000000000000000000000000000000000030c37400001c
  | 0, 3 => 0xcd34880000000000000000000000000000000000000000000000000000000000cd34880c1820000000000000000000000000000000000000000000000000000030c37401c39f00000000000000000000000000000000000000000000000000033efb873fffe300000000000000000000000000000000000000000000000000000c30800c18200000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000003fffffc0c183c00000000000000000000000000000000000000000000000000000c30f00c183c
  | 0, 4 => 0x3cf3cfb0e1c3c00000000000000000000000000000000000000000000000000000c30800000000000000000000000000000000000000000000000000000000003fffffffe3c7c0000000000000000000000000000000000000000000000000003f03f03001c000000000000000000000000000000000000000000000000000000cd3488cc1ba00000000000000000000000000000000000000000000000000003f000fff0003f00000000000000000000000000000000000000000000000000030e38f30e1c3c00000000000000000000000000000000000000000000000000000fc0fc0fe03f
  | 0, 5 => 0x3003003003c00000000000000000000000000000000000000000000000000003cf3cfbcfdfbf0000000000000000000000000000000000000000000000000000fdf7fcfdfbff00000000000000000000000000000000000000000000000000030e38f30fdfbf0000000000000000000000000000000000000000000000000003cf0003cfc0000000000000000000000000000000000000000000000000000003f3cf7ff3e7df0000000000000000000000000000000000000000000000000000fdc000fde000000000000000000000000000000000000000000000000000000030c3743003dc
  | 0, 6 => 0x332f48b323ba30000000000000000000000000000000000000000000000000003ffc37400000000000000000000000000000000000000000000000000000000030e00730e001c000000000000000000000000000000000000000000000000000030c00031e0000000000000000000000000000000000000000000000000000003ffff8ffe3c6000000000000000000000000000000000000000000000000000030e38f0f1e3c30000000000000000000000000000000000000000000000000000f1f8f0f1fc3c0000000000000000000000000000000000000000000000000003f0ff77001c1c
  | 0, 7 => 0xfdf7fc0c183c0000000000000000000000000000000000000000000000000003fffffc0c18200000000000000000000000000000000000000000000000000000c10478c0001c0000000000000000000000000000000000000000000000000003f0c003f1e0000000000000000000000000000000000000000000000000000000c03400c1db830000000000000000000000000000000000000000000000000003f00003f00000000000000000000000000000000000000000000000000000000030c30031e3c30000000000000000000000000000000000000000000000000000000003ffffff
  | 0, 8 => 0xc03400c01b800000000000000000000000000000000000000000000000000003f3cf0ff3e7c3000000000000000000000000000000000000000000000000000030fc8831fc200000000000000000000000000000000000000000000000000000f03700f01bc00000000000000000000000000000000000000000000000000003cf3c8bce1c200000000000000000000000000000000000000000000000000003ffc003cfc0000000000000000000000000000000000000000000000000000003ffffff0e1c3c000000000000000000000000000000000000000000000000000030c374000000
  | 0, 9 => 0x30e00030e0000000000000000000000000000000000000000000000000000000030c07031e01c0000000000000000000000000000000000000000000000000003ffff8fffffe30000000000000000000000000000000000000000000000000003fe0003fe00000000000000000000000000000000000000000000000000000003003803001c0000000000000000000000000000000000000000000000000000033efbf70e1c3c0000000000000000000000000000000000000000000000000003003873001c1c0000000000000000000000000000000000000000000000000003fd3f8b0c1c20
  | 0, 10 => 0xfff000fffc00000000000000000000000000000000000000000000000000003cf3cf800000000000000000000000000000000000000000000000000000000030e070f0e03c300000000000000000000000000000000000000000000000000030e38030e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c377ce1c200000000000000000000000000000000000000000000000000003ffc0033fe0000000000000000000000000000000000000000000000000000003ffc000001fff
  | 0, 11 => 0xf1c70cf1e3c3000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000c00700c001c0000000000000000000000000000000000000000000000000003c0fc77c1fc1f0000000000000000000000000000000000000000000000000003ffff03ffffc00000000000000000000000000000000000000000000000000003f0c377f00000000000000000000000000000000000000000000000000000000302080303c7830000000000000000000000000000000000000000000000000000cd0000cdc383
  | 0, 12 => 0xcd348b32245c0000000000000000000000000000000000000000000000000003fffffc00001c000000000000000000000000000000000000000000000000000332cb7732245c0000000000000000000000000000000000000000000000000000fdf7fcfc387c0000000000000000000000000000000000000000000000000003f3cf7ff2245c000000000000000000000000000000000000000000000000000030c37430001c00000000000000000000000000000000000000000000000000000c00000dc3830000000000000000000000000000000000000000000000000003c30c7bc3c79f
  | 0, 13 => 0x3fffffc001c3c000000000000000000000000000000000000000000000000000000000031e3df000000000000000000000000000000000000000000000000000332cb77ffffff0000000000000000000000000000000000000000000000000003fffffffe000000000000000000000000000000000000000000000000000000030e38f000000000000000000000000000000000000000000000000000000000030e38830e1c2000000000000000000000000000000000000000000000000000033efbf73fffff0000000000000000000000000000000000000000000000000000fdf7fc000000
  | 0, 14 => 0xfc0740fe01f0000000000000000000000000000000000000000000000000003ffc70fffe3c30000000000000000000000000000000000000000000000000000f1c000f1e0000000000000000000000000000000000000000000000000000003c03c03c01f800000000000000000000000000000000000000000000000000003f0ff77f1ffdf000000000000000000000000000000000000000000000000000030037031c3df0000000000000000000000000000000000000000000000000000cd3488cddba30000000000000000000000000000000000000000000000000003c03803c01c00
  | 0, 15 => 0x3f03f03c01f800000000000000000000000000000000000000000000000000003ff0003ffc0000000000000000000000000000000000000000000000000000003ff3ffb0e1c3c0000000000000000000000000000000000000000000000000000fdc374fde3df0000000000000000000000000000000000000000000000000003ffc00fffe0030000000000000000000000000000000000000000000000000003ffc08bffe0230000000000000000000000000000000000000000000000000003f03803f01c000000000000000000000000000000000000000000000000000000cd3400cddb83
  | 1, 0 => 0x1c38300000000000000000000000000000000000000000000000000030e38730e1c1c0000000000000000000000000000000000000000000000000003cf3c8bffffff0000000000000000000000000000000000000000000000000003ffffffce1c200000000000000000000000000000000000000000000000000003ffcb03ffe4400000000000000000000000000000000000000000000000000003fd3f8bfddfe300000000000000000000000000000000000000000000000000033fcbff3fe47f0000000000000000000000000000000000000000000000000003fffffccc1820
  | 1, 1 => 0xc10408c1c3830000000000000000000000000000000000000000000000000003fffffc30205c000000000000000000000000000000000000000000000000000030fffc303fff00000000000000000000000000000000000000000000000000000ffcfc0ffc3f00000000000000000000000000000000000000000000000000030ff8ff0ffc3f00000000000000000000000000000000000000000000000000000e00f00e003c0000000000000000000000000000000000000000000000000000cfc4fccfe03f0000000000000000000000000000000000000000000000000003ffffff32245c
  | 1, 2 => 0x3f00303f003c00000000000000000000000000000000000000000000000000003ffffffffe0000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003fff8f3fffc3c0000000000000000000000000000000000000000000000000000000003fddfe30000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000000000003fffffffe1ffc0000000000000000000000000000000000000000000000000000fdf78cfdfbe3
  | 1, 3 => 0x3cf3fffce1fff0000000000000000000000000000000000000000000000000003ffffff0e1c200000000000000000000000000000000000000000000000000000003c88001c200000000000000000000000000000000000000000000000000003fffffffe3c7c0000000000000000000000000000000000000000000000000003ffffff001c000000000000000000000000000000000000000000000000000000fdf78c0000000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000003ffc377ffe3df
  | 1, 4 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003f03703f01bc00000000000000000000000000000000000000000000000000003f03f03f1dfc30000000000000000000000000000000000000000000000000000000000f1e3c30000000000000000000000000000000000000000000000000003fffffccddba30000000000000000000000000000000000000000000000000003f03f00f01bc00000000000000000000000000000000000000000000000000003fff48b0e1820000000000000000000000000000000000000000000000000000001fffc01ffff
  | 1, 5 => 0xcd3488cdc383000000000000000000000000000000000000000000000000000332cb7732245c0000000000000000000000000000000000000000000000000003cf3c880000000000000000000000000000000000000000000000000000000003f03b03f01fc0000000000000000000000000000000000000000000000000000030c37430205c0000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000003ffffff0e000000000000000000000000000000000000000000000000000000000000033fffff
  | 1, 6 => 0xf1c70c0000000000000000000000000000000000000000000000000000000003fefff70e1c3c0000000000000000000000000000000000000000000000000000c03400c01b800000000000000000000000000000000000000000000000000003f2ff03f23fc00000000000000000000000000000000000000000000000000003fe38f3fe1c3c0000000000000000000000000000000000000000000000000003ffffff02041c0000000000000000000000000000000000000000000000000003ffffff0204000000000000000000000000000000000000000000000000000000c03f00c01fc0
  | 1, 7 => 0x3fffffc31e3df00000000000000000000000000000000000000000000000000033fcbff3e247c0000000000000000000000000000000000000000000000000003f03f03f01fc000000000000000000000000000000000000000000000000000030e38f3001c1c0000000000000000000000000000000000000000000000000000cc3480cddba30000000000000000000000000000000000000000000000000003fd3f880000000000000000000000000000000000000000000000000000000003fff48bfffba30000000000000000000000000000000000000000000000000000cd0000cdc000
  | 1, 8 => 0x3fe3ff3fe1ffc00000000000000000000000000000000000000000000000000033ef8f33ffc3c00000000000000000000000000000000000000000000000000033ec3773fe3df0000000000000000000000000000000000000000000000000003fffffff01fc00000000000000000000000000000000000000000000000000003ffffff0e182000000000000000000000000000000000000000000000000000003fc3fc0000000000000000000000000000000000000000000000000000000003f03f03f01fc00000000000000000000000000000000000000000000000000003fffffc300000
  | 1, 9 => 0xcfc000cfe0000000000000000000000000000000000000000000000000000003fffffc0e0020000000000000000000000000000000000000000000000000000030c3743000000000000000000000000000000000000000000000000000000000000003f3e7df0000000000000000000000000000000000000000000000000000f1c77c000000000000000000000000000000000000000000000000000000000332cb7732245c00000000000000000000000000000000000000000000000000003003703003dc0000000000000000000000000000000000000000000000000000303300301bc0
  | 1, 10 => 0xf00300f003c00000000000000000000000000000000000000000000000000000f1fffcf1ffff0000000000000000000000000000000000000000000000000000cd3488cddba30000000000000000000000000000000000000000000000000003fffffc0fe03f00000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000030c37431e3df0000000000000000000000000000000000000000000000000003f03f8bf01fe30000000000000000000000000000000000000000000000000000cd34880c0000
  | 1, 11 => 0x3fff4880000000000000000000000000000000000000000000000000000000003fffc8bfffc200000000000000000000000000000000000000000000000000003cf0003ce00000000000000000000000000000000000000000000000000000003f0ff740000000000000000000000000000000000000000000000000000000000000000cddba300000000000000000000000000000000000000000000000000030e38f000001c00000000000000000000000000000000000000000000000000003fc3fc3fe3ff000000000000000000000000000000000000000000000000000000c07401e01f
  | 1, 12 => 0x3f03f000000000000000000000000000000000000000000000000000000000003cf38f3cfdc3c0000000000000000000000000000000000000000000000000003f0ff07f03fc00000000000000000000000000000000000000000000000000003ffffff0e001c0000000000000000000000000000000000000000000000000000cd3488cddba300000000000000000000000000000000000000000000000000000037fc001bff0000000000000000000000000000000000000000000000000003cf3cfbce1c3c00000000000000000000000000000000000000000000000000030e38830e1c20
  | 1, 13 => 0x30e38f3001c00000000000000000000000000000000000000000000000000000030c00031e383000000000000000000000000000000000000000000000000000000000031e3c3000000000000000000000000000000000000000000000000000030c3740000000000000000000000000000000000000000000000000000000000cd3488cc182000000000000000000000000000000000000000000000000000030c38f30c1c3c0000000000000000000000000000000000000000000000000003f00b03f0044000000000000000000000000000000000000000000000000000030f38fb0e1c3c
  | 1, 14 => 0x3fffffc302040000000000000000000000000000000000000000000000000000300007300001c0000000000000000000000000000000000000000000000000000cd34f8cddbbf00000000000000000000000000000000000000000000000000030e38f3ffffff000000000000000000000000000000000000000000000000000332cb740000000000000000000000000000000000000000000000000000000000fd3788fddbe30000000000000000000000000000000000000000000000000000cd3488cdd8200000000000000000000000000000000000000000000000000003ffffffcfdfbf
  | 1, 15 => 0x3ffffffce1c3c0000000000000000000000000000000000000000000000000003ffffff3fffff00000000000000000000000000000000000000000000000000000000000fe03f00000000000000000000000000000000000000000000000000000000fc00003f0000000000000000000000000000000000000000000000000000003bf4001fff0000000000000000000000000000000000000000000000000003cf348b0e0000000000000000000000000000000000000000000000000000000030c304302040000000000000000000000000000000000000000000000000000030c37431e01c
  | 2, 0 => 0x3ffc003f1e0000000000000000000000000000000000000000000000000000000f1c304f1e3c30000000000000000000000000000000000000000000000000003f0c377f1e3df0000000000000000000000000000000000000000000000000000cff4fccffbbf00000000000000000000000000000000000000000000000000000d00880dc0230000000000000000000000000000000000000000000000000000cc3480cc1ba000000000000000000000000000000000000000000000000000030e00030fc0000000000000000000000000000000000000000000000000000003ffc803ffe400
  | 2, 1 => 0x30c304f1e3c30000000000000000000000000000000000000000000000000003ffff8bffffe300000000000000000000000000000000000000000000000000030e38f00c183c0000000000000000000000000000000000000000000000000003fffffc02201c0000000000000000000000000000000000000000000000000003f03ffff01fff0000000000000000000000000000000000000000000000000000003f00001fc00000000000000000000000000000000000000000000000000003f0ff03f1ffc000000000000000000000000000000000000000000000000000030e38f3cfdfbf
  | 2, 2 => 0x3ff0001ffc0000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000003ffc003fe000000000000000000000000000000000000000000000000000000003cf3f43dfbff00000000000000000000000000000000000000000000000000033e00033e00000000000000000000000000000000000000000000000000000003ffffffce000000000000000000000000000000000000000000000000000000033003033003c0000000000000000000000000000000000000000000000000000030c374000000
  | 2, 3 => 0x30c30031e3c00000000000000000000000000000000000000000000000000003cd3c8bcddfa30000000000000000000000000000000000000000000000000003ffcb77ffe45c000000000000000000000000000000000000000000000000000332c0033220000000000000000000000000000000000000000000000000000003f13f0bf01fc000000000000000000000000000000000000000000000000000030e38f33fffff0000000000000000000000000000000000000000000000000000000003cfdfbf000000000000000000000000000000000000000000000000000330cb7730245c
  | 2, 4 => 0x3f00003f000000000000000000000000000000000000000000000000000000000cd3488c000000000000000000000000000000000000000000000000000000003fffffff01c000000000000000000000000000000000000000000000000000003ffffff3220000000000000000000000000000000000000000000000000000003cf3c8bce1c200000000000000000000000000000000000000000000000000000003cf8001fbf000000000000000000000000000000000000000000000000000000070c0003c30000000000000000000000000000000000000000000000000003fff803fffc00
  | 2, 5 => 0x3ffffff3e3c7c0000000000000000000000000000000000000000000000000003fffffcc00000000000000000000000000000000000000000000000000000000332cb77f3e7df0000000000000000000000000000000000000000000000000003023fff021fff0000000000000000000000000000000000000000000000000003f03f03f01fc000000000000000000000000000000000000000000000000000030e38f00c18200000000000000000000000000000000000000000000000000003ffc073ffe01c0000000000000000000000000000000000000000000000000000000003ffffe3
  | 2, 6 => 0xc3080cddba30000000000000000000000000000000000000000000000000000000003ce1c200000000000000000000000000000000000000000000000000000000000c1c3830000000000000000000000000000000000000000000000000000f0f774f1fbdf0000000000000000000000000000000000000000000000000000000003ffe3df0000000000000000000000000000000000000000000000000000000000ffe3ff00000000000000000000000000000000000000000000000000000ffffc0fffff0000000000000000000000000000000000000000000000000003ffc003f00000
  | 2, 7 => 0x3cf3c8bce1c2000000000000000000000000000000000000000000000000000033ec3770e00000000000000000000000000000000000000000000000000000003ffffff001c1c0000000000000000000000000000000000000000000000000003ffc70c0000000000000000000000000000000000000000000000000000000003ffffff0e1c3c0000000000000000000000000000000000000000000000000003ffc08bffe0200000000000000000000000000000000000000000000000000003fd348bf000000000000000000000000000000000000000000000000000000003fffffffe1c3c
  | 2, 8 => 0xcd34880000000000000000000000000000000000000000000000000000000000c00000c1c3830000000000000000000000000000000000000000000000000003fffffcc000000000000000000000000000000000000000000000000000000000cd34f800001c0000000000000000000000000000000000000000000000000000f1c77cf1e3df000000000000000000000000000000000000000000000000000030c30431e3c30000000000000000000000000000000000000000000000000000cd3ffc0000000000000000000000000000000000000000000000000000000003cf3c8bffffe3
  | 2, 9 => 0xfffff0000000000000000000000000000000000000000000000000003cf3c8bcfdfa30000000000000000000000000000000000000000000000000000cd3488cc18200000000000000000000000000000000000000000000000000000c10408000000000000000000000000000000000000000000000000000000000332cb7733e7df000000000000000000000000000000000000000000000000000030c37430205c0000000000000000000000000000000000000000000000000000f1ff8cf1ffe30000000000000000000000000000000000000000000000000003ffffff0e1c00
  | 2, 10 => 0x30c37431e3df00000000000000000000000000000000000000000000000000033efbf73e3c7c000000000000000000000000000000000000000000000000000302087302041c0000000000000000000000000000000000000000000000000000cd0000000000000000000000000000000000000000000000000000000000000002c07402201c0000000000000000000000000000000000000000000000000000c10408f1e3c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd3c88cddfa3
  | 2, 11 => 0x3020803020400000000000000000000000000000000000000000000000000000332cb74000000000000000000000000000000000000000000000000000000000030c30400000000000000000000000000000000000000000000000000000000030e38f30e1c3c0000000000000000000000000000000000000000000000000003cf3c880000000000000000000000000000000000000000000000000000000003fffffc0c000000000000000000000000000000000000000000000000000000003cf3f40c1820000000000000000000000000000000000000000000000000000000007031e3df
  | 2, 12 => 0xcd3400cddb800000000000000000000000000000000000000000000000000003ff3f8bfe1fe0000000000000000000000000000000000000000000000000000330fb7731ffdf0000000000000000000000000000000000000000000000000000f1c70cf1e3c30000000000000000000000000000000000000000000000000000000000fdfbff0000000000000000000000000000000000000000000000000000c10408c000000000000000000000000000000000000000000000000000000003fffffcf1e3c3000000000000000000000000000000000000000000000000000000000332245c
  | 2, 13 => 0x3fffffccdc0000000000000000000000000000000000000000000000000000003ffc377ffe0000000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000030c37401c3830000000000000000000000000000000000000000000000000003cf3cf8cddba300000000000000000000000000000000000000000000000000033efbf431e3df000000000000000000000000000000000000000000000000000030c37431e0000000000000000000000000000000000000000000000000000003fff8f30e1c3c
  | 2, 14 => 0x332ffff323fff0000000000000000000000000000000000000000000000000003300b033004400000000000000000000000000000000000000000000000000000cd3ffccddfff0000000000000000000000000000000000000000000000000003fffbf7ffffff0000000000000000000000000000000000000000000000000003ffff03f01fc00000000000000000000000000000000000000000000000000000000003ffe00000000000000000000000000000000000000000000000000000030c38830c1c2000000000000000000000000000000000000000000000000000033e3bf33e1ffc
  | 2, 15 => 0x3740003df0000000000000000000000000000000000000000000000000000fdf7fc31e3df0000000000000000000000000000000000000000000000000000003488001ba30000000000000000000000000000000000000000000000000003fd3f88cddba30000000000000000000000000000000000000000000000000000fdf7fccddba30000000000000000000000000000000000000000000000000003fd3f8bf01fc00000000000000000000000000000000000000000000000000003fd3f03fddfc00000000000000000000000000000000000000000000000000003fff083fff820
  | 3, 0 => 0x3cf348bcfdba300000000000000000000000000000000000000000000000000030e3fff0e1fff0000000000000000000000000000000000000000000000000000f00700f003c00000000000000000000000000000000000000000000000000000cd3488c01b800000000000000000000000000000000000000000000000000003fffffc31e0000000000000000000000000000000000000000000000000000003ffffffffffc00000000000000000000000000000000000000000000000000003ffc303ffe3c00000000000000000000000000000000000000000000000000003f0ff7431e3df
  | 3, 1 => 0x3fffffcfdfbff0000000000000000000000000000000000000000000000000003fffffc01c3830000000000000000000000000000000000000000000000000003ffc000cdc0000000000000000000000000000000000000000000000000000003f2ff77f23fdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0030e00000000000000000000000000000000000000000000000000000003ffff77ffffdf0000000000000000000000000000000000000000000000000003fdfffffdffff
  | 3, 2 => 0x3ffc00031e0000000000000000000000000000000000000000000000000000003fffffffffba30000000000000000000000000000000000000000000000000000000b7400045c0000000000000000000000000000000000000000000000000003ffffffffe3df000000000000000000000000000000000000000000000000000030fffc31ffff000000000000000000000000000000000000000000000000000030030031c3c300000000000000000000000000000000000000000000000000000000030e1c3c0000000000000000000000000000000000000000000000000003cffcffcffc3f
  | 3, 3 => 0x3fffff3fffffc0000000000000000000000000000000000000000000000000003ff3ffbffdfff0000000000000000000000000000000000000000000000000003fffffc001fff00000000000000000000000000000000000000000000000000000038f0001c3c00000000000000000000000000000000000000000000000000003000003000000000000000000000000000000000000000000000000000000003f03403f01b800000000000000000000000000000000000000000000000000003ce3cf3ce1fbc0000000000000000000000000000000000000000000000000003fe3ff3f01fc0
  | 3, 4 => 0xcd348801c38300000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000300000000000000000000000000000000000000000000000000000000000030000018000000000000000000000000000000000000000000000000000003fd348bfddba300000000000000000000000000000000000000000000000000000f00880e0020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2dd759edddba7000000000000000000000000000000000000000000000000000177dffd276eff0000000000000000000000000000000000000000000000000002dd759e8d5aa7000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003ffffffaf7eff000000000000000000000000000000000000000000000000000055559c55cba7
  | 0, 1 => 0x3fffffc0102020000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000001269af1266cfd0000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000002dd759edddba7000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003f83f23f89fc8
  | 0, 2 => 0x3ffe54ffff3120000000000000000000000000000000000000000000000000003f97f2ff99fca000000000000000000000000000000000000000000000000000051450c5183020000000000000000000000000000000000000000000000000002dd6a22ddd5480000000000000000000000000000000000000000000000000003fffffc01020200000000000000000000000000000000000000000000000000028c30928c58a50000000000000000000000000000000000000000000000000002dd759edddba7000000000000000000000000000000000000000000000000000177dffd276eff
  | 0, 3 => 0x2dd759c0102020000000000000000000000000000000000000000000000000002dd759e8d5aa7000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000002d9650ed9930200000000000000000000000000000000000000000000000000028c30928c58a50000000000000000000000000000000000000000000000000000001fbc000eef0000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003aebaf3ae7cfd
  | 0, 4 => 0x3ffffffaf7eff0000000000000000000000000000000000000000000000000002dd759c0102020000000000000000000000000000000000000000000000000003aaaa63aa34580000000000000000000000000000000000000000000000000003f83f23a81ec80000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003f8209ff891270000000000000000000000000000000000000000000000000003ffffffaf7eff000000000000000000000000000000000000000000000000000007c0dc076037
  | 0, 5 => 0x1701f21708fc80000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffe043fff110000000000000000000000000000000000000000000000000000173cf6d73a75a0000000000000000000000000000000000000000000000000003ffe043fff110000000000000000000000000000000000000000000000000000177dffd77efff
  | 0, 6 => 0x12295dd222ab70000000000000000000000000000000000000000000000000003fffffc0102020000000000000000000000000000000000000000000000000003aebaf3ae7cfd000000000000000000000000000000000000000000000000000177c04177e11000000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003aebaf05081000000000000000000000000000000000000000000000000000000515ab0518ded0000000000000000000000000000000000000000000000000003ffffffaf7eff
  | 0, 7 => 0x3ffffffaf7eff0000000000000000000000000000000000000000000000000003fffffe8d5aa70000000000000000000000000000000000000000000000000001269af1266cfd0000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003f82003f89100000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000000000003fefdfd
  | 0, 8 => 0x2d83502d89b80000000000000000000000000000000000000000000000000000051450c518302000000000000000000000000000000000000000000000000000177c04177e1100000000000000000000000000000000000000000000000000003f83f23f89fc800000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003ffffffaf7eff000000000000000000000000000000000000000000000000000177dffc010202
  | 0, 9 => 0x3aea043ae7010000000000000000000000000000000000000000000000000000177daf177edfd0000000000000000000000000000000000000000000000000002d9650ed993020000000000000000000000000000000000000000000000000003fea043fef1100000000000000000000000000000000000000000000000000003a83a23a81cc80000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000003fd7fbfad5eef
  | 0, 10 => 0x7df60076ed80000000000000000000000000000000000000000000000000003fffffc0102020000000000000000000000000000000000000000000000000003aea54fae72120000000000000000000000000000000000000000000000000003aeba63ae7cd8000000000000000000000000000000000000000000000000000055559c010202000000000000000000000000000000000000000000000000000177dffe8912020000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003ffe040010ced
  | 0, 11 => 0x508100000000000000000000000000000000000000000000000000000177dffc0102020000000000000000000000000000000000000000000000000003aebaf3ae7cfd00000000000000000000000000000000000000000000000000028fe0de8f70370000000000000000000000000000000000000000000000000003ffff63ffffd80000000000000000000000000000000000000000000000000003fffffff99302000000000000000000000000000000000000000000000000000055559c55cba70000000000000000000000000000000000000000000000000002dd759edddba7
  | 0, 12 => 0x2dd759d23265a0000000000000000000000000000000000000000000000000003fffffd276eff0000000000000000000000000000000000000000000000000001228a612224580000000000000000000000000000000000000000000000000003aaaa63aa34580000000000000000000000000000000000000000000000000001228a61222458000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000002dd759edddba7000000000000000000000000000000000000000000000000000173cf6d73a75a
  | 0, 13 => 0x3fffffc010eef000000000000000000000000000000000000000000000000000000000176edfd0000000000000000000000000000000000000000000000000001228a63fefdfd0000000000000000000000000000000000000000000000000003fffffffff3120000000000000000000000000000000000000000000000000003aebaf00000000000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffc010202
  | 0, 14 => 0x7c0dc0760370000000000000000000000000000000000000000000000000003ffe54ffff31200000000000000000000000000000000000000000000000000005140005181000000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003f83a23f89dc8
  | 0, 15 => 0x3f83f23f89fc80000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffe04ffff1120000000000000000000000000000000000000000000000000003ffe0dffff1370000000000000000000000000000000000000000000000000003f83a23f89dc80000000000000000000000000000000000000000000000000002dd759edddba7
  | 1, 0 => 0x54c9a50000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000002882003fefdfd0000000000000000000000000000000000000000000000000003fffffe8912020000000000000000000000000000000000000000000000000003ffea63fff5580000000000000000000000000000000000000000000000000003fd7fbffddfef000000000000000000000000000000000000000000000000000127cafd27647f0000000000000000000000000000000000000000000000000003fffffe891202
  | 1, 1 => 0x51450c5183020000000000000000000000000000000000000000000000000003fffffd23265a0000000000000000000000000000000000000000000000000000001fbc000eef000000000000000000000000000000000000000000000000000007c0dc0760370000000000000000000000000000000000000000000000000003affaffaf7cff00000000000000000000000000000000000000000000000000000680d0066035000000000000000000000000000000000000000000000000000007c0dc0760370000000000000000000000000000000000000000000000000003fffffd23265a
  | 1, 2 => 0x3f83f23f89fc80000000000000000000000000000000000000000000000000003fffffffff3120000000000000000000000000000000000000000000000000003ffe0400100000000000000000000000000000000000000000000000000000003fffaf3fffdfd0000000000000000000000000000000000000000000000000000000003fcdded0000000000000000000000000000000000000000000000000003fffffff993020000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dd759edddba7
  | 1, 3 => 0x2883fbe881eef0000000000000000000000000000000000000000000000000003fffffe89120200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffab365a0000000000000000000000000000000000000000000000000003ffffffa91eca0000000000000000000000000000000000000000000000000002dd759c0102020000000000000000000000000000000000000000000000000002d82002d891000000000000000000000000000000000000000000000000000003ffffffffffff
  | 1, 4 => 0x3ffffffa912020000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003fd7fbffddfef00000000000000000000000000000000000000000000000000000000005081000000000000000000000000000000000000000000000000000003fffffedddba70000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003fff5dfaf7ab70000000000000000000000000000000000000000000000000000015fbc010eef
  | 1, 5 => 0x2dd759edddba7000000000000000000000000000000000000000000000000000177dffd23265a00000000000000000000000000000000000000000000000000028820000000000000000000000000000000000000000000000000000000000003f83f23f89fc8000000000000000000000000000000000000000000000000000177dffd23265a0000000000000000000000000000000000000000000000000003fffffc054aa70000000000000000000000000000000000000000000000000003ffffffaf72120000000000000000000000000000000000000000000000000000000003fefdfd
  | 1, 6 => 0x51450c0102020000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003fabf63fabfd80000000000000000000000000000000000000000000000000003febaf3fefdfd0000000000000000000000000000000000000000000000000003fffffd23265a0000000000000000000000000000000000000000000000000003fffffc0102020000000000000000000000000000000000000000000000000002d83f22d89fc8
  | 1, 7 => 0x3fffffd77efff0000000000000000000000000000000000000000000000000001228a612224580000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003fd7fbc0102020000000000000000000000000000000000000000000000000003fff5dffffbb70000000000000000000000000000000000000000000000000002dd6002ddd100
  | 1, 8 => 0x3febff3fefffd0000000000000000000000000000000000000000000000000003fffaf3fffdfd0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffff99fca0000000000000000000000000000000000000000000000000003ffffffaf7ab7000000000000000000000000000000000000000000000000000177dffc0102020000000000000000000000000000000000000000000000000003febf63feffd80000000000000000000000000000000000000000000000000003fffffd718302
  | 1, 9 => 0x2dfe042dff1100000000000000000000000000000000000000000000000000003fffffc010202000000000000000000000000000000000000000000000000000177dffd718302000000000000000000000000000000000000000000000000000000000172a558000000000000000000000000000000000000000000000000000177dffc0102020000000000000000000000000000000000000000000000000001228a612224580000000000000000000000000000000000000000000000000001769ff176effd0000000000000000000000000000000000000000000000000003f83f23f89fc8
  | 1, 10 => 0x3f83f23f89fc80000000000000000000000000000000000000000000000000000515fbc518fef0000000000000000000000000000000000000000000000000002882002dcd9a50000000000000000000000000000000000000000000000000003fffffc076237000000000000000000000000000000000000000000000000000007c0dc010002000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000003f83fbff89fef0000000000000000000000000000000000000000000000000002dd759e8d5202
  | 1, 11 => 0x3fff5dc0102020000000000000000000000000000000000000000000000000003ffe043fff11000000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003fffffc0102020000000000000000000000000000000000000000000000000000000002dcd9a50000000000000000000000000000000000000000000000000003aebaf1266cfd000000000000000000000000000000000000000000000000000177dffd77efff000000000000000000000000000000000000000000000000000007c0dc076037
  | 1, 12 => 0x3f83f200002000000000000000000000000000000000000000000000000000003fffaf3fffdfd0000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003fd7fbffddfef0000000000000000000000000000000000000000000000000000001fbc000eef0000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000002882002881000
  | 1, 13 => 0x3aebaf3a81cc8000000000000000000000000000000000000000000000000000177d5dd77ebb70000000000000000000000000000000000000000000000000000000000508100000000000000000000000000000000000000000000000000000177dffd210eca0000000000000000000000000000000000000000000000000002dd759e8912020000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000003f82a23f895480000000000000000000000000000000000000000000000000003aebaf3ae7cfd
  | 1, 14 => 0x3fffffc0102020000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003aebaf3fefdfd000000000000000000000000000000000000000000000000000177dffc0102020000000000000000000000000000000000000000000000000003fd7fbffddfef0000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003ffffffffffff
  | 1, 15 => 0x3ffffffaf7eff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000000000066035000000000000000000000000000000000000000000000000000000009c0000270000000000000000000000000000000000000000000000000000001fbc000eef0000000000000000000000000000000000000000000000000003fff5dfaf72120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177dffd77efff
  | 2, 0 => 0x3ffe043fff110000000000000000000000000000000000000000000000000000051450c5183020000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dff5dedffbb7000000000000000000000000000000000000000000000000000005409c0540270000000000000000000000000000000000000000000000000002dc3592dcdba50000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003ffe043fff110
  | 2, 1 => 0x5081000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000003fffffc0322120000000000000000000000000000000000000000000000000003f83fbff89fef0000000000000000000000000000000000000000000000000000001f20000ec80000000000000000000000000000000000000000000000000003ffff63ffffd80000000000000000000000000000000000000000000000000003aebaf3fefdfd
  | 2, 2 => 0x1fb0000eed0000000000000000000000000000000000000000000000000003fffffd2762120000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fea043fef1100000000000000000000000000000000000000000000000000003fffffe8912020000000000000000000000000000000000000000000000000003f83f23f89fc8000000000000000000000000000000000000000000000000000177dffc054aa7
  | 2, 3 => 0x177df6177efd80000000000000000000000000000000000000000000000000003fd7fbffddfef0000000000000000000000000000000000000000000000000003ffea63fff55800000000000000000000000000000000000000000000000000012280412220100000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003aebaf3fefdfd0000000000000000000000000000000000000000000000000000000003fefdfd0000000000000000000000000000000000000000000000000001228a61222458
  | 2, 4 => 0x3f83a23f89dc80000000000000000000000000000000000000000000000000002dd759ed993020000000000000000000000000000000000000000000000000003fffffff99fca0000000000000000000000000000000000000000000000000003fffffd2322120000000000000000000000000000000000000000000000000002dd759e8912020000000000000000000000000000000000000000000000000000001fbc000eef000000000000000000000000000000000000000000000000000000050c0002020000000000000000000000000000000000000000000000000003fffa63fffdd8
  | 2, 5 => 0x3ffffffaf7eff0000000000000000000000000000000000000000000000000003fffffed993020000000000000000000000000000000000000000000000000001228a6172a5580000000000000000000000000000000000000000000000000000001fbc000eef0000000000000000000000000000000000000000000000000003fc3fb3fcdfed0000000000000000000000000000000000000000000000000003aebaf28c58a50000000000000000000000000000000000000000000000000003fffaf3fffdfd0000000000000000000000000000000000000000000000000000000002d89100
  | 2, 6 => 0x28c3092dcd9a5000000000000000000000000000000000000000000000000000000000288100000000000000000000000000000000000000000000000000000000000005081000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000000003fefdfd000000000000000000000000000000000000000000000000000000000056e135000000000000000000000000000000000000000000000000000007dffc076eff0000000000000000000000000000000000000000000000000003ffe043f99100
  | 2, 7 => 0x28820028810000000000000000000000000000000000000000000000000000003ffffffaf72120000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003ffe54c0102020000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003ffe043fff1100000000000000000000000000000000000000000000000000003fd759ff993020000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 8 => 0x2dd759c054aa70000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000003fffffc0102020000000000000000000000000000000000000000000000000003fffffd276eff000000000000000000000000000000000000000000000000000177dffd77efff000000000000000000000000000000000000000000000000000051450c5183020000000000000000000000000000000000000000000000000002dd7fbc0102020000000000000000000000000000000000000000000000000002882002d89100
  | 2, 9 => 0x66cfd0000000000000000000000000000000000000000000000000002dd759edddba70000000000000000000000000000000000000000000000000002882002881000000000000000000000000000000000000000000000000000000051450c010202000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000001228a61222458000000000000000000000000000000000000000000000000000051450c5183020000000000000000000000000000000000000000000000000003ffffffaf7eda
  | 2, 10 => 0x1228a6176edfd0000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000001228a612224580000000000000000000000000000000000000000000000000002dd759c01020200000000000000000000000000000000000000000000000000000280400220100000000000000000000000000000000000000000000000000000000000508100000000000000000000000000000000000000000000000000000055559c054aa70000000000000000000000000000000000000000000000000002dd759edddba7
  | 2, 11 => 0x1228a60000000000000000000000000000000000000000000000000000000000051450c0102020000000000000000000000000000000000000000000000000003aebaf3ae7cfd0000000000000000000000000000000000000000000000000002dd759c0102020000000000000000000000000000000000000000000000000003fffffe8d52020000000000000000000000000000000000000000000000000003fffffe8d5aa70000000000000000000000000000000000000000000000000001269af176edfd
  | 2, 12 => 0x2dd7502dddb800000000000000000000000000000000000000000000000000003f83f23f89fc80000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000051450c5183020000000000000000000000000000000000000000000000000000000003fefdfd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc5183020000000000000000000000000000000000000000000000000000000001222458
  | 2, 13 => 0x3fffffeddd3020000000000000000000000000000000000000000000000000003fffffffff3120000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffc55cba70000000000000000000000000000000000000000000000000003fffffedddba70000000000000000000000000000000000000000000000000003fffffd77efff000000000000000000000000000000000000000000000000000177dffd77e3120000000000000000000000000000000000000000000000000003fffaf3af7cfd
  | 2, 14 => 0x1229ffd222eff0000000000000000000000000000000000000000000000000001200a212004480000000000000000000000000000000000000000000000000002dd7fbedddfef0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff63f99fc80000000000000000000000000000000000000000000000000000000003fef1100000000000000000000000000000000000000000000000000003ac3ab3ac5ced0000000000000000000000000000000000000000000000000003febff3fefffd
  | 2, 15 => 0x1fbc000eef0000000000000000000000000000000000000000000000000003fffffd77efff000000000000000000000000000000000000000000000000000000159c000aa70000000000000000000000000000000000000000000000000003fd7fbedddba70000000000000000000000000000000000000000000000000003fffffedddba70000000000000000000000000000000000000000000000000003fd7fbff99fca0000000000000000000000000000000000000000000000000003fd7f23fddfc80000000000000000000000000000000000000000000000000003fff0d3fff9b5
  | 3, 0 => 0x3fff5dffffbb70000000000000000000000000000000000000000000000000003aebfffae7eff00000000000000000000000000000000000000000000000000005005005083000000000000000000000000000000000000000000000000000002dd759ed99b820000000000000000000000000000000000000000000000000003fffffd77e3120000000000000000000000000000000000000000000000000003ffffffffffda0000000000000000000000000000000000000000000000000003ffff63ffffd80000000000000000000000000000000000000000000000000003fffffd77efff
  | 3, 1 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffffc55cba70000000000000000000000000000000000000000000000000003ffe042ddd1000000000000000000000000000000000000000000000000000003fabf63fabfd800000000000000000000000000000000000000000000000000012680412660100000000000000000000000000000000000000000000000000003ffe043af70100000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 2 => 0x3ffe04177e1100000000000000000000000000000000000000000000000000003fffffffffbb70000000000000000000000000000000000000000000000000000000a200004480000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000001755fbd75cfef0000000000000000000000000000000000000000000000000000000003ae7cfd00000000000000000000000000000000000000000000000000028fe0de8f7037
  | 3, 3 => 0x3fffff3fffffd0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffc010eef0000000000000000000000000000000000000000000000000000001ab0000ced00000000000000000000000000000000000000000000000000017000017081000000000000000000000000000000000000000000000000000003f83503f89b800000000000000000000000000000000000000000000000000003febff3fefffd0000000000000000000000000000000000000000000000000003febff3f89fc8
  | 3, 4 => 0x2dd759c55cba70000000000000000000000000000000000000000000000000000501500508b8000000000000000000000000000000000000000000000000000000410900448a50000000000000000000000000000000000000000000000000003a82003a8100000000000000000000000000000000000000000000000000000028830028818800000000000000000000000000000000000000000000000000003fd759ffddba70000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 423 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 423 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 423 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 423 then wireAt i else 0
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
  | 5 => 1
  | 6 => 97
  | 7 => 56
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x938c990d
  | 6, 0 => 0x9ed6293196221b21902d5b0c8e6a85208b7137ab8a7a9a9d8a2f0bc1896611f28284318978b9448073b23fea736c3eab6ff442ca6fa4586169f194fb69904ec9660234196552ddc964f83f645ef5b1065cf3f3cf5c624eb45a2cc3f455e2737254306802509b8e214e944b3c4bd5d5044b83029749ee7a49481af57146c1b2c8468e3af943df8d0243b89a5d40d790203d4cb9023c9dc9243c394efb3b113a1f371fff3132dfd22e316c6b9a2bf0eb492a4abc0b26bcb7da20f0ba561e09700e1c0015e91b30be7f1914119e184f715d1658ec5615459a96132809e30c5be1980c12d1f908a8672206a5dad805ecc2ee05eb79380330b35301766d8100f8abef
  | 6, 1 => 0xffe602bdfbcb785cf5f4fc2af56a71faf49b75c0ee12c54dec6f887bebb11d6be836ca65e6527f1ce4db98e8de3480bcdcc9e4eed76d37a2cfd29977cfba4a1ccec12179ce46ef54c3cb5e91bcd4bababc2067d6bbf07120b9695cedb9653685b62fce1db6231338b5b4c94fb187c3e5ad975e97ad209d4facd99b96ab94a992a70aed3f
  | 7, 0 => 0xfe971ab2fb1c975df071128beee8ad45e8f3ed30e7311744dd21c15adb4ac3adda5e734ed2b37aa2cd7353edca94fea2c87c4895c3101f35c08ae272b8e919f6b6e02c80afe37ca7a86c13e6a5937c4ea0e187959f1f0e9294ffe11f8a713de3831991366f1f7e7a6bee9c076724e6de5bcd8fcd59bf3e1355e7a0d652e2f8d7526f455b4e31041e4cfebf194c6505a34b8b4c2a479295b946d957714433319840fd5c893f1911403c05e1c63bbd9fd83b9517d92cbbaac62563fe1925029ba323bebf211c91f0b519570811122bc8a90f52f7e705a02dba0346c6ec0122554d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 6, 3 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 671 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 671 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 550 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 550 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 36 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 36 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764834918858530944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77173__k10_aux

theorem PEqualNP.Outside.V_meta_77173__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918858530944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918858530944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77173__k10_aux.upper, PEqualNP.Outside.V_meta_77173__k10_aux.lower⟩
