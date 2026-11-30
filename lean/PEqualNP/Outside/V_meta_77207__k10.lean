import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77207__k10_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a8808088880000a8a8808088880000a8a8808088880000a8a8808088880000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaa8c080c888c000eaa8c080c888c000eaa8c080c888c000eaa8c080c888c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 19), (7, 23), (7, 39), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (35, 39), (35, 51), (37, 39), (37, 53), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [3, 7, 7, 17, 18, 21, 21, 22, 35, 35, 37, 37, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [19, 23, 39, 19, 19, 23, 53, 23, 39, 51, 39, 53, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [23120433194771]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe1109710
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3ff000000000000000000000000000000000000000000000000000000000000031ce6000000000000000000000000000000000000000000000000000000000003e0f80000000000000000000000000000000000000000000000000000000000031c0000000000000000000000000000000000000000000000000000000000000293970000000000000000000000000000000000000000000000000000000000006f6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff440000000000000000000000000000000000000000000000000000000000035de6000000000000000000000000000000000000000000000000000000000003eafb0000000000000000000000000000000000000000000000000000000000035d44000000000000000000000000000000000000000000000000000000000002b7bf000000000000000000000000000000000000000000000000000000000003ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (6, 14), (7, 15), (7, 23), (7, 39), (10, 14), (11, 15), (11, 27), (12, 14), (13, 15), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (22, 30), (25, 27), (25, 57), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (35, 39), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 57), (42, 46), (43, 47), (43, 59), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 6, 7, 7, 7, 10, 11, 11, 12, 13, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 29, 29, 35, 35, 37, 37, 38, 38, 41, 42, 43, 43, 44, 45, 45, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [19, 14, 15, 23, 39, 14, 15, 27, 14, 15, 19, 19, 23, 53, 23, 30, 27, 57, 27, 30, 30, 31, 61, 39, 51, 39, 53, 39, 46, 57, 46, 47, 59, 46, 47, 61, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [54061511806483, 54000743812665, 59559285820967, 49602697302837, 66203451724558, 12125518509326, 7890344940327, 54126087310905, 47404312759835, 54060872044089, 54070065958453, 30834395788046, 59499192061459, 23120433194771, 7890344939047]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 249
  | 6 => 1098
  | 7 => 768
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc68aef1b8fdc3e9f7bb37fff69a56fd609888472
  | 5, 0 => 0x390c53c038b34bc3377d550c377c4b0136b3a60634da330034cbd517348167d93420ed1032dec133323918a930513f0f295bb3472889cc76285ad5fb28557a0a25637b5323346ccd2265803922111ad02187b16c20bae7942035de4b202215df1ff684321f6e31711e97c32f1e4adc7b1e37ff441ddc9d3f1c815cad1a077bf2192e221717b96c1b17900ecf177cc5fe1729469913ea5ca8133e84c112f95c9112cab24e12881a4c11b3dfff10ce3d5f10a3d2310ebb1b540e757bcd0d213aee0ca3b5de0c54cf460be6d814096ca61209422dad07b9bcfa0784ed8806f786ca067f12b906658fb805eb4e420546bbe702e354b502d3266202274e7b00993710
  | 5, 1 => 0x729254027263f4d07113d9c170129c356d27b7b26c66792d6c4d55576b3f50086a0153b26926e5bd68f07097686d9fcd658b6d1c64d3abf16465a44a63a30bbe62be5a756262d6a560b2e2d25e4628bc5def06025dcf567e5d3cd68d5ca912165c74a1955bafa1ca5b3ec55e5a9d2af859df37c559daaef058b4d59658645d93572b72a656f1e70e56ed5c5755e0f59e55a3fd585573433b539823e552bc02a9528bd5785277fb07516db755515210cf513cd68450f654895054c67c4e648a904d0bc2944be4ad0a49ef38174886f7a6479d9f5045e2cb41457a8313439b656543413f473fde6e8b3eeb79233d3683273cf59fa73acd4ed43a53c3083a4163b0
  | 5, 2 => 0xc5eecab7c564ca62c4e64ae1c406b18bc356d579bff5c8ddbb163816ba346190b8fbf8e2b434601db2cbece3b2553ffcafcd51d7ae2cc04ead3a45c1ac10017cabf42c89ab88dcbfab23472da9ba771aa5402875a3cb43f7a3630377a2ff17439f7f57a99ea4d57f9cb90d3a9bd4dae39b41166c99bd0b2a991539b198f28dab9634495d95a12445943fb8129209edda91a9939791842734911817a58f6629ac8f4176b68eaafb138da0978a8aa95f9a8a1869478a0ad16987646190862458958144f5ff8056d14d8009ee257e0089aa7da394677d06b4c27bddd5a07ad094b77965532a78f95c1f78138511777fc09a7720d34e768b9545764d2b4a731d0194
  | 5, 3 => 0xfc218ed8facfa1cefa6af001fa210620f71c1030f6695488f20e9966f184ca38f037db18f017791eefbe0b3def3806bfedea79aaedb15372ed3afeafeaf9c582e9c683a6e98e6124e8fa9cade811cad3e6bd2d42e69ded7de5fc05cee594636fe498c4b8e26a664ae22d262ae207f94adff948f9df2d496dde56981fdd87f494dd1a5b1cdc21711bd86742e3d4ce6d2fd48fdd54d47d2d29d449a65fd410831cd2c24784d02316fecef16b05cd1dcea2cc4c8453cbcb64c9cba49ca0cba0019fca9a965aca658e24c93d83abc878272ac8373744c7be00b4c71ed96bc6a20bd2c67cb4af
  | 6, 0 => 0xd15d59f0ce919930c86d19d0c76b2fc0c5be1980c12d1f90b8dbacc0b760dc10b1419d90ac0be340a5a9dcf0a533d690a25bb570a0ee3b50a0aa76c0a07784409ad6c7409962958097f425508c07176088b9c3708461754082a1dbb0816162107fe25ca07d36c8207b9bcfa076a3e3a073fa10a071ebcc6070b6e2706e534f106b6b95906a5dad80670b57b05ecc2ee05a94a3505a60b080573298d0567fa510524aa2c04fa332104d61224046755160462e13503e84179033c60d90334891e0330b35302d338cd027b432e023e5948022c4bdc022760e602187aa10208f2360184b62a01766d81013b890c0104b42a00f8abef0084b00c0012918d0010041b
  | 6, 1 => 0x1cf69e0d1cb356241c4c67451c47a89d1ba8fd461b8989a61b30be7f1b086a1c1af080381ae554351acafc521a49943a19f58fc019b9c8681932068f18a1f77718917f94185e1bcc185ae1601831f6cc180bfcf817e5a7ad17da74f31783d36c17802805175f8857170d28fa170095b516fa6efa167b58e8165bdebe1658ec5616541029163ccd4b15459a96152bd00a151b48d31504d43414c746c714a1cfb5149a449b146dd678145b541c13e889c512f95c9112e6d7151182c6e911418fe410d6ef0210ac4a07108dfb0010886d16106d9edf104494740f39231c0f32ce300f0a2ca10ef87a470ed48efb0eccb7400ebb1b540ea563de0dba13340d7be684
  | 6, 2 => 0x2f364e4c2f16dd022eec00002ee5b6912eb1aa0b2ea6c05d2e80e4e22ddb3bc92d7eac952d6ecb4f2d3cb38d2cfd4cb22c9221e72baf016a2bac739c2b8ad2742a8549b02a7a04d92a6115a22a4abc0b2a410c032a1cd32229c9f845298caa252967649129450b2728ebeb2e28e9a9222866bf56282d806127bf8f0327a448362791efa126786960264570c02608ac44254ee82f241a1c8a23a8da94234d886f23197be922cb4d0d223769d321f40ce021d6d258212acd6b20f0ba5620476526201958db2014b8841fbbaa661f8294af1f6e31711f601c511ed2190f1ea7e76f1e9577501dfc4fb01df565bf1de8e6291de8a87b1db48e521d815c911d62fcac
  | 6, 3 => 0x3d2718ad3cc117773c9b41913c904c443c153f903bf920853bcc4b8e3bc2caa43b3a508c3a7dbf433a728eb63a477a8b3a36cad53a1aabca3a0dba0e39a6d15b396b594f3961e227395f96ae394fcac6394c3f4b39385a32390d0b5438d4e1af3899aedb38650d423837a20037a5ab2f378bca19371fff3136e64155369255f03666b6bc35fa329535e29a0f3582312935389f973524378134d6594234bd92e334b63239344e166f344b14f1340c055d33bf6f82337932f9336ab0ed333c765832dfd22e32c3ca6c32c32c7d32b9d019329b14f232998b1f329818b0322057b6320a357a32008a2931be3162318eea8b31747fcf314fc4ae3133a6e830341d6c
  | 6, 4 => 0x4bfbcd8a4bd0eb074b8302974b3060ba4afccd1e4ad4adef4ab096b74a974fec4a42829849ee7a4949e34a3c499b5245494e12bb494735504940b5f64926b510490705cf48ef7a5e48612fe147a969a647a37985479899714762397847610a6f4741da7546f8474e46c1b2c8464e4aab463be178460c542045eb319d45dc9cc345d63c9845c4616d45a5371e45701e2244e31715448e9c83448677754421a80f43cfd02243c057a643a5743a43a1de0c433fa33f4323f83b4307d93042d567a8421efd3341d18a474197cdb141814761417ae7e7415cb16f408a0596405380cd3fd129013fa021c53f313b653e51fe3b3da13db43d7b1e3a3d3209773d277efd
  | 6, 5 => 0x5d863dab5d3edab75d22bbac5d0437f15d03b9ec5cfc81f05cf2b5ff5c8e153c5c74a1955b141d745a85e4375a68458d59cc583a597866275932157958c2049758bcfd23588e546458814a3c5745e0fb56d50a2756c1f2db56b21c845683799a559b0952557f5c91557784d655285395550e493254f4fcba54aaacd3547db453547c7bae54306802542a3bbc540d75f753b9ba09538a35da533ce857531098e0527c935651eea6ae516453ce513d654050fcb6f2507c18da5051ca7b4fd63c634f8a3cb44f5a6fd74eda045e4ed591294ecd1a174eb232304e7421054e4076434e226b744de1bf624d24cf014ce69ba94ccd68b54cad02654c3ac3c24c3713e3
  | 6, 6 => 0x69627b62689eda766821124f67b8600567a1484c6781ad78676ecbc2670c881e670627f366fae65966e4cb6d66c490a2667b89e2664f68736624a083661766a565d40dfd65bfd90d65b5aefd65533e696539ae4664f83f6464ef0a7e6452eb0d64127297632c349262d8cb5d62b51302628d2c46628562b16280cd08627b8a146261cfa961c51f9f61c4a062617feb5d6175c9e86147e0bb6130f73c61113cc260f461d060f0e55260c081b760804f1e602bb2d3602b50d26014a9d0600b42b25ff88ac55fc3552a5fb4db715fae7b465f726dc35f71edf25f3c4a0f5f16df6a5e74b1945e71f8f65e656a0e5df820a75ddc019c5dd275755dd029f45d9e8de6
  | 6, 7 => 0x7976ef167965532a793cfc4f79200ff078b944807898b89a78734632784a37a47846c68b7834c39577c76e4b772d50a876ec036776583ef0764d3db5764d2b4a761580527603a2dd75d13e92755c77a175151b7474febb12744fee3074391d8f73fbe2cc736c3eab730ae2ca72d87a3471faf6d871c71b6c71a2858c711aed5170f9934070ba280f706fc19e701c39856ff7ece76ff442ca6ff14a9a6fa458616f384a306f0092436ec539806e7d846d6e13b8366df384186dcb66586dc9b1f96d89a1566d87e1ce6d5d4dc16d3049b76d19a2926cd3af3b6cd020406c8913746c55d0e46c33a2316c02de6e6bbfeeb56bb59c5b6ba2e3c56ab50f9369d42390
  | 6, 8 => 0x85a4a1268577d8858575342885542c2584fccbd184c9baf484952cea8490d6448430e6bc8408da6a83e4fe5d83db047682d256fe82843189827719248268127e82212cd381f06d1281d44e07819b4b088182b759817986fa8134181c8103242c80f5fc9980f382ad80a2987a8076a51f807590388073565a7fefa5537fc490577fa1e4517f9ad7a77f7faf457f5d02fb7ee26c7b7e6b005c7e41b25a7dd684707dd29a7c7d9e80da7d76b7087d3ab3ae7d05f6f57cc86c177cacf5f97cac07e37c94136b7c8d51b07c6b304c7c4862047bdfce387bb3936c7ba061757b901b097acc2fde7a98c0657a5d67a27a2be2bb7a1a3cad79e743ee79a9ddf4797ec6d1
  | 6, 9 => 0x9522500394fb60b6945f6d9c93ab6f8d934f2dc492f9ae4292f6b09392bf5822927e36f2924ad8ac92378418920b188891d7069f9180cfe5916748739129b39190532c1a902d5b0c8fdf0cbf8fa1088c8f6a7ab58f4be6f88f1475508e8f081c8e6dd7328e6a85208e26e5f78ddc96dc8dcccf308d7ea7078d7584e38ce6acb38c0b847c8bfbf3508b6e36028b34a47b8b204bc98b1d8f938b047cde8af32bff8ae435ad8a7a9db88a7a9a9d8a3c9d7c8a2f0bc18a0a542789cec5d189c669248990c85b897d0b8e88d6051288d133a7888a4536883d2e4d880cdd5b87f329e787f05116876461908747520087347efa868e67f0862eae4f8604fe9385b1d12f
  | 6, 10 => 0xa6768364a66877f9a5da4240a59a5c9ea54674b0a51dfaf1a4e102aba4bc745ba4a14780a406231da3e292d5a3cb43f7a3c1e73da3a74f86a37f1985a35ef42ea35a4b36a34fd1cea2dee76ea2b12677a2ae82fba296fa28a22d274ca1b5005aa1b479b5a1745b98a1087aaba0fdb8f1a074b5ca9f67cab99f4d72d69efdaaf79ed629319ea165819e8013fc9e589e249e2dbe589e236acf9d6407ef9c224ca49c18e74f9c029e899bd4dae39b5bb1f19b5a8a139b52b2589b41166c9b27dcd09b27740c9b21b25d9adb35989aa6da719a022e7c995be1e199428cac992c3d6a99179fc898b5e8a797c6c60c97942172977eb5a296bc370a9679336095bdb7e2
  | 6, 11 => 0xb4c8726fb4be85ccb4ac87d5b45f1edeb4081b57b3beb898b3b8f888b369e4f5b34b2de9b334208fb324fe99b312af53b2a179deb2a00218b2295fe2b224595eb18a9ed7b03b1c5fafedb434afecda51afcf8922af81c9c5af4f6175af3e8a8faef39f1aaeb1faadae7a07f8ae6d575aade4d713add5ff5eadce3011adcd0863ad87bef6ad7e5da4ad40cc1bad2c0b55ad209d4fad0c5bd1acd99b96ac9e215dac637b96ac3c988dac142108abe61769abb4f5adabb1a6e8ab9587ddab94a992ab6b67d5ab42051eab3a3f82aaf860f8aab60831aa9b5389aa4ba25ea8fc3611a8cc5a0fa8255610a7b2ffc7a76b4f4da750f76aa70aed3fa6bf7766a6a51f83
  | 6, 12 => 0xc45ac750c4374b3ac406c3f6c3cecc72c3b8384fc3a85e1ec3409628c3248b03c2d474bfc2b84153c25748e3c23ae89fc1fd94bec1bcbd40c1438dfbc0eb8503c0aefa8cc0a3db5dc060a091c007349cbfcadd86bfc27170bf9f3490bf3fcb31bf169989beb94159be93f34abe81d49cbdbc8780bd575833bd15572dbcf80b4bbcd4bababccf522bbc8b9d4cbc2067d6bbf07120bba988a8bb9554cdbb8a5aaabb3f33fabb37a523bb2c83cfbafd75fcba8bcd3cba5b0813ba0e68efb9a1b450b9720104b9719e2ab9695cedb9653685b95247afb8200a2db7beecdcb792a617b749d50ab73c469db6187b80b5ed3c51b5a0c1abb574c2ceb53b33b9b533f09f
  | 6, 13 => 0xd03db7cad02ede41d02316fed000bef7cfd29977cfa9f353cf93d6a0cf6ae6fbcf171212cf16e621cf104267cec12179ce8e225cce6a62a9cde714bccdb5173bcd6c83e8cd4d4423cd4223a3cd029b64ccd7abf8cccc8a9ecca51854cc43ba15cc3c097fcb9f62becb7a0fdfcb5b9707cad7f953ca2c216cca011952c95c486fc955416bc949a14ac9342601c92eff1fc91ee96ac8bad58ec8b74ff0c8a2587dc89d7b8fc89b3aa8c8897092c8863972c85246a6c83f717cc8357b33c803b5f7c802f5cdc7e9128dc75cace6c7581aaac74f6e12c7230208c6d99631c6bcc5edc65e5153c614d73bc610ee06c576664ec55adcc7c4f23cc7c4af04e0c484c5f5
  | 6, 14 => 0xe2331972e1d78511e1ccf1efe1c1513be1989ce6e186239fe17ef874e17af7d2e164f719e1559b8fe0cf1febe0b0c46fe0551cf8e054a0c7e01ab8c1dfa8f2e8df9bd708df1af192deb9fbbcde3eef08de3480bcdd71a4dadd580b4fdd10cae8dcf7b9f8dcc9e4eedcb029fddc90cb08dc240b61db3264eddaba50fad977733ed96a2915d947d6bcd8bdf00cd8665237d83c1955d83420ded8078597d7fe104bd7bf8d9ad7b2b7e6d78489b0d6d828a2d69581d4d66d61e3d5ba5b61d59bfc3bd5729a07d55324bed51552b6d499d050d454066cd43a869fd3ca8f6fd2e04dfdd2b65212d23889ebd22be54ed1a51e2fd1256833d11892ced07e7903d0473762
  | 6, 15 => 0xf1d10e6ff15ee254f12bd3c4f0ffaaaef0d41a31f0089112efa703a7ef9917deef959e75ef8cabc4ef8bcdfbef6b2279eeb6c0aeee12c54dee108515edff4ae2edf3b601eda8014eed9ec393ed2e695fed14e65eec9c2465ec9aa4e8ec6f887bec452a34ec41d777ec0423fcebf6128debed4b1aebb2e6e3ebb11d6beb9e1ad9eb1a9bc8eaf9c582ea7e1bbfea61fcb4ea1a7b81e9d243d8e9c4d5cfe9bd95f2e9bb432de9b624cde9827d08e918fde8e8d6a521e82f92fee6527f1ce64c55b1e59b1a55e59a4bdce579ce2be54da7b3e542f83be50d6128e4de2998e4db98e8e458c67ce41d95bbe3e26edde3963e6de34e74c9e2d0e57ee27a972be25e7820
  | 6, 16 => 0xfe2c1ca4fdf4a2a0fdaefc54fda28674fd93ab53fd890f63fd6000eefd03f230fcf71076fcab9746fc91d61bfc697111fc02cecffba0428cfb964055fb6d2ecffb414537fad792e2fad3ffe0facfb439fac5e212fac0f34cfa99b34efa9321d7fa8559f5fa5536aff9fa5aa8f9f5fb7ff9eddb67f9e348d9f9a8b337f9963cc4f97a08f4f93770f2f914bcf6f8d39dbaf80adb2cf794c018f760f6a9f75328d7f6b5bc52f6af865bf65e2a99f5ece40cf585ad9ef56a71faf5607dcdf54e52eff524d273f4fbad49f49b6d07f46fc605f421cbc3f407a890f3ea6d26f3756ca3f36d449cf353e2dff30425ecf2ab5983f2a008caf2962ebaf1dfc445f1deac57
  | 6, 17 => 0xffe602bdffe0783cffdd78bdff49e5b7ff3a2dc7ff2ee50eff0d80a2ff0a572aff0316fafe6faf54
  | 7, 0 => 0x147387c81444561114352eb4141f8fdd140ddc3213ec0a3313cb5eb413b478a213a260fd131d3b54122bc8a911f546a611c9fc59108cbea2106602d20f52f7e70edcd7070ed48efb0ecd7e060eccb7400ebb1b540e62c7b30de1f81f0dd0f89d0dbed9ef0db6ae630db3a33c0d359d660d31a8270c11c00d0c0c577e0b8bbf6b0b5d6d290b0770120ae68dfb0a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810670b57b0626d89105a02dba0544cdf60499b2c1046cf47e0451cc9a03a5f4b303490f6b02fbbdeb02f5fddb02c7e1c6028b04db01dd076b01c0cf2f0122554d00f8abef00f26ece002f4827
  | 7, 1 => 0x28f2496d28a5bcb42880e0ed280c081526c74c0626b60929257200952563fe1925029ba324f1d90e242a74e0241a19e72358f6eb22f2b39022d42c94225227cd2232fccd21f40ce021da3c20216845b420c3fe2c20bd10b42039fdd7201138cd1f601c511eb180c41dbf2e791d0c61251c91f0b51c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae554351acafc521a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf19570811194d07b418bc18ae18b98c20189246be186b8f5c17c2485d1780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a
  | 7, 2 => 0x3cc117773ca49d893c5cd0913c153f903c05e1c63bcc4b8e3bbd9fd83ba453603b9517d93b8c25f93b41294f3aefec363a9cdd1a3a36cad53a2919be395780d438f32a2038d4e1af3889bf72386dc67538495668376a4f69375c328c3661bf2535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac4949335a9b0e333c765832b9d01931c32ec331b30d7c31701ec5315f0dca313507a630c2219f30b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f57be142f1086872ee5f83b2eb1aa0b2d6782ad2cfda1512cf45da32ceb381e2cc710002cbbaac62c9d909e2c4612372b5379482ad2a9b42aa9504829f7564d2955dcb1292e66d9
  | 7, 3 => 0x4e828a574e31041e4e14e5134d8180284d2885244cfebf194cd3f7294cae6cf64c8d80f44c8364a34c6505a34c50a0f34c1021324c02950f4b8b4c2a4b550f714b36c4a04b0d465449d837ae49c137dd48bfad1f48be36e948a30f4847f7376147c09368479295b9477294e6470ecdb246f3f1d646e757da46d9577146cd9c504621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff64433319843cfd0224323f83b42d860fb42a809fe4298d5fc419260b7417604ab40fd5c89409f8ab4408d44064027bccd400015073fe16c1f3fd89f2f3f1911403ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce7
  | 7, 4 => 0x6430b85d63ff7f4763d8096f62a89ff761b0ce8d60c081b7608a602b603fd0126014a9d06013f4556001d5a75fecffb25faaa4325e4f53365e4e7aea5df820a75ddc019c5db7a25f5d3edab75d017f515cfc81f05bcd8fcd5b8b47325b1760205ab5abb15a910ab55a24f22f5a0f56b159bf3e13595bb8d458bcfd2358871ddb57c46348571071d556c7b29456713ef9563d6c9d563a3637560409b255fdc57d55e7a0d6559741d6555e780a54f4fcba54bb1162537f76e652e2f8d752b23514526f455b52652dd55264f3015169512f5164663950d632f750c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1d7d8f4f1c75a54eb1e752
  | 7, 5 => 0x7ac3e1087a98c0657a5ac63379fc07f6795af53879200ff078e4f5a278ba6f2e77cbd182776a85b4773a3b4c770282c076abcfae768e6365764d3db575a3370774febb12748bed82739f2b397278be2071e3fb2171cfa26f71cce63971631f677128b497711403f870f150466f36b6b86f1f7e7a6f014b916ee55b736e13b8366d7b8cdc6d5d4dc16cb455396c33a3606bee9c076bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d69415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6781ad786724e6de6722ad0067108e5267103ec5664a2e4d6640f86d655e0be164f1090064bb1a68644d15206438425e
  | 7, 6 => 0x91ffdd07911bcb6190dec3a290943691902d5b0c8ff96af68f8b65ae8f0950aa8ed4acb68e6a85208d8425078cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d8a713de3895dd9a188c8f860889ee77a8863d05b878389bf87263362868acfaf861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777852f6aa28507f4ca84fccbd184d2c17584613cd484135e9584013fe783f3378c83b31a7d83490ab08319913682843189824f20f6824ebd7681f06d12813e6f728130b34b8128f3f380b185228077f719804dee4d7f2d59fd7dd7bdf57dc3c7c37db3707d7db0481d7c3a52057b901b097b7c8fb0
  | 7, 7 => 0xa5ef21d7a5dd0329a5cfa42ba5c07eeda59a5c9ea54349f0a5312b42a4234630a3bebdf8a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea1f4e361a10a5eb9a0e18795a0c6aa12a07a6a93a039bc459f57d0349e60f45a9deb9d439dd97e959cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699d4553f9972845b9941b91698fd6fd7988b180e98440b229839f57d97e410729794217297941ecf96f519d9967edfc895feb81b956af0e495546bd09549597394ffe11f94ea215094e23c7194dbd1b494acc9529492ddb29437159c935864a69353153f92a935379244de8392427637
  | 7, 8 => 0xbd15572dbc1d1430bb70a784bb389c78baf2a1aebab4727aba47a138ba427f45ba2b822dba11faf3b9653685b8db3bf4b7f96484b7aa7e56b7794bf6b749d50ab6e02c80b6498d71b5e0fc76b5c668b8b5111350b4f2b450b49043bcb4659c05b40748eeb34b2de9b275c1e6b19e29acb1838f47b0b62913b0b06ff8b084e60eb03b1c5fb0316723b0049811afe37ca7af99e6ccaf359018aeaf7316ae08364cadf62d26adf473f8ad87bef6ad7136f2acd99b96ac584a90abb1a6e8aba7945fab7128a0aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca86c13e6a837e8f9a7de7870a77db8c7a6ea9da8a6bea662a64e8b36
  | 7, 9 => 0xd24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cedaf033ce8e225cce16f6e3cdef810bcdef7705cdc8ba32cdc54d36cd52d7cdcc3c097fcbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018c8a2587dc87c4895c8357a45c82a4e78c7abb727c77e7691c66c1ee5c629c73fc5ca4838c58557c3c5825014c43bc065c41fa15ac3827a75c3753fb4c3101f35c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc09467eac08ae272c088584ac060a091c02871dec026c9e4bfb0bb14bf75efa6bebd2cbbbead66f1be769f18be620e8cbdf4d4f6bdbc8780
  | 7, 10 => 0xea5d6b67ea5d0618e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8f3ed30e8dba282e8a202a5e7baf5ffe78c552be7311744e72b167be703cb5fe6527f1ce604fcffe5f93c5de5f2c308e50d18f3e4e004dee45de151e4386609e3963e6de3412cc1e27a972be2760958e1f09bdde1edd638e183f5d5e173acfedf1c1212df1b03fdde53bb01ddb2f137ddaadc85dd44ebefdd09d483dcf66048dc851221db4ac3addb3264eddb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da5e734eda5a94e6da067d68d80e38fad7c3a15ed71460e3d6a4388cd65b2656d6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d2b37aa2d271ba71d2598add
  | 7, 11 => 0xffb3f673ff123350ff0a3806fee14d72febb539efe971ab2fdf4a2a0fda9c5a0fd76da79fd1304b1fcf71076fc4e4806fc327fb3fbadfa39fba0a51cfb6d2ecffab21684faa3a2ccfa359d84f9a8b337f9554771f92dd199f8ec2452f80adb2cf8037aa5f7e1aeb9f75ba0adf61649e1f56a71faf54e52eff542c7dcf46969daf3caa704f3c7c120f2feec90f2c3d571f29bf981f1dccc71f071128bf05ab396f0457ffeef2e9b0feee8ad45ee9b0dd6ee82c328ee18b783ee12c54dedbd194fedacebaced95a377ed6973f8ece046c1ec663512ec58a0dbec4ae460ebed4b1aeb7c0bb4eb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0bea7e1bbf
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000a0a0a0a000000000
  | 0, 1 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffa0ffa000000000000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 2 => 0xffaaffaa000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f0000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 3 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000055555555aaaaaaaa00000000000000000000000000000000000000000000000055555555ffffffff
  | 0, 4 => 0x8888000088880000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c30000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000cc88cc88cc88cc8800000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ff00ff00f000f000
  | 0, 5 => 0xaaaaaaaa888888000000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | 0, 6 => 0xffff000000000000000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffff0000aaaa00000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ffaaaaaa000000000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ffff888800000000
  | 0, 7 => 0xcccccccc00000000000000000000000000000000000000000000000000000000c8c8c0c0c8c8c0c0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 0, 8 => 0xe0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000000f000fffffffff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 0, 9 => 0x550055ffffffff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000033333333cccccccc000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff00ff88ff0000000000000000000000000000000000000000000000000000005555ffffffff000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 0, 10 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000fafaaaaa0000000000000000000000000000000000000000000000000000000000ff00ff0fff0fff000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000ffff0000cccc00000000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000fafafafaf0f0f0f0
  | 0, 11 => 0xaaa0aaa0aaa0aaa00000000000000000000000000000000000000000000000003333cccc3333cccc000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000003377337733773377
  | 0, 12 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000afafafaf00000000000000000000000000000000000000000000000000000000f0f0f0f0f000f0000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 0, 13 => 0xbbbb0000bbbb0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000555555557777ffff000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000ffff0000888800000000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 14 => 0xeeeeaaaacccc0000000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000eeeeeeeecccccccc0000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000555555555555ffff000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 15 => 0xffccffccffccffcc000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000eeee0000aaaa0000
  | 1, 0 => 0xfa00f000fa00f000000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000aaaa8080aaaa0000000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0
  | 1, 1 => 0xfafaf0f0fafaf0f0000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ffaa0000aaaa0000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0
  | 1, 2 => 0x3c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000aaaaa0a0aaaa00000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000aa000000aa000000
  | 1, 3 => 0x6666666666666666000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ffffa0a0000000000000000000000000000000000000000000000000000000000000ffff5555ffff000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 1, 4 => 0xfffffffff0f0f0f00000000000000000000000000000000000000000000000005555aaaa5555aaaa000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000aaaa888800000000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000faaafaaa000000000000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000eeeeaaaa00000000
  | 1, 5 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000aaaa8080aaaa808000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafafafafafa
  | 1, 6 => 0x8080808080808080000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffffffcccc00000000000000000000000000000000000000000000000000000000ffff0000cccc
  | 1, 7 => 0xaaaaafafaaaaafaf000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffffaaaaffff0000
  | 1, 8 => 0xf8f8f8f8f8f8f8f800000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000fff0f0f000000000000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000ff00ff00ffffffff00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000ff00ff00f000f0
  | 1, 9 => 0xffff5500ffff5500000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888
  | 1, 10 => 0xaaaaffffaaaaffff000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffff5050ffff5050000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffff0f0fffff0f00000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f
  | 1, 11 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000333330303333303000000000000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000005555444455554444000000000000000000000000000000000000000000000000cccc0000ffffffff000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 1, 12 => 0xccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ff0cff0cff0cff0c0000000000000000000000000000000000000000000000000505ffff0505ffff000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000005555555500000000
  | 1, 13 => 0xffaa0000ffaa00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffff00ff000000000000000000000000000000000000000000000000000055ffff0055ffff
  | 1, 14 => 0xffffffff005500550000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000aaaaaaaaffffffff00000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000ffffcccccccccccc
  | 1, 15 => 0xfffffffff000f000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a80000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0fffff0f0fffff000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000f0f0f0f0c000c000
  | 2, 0 => 0x5050505050505050000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff
  | 2, 1 => 0xfff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f500000000000000000000000000000000000000000000000000000f0fffffffff0000000000000000000000000000000000000000000000000f0f3f3f0f0f3f3f00000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 2, 2 => 0xf0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f30000000000000000000000000000000000000000000000003333ffff00000000000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff
  | 2, 3 => 0xff30ff30ff30ff3000000000000000000000000000000000000000000000000055555f5f55555f5f0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000afaf0000afaf0000000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 2, 4 => 0xfafaaaaafafaaaaa00000000000000000000000000000000000000000000000011111111ffffffff0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000cf00cf00cf00cf00000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a00000000000000000000000000000000000000000000000000000fafa0000fafa
  | 2, 5 => 0xf0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffc0c000000000000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffff1111ffff1111
  | 2, 6 => 0xf0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000cc00cc00ffffffff00000000000000000000000000000000000000000000000033333f3f33333f3f000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000fffafffa00000000
  | 2, 7 => 0xaaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 2, 8 => 0xccccffffccccffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffffffff000f000f0000000000000000000000000000000000000000000000005555555544444444000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000ffffffff55550000
  | 2, 9 => 0xf0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ffffccccffff0000
  | 2, 10 => 0xfffffcfc0000000000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055555050555550500000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c00000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f000000000000000000000000000000000000000000000000000f000f000f000f
  | 2, 11 => 0xffffaaaa0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0ffffffff00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffff0000ffff33330000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000ffffffff00005555
  | 2, 12 => 0xff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ffffffff0000ff00000000000000000000000000000000000000000000000000ff00ff00ff33ff3300000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ccccccccffffffff00000000000000000000000000000000000000000000000000000000cccccccc
  | 2, 13 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffff0000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000
  | 2, 14 => 0xf0f0fffff0f0ffff0000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000003333ffffffff000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000ffff0055ffff00550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000fefe0000fefe0000
  | 2, 15 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffff050505050000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000fafaf0f000000000000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000005555777755557777
  | 3, 0 => 0xffee0000ffee0000000000000000000000000000000000000000000000000000cccccfcfcccccfcf00000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000ffff0000fcfc000000000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffff4444ffff4444
  | 3, 1 => 0x2222222222222222000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88
  | 3, 2 => 0xfefefefe00000000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffff0000eeee000000000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000dddddddddddddddd
  | 3, 3 => 0xff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ff00ff00ff0fff0f00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000eaea0000eaea0000
  | 3, 4 => 0x5050505ffffffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f00000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ccddccddccddccdd0000000000000000000000000000000000000000000000000000ffff3333ffff
  | 3, 5 => 0xffffffffcccccc00000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f100000000000000000000000000000000000000000000000037373737373737370000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000000000003333ffff000000000000000000000000000000000000000000000000eaeaeaea00000000
  | 3, 6 => 0xffffffff33333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 3, 7 => 0x505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000f300f300f300f3000000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa00000000000000000000000000000000000000000000000001111111111111111
  | 3, 8 => 0xccccccccc0c0c0c0000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000005555555555550000
  | 3, 9 => 0xff00ff00000000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 3, 10 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 3, 11 => 0xffffff0000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000ffff0000f0f0000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 3, 12 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 3, 13 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff00000fff00000
  | 3, 14 => 0xfffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffccffcc00000000
  | 3, 15 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffccccccffcccccc
  | 4, 0 => 0xc0c00000c0c00000000000000000000000000000000000000000000000000000ffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x240800801402002004074010020040640140400801400c02004004
  | 5, 0, 0 => 0x480e04024051412040020042350400d0880108542007c02050015038100341e07540e0400d0081c50380d06c0b06940e0400d00819504002004180594170400f0080150080b004160454120400d054015038100081404d41203c020041150400f0080b00540e0340c02c0a5
  | 5, 0, 1 => 0xc0100340200540e0400d0082f503820008140b94170400d0880150b408008140b1412034220041150400d0880b0054170400d0080150482b034020054100342a02c015040290080b0054100342802c27500c0d0080b0054100340202c01509810008010594120400d094145
  | 5, 0, 2 => 0x400d0084100540e1000d0fc1d50400d0f80b0054120400d0f40150380d0f00c0294100ec0202c01504810010020054120e80d0081450400d0e4020054370400d0083850dc10034020d94100d40202c0150382d020140cd4340400d02c3350c8100340200541203810008315
  | 5, 0, 3 => 0x400d0080113d4100340b13833503810034141354120380d1301450484b0341b005412040470040a51280d0080b005410034020044950481012047029410034020504650384507c0205142603402004115040440080b00541204043008015034020041804540e02002050425
  | 5, 0, 4 => 0x4810034141794101740202c0150345c0080b0054120402a0045b50485a03c021654120400d0045850381015c020514101580d0080150381f00814155410034020705450380307c020514530403b0fc14504810008141494340400202c165040510340202d41014002004005
  | 5, 0, 5 => 0x1a4100340202d410034020040750400d008381a14670200202c0150400202c4e05940e0400d0703351980d0080b005410008650041650481003c021394100340202c545038051900218d412188611801450dc1003402071412020020045f50380501002051410034020702c5
  | 5, 0, 6 => 0x382007c140cd40e0100205006505c10034010cd4370400d008725038101c40b1c1410034021bc0b50d010034020614340340202c1150400d02c010cd42007c020502c51b8100346d07140e0400d0086c50480e040021ad410034021a80150485a034221654120403e0045b5
  | 5, 0, 7 => 0x487b0d46d05140e0400207016501464008140054120341b0041a50dc10034380cd4121e8790085b50400d1e00202d4100347700801504810034021d94120340c0040a514c1019002051412034480300a5040751c40b0054100347400473514c10034020e14120400d0884e5
  | 5, 0, 8 => 0x38170342216547f0341b02c015098100340213940e0403b0fc1d505c100080105940e0342202c5950400d0087e0054120400f0880150400202c0105940e0407d0a85b50400d0084e06140d0080b1381150400d1f00200540e020020500750481003c0200541003441004335
  | 5, 0, 9 => 0x14c10034020714870340202c0150380d0081c0454860400d00801503840190020514120400d008855040470080b00540d2100202c01520c1003402051482040351b41450241003402005412040351b48150dc100083805947b0340202c015048100342200541204080008015
  | 5, 0, 10 => 0xdc0d008380454100346f02c3350480e2300205140e040640081d50382d0200218d4260400d00801522c100340202d4120408a00814505c0d0080104542b0340202c015038100341502d410034020041850340202c0104540e0400d008895040880080b0054790340202c015
  | 5, 0, 11 => 0x1000d0080b00540d0300202c0150b408008140054120400f00433501464008140b14100346002c015040950340202d40e2500d0081450dc100340224d412038100349252440d0080b24140e0400d1f00a50408f0080b239412040611808d503809020020514100100202c015
  | 5, 0, 12 => 0xd0100340202d4121e4020045b5048101100102940e0404702c0a50400d0080b2694120380d008995048870080116d40e0348402c0a503805190140cd4122600800801514c100341e05141203810050975048660340200541002c010cc1650400d0083825941204071004705
  | 5, 0, 13 => 0x14c400343f05140e0400d28c145040a20340200540e0402a02c5b50380500814285412038790a85b50400d28002005412038100349f504862184022354101900202c015278101846005149d0140d0080150480f0080116540e0408802c0a52700d0080b00549b0400d008015
  | 5, 0, 14 => 0x38a507c020514100340229001505c10034021394620340202c0150480d1700102940e0403c11c0a50400d0080b13940e0801f0086350400d004180cd40d02c010cc1150400d008650054200340202c0152740d008010194120407a0a85b50480d088011654120380f088595
  | 5, 0, 15 => 0x10034020700150400f008010854821ec0d1b414504810034022994120380c11c0a50487b0346d2054120402200416509810034010cd40e00c02050005
  | 6, 0, 0 => 0x38320400d0081460480e2a00216c11604810034ad1200a60382d040020501662b0100340202c016038102a00202c5b6038100340200418604891034020509060380d0080b0041162ac0e0400d0081460480e0400d008aa603810034140cca962080e0400d0081460480e2a0790085b6038100ec0205021629c1007c020502c6
  | 6, 0, 1 => 0x48bb04002050ba60381003439008146048b90400d0081462e0370400d0081460481003402004b760480e0d402050116048b62d40d008636048b4034021642c60480e0400d008b36038100d4020500b60480e040b20081462c410034020502c60481003402050b060480e0400d2bc1462b8100340205001604810034ad0040a6
  | 6, 0, 2 => 0x400d2f402050016048100341b0040a60400d008630b02160480e0400d0f4146048bc0400d0081462780e0400d0088d6048102a07a0085b60480e0ec020501160480e040640086360400d0080b0043360000e0400d0081c5038100ec020500b62c4370400d00814629c0e0401f050336048101d4710502c60480e04004008146
  | 6, 0, 3 => 0x3100e0400d008146048c30400d0081460480e040350088160480e2d00d164336038c203402050c1603810034021041460480e03402050c062c40e0400d0503360480e0400d008bf60400d0f0020500160480e040be008146048102540d0081460382d040021c41460980e0400d008016048530403b0081460400d0f048008146
  | 6, 0, 4 => 0x400d0080b18c2c6048100340232401603810034630cc2162080e040350081463200e0400d0080b60480e040022341660480e0404300814604810034600500160380d0081406011604810034021386362b80e0400d0081460480e0400d2b40a6000100340202c0150480e040c71c41460480d00801044c66038c50400d008146
  | 6, 0, 5 => 0x480e0800d008636038100343c0080a603810034bd0081460484003402050016048cf0400d0086360000e0801f008145038103380d0081460480d0300205001633410034020502c60480e040cc050cb60480e040ca1c41460480d1200c008146000170400d00801527810034020502c60480d008630442c62c46e0400d1b4146
  | 6, 0, 6 => 0x480e034630cc1162b80e0400d0080b60481003402004d46048100080116c16604810034020045f6038100340b18c336048d30400d0081463483704002050166048d10406100814603810034020fc1d6038100340202c1a60980e03402050116274100340202c0160480e04002050d0604810050010cc166038100343c008146
  | 6, 0, 7 => 0x19c100340202c0162b00e0343f050116048103640d00801604810034140ccd863340e0400d0503360480e040470500a6038100340205049604810034020509a60387d0340205011604810008140582c60480e0400d180146038100340235c0b62780e0400d050336048d60400d0084e63540e0400d0081460387d1e40d008146
  | 6, 0, 8 => 0x4810008710045b62b80e0400d008e0603810034020504f637c0e0401f008146000370400d008385048340400d0081460485a0400d0503362b0530400d0fc146048de0400d0080160480e0400d050dd60381000814058a960381003402050dc60480e0400d008db603810034023681460480e1880d0086360480e12c0d06c146
  | 6, 0, 9 => 0x480e3980d00814604810034021b4816048b41680d0085960480e040e5008146038100347102c0a60382d034020501160480e04075050e460489c0340205001604810034020e00160480e38c0d0081460481003402050e260480e040140cc1660487f0341b0502c63840e0400d00814603810140020500060407d1e80d008146
  | 6, 0, 10 => 0x3a40e0400d0081d620810034021b41460481003402138d86038101580d0081462b8100340218c2c603810034022342160481003402050e860480e0400d39c1460480e2d0021641660480e0b408008146048b90400d18c336048340400d0080b62c40e040020501660400d0080b0045960486e0406d0501660481019002050016
  | 6, 0, 11 => 0x480e0402a0505b60481003402050ef60481003402004ee60480e2700d0081460480e0400d0083860480e0400d008ed6048b80400d0080160480e0400d00836603810008630582162b00e0400d07814604810034020740163b0100340202c2c60480e0400d0505860480e040eb0081463a8370400d0081460487b034020502c6
  | 6, 0, 12 => 0x3c00e0400d0fc1460480e1003b008146048100340208801604810034020046363480e0400d0081d60480e1ec0d0503360481011c020502c60480e034022341160400d0080116c21604810034480086360480e0400f00863604810034280040a6038100340202c8d62b80e0400d18c336048b40400d0084e60400d050010cc216
  | 6, 0, 13 => 0x38340400d0080b6048200340205001604810034020047360480e0086305811603867020020502160400d1840202c016038100080b18c1660400d008140b0216040a80340202c0160481023c6100814614c100341f0081463b00e0400d02c3360481003402050f2604810034023c40160382d0340206c1460480e04064008146
  | 6, 0, 14 => 0x3810008650501660400d0080b0045b634837034020501160480e0400d050f660382d034080081460481000814058d862b00e0400d3d41460480e0400d0081d63340e040020501660486e1ec0d1b41460480d050010cc1160480e020020505f60400d0500b00433603810034023d0a962780e04002050166038100340202cf36
  | 6, 0, 15 => 0x480e0400d0a00a60480d008140442c63340e040f800814603867020020500b60400d0081402c2c60400d0080b0282c603810034140cc2160485a040020501663dc0e0400d0081460dc10034023d414604879034020502c603866034020500b604810034020504e604810034020284e60480d0080116c1160480e04047050336
  | 6, 1, 0 => 0x480e0400d0a86360400d1d00202c0161b8100346d0502160480e1e40d0503360480e03402164fd6040500340202c01603810034020506a605c10034020502c60380d00814044a960480e3f002050fb6048d104002050fa60480e0400d0086360381003402050076048d60400d008016048f90400d0081460486203402050016
  | 6, 1, 1 => 0x480e1fc1b050166048530400d0503360400d0080b0044e64040e0400d008146038101d4710502160480e041000081463fc0e0401f0081463a405034020502c60480e034140cc116048100340202c4e60480e0400d008fe604810034022042c6038b403402164216038100341402c336038100340b0283360480e0400d088636
  | 6, 1, 2 => 0x400d0080b0049061b8100346d0500b6048b40400f0080160480e0410800907620810034020502c6048b90400d008f36038170400d0503362b00e1000d0fc14603810034024180b6414100340205104640c0e0400d0080b604810035020080160484b0400d0080160400d0083f02c01629c0e07c02050116048b90400218c166
  | 6, 1, 3 => 0x3810034020510d60480e040020510c603810034740507363a40e0140d050336048101e80d0085b60480e0403b0081d60480e0400d204336038b40340202c5962c40e034020501160381003402060a9604810034020050b60486e0346d0501162d8100340202c01604810034020510a6049090400d008016048101e80d050336
  | 6, 1, 4 => 0x480e1ec020501660380d00863044216049120400d008016038b405c0d0085960480e041110081462080e0400d05033603810034020511062b80e0400218c1660481003402004d860480e0403500863604002050010582160480e1d4710501160390f0401f0081460480e0410e008146038101d4710500b62c4530400d008146
  | 6, 1, 5 => 0x40020500b0041660381003402458146048b90400d05033634810034020509660480e04115008146048d1040610088d603810034020511460400d00814360216048100351300814603810034770081460481003c02050016038100340202c4e63b00e0400202c1660486e0400d1b48160480e0403b0086360480e0340c0500a6
  | 6, 1, 6 => 0x38100081405821604810034020511960480e0400d46014603810034020606360480e0400d1808d60480e0341b0501a60380d0080b18c1160400d0080b00411616810034020502162b810034020502c604810034ad0282c604802050010581160400d0080b004006048b40400d0080160480e040020511761b8820400d1b4146
  | 6, 1, 7 => 0x480e040351b4146048100344800814604810034480080a6038400341f0081460400d0f0020502c60480e0400f00814616810034020500b62b80e0400d050336000100340b0043350480d00814044d860480e0411a1c41460400d0081402cd860381003441050336048b40400d0880163a4100340202c0162780e03402050116
  | 6, 1, 8 => 0x38100080b0281660480e0400d0091e62e4100340218c2160387f0341b0502160400d2b40202c0162b00e0400d0fc1d60980e0400d0086360480e040710511d604810034024701460480e1e402050166358260400d008016048100340205001604810034020040a60480e0400d0091b6038100347c0081460485a03402050116
  | 6, 1, 9 => 0x480e48c02050166048100342a05001604810035220081460480e0400f08814604810034600502c6348100340202c01605c5a0400d008146049210400d0080160400d008d702c2c6048100a4020500160480e008140581160480e0400d0081c604810034020512060480e47c0d008146038100081402c1660481003428050276
  | 6, 1, 10 => 0x400d0081b02c01604810034610088d60400d0080b004966344100340202c016048d10406105033603810034020512662b00e0400d0fc6360381704002050166038100343c050336038101f40d0086360380503402051256048530400205016603810034020507e6048b503402051246038103380d0503360481003422050016
  | 6, 1, 11 => 0x387b0340205021604810050330582c63a40e01402050166048b90340218c1160480e04002204166048100340202c01604840034020502c62e4100340202c6360387f0341b0500b64a40e0400d0081460480d030020502c604810034281b4146049280400d0081460400d008f40042160481049c0d008016048101e802050166
  | 6, 1, 12 => 0x480e0400d008726048100d4020500160480e0400d0a81460480e0412c008146048340400d0503360480e040800081460492b0400d0080160480e040290081460382d0400d008636040050340202c0160492a0400d008016048170400d0080160400d0200202c0162080e04002050166048102a0020045b60381003402204a46
  | 6, 1, 13 => 0x4810034020745460387b034020500b60381011c020502162b80e0340218c116048100ec02050016039300400d0081460480e0412f008146038101401f0081460481003402004e0603402050010442164b810034020500160480e1000d0503360480e0400d0881460480e0340c0503360480e0801f0081464b40e0400d008146
  | 6, 1, 14 => 0x380d210020500b60493603402051356048912d40d00814604810034020e02c6038100341f0081d6038100340202c016038090400d0081460381007c0205134603810034024cc1463b00e0400d0081860480e0400d0513263b00e0340202c116348370400d008386049310400d008146048100343e050016048b904002050166
  | 6, 1, 15 => 0x480e040ad028166000100080b004165038170400d0080160480e040350081462180e0400d00814604810110020500160480e11c0205011603879034020502160480e1ec0d008816048370400d0083860381011c020500b60480e041370081460400d00814004186034020500b0041160480e040a80085b6000120400f008015
  | 6, 2, 0 => 0x3810034022346a614c10034020502160480e0400d0e03362080e1ec0d0081460480e4f00d0081460480e0400d0093b64e80e0400d0081460480e0403b0081460480e0400d0093960380d008140442164b80e0400d0081463449e040610081460480e040a80a85b604810190020502c604938040610081462b80e04002050166
  | 6, 2, 1 => 0x3879034020500b604810034020041a604810034020742c65000e0400d0086360981003402050016048b62d40d0503360400d0080b004066048f00400d1b4146038200341f0081460480e0400d0093f62780e0400d1801460480e0400d0f8146038100347402c0a60480e4f80d0081460480e0400d0093d60000e01464008145
  | 6, 2, 2 => 0x408f0340202c0160380d0081402c1160380d0080b028116348370400d0086360480e0400d4080a603810034022042160481003402004c66038100f0020501660480e040640503360480e041420085b60480e0400d0094162b8b90400d0086360400d0080b004186048100340118c3360407a0340205021603810220020500b6
  | 6, 2, 3 => 0x487a1e40d0081460480e19c080086360480e040600501660382b034020500b6048100340218c2c60480e1880d0088d62b0100343f05001604853034020501160480e040440081460484a0340205001614c10034020500b60480e0400d0094360407d0340205001603810034020501860400d050330b02160381003402028186
  | 6, 2, 4 => 0x48101440d0081460480e034022041160481003547051466038100340202c8160480e0400d05145604820034020502c6038100340218ca960487a034020501160481003414138336000120400d0880150407a034020500b65100e0400d0081460480e0400d0743360381703402050116048b90400d008016038370400d008386
  | 6, 2, 5 => 0x480e0400d18c3360b410034020500160480e10002050166048d60400d0043360489d0400d00801629c100340202c0160480e5240d0081462e410034020502160480e030020501660480d050330442c60980e0400d0081460383704064008146520370400d00814604834040020501660400d0500b0cc2c6048100340216c4e6
  | 6, 2, 6 => 0x48980400d0080162b00e0400d0fc1461fc100340202c0160480e1280d00814604862034020502c60480e0800d0503360480e040020514d60494c0400d008146244100340202c016038101f40d00814629c0e0401f00863604810034710040a60400d0a00202c0162080e034020501160480e38c020501660494b0400d0514a6
  | 6, 2, 7 => 0x480e040751c4636038100350602c3362080e0400d008816048100340200507603810034ad0282160480e02002051506048b90340205011603810010020500b62c40e0400d0086362e410034020500b6038101f40d0a8146048100354f0080160486e0400d1b463604810184020514e629c0e0801f0081460480e040ad11c0a6
  | 6, 2, 8 => 0x38102a07d0085b604810174020500160400d009160502c603810034ad02c0a604810034022340160480e040020e016603810034020515260480d170020500165440e0400d008146038100f0470081460400d0080b0042760382d0400d00814603810034021b41c6038100340202c7060480e1880d0503360480e04002050a16
  | 6, 2, 9 => 0x55c0e0400d0081460480e034020515660400d0086d02c016040750340202c0160dc100340205155604810008f1004166048100080118c1663b0340400d0080b60480e0400d00954634410184020502160001003402004185048b62d4020501662b80e034020501160480e034ad0281160000d0080b0041150480e04002051536
  | 6, 2, 10 => 0x34410184020500b6048100340218cd860380d0f0020501163340e0400d008636048b40400d0043360480e030470081462b00e0403b0fc146048100340205054604810020020045b60481003402051596038100341b02c0a62780e0400d008636049380400d1b414604002050160b021603810034600502165600e0400d008146
  | 6, 2, 11 => 0x381005033058216048690400d0081460485a0400d0086360480e0400d0088d60384003402050216048670200205001604810008141381660380d030020502160495a0400d008146048d1184020501160d01003402050216000260400d0080150400d07c0202c0160481003c020502c60480e04002074166038100340202c276
  | 6, 2, 12 => 0x2780e1880d00814603810034020515f60d010034020500b604810034480503360480e0400f0503365000e0400d0081460480e040a80095e60480e0400218c1660480e0415d008146048d6040020041660400d00814004a9604802050160442c60480e0346005011603810570020515b6040020500b0582c603810034600500b6
  | 6, 2, 13 => 0x4810034020045b659010034020502c60480e58c0d0081460480e040710507062e0100340205096604810034021bc146348370400d00814603840034020500b60480e034020516260480e080020501660380d030020500b604834034020501162b8b90400d008146048100341400433604810034010283360381003561051606
  | 6, 2, 14 => 0x4810034025a801604810034020502c60480e1fc0d06c6360480e2600800814604810034024180165a41003402051686049030400d008016048531000d0081460400d0083802c0160480e59c0d0516660480e050330581160480e1980d0081460480e47c0d05033603810034025940b6038100500b0cc16629c1007c02050016
  | 6, 2, 15 => 0x48101d47105001604810034220502c62c40e0400d0081c604810034025bc016048100342a0502c6038103640d0080b6038100340202d6e60480e188020501660381003402050a9603810034020e0216048b4034020045960480e0400d0096d60480e0400d5b0146038100340202d6b60480e2d00f0085962c41003402050016
  | 6, 3, 0 => 0x48105dc0205176626c0e0400d008146038100340205175629c0e0401f008146039740400d0081460481023c020045b60381019002050216049730400d0081460480e0400d0503360400d0080118c2160480e3780d0097265c40e0400d0086360480e1e4020505b6048105c00d008146048100340b0043362d8b503402050216
  | 6, 3, 1 => 0x38100340202ca96040b50340202c0162d8b5034020500b6038105e80d0080b629c0e040020502e60400d0080b0042c603810034ad0f00a604810034780081460389d0140d0081460480e034020e01160480e03c020505960480e041791c414603810034020e00b62e0100340202c0160480e0400d0097860480e1ec0d008636
  | 6, 3, 2 => 0x480e0404700863627810034020500160480e040751c41460417b03402050016048100d4020502c60480e19002050116048b4040020041660480d0080118c11603810190020500b60400d008141382160400d0080b0046360dc100340202c0162c40e0400d00814603810034020742160486e0400d1b4146048102a00216c2c6
  | 6, 3, 3 => 0x49800400d00863603810034a00081460480e040a816c3360480e5fc080081460480e0408f0085b65f80e0400d0081460480e2d00d0885960480e040023c57d6038100340218c216038100340b0043363341003402050016048100ec020502c635810034020042160400d0080b00473603402050110b02160480e0400d5f0146
  | 6, 3, 4 => 0x49840400d00814604810120020501660480e0340205183604810034026082c6048530400d0081d63a40e014640081460480e040350503360480d00814138116038100340202cee603820034020502160400d0081402c4e60480e034ad0300a60480e03402074116049810400d00814603810034020740b60485a0400f008146
  | 6, 3, 5 => 0x358100340202c0160480e0403b05033604810034020040060400d008140602c6048100091c050166048d104061180146038102880d0081460481000814004166049870400d008146034020500b0442c60480e1e40d00863604810008010281660380d050330442160480e0400d0089360480e0400d6181460480e03402051856
  | 6, 3, 6 => 0x3820034020500b60389d0340205006603862034020502160380d0f00c008146038106280d008146048530400d0086360486e040351b41460480e034220505962780e0400d008146038105ec0d008146049890400d0081460480e0400d0098860480e0340218c116038100340202c636048d6034020041162b00e0400d008386
  | 6, 3, 7 => 0x381003414060336048101e80d008636000340400d0080b50480e0400d640ee603810034740fc1460380d0500b0cc1160487f0341b0500160480e0400d4198f6048100358e0080160498d0400d008636630370400d00814603810034021941460481003402050d86038170400d0086362b00e040640081460498b0400d008146
  | 6, 3, 8 => 0x480e0146400814603810034020519260407d034020502c603862034020500b60397f0140d0081460480e040020501660480e0400d6441463a8100340205096604810034630cc2c63a40e0140d008636048100080b0041664a40e0400205016609810034020502c60485a0400d0081460000e0b408008145038100801f008146
  | 6, 3, 9 => 0x480e0400d6541460487b034020500160480e040220501660480e040611801460480e040f80081460980e0400d0503360480e0402a0501662b810034020046360480e041941c41460481003402004fd6049930400d0081462b0100343f0502c614c10034020fc1460381003402050a462080e0400d0086360485a0400d088146
  | 6, 3, 10 => 0x481012047008146048100340f008016038670b4080081460b410034020502c62b00e0400d0519b60480e040020519a60480e0341b0519960400d0081446421604810035980081460381065c0d0081466580e0401f0081460480e0400f008016038101f40d050336048b90400d0086363b0100340202c0162d01003402004216
  | 6, 3, 11 => 0x400d0080b0041663100e0400d00863604810034023d00160400d120020502160481003402051a0604810034020055e60381003c02050216048b4034020041160480e034020519f6038100340202d0b62d0100340202c0160480e0419e0519d60481011c020500160480e6700d0081463a8100340202c016038100080b004166
  | 6, 3, 12 => 0x480e041a50503360486e0400d051a4603805034640081460382d0400d05033603802050160442162d0170400d008016048870340205001668c0e0400d00814634810034020506861b8100340202c0160480e0400d009a262b80e0400d0086360480e0400d68414603810034020501c60400d008140042160400d00801028216
  | 6, 3, 13 => 0x38100343c008636000100340202c4e50480d008140041160480d008010281160400d0087102c0160400d0081402c0160480d120020501160480e040d90085b63a4530400d0081460400d0080b0040a60480e03c020501160400d120020500b60381003c020500b604879034020500163b00e0400d0080b6039120400d0080b6
  | 6, 3, 14 => 0x3540e0400d0086360480e0400d0880160400d488020500b60381000814060166038170400f008146048d30400d008636038020500b05811603810035a800814604810034022342c6048d1040610086360400d0080b0042160480e0400d0541460480e040470081463a80e0400d0080b60381003402051a76048100346d051a66
  | 6, 3, 15 => 0x348530400d00814604810034022040160480e0400d1d00a60480e0400d051ad60480e04002051ac60480e1000d0081d604810008630582c6049800400d0081466ac0e0400d0081460480e0400d1806366a80e0400d00814603810034020504260480e0400d5080a6038100340205021605c10034020500160381003402051a96
  | 6, 4, 0 => 0x980e040020501660480e0340c00863604810034020041860480e1ec35008146048340400d0086360480d0080b0041160480e040880081466bc0e0400d008146048100340235cd860480e0400d2343360480e040020502360480e041ae0081460488b0400d0081460381003422050216038100342a0502163a40503402050016
  | 6, 4, 1 => 0x480e0ac0d008146038100342a0500b6038101f4020501660480e0400d009b26048530400d0081460480e1e40d0a814604867020020502c603803034020500b60480e040630cc166048d1188610081460480e0400d6c41460480e041b00081460480e1000d00863603810034020500b62081003402050016038100340202c0a6
  | 6, 4, 2 => 0x48100340116c3362b00e0403f0501660480e0400d2b50b6038102a00216c216048100346f0503360381003402051b460480e03422050116348370400d0503360dc10034020503860498d0400d0081460480e1880d1801460400d008140b0a9603810034220500b60480e0342a050116038170400d008146039b30400d008146
  | 6, 4, 3 => 0x38170400d08814604810034140cc2c60480e0400216dbf6038100d4020502166f80e04002051bd604810035060043360480e6f00d050336038100343f051bb60480e0400d0088160480e041ba1c4146048260400d0080160480e0400d009b960480e0400d029b866dc0e0400d051b660381003402051b56048101e80d008146
  | 6, 4, 4 => 0x3810035c30080b60400d0080b0048e60c00e0400d0081460481003402004706048101e80d0a81460480e04002051c260381003402051c160481023c020508e60480e0400d009c060480e19c08050336
  | 7, 0, 0 => 0x480e3781003402051c1203810034140cdb67049c40381003402051c120386703402050117038670400d0081402dc0e040050341f0081470480e040d903402051c1203810034020516e7348120400d008140b1c1203810184021c41470480e0400d008145adce90480e0400d0503370480e0400d008140b9c002080e0400d00814604810034ad008140b1db70480e0400d050337
  | 7, 0, 1 => 0x480e0417a03402051ce9038370400d0081470481003402050010b1cec0480e0400d008637718120381003402051cd20480e0400d0503370480e0400d008140e1c126580e0400d0081470480e0400d2b4140cdc0e0400d00814164217048100340206c140b1c1234410034020502c70480e040021c41416dc00048b90400d0081460480e0400d009c5051cd2048370400d008147
  | 7, 0, 2 => 0x3810034020500b165c002b80e0400d008146048b60381000814059c000480e0400d2b40a6000000400d0080b005412038100341b050337048d103810034140cdc120400d00814004637048370400d00814005c120380d00814045c87048100140d008140b1c120400d020020502c70480e0400d009c7051c120381003402050a97048102d40d00814005c12038100083f050167
  | 7, 0, 3 => 0x49360400d008140b1c1203810034080503372b0120384003402051c12038107240d008147038102a00d00814085c1203810034020501d70480e0400d0080116dc121b80e0400d0086370480e19c0d0081b051cd2038370400d00814729c120381007c02051c1203810034140043370480e0400d00863059c12038106500d0081470480e2d0100340218dc120381003402051047
  | 7, 0, 4 => 0x480e0400d0082a051c0e0400d0081416c217048d60400d00814005c1203810034020516870480e0400d73002051c00048d1040610081460480e0400d008146fdc120381072c0d0081472c4120381003402051c1203810034020502c70000e0400d0f002051812039ca0400d0081470480e0400d008143b9c122e00e0400d0081470480e04005034140cdc0e0400d18402050217
  | 7, 0, 5 => 0x3810034610081402dc12038100340218c217049cd0381003402051c0e040a8034020500b70001204002050160b18000480e0400d1801460480e0400d008f1051c1203810034020519d70480e2a07903402051c1203810034021c46370480e19c0d02002051c1203810034020881470480e0400d00814495c1203810034020506370480e0dc1003402051c120381003402028637
  | 7, 0, 6 => 0x29c0e0400d07c02051c000480e040140cc1660480e0400d00814691c12040a81e80d0081470001203840034020518120380d0081416c117000120380d0300205180e0400d0081402c5b7000120d010034020518e90480e040020501670481003547008140b1c127380e0400d0081470480e0400d008141cdc120380d184020501170480e2a00d00814045c120381000814058117
  | 7, 0, 7 => 0x480e0400d0081463dcb6038100340205021703810034740081402dc0e04050034020500b7348120381000814059ccd0480e0400d0081470480e7401003402051c0e0400d0083f0502170489e0381003402051c12038102b402050167048d60381003402051c120380d00814045cf70486e038100346d051c12038100340202c6373449e0381003402051c124e00e0400d008147
  | 7, 0, 8 => 0x480e0400205001059c000480e0400d0083860480e034020fc14045c1203810035020081470480e0400d00814519c120384b0400d0081470480e7441003402051c0e0400d0083f0500b729c120400d008140b1cac0480e0400d0081d70480e0400206c14059c123440e040020501670480e0400d00863381cec04810034020500170480e0400d1b471051c12038101d40d1c4147
  | 7, 0, 9 => 0x12038101900205180004810034020046362b012038100340218dc120381001402050167048100340205001059c121fc10034020502c70480e0400800814059dd20480e0400d008147000122d8b5034020518122d80e034020501170480e0400d0081442dc122d010034020500172d80e0400d0081402dc124240e0400d0081473a8120400d00814005c12038b40400f008147
  | 7, 0, 10 => 0x48100340205001029c000480e0400d0081d63a40e0400d00814085c120387f0400d050337049d40381003402051c12038100340218c3370480e1681003402051c12038100340274c147038100340205011085cec0480e0400d0081470480e4481003402051c12038106e80d0081470480e0400d00814361c000400d008140b021629c1203810034140cdc121b81003402050017
  | 7, 0, 11 => 0x1203402050110b1812038102b4470081472b812038100340218dc000400d0081402c2c60480e3081003402051c0003810034140cc21603810034020500b001c12038b40400d0081470480e0400d75802051cac03810034020fc147048100340205001085cea0480e0400d008147754120381003402051c0004810034020504e60480e0400d00814539c120400d00871050017
  | 7, 0, 12 => 0x48b9038100340218dc120381003402051bd73480e0400d00814085ce90480e034020501170480e2d01003422051c120400d0086d0502c73a40e0400d0081402dc1204075034020502c73b012038100340202dc121b80e0400d00814703810034ad00814085c000480e0400d0086360480e0400d0081e051c00048d60400d00801603810034020500b045c120381003402050167
  | 7, 0, 13 => 0x3810034ad0081402dc122ec0e04002050167048100341f008140b1c0e0400d0081b050217358260381003402051c1203810034021c41473440e0400d00814085c1203810034020500a70480e0419e03402051d690381003402050217000120380d05033045800038100341402c336048370400d0086d051c120381000814058fb704810034020500b005c000480e0800d008146
  | 7, 0, 14 => 0x480e0400d0081432dc0e0400d020020502170480e75c1003402051c1203810034023d414700012038620340205180e0400d00814004217348120380d00814045cd203810034020500b7049210381003402051c0e0400d584020502170480e040c703402051c12038100346d0503370480e0400d33002051c12038101d40d0503370480e0400d00814085c120380d2b402050117
  | 7, 0, 15 => 0x486e038100d402051c1203810034020500b70480e0400d0080b029cb103810034021b41470480e040ca03402051c0e0400d008f40502170480e0412703402051c123440e034020501170480e19c100340218dc0e0400d0081b0500b703810034020500b259c12038100341f05033737c120381003402051cd103810034020500b7038100140d00814085c12038105dc0d008147
  | 7, 1, 0 => 0x480e05c1003402051dbe0480e0400205016703810034080081402dcac04810034020500170480e040a80081416dc1203810034020506870480e0340205001045c12039d90400d00814729c120381000814059dd80480e0400d00814703810034020500b005c12038104200d0086370480e0400d70c02051c120400d008140048e70480e0400d0086341dce92b00e0400d008147
  | 7, 1, 1 => 0x480e0400d0085918dc120400d00814004337348ac0381003402051c1203810034020517d73a4120380503402051c1203810034020516070480e0400d76802051c120400d008140b10470480e0400d00814381c0e0dc100341f0081470480e1fc1000814059c00048b40400d0080160480e0400d11c02051c120392b0400d008147038100140d0081402dc124a80e0400d008147
  | 7, 1, 2 => 0x120400d00801029812039670400d008147000120400d120020518ac0480e0400d008147000120381003c0205181277c0e0400d0081470480e7781003402051c12039dd0400d0081470480e0400d00814239c12038100340218cf370480e0400d00814529c120381003402051507048820381003402051c12039dc0400d0081470000e04002050160858120381003402051db7
  | 7, 1, 3 => 0x480e0400d008142e9c12038100086d0501670480e0407500814059c1203810034020503370480e0407a03402051c000480e00814058116780120381003402051d050480e0400d0081470000e040020500b0598120400d0081418c2c7048370400d008140b1c12038fc04002050167320120381003402051c12040b5034020502c70480e14c1003402051c000481003402050016
  | 7, 1, 4 => 0x480e0400d78402051c120381003402050c670480e0400d05033675cae0480e0400d008147000120400d0080b00580e0400d0081402c1870480e0400d050630cdc12038370400d05033703810034ad0f002051c1203810034020501a70480e0400d0081456dc12038102d40d05033703810034020500b019c1203810034610086370480e040a80340218dc1203810034140cc2c7
  | 7, 1, 5 => 0x480e0400d00814699c000480e0400d0a8146048b90381003402051c1219c10034020500170480e0415c03402051c12038101d4021c4147790120381003402051c1235810034020502c729c0e0400d00814085c120381078c0d008147000120381003402051812038100340235c1470480e0401f00814059c120380d00814045e270480e0400d0085b18dc121b810034021b4147
  | 7, 1, 6 => 0xe0400d0080b00581203810034710500a704810034020502c519ca70480e03402050117048d603810034140cdc120389d0400d00814729c0e0400d0081402dc123440e0400d1801470480e0401f00871051cff0480e0400d0081470480e034ad03002051c0e1fc10034020502170480e0400d0f002051cac0480e0403b0081470480e0400d05033599c000480e0400d088146
  | 7, 1, 7 => 0x480e0410803402051c000380d008140442160480e0400d0081441dc120400d008140b13570480e43c1003402051c000480e04035008146048b6038100340218dc12038100354f0081470480e19c1003402051c120400d008140045970480e1fc0d00814045c12038980400d0081470480e0400d0503363dc0e1fc10034020500b700012038102a00216d81203810034020fc637
  | 7, 1, 8 => 0x480e040b500814059c000380d0081402c1163481203810034020e1c120381003402051c870480e04002050160b1c1203810034020508d7794120381003402051c1234410034610081470480e0400d6400218dc0e0400d0086d050217048d10381018402051ce90480e04064008147038101d40d00814085cec04810034020502c700012038100ec020518120400d008140b0d87
  | 7, 1, 9 => 0x480e0d01003402051c121b810034020502c70480e0400d008635c9c0e0400d0086d0500b7038101d40d0081402dc00048100340218c2c60480e040023c414059c120400d184020500170480e0400205063059c120383704002050167048102a00d00814005c120400d008140582c73b01203810034140cdc0e0400d07c020502170000e0400d008140618122d010034020502c7
  | 7, 1, 10 => 0x480e0341f00814045c120397f0400d0081470480e0400d05033059c000980e0400d008146038100341f0081402dc12038b40400d0503373a412038100340218dc120400d008140045b70480e040080081416dc1279c0e0400d0081470480e0400d79802051c120387f0340206c1470480e0400d00863045c120380d0086d0501170480e0400d008143cdc120387503402050117
  | 7, 1, 11 => 0x48105dc0d008140b1c12039e80400d00814734812038100340218dc0e0400d00814084a97000ac038100343f05181203810034610081470480e040a803402051c1203810034ad008637048d60381000814059c00038101f40d00814604810034020502c085c121b80e0400d0503370480e1fc0d02002051c000480e0400d18c33604810034021c4140b1c120400d008140282c7
  | 7, 1, 12 => 0x49030381003402051c12038100340206c6377ac120381003402051c120400d0083f0500170480e041ea03402051c123440e0400d008637048100340205001139c120400d0081402c2c70480e041e903402051c1203810034140cc2170480e0400d0081416dc12038102a00d0a81470480e0400d46802051c1203810034710503370480e0400d0500a0cdc12038106780d050337
  | 7, 1, 13 => 0x480e0400d0200218dc1203810034020516f703810034020502c085c1203810035420081470480e2d00d00814165c125200e0400d0081472b00e0400d07c02051c120381003402004637048b60400d00814005c120400d008140049070480e0400d0096a051c1203810034020511d70000e0b410034020518120381003402051cf7048b6038b503402051c120381003402418147
  | 7, 1, 14 => 0x480e0400d0083f051c1203810034020513470480e0400d00814139cec0480e04002050167048d10386203402051c127b40e0400d008147038100340205063085c0e0dc10034020502170381003402050215a1c12038107b00d0081470480e0400d1d002051c12038101400d008147038102d40d00814085c1203810034640081470480e0400d0500b0cdc12038100140d008637
  | 7, 1, 15 => 0x480e0340205063045c120383703402050117038670b41003402051c120400d0081400411700012038100340223580e0400d0081402c637038370400d0081402dc122d80e0400d008147048d60381003402005cac04810034020502c7038102d40d0081402dc122d05a0400d0081470480e03402050110b1c0e0400d0081402c2c77b8120381003402051cb803810034020500b7
  | 7, 2, 0 => 0x480e59c10034140cdcac0480e0400d0503370480e0400d64002051c121b80e040020501670481003402050330b1c000480e0400218c1663580e0400d00814085c12039ef0400d0081473a4120400d00814005c0e0400d0081402c7370480e0400d00814391c1203810034140cd4a70480e0400d008146e1d0504810034020502c70480e0400d008145d9c12038b404002050167
  | 7, 2, 1 => 0x120400d008140b18120400d008d70502c73580e0400d0081402dc1203810034020500070480e040021c414059c12038100081402816704810034ad00814005df10480e0400d00814704810034ad12002051c1252c0e0400d008147000120400d0080116d8120381003402051557000d20dc1003402051812039f00400d008147000120400d050010cd8120381000814059bd7
  | 7, 2, 2 => 0x480e0400d008146d9c122e410034020506370480e040020501632dc12038100358e008147048100340206c14005c120400d00814004967048d10400d00814005c0e040a81f40d0081473a4120381003402051c000381003402050a966dc120381003402051c1203810330020501670480e0400205016085c000480e19c08008146048d60380d00814045cd20481003402050017
  | 7, 2, 3 => 0x121b8100346d0518d20480e0400d008147048100140d00814005c12038b40400d008017048100340800814005ca70480e0400d0086370480e0400d2b402051c121b80e1ec0d0081470480e0400d2b402029cec0381003402050217000a70381007c02051812038100081402c167049f30381003402051c120381003402050fa77c8120381003402051c000480e0400d050336
  | 7, 2, 4 => 0x3b00e0400d0081402dc1203810008140597d70480e0400d009f4051c120381003402050967038c20400d00814085c000480e040751c4146048d10381003402051c0e2d01003402050217049690381003402051c120387f0400d00863700012038b4034021658ae0381003402050637048670400d008140b1c120381003402050fd729c120382003402051c002c40e0400d008146
  | 7, 2, 5 => 0x480e2d00d00814045cac0480e04002050167038b40400d0081402dc127d80e0400d0081470480e0400d00860051c12038100340f0081470480e19c10034140cddf50480e0400d0081470480e0400d00814005c1203810034020040a70480e0400d12002051c6e03810034020502170480e0400d58402051c00038100340218c2163b0120380d00814045c0e0400d00814058217
  | 7, 2, 6 => 0x480e0400205033059c002780e0400d008146038b405c1003402051c121b80e03402050117000120380d0086304586e03810034020500b70000e0400d0080b18d8120381003402051bb70481003402050590b1c120380d0081405811703810034021c414085c0e0400d0081402821703810034020500b059c0004810008140041660480e0400d008f4051c1203810034020515e7
  | 7, 2, 7 => 0x480e7e01003402051c120380d008710501170481023c0d00814005c000485a0400d0081460480e034020500a045c0e0400d008710500b70480e0400d050590cdc0e0400d0081402c0a7049f70381003402051c120381000814058ba7000120400d0081436181203810034021b46370480e040750340218dc003340e0400d0081460480e4d81003402051c12038100340202c017
  | 7, 2, 8 => 0x29c120400d00814005c12038de0400d0086370480e0400d00814205c1203810035fa0081470480e0400d51c02051c120400d184020502c71b8820381003402051c12040a8034020502c70480e0400d00814491c000480e040020501660480e0340205011085c12038100341f0086377e4120381003402051c0e0400d0081402c217038100340205021305c121b80e0400d008817
  | 7, 2, 9 => 0x480e040a80340216dc126300e0400d0081470480e0400d184140cdc1224410034020500170480e040a8034140cdc120400d0a0020500170480e0408f03402051c120381003402051e270480e0400d00814061c00048b90400d008636000120387f0341b0518122ec0e0400d00814704810034020505b0b1c0e0400d008140856070480e034020500b045c1203810034027ec147
  | 7, 2, 10 => 0x480e7f41003402051c12038100340205070729c120381003402051c120380d00814045db7000120387b03402051812038100343b0081470480e0400d418140cdc002b80e0400d008636048260381003402051c000400d008140042160480e19c1000814059c12038100341416c3370480e0400d0d402051cac03810034020502177f0120381003402051c121fc1003402050017
  | 7, 2, 11 => 0x480e19c1000871051c12038100340218cee70480e0400d2b414029c000400d0081402c0160480e7f81003402051cac0480e034020501170480e2441003402051cac0480e0400d0fc1472b00e0400d0081402dc1203810034280081476f8120381003402051c120400d0083f0502c70480e0407d03402051c0e0400d008140cc21704810034020500109dc003b00e0400d0080b6
  | 7, 2, 12 => 0x480e0400205059059c12040750340205001704810034020502c5d9c1203810034020519970480e040b50340218dc120381003402050b7704a000381003402051c000480e040470081462b01214c1003402051cec048340400d0081470480e0400d008630b1c122d810034020502c703810034020502156dc120387f0400d0081470480e7fc1003402051c000480d00814004116
  | 7, 2, 13 => 0x480e0417903402051c000480e1e40d008146048100341f00814005c120381007c080081470480e0400d0081409dc122d80e0400d050337038105700d00814085c120382d0400d0081470480e0400d06c14029c120380d008140cc1170480e0400d0081466dc12038100343f05033703810034020500b0cdc12038370400d0086370000e0400d008140858120400d0086d050017
  | 7, 2, 14 => 0x3a4120400d008140b1c1203810184020501670480e040a800814059c00038170400d0081460480e0400d0086d051c12038101d40d008147048d6038100340218dc00048530400d0081460481003402050110b1c0e0dc10034020fc1470480e0400d00814325c000480e034020501160000e0400d0081402d800038100340202c0a60480e3f01003402051c120380d00814044c67
  | 7, 2, 15 => 0x48f00381003402051c1203810034140cc1170480e0400d00814351c12038100081416c1670480e0400d0081417dc12038100341f008147000120400d050330b180e27410034020500b7000e90380503402051812038100340259414700012038100340220580e19c1003402050217048d10381003402235c1252c0e0400d0503370480e0400d00a01051c00048101e80d008146
  | 8, 0, 0 => 0x120400d008140058ac0480e0400d0081470480e0400d0081402dc1203810034020502170480e0400d00871051c1203810034020500a70486e0381003402051c000480e0400d0086360480e0400d00814059c12038b40400d0081473b0120381003402051c123580e0400d0081470480e0400d0081418dc12038370400d0081470480e040b503402051c1203810034020502c7
  | 8, 0, 1 => 0x48d10381003402051cd20480e0400d0081470480e0400d2b402051c000480e0400d0503363a4120381003402051c120381003402050117000120400d008140b18122d80e0400d0081470480e0400d0083f051c1203810034020505b70480e0400d18402051c12038102a00d0081470480e0400d00814165c12038670400d0081470001203810034020518120381003402050337
  | 8, 0, 2 => 0x12038100341f0081470480e0400d0086d051c12038101d40d008147000120380d0081404580003810034020500b60000e0400d008140858120387f0400d00814729c120381003402051c000480e040020501660480e0400503402051c1203810034080081470480e0400d00814005c12038100340206c147
  | 9, 0, 0 => 0x480e0400d008146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xda60000000000000000000000000000000000000000000000000000000000000da00000000000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000c00e067003000000000000000000000000000000000000000000000000000000c00fa070030000000000000000000000000000000000000000000000000000003681d98cc8ff00000000000000000000000000000000000000000000000000000070006334000000000000000000000000000000000000000000000000000000000c06000000
  | 0, 1 => 0xc00e0670331c0000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000c70e1e70f31e0000000000000000000000000000000000000000000000000000300de06f02e00000000000000000000000000000000000000000000000000000007da780000000000000000000000000000000000000000000000000000000000001818000dd0000000000000000000000000000000000000000000000000000f80fe60000000000000000000000000000000000000000000000000000000000c00e00700300
  | 0, 2 => 0xf87fe7800000000000000000000000000000000000000000000000000000000038f1e18f0ce100000000000000000000000000000000000000000000000000000001818000dd0000000000000000000000000000000000000000000000000000007da7e336dd000000000000000000000000000000000000000000000000000038f1e1f0f31e0000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000007f01f80fc1f0000000000000000000000000000000000000000000000000000f80fe07f03e0
  | 0, 3 => 0xc70e1e00000000000000000000000000000000000000000000000000000000003681d98c00e00000000000000000000000000000000000000000000000000000007da78000dd0000000000000000000000000000000000000000000000000000007da780000000000000000000000000000000000000000000000000000000003001c00c00e00000000000000000000000000000000000000000000000000000000da1e302dd0000000000000000000000000000000000000000000000000000ff82586336dd0000000000000000000000000000000000000000000000000000ff82587fffff
  | 0, 4 => 0xfffda78000000000000000000000000000000000000000000000000000000000368e260ccb0000000000000000000000000000000000000000000000000000000e703803c41e00000000000000000000000000000000000000000000000000003ff1f98fcce300000000000000000000000000000000000000000000000000003001c18c00fd00000000000000000000000000000000000000000000000000000000007fffff0000000000000000000000000000000000000000000000000000f80fe0700300
  | 0, 5 => 0x7da78000c0000000000000000000000000000000000000000000000000000038f1e1ffffff0000000000000000000000000000000000000000000000000000ff0ffe0000000000000000000000000000000000000000000000000000000000000fff8003ff0000000000000000000000000000000000000000000000000000f80fe67f03e0000000000000000000000000000000000000000000000000000006019980c0df0000000000000000000000000000000000000000000000000000c70e1e70f31e000000000000000000000000000000000000000000000000000036f1d9effcff
  | 0, 6 => 0xfff0000000000000000000000000000000000000000000000000000000000000007181e334000000000000000000000000000000000000000000000000000000c7001870f01e0000000000000000000000000000000000000000000000000000fff0006334000000000000000000000000000000000000000000000000000000c97e267337000000000000000000000000000000000000000000000000000000f87da78000000000000000000000000000000000000000000000000000000000c773b993c5c30000000000000000000000000000000000000000000000000000fff181800000
  | 0, 7 => 0x3681d9800000000000000000000000000000000000000000000000000000000006001800c01e00000000000000000000000000000000000000000000000000003681c18cc8fd000000000000000000000000000000000000000000000000000036fdff8000000000000000000000000000000000000000000000000000000000c70e1e00c01e0000000000000000000000000000000000000000000000000000f8001fff001f0000000000000000000000000000000000000000000000000000307de78000000000000000000000000000000000000000000000000000000000007da7e33400
  | 0, 8 => 0x60c1e60f21e0000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000f80e00700300000000000000000000000000000000000000000000000000000006001860f01e0000000000000000000000000000000000000000000000000000c70e0670f31c000000000000000000000000000000000000000000000000000000f001ffffff0000000000000000000000000000000000000000000000000000c97fa78000000000000000000000000000000000000000000000000000000000f80fe00c00e0
  | 0, 9 => 0x780187fffff0000000000000000000000000000000000000000000000000000ff8fff9ccbff0000000000000000000000000000000000000000000000000000c97e260cc8ff00000000000000000000000000000000000000000000000000003171c60c34e00000000000000000000000000000000000000000000000000000f80fe1ff03fd0000000000000000000000000000000000000000000000000000f80fe07f03e000000000000000000000000000000000000000000000000000000002587fffff000000000000000000000000000000000000000000000000000036f0006ffc00
  | 0, 10 => 0xc70e1e0f0ce10000000000000000000000000000000000000000000000000000c77da7800000000000000000000000000000000000000000000000000000000007f01f8ffcff00000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000fff0000cc800000000000000000000000000000000000000000000000000000038fe1e0f0f1e0000000000000000000000000000000000000000000000000000c070007334000000000000000000000000000000000000000000000000000000c77fbff0f31e
  | 0, 11 => 0xda66332dc0000000000000000000000000000000000000000000000000000c971d9f334ff0000000000000000000000000000000000000000000000000000c70e1e73f31e00000000000000000000000000000000000000000000000000003001c06f00e00000000000000000000000000000000000000000000000000000000c0660321c0000000000000000000000000000000000000000000000000000f870007f34000000000000000000000000000000000000000000000000000000000da06302c00000000000000000000000000000000000000000000000000000cffe3e73ff02
  | 0, 12 => 0xff0ffe7ff3fe0000000000000000000000000000000000000000000000000000f80fe1ff03e0000000000000000000000000000000000000000000000000000038fde78000000000000000000000000000000000000000000000000000000000c70e1e7003000000000000000000000000000000000000000000000000000000ff82581cc9220000000000000000000000000000000000000000000000000000f80e007f03000000000000000000000000000000000000000000000000000000c7000070f00000000000000000000000000000000000000000000000000000003680180cc81e
  | 0, 13 => 0xc970007334000000000000000000000000000000000000000000000000000000fff1d9fffcff00000000000000000000000000000000000000000000000000003680000cc8000000000000000000000000000000000000000000000000000000ff82587fffff0000000000000000000000000000000000000000000000000000388c466c3a3c0000000000000000000000000000000000000000000000000000007c060000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000fffffffff
  | 0, 14 => 0x36fda78cc80000000000000000000000000000000000000000000000000000000072586335220000000000000000000000000000000000000000000000000000f78fdffcfbff000000000000000000000000000000000000000000000000000036fdff8cc8ff00000000000000000000000000000000000000000000000000000001818000000000000000000000000000000000000000000000000000000000ff82581ccbff000000000000000000000000000000000000000000000000000006001800c01e0000000000000000000000000000000000000000000000000000000d87e032dd
  | 0, 15 => 0xfe8ff9ffcbff0000000000000000000000000000000000000000000000000000007da78000c00000000000000000000000000000000000000000000000000000c77fbf8000000000000000000000000000000000000000000000000000000000307de78c00e00000000000000000000000000000000000000000000000000000f801c07f00e00000000000000000000000000000000000000000000000000000c7700073f4000000000000000000000000000000000000000000000000000000c00fa07303c0000000000000000000000000000000000000000000000000000036f000633400
  | 1, 0 => 0xc00e007303000000000000000000000000000000000000000000000000000000ffffe780000000000000000000000000000000000000000000000000000000000070006334000000000000000000000000000000000000000000000000000000300de00c00e00000000000000000000000000000000000000000000000000000fff0000003ff0000000000000000000000000000000000000000000000000000fff1d98000000000000000000000000000000000000000000000000000000000007181e334dd0000000000000000000000000000000000000000000000000000000c0660321c
  | 1, 1 => 0xc77e1e73f71e00000000000000000000000000000000000000000000000000000000006030000000000000000000000000000000000000000000000000000000007c0663361c0000000000000000000000000000000000000000000000000000c0fe01f00f010000000000000000000000000000000000000000000000000000f870006334000000000000000000000000000000000000000000000000000000c701e1f0f0e10000000000000000000000000000000000000000000000000000007da79cc9220000000000000000000000000000000000000000000000000000060c1e00c01e
  | 1, 2 => 0xf18fc7fc3be100000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000c770006334000000000000000000000000000000000000000000000000000000f80fe000fc1f0000000000000000000000000000000000000000000000000000007c066334000000000000000000000000000000000000000000000000000000c903819001dd0000000000000000000000000000000000000000000000000000f87fe07f37e00000000000000000000000000000000000000000000000000000000000630000
  | 1, 3 => 0x36fc7e6ffe220000000000000000000000000000000000000000000000000000fffe1e0000000000000000000000000000000000000000000000000000000000f87fe7ff03e00000000000000000000000000000000000000000000000000000f80fe07f33e00000000000000000000000000000000000000000000000000000fffc060000000000000000000000000000000000000000000000000000000000000fff9ccbff0000000000000000000000000000000000000000000000000000078db863cac20000000000000000000000000000000000000000000000000000f80fe67f33fc
  | 1, 4 => 0xfffffff0f31e0000000000000000000000000000000000000000000000000000ff8da79ccadd0000000000000000000000000000000000000000000000000000f80fe0000000000000000000000000000000000000000000000000000000000000718180000000000000000000000000000000000000000000000000000000003681d9f337000000000000000000000000000000000000000000000000000000c07fa7800000000000000000000000000000000000000000000000000000000038f1e18ffcff000000000000000000000000000000000000000000000000000036fda7800000
  | 1, 5 => 0x3e81d98cc8ff0000000000000000000000000000000000000000000000000000ffffff9cc922000000000000000000000000000000000000000000000000000036fdffeffeff0000000000000000000000000000000000000000000000000000ffffff8cc8ff0000000000000000000000000000000000000000000000000000fffff9800000000000000000000000000000000000000000000000000000000000700063341c00000000000000000000000000000000000000000000000000000000006336dd0000000000000000000000000000000000000000000000000000c77fbff3f7df
  | 1, 6 => 0x1c0000000000000000000000000000000000000000000000000000ffffe07fffe00000000000000000000000000000000000000000000000000000f800007f00000000000000000000000000000000000000000000000000000000f87fe7ff37fd0000000000000000000000000000000000000000000000000000000da7e332dd0000000000000000000000000000000000000000000000000000c7001800c01e0000000000000000000000000000000000000000000000000000ffffff8cc8000000000000000000000000000000000000000000000000000000000fff8000ff
  | 1, 7 => 0x7de7e336fd0000000000000000000000000000000000000000000000000000c70e1e70c31e000000000000000000000000000000000000000000000000000036f1d98000000000000000000000000000000000000000000000000000000000fff0007fc8000000000000000000000000000000000000000000000000000000fff1e1fffce1000000000000000000000000000000000000000000000000000038f0000f0c000000000000000000000000000000000000000000000000000000fff2587ffd220000000000000000000000000000000000000000000000000000fffda7fffc00
  | 1, 8 => 0xc70f9ff0f3df000000000000000000000000000000000000000000000000000000700780341d0000000000000000000000000000000000000000000000000000ff0e1e0000000000000000000000000000000000000000000000000000000000ffffff8cc8220000000000000000000000000000000000000000000000000000ff80007ff8000000000000000000000000000000000000000000000000000000f80fe07fffff00000000000000000000000000000000000000000000000000000000007f03e0000000000000000000000000000000000000000000000000000007f01f80f01e
  | 1, 9 => 0xfff2407ffd200000000000000000000000000000000000000000000000000000cf7e3e0000000000000000000000000000000000000000000000000000000000ffffff8c00e000000000000000000000000000000000000000000000000000003ef1f98fccff00000000000000000000000000000000000000000000000000003081c18c08e10000000000000000000000000000000000000000000000000000f781d9fcf8ff0000000000000000000000000000000000000000000000000000007da7e0321c0000000000000000000000000000000000000000000000000000ffffff8000dd
  | 1, 10 => 0x7fffe337ff0000000000000000000000000000000000000000000000000000fffda7fffedd0000000000000000000000000000000000000000000000000000ffffff90c10200000000000000000000000000000000000000000000000000000002580001220000000000000000000000000000000000000000000000000000fff2187ffd020000000000000000000000000000000000000000000000000000fffffffffc000000000000000000000000000000000000000000000000000000fffe1e7fff1e0000000000000000000000000000000000000000000000000000f9f3e19f0de1
  | 1, 11 => 0xffffff80c01e0000000000000000000000000000000000000000000000000000ff8ff87fcbe20000000000000000000000000000000000000000000000000000c97e06733700000000000000000000000000000000000000000000000000000000000073f7df0000000000000000000000000000000000000000000000000000ff80581cc82200000000000000000000000000000000000000000000000000003680007fffff0000000000000000000000000000000000000000000000000000c07fa7f337dd0000000000000000000000000000000000000000000000000000000da78002dd
  | 1, 12 => 0x3601d98cc0ff0000000000000000000000000000000000000000000000000000f80fe1ff03e10000000000000000000000000000000000000000000000000000c70e1e70f3000000000000000000000000000000000000000000000000000000f9ffe7ff3fe10000000000000000000000000000000000000000000000000000f88fe1ff0be10000000000000000000000000000000000000000000000000000388fff8c0bff0000000000000000000000000000000000000000000000000000ffffff9001000000000000000000000000000000000000000000000000000000ff8258000000
  | 1, 13 => 0xfe78003fd00000000000000000000000000000000000000000000000000003680580cc8220000000000000000000000000000000000000000000000000000ff82587fff220000000000000000000000000000000000000000000000000000ffffffe336dd0000000000000000000000000000000000000000000000000000c70e1e70331c0000000000000000000000000000000000000000000000000000ffffffe334000000000000000000000000000000000000000000000000000000ffffffff03e00000000000000000000000000000000000000000000000000000078fff80cbff
  | 1, 14 => 0xffffff80c8020000000000000000000000000000000000000000000000000000c17e2673370000000000000000000000000000000000000000000000000000003681d98cc8000000000000000000000000000000000000000000000000000000007da7ffffff0000000000000000000000000000000000000000000000000000ff80001cc8000000000000000000000000000000000000000000000000000000000fff8002dd000000000000000000000000000000000000000000000000000038fde7ef3efd0000000000000000000000000000000000000000000000000000fff1d98cc8ff
  | 1, 15 => 0xfffffff003000000000000000000000000000000000000000000000000000000007d87e336dd000000000000000000000000000000000000000000000000000007801800c8020000000000000000000000000000000000000000000000000000f8ffe1ff0fe100000000000000000000000000000000000000000000000000003801e00f00e0000000000000000000000000000000000000000000000000000038ffff8f0fff0000000000000000000000000000000000000000000000000000fff00073f4000000000000000000000000000000000000000000000000000000c70e1e000000
  | 2, 0 => 0xc7021810c1020000000000000000000000000000000000000000000000000000c97fa7f337dd0000000000000000000000000000000000000000000000000000ffffff8003ff0000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000fffda7e336dd0000000000000000000000000000000000000000000000000000307de7ef36fd0000000000000000000000000000000000000000000000000000fffffe0000000000000000000000000000000000000000000000000000000000c70e1e70ff1f
  | 2, 1 => 0xff0ffe70f31e0000000000000000000000000000000000000000000000000000c78e1e70fb1e00000000000000000000000000000000000000000000000000000001e1ffffff000000000000000000000000000000000000000000000000000038ffe78f0fe10000000000000000000000000000000000000000000000000000fffe7e7fff220000000000000000000000000000000000000000000000000000000dff8002ff0000000000000000000000000000000000000000000000000000fff181fffcdd0000000000000000000000000000000000000000000000000000ff8e5e7cfb3e
  | 2, 2 => 0x38f1e1ff3fe10000000000000000000000000000000000000000000000000000007fff8000000000000000000000000000000000000000000000000000000000c70e1e73f71e0000000000000000000000000000000000000000000000000000c97fff80000000000000000000000000000000000000000000000000000000003070006f34000000000000000000000000000000000000000000000000000000f87fe7e336dd0000000000000000000000000000000000000000000000000000c60e1e70f31e000000000000000000000000000000000000000000000000000000000073ff1f
  | 2, 3 => 0xf90fe67f33e00000000000000000000000000000000000000000000000000000ff83f99cc9e30000000000000000000000000000000000000000000000000000087020030400000000000000000000000000000000000000000000000000000038f0006f3c000000000000000000000000000000000000000000000000000000007da7e3361c0000000000000000000000000000000000000000000000000000368ddfecfaff00000000000000000000000000000000000000000000000000000070007ffc0000000000000000000000000000000000000000000000000000003681d98cc81e
  | 2, 4 => 0xc77da7f3f6dd0000000000000000000000000000000000000000000000000000c902007fffff000000000000000000000000000000000000000000000000000000000000fc1f000000000000000000000000000000000000000000000000000000001f80001f00000000000000000000000000000000000000000000000000003801e00f00e0000000000000000000000000000000000000000000000000000036f0000cc8000000000000000000000000000000000000000000000000000000fffc067ffe1c0000000000000000000000000000000000000000000000000000000fbf8003df
  | 2, 5 => 0xc70e1870f31e0000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fff0180000000000000000000000000000000000000000000000000000000000c70e3e70f31e0000000000000000000000000000000000000000000000000000f87da7ff36dd0000000000000000000000000000000000000000000000000000ffffe7fffffd0000000000000000000000000000000000000000000000000000ffffff8c08e10000000000000000000000000000000000000000000000000000fff2007ffd00
  | 2, 6 => 0xc70e1e60f21e0000000000000000000000000000000000000000000000000000f80fffff03ff0000000000000000000000000000000000000000000000000000000fe00003e000000000000000000000000000000000000000000000000000000000000f0ce100000000000000000000000000000000000000000000000000003001c07fffff0000000000000000000000000000000000000000000000000000c97fe7f337e10000000000000000000000000000000000000000000000000000fff0007f34000000000000000000000000000000000000000000000000000000ff7fff800000
  | 2, 7 => 0x7da7e032dd0000000000000000000000000000000000000000000000000000f90fe07f03e000000000000000000000000000000000000000000000000000000071818000dd0000000000000000000000000000000000000000000000000000f80fe67f03e00000000000000000000000000000000000000000000000000000007da7e336c00000000000000000000000000000000000000000000000000000ffffff8003000000000000000000000000000000000000000000000000000000007da7e334dd0000000000000000000000000000000000000000000000000000fff0187ffc1e
  | 2, 8 => 0x368fff8ccbff00000000000000000000000000000000000000000000000000000001d98000ff0000000000000000000000000000000000000000000000000000c87e267337000000000000000000000000000000000000000000000000000000ffffff800c010000000000000000000000000000000000000000000000000000ff82580cc8220000000000000000000000000000000000000000000000000000067dbfe3f6df0000000000000000000000000000000000000000000000000000007da7e337ff0000000000000000000000000000000000000000000000000000ffffff9cc800
  | 2, 9 => 0xc70c0670f21c00000000000000000000000000000000000000000000000000000001e18000e1000000000000000000000000000000000000000000000000000038f1e18c08e10000000000000000000000000000000000000000000000000000fff0007ffd220000000000000000000000000000000000000000000000000000fffe267fff000000000000000000000000000000000000000000000000000000c970007334000000000000000000000000000000000000000000000000000000f88fe07f0be00000000000000000000000000000000000000000000000000000fff1d9fffc00
  | 2, 10 => 0xffffdf800000000000000000000000000000000000000000000000000000000007701f80f41f00000000000000000000000000000000000000000000000000000000000003ff0000000000000000000000000000000000000000000000000000ff82181cc902000000000000000000000000000000000000000000000000000038f1c18f0ce100000000000000000000000000000000000000000000000000000000007fff1e0000000000000000000000000000000000000000000000000000ffffff8000e1000000000000000000000000000000000000000000000000000000f001800c01
  | 2, 11 => 0x7ffedd0000000000000000000000000000000000000000000000000000fff3f99fcde30000000000000000000000000000000000000000000000000000c70c1e70f21e0000000000000000000000000000000000000000000000000000c70e1e7fffff000000000000000000000000000000000000000000000000000000000070f31e0000000000000000000000000000000000000000000000000000fff0007fff000000000000000000000000000000000000000000000000000000c90fff9003ff0000000000000000000000000000000000000000000000000000ffffff800122
  | 2, 12 => 0xf97fe67f37e00000000000000000000000000000000000000000000000000000c80e2073030000000000000000000000000000000000000000000000000000003681d98000dd0000000000000000000000000000000000000000000000000000ffffff8003e00000000000000000000000000000000000000000000000000000f80fe07f37e0000000000000000000000000000000000000000000000000000006f01f80fc1f00000000000000000000000000000000000000000000000000003681d9ffffff00000000000000000000000000000000000000000000000000000000000cc8ff
  | 2, 13 => 0x7da7e302c00000000000000000000000000000000000000000000000000000007da06336c00000000000000000000000000000000000000000000000000000007da7f337dd00000000000000000000000000000000000000000000000000003681d980c0df00000000000000000000000000000000000000000000000000000000001cc92200000000000000000000000000000000000000000000000000003681818cc8dd0000000000000000000000000000000000000000000000000000fff0007fffff00000000000000000000000000000000000000000000000000000000007ffc00
  | 2, 14 => 0xc70ffff0f3ff0000000000000000000000000000000000000000000000000000000e1e00031e0000000000000000000000000000000000000000000000000000000e267fffff0000000000000000000000000000000000000000000000000000ff8fff8000000000000000000000000000000000000000000000000000000000fff0187ffc020000000000000000000000000000000000000000000000000000f802401c01200000000000000000000000000000000000000000000000000000ffffff9c01200000000000000000000000000000000000000000000000000000f7f0007ffc00
  | 2, 15 => 0xff0ffe7f03e00000000000000000000000000000000000000000000000000000ffffff8c082000000000000000000000000000000000000000000000000000000071a18304c100000000000000000000000000000000000000000000000000003681d80cc8fe0000000000000000000000000000000000000000000000000000c77e1e0000000000000000000000000000000000000000000000000000000000c77fbfe336dd0000000000000000000000000000000000000000000000000000f78e1e7cfb1e0000000000000000000000000000000000000000000000000000ff8e7e1ccb22
  | 3, 0 => 0xfef0007ffc0000000000000000000000000000000000000000000000000000003681f98cc8ff000000000000000000000000000000000000000000000000000007f01980fc1f0000000000000000000000000000000000000000000000000000fff0007cf800000000000000000000000000000000000000000000000000000007f01e00fc1e0000000000000000000000000000000000000000000000000000007fe7e337fd0000000000000000000000000000000000000000000000000000fff0187ffc000000000000000000000000000000000000000000000000000000fff0587ffc22
  | 3, 1 => 0x7c26633600000000000000000000000000000000000000000000000000000036fda7effedd0000000000000000000000000000000000000000000000000000fff2587ffc000000000000000000000000000000000000000000000000000000fffe1e7ffc000000000000000000000000000000000000000000000000000000fff0407ffc200000000000000000000000000000000000000000000000000000c70fbe0000000000000000000000000000000000000000000000000000000000ff70007ff4000000000000000000000000000000000000000000000000000000007da1e336dd
  | 3, 2 => 0xf7ffff8000000000000000000000000000000000000000000000000000000000fffe1e70f31e00000000000000000000000000000000000000000000000000003681d98c00fd0000000000000000000000000000000000000000000000000000f78fdf8cc8ff0000000000000000000000000000000000000000000000000000fff0006ffc0000000000000000000000000000000000000000000000000000000000007ffcff00000000000000000000000000000000000000000000000000003681998cc8df0000000000000000000000000000000000000000000000000000ff83d99cc9ff
  | 3, 3 => 0x7f01f80c81f0000000000000000000000000000000000000000000000000000cf7e3e73f71e0000000000000000000000000000000000000000000000000000c10e067033000000000000000000000000000000000000000000000000000000f80fe07f0fe10000000000000000000000000000000000000000000000000000c97e267fffff000000000000000000000000000000000000000000000000000038f1e18f00e00000000000000000000000000000000000000000000000000000017006003400000000000000000000000000000000000000000000000000000006700063f400
  | 3, 4 => 0x3880407fffff0000000000000000000000000000000000000000000000000000000e260003000000000000000000000000000000000000000000000000000000cf0e3e73f31e0000000000000000000000000000000000000000000000000000c97ffff337ff0000000000000000000000000000000000000000000000000000fffdff8000000000000000000000000000000000000000000000000000000000007da7e302dd00000000000000000000000000000000000000000000000000003781d98cc8ff0000000000000000000000000000000000000000000000000000000ffff337ff
  | 3, 5 => 0xffffff8cc8e00000000000000000000000000000000000000000000000000000cf0e1e70f31e0000000000000000000000000000000000000000000000000000f9fe667f3f2000000000000000000000000000000000000000000000000000003871e18f04e10000000000000000000000000000000000000000000000000000ffffff80c0000000000000000000000000000000000000000000000000000000ffffbf80000000000000000000000000000000000000000000000000000000000000007337ff0000000000000000000000000000000000000000000000000000067dbf800000
  | 3, 6 => 0xfffffff337000000000000000000000000000000000000000000000000000000c97e2600000000000000000000000000000000000000000000000000000000000000007f37fd00000000000000000000000000000000000000000000000000000000007ff3fe0000000000000000000000000000000000000000000000000000feffff8000000000000000000000000000000000000000000000000000000000007fa7e337dd00000000000000000000000000000000000000000000000000003681d98cc8e00000000000000000000000000000000000000000000000000000c70e1e70f01e
  | 3, 7 => 0x3880400c08200000000000000000000000000000000000000000000000000000ffffff8f0ce1000000000000000000000000000000000000000000000000000038f1e18000000000000000000000000000000000000000000000000000000000c80e2073030000000000000000000000000000000000000000000000000000000000007337000000000000000000000000000000000000000000000000000000f780007cf8000000000000000000000000000000000000000000000000000000007da66336dc0000000000000000000000000000000000000000000000000000c90200100100
  | 3, 8 => 0x3681d980c01e0000000000000000000000000000000000000000000000000000fffffff3f7df00000000000000000000000000000000000000000000000000003681c00cc8e00000000000000000000000000000000000000000000000000000fffe007fff00000000000000000000000000000000000000000000000000000036fdffe336dd000000000000000000000000000000000000000000000000000030f1e18f0ce100000000000000000000000000000000000000000000000000000000006ffeff0000000000000000000000000000000000000000000000000000ff82581cc800
  | 3, 9 => 0x7f01f8000000000000000000000000000000000000000000000000000000000ffffbfffffdf0000000000000000000000000000000000000000000000000000ffffe07f03e00000000000000000000000000000000000000000000000000000c60e1870c31e0000000000000000000000000000000000000000000000000000c70fbe73f3de0000000000000000000000000000000000000000000000000000fff0007f00000000000000000000000000000000000000000000000000000000f7ffffffffff000000000000000000000000000000000000000000000000000006801980c81f
  | 3, 10 => 0xfe8ff9ff03e00000000000000000000000000000000000000000000000000000c700000000000000000000000000000000000000000000000000000000000000ffffffffffe00000000000000000000000000000000000000000000000000000fffda07ffec000000000000000000000000000000000000000000000000000003601d80cc0fe0000000000000000000000000000000000000000000000000000fffffff0f0000000000000000000000000000000000000000000000000000000fe8ff98cc8ff0000000000000000000000000000000000000000000000000000fe8fe07fcbe0
  | 3, 11 => 0xffffe00000000000000000000000000000000000000000000000000000000000ff0fe07ff3e00000000000000000000000000000000000000000000000000000ff7ffffff7ff0000000000000000000000000000000000000000000000000000fff00070f000000000000000000000000000000000000000000000000000000007f00000fc000000000000000000000000000000000000000000000000000000c70e0070f3000000000000000000000000000000000000000000000000000000feffffffffff0000000000000000000000000000000000000000000000000000ffffffe0321c
  | 3, 12 => 0xfff1c07ffce00000000000000000000000000000000000000000000000000000c70e1e60321c0000000000000000000000000000000000000000000000000000fffffffffcff0000000000000000000000000000000000000000000000000000fffffffffedd0000000000000000000000000000000000000000000000000000f78fdff0f31e000000000000000000000000000000000000000000000000000007001e00f01e0000000000000000000000000000000000000000000000000000368df9efcaff0000000000000000000000000000000000000000000000000000ffffffeffeff
  | 3, 13 => 0xff8ffffffbff0000000000000000000000000000000000000000000000000000ffffffe302c00000000000000000000000000000000000000000000000000000ffffe07ffc000000000000000000000000000000000000000000000000000000f68fd9fccbff0000000000000000000000000000000000000000000000000000fffffffff3fe0000000000000000000000000000000000000000000000000000f78fdf8000000000000000000000000000000000000000000000000000000000f70fde7cf3fe0000000000000000000000000000000000000000000000000000ff00007ff000
  | 3, 14 => 0xffffdfffffff0000000000000000000000000000000000000000000000000000fffdfffffeff0000000000000000000000000000000000000000000000000000ffffffffff1e00000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000fffffe7ffffe0000000000000000000000000000000000000000000000000000fffffffcfbff0000000000000000000000000000000000000000000000000000ffffffff37fd0000000000000000000000000000000000000000000000000000fe8ff9800000
  | 3, 15 => 0xfe80007fc8000000000000000000000000000000000000000000000000000000ff0e1e7ff31e0000000000000000000000000000000000000000000000000000fe0ff87fc3fe0000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000600180000000000000000000000000000000000000000000000000000000000c70e1e70f0000000000000000000000000000000000000000000000000000000ffffffffcbff0000000000000000000000000000000000000000000000000000fe81d9ffc8ff
  | 4, 0 => 0x6000000c0000000000000000000000000000000000000000000000000000000fffff9ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5b6daec220100000000000000000000000000000000000000000000000000000584da04200000000000000000000000000000000000000000000000000000000fc4ff04200000000000000000000000000000000000000000000000000000000e72edef8a3760000000000000000000000000000000000000000000000000000fc4ff07a83660000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000005bf925677c890000000000000000000000000000000000000000000000000000432c8ec02010
  | 0, 1 => 0xe72edef8f37e0000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000fc4ff07f83e600000000000000000000000000000000000000000000000000005bfdafc22010000000000000000000000000000000000000000000000000000012958ba55edd0000000000000000000000000000000000000000000000000000ff6ffec220100000000000000000000000000000000000000000000000000000e40ed0788366
  | 0, 2 => 0xffffffc22010000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000005bfdafe77edd000000000000000000000000000000000000000000000000000018d1213ad36e0000000000000000000000000000000000000000000000000000ffffffc22010000000000000000000000000000000000000000000000000000003b00f807c190000000000000000000000000000000000000000000000000000fc4ff07f83e6
  | 0, 3 => 0xe72edec020100000000000000000000000000000000000000000000000000000b697dbbd83f600000000000000000000000000000000000000000000000000005bfdafe77edd00000000000000000000000000000000000000000000000000005bfdafe77c990000000000000000000000000000000000000000000000000000b407d03d83e600000000000000000000000000000000000000000000000000005addabe75edd0000000000000000000000000000000000000000000000000000a40250255ecd0000000000000000000000000000000000000000000000000000a402503ddfef
  | 0, 4 => 0x129101255c890000000000000000000000000000000000000000000000000000fffdafc220100000000000000000000000000000000000000000000000000000b691013ddc890000000000000000000000000000000000000000000000000000ae46fabad37e000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000fc4ff07a8366
  | 0, 5 => 0x5bfdafe77edd000000000000000000000000000000000000000000000000000018d1213fdfef0000000000000000000000000000000000000000000000000000ff6ffec2201000000000000000000000000000000000000000000000000000000006da8003760000000000000000000000000000000000000000000000000000ff6ffeffa3f60000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000f7bfdffdffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 6 => 0xfff92542200000000000000000000000000000000000000000000000000000005bfdafe77c990000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000fff925677c8900000000000000000000000000000000000000000000000000004968244220000000000000000000000000000000000000000000000000000000fffdafc220100000000000000000000000000000000000000000000000000000bcd3711f8da30000000000000000000000000000000000000000000000000000fffdafc22010
  | 0, 7 => 0xb697db8000100000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000fc492aff80900000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77c99
  | 0, 8 => 0xe72edef8f37e00000000000000000000000000000000000000000000000000000006dabddc990000000000000000000000000000000000000000000000000000fc4ff07a83660000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000e72edef8f37e00000000000000000000000000000000000000000000000000000090013ddfef00000000000000000000000000000000000000000000000000005bfdafc220100000000000000000000000000000000000000000000000000000fc4ff07f83e6
  | 0, 9 => 0x3ddfef0000000000000000000000000000000000000000000000000000a406da98837600000000000000000000000000000000000000000000000000004968247fffef0000000000000000000000000000000000000000000000000000b527d43da3e60000000000000000000000000000000000000000000000000000fedffbffdfff0000000000000000000000000000000000000000000000000000fedff17fdfef00000000000000000000000000000000000000000000000000000002503ddfef0000000000000000000000000000000000000000000000000000fff9257ffc89
  | 0, 10 => 0xe72edec52c910000000000000000000000000000000000000000000000000000fffdafc22010000000000000000000000000000000000000000000000000000003b00f857c9900000000000000000000000000000000000000000000000000005bf925677c890000000000000000000000000000000000000000000000000000fff9257ffc89000000000000000000000000000000000000000000000000000018d7fb870ff70000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000fffffffaf37e
  | 0, 11 => 0x5b6daee772dc0000000000000000000000000000000000000000000000000000496efec223760000000000000000000000000000000000000000000000000000ff6ffefff3fe0000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000432c8ee0725c0000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000584da06702c40000000000000000000000000000000000000000000000000000496824422000
  | 0, 12 => 0xff6ffefff3fe0000000000000000000000000000000000000000000000000000fedffbff83f600000000000000000000000000000000000000000000000000005bfdafc220100000000000000000000000000000000000000000000000000000e72edef8a3760000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000e7280478f0080000000000000000000000000000000000000000000000000000b697dbbddfff
  | 0, 13 => 0x5bf925677c890000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b691013ddc890000000000000000000000000000000000000000000000000000a402501883660000000000000000000000000000000000000000000000000000432c8ee0725c00000000000000000000000000000000000000000000000000005bfdafc220100000000000000000000000000000000000000000000000000000fff925677c8900000000000000000000000000000000000000000000000000000006dabddfff
  | 0, 14 => 0xfffdaffffc9900000000000000000000000000000000000000000000000000005bfb75677dab0000000000000000000000000000000000000000000000000000f7bfdffdffff0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000012958b8000100000000000000000000000000000000000000000000000000000a402501883660000000000000000000000000000000000000000000000000000a606dab8d37e000000000000000000000000000000000000000000000000000053bd8fe57edd
  | 0, 15 => 0xfedffbffdfff00000000000000000000000000000000000000000000000000005bfdafe722d40000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000ffffffffa3f60000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000fff925677c89
  | 1, 0 => 0xfc4ff07f83e60000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77c990000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000fff9254223660000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000e72edef8f37e
  | 1, 1 => 0xffffffffffff000000000000000000000000000000000000000000000000000043280460700800000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000e49ed1788f670000000000000000000000000000000000000000000000000000fff925677c890000000000000000000000000000000000000000000000000000e7280478f00800000000000000000000000000000000000000000000000000005bfdafdaa1320000000000000000000000000000000000000000000000000000e72edef8f37e
  | 1, 2 => 0x51b905452c8100000000000000000000000000000000000000000000000000005bf9254220000000000000000000000000000000000000000000000000000000fff925677c890000000000000000000000000000000000000000000000000000fc4ff0425c0900000000000000000000000000000000000000000000000000005bfdafe77c99000000000000000000000000000000000000000000000000000012958ba55edd0000000000000000000000000000000000000000000000000000fffff57fffef0000000000000000000000000000000000000000000000000000584920670080
  | 1, 3 => 0xed6a745aa1220000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000ffffffffa3f60000000000000000000000000000000000000000000000000000ff6ff47ff3ee0000000000000000000000000000000000000000000000000000fffdafc2201000000000000000000000000000000000000000000000000000000006da9883760000000000000000000000000000000000000000000000000000584da06702c40000000000000000000000000000000000000000000000000000ff6ffefff3fe
  | 1, 4 => 0xfffffffaf37e0000000000000000000000000000000000000000000000000000a4048a9882540000000000000000000000000000000000000000000000000000fc4ff07a836600000000000000000000000000000000000000000000000000005bfdafc220100000000000000000000000000000000000000000000000000000b697db8000100000000000000000000000000000000000000000000000000000ffffffc22010000000000000000000000000000000000000000000000000000018d121075c890000000000000000000000000000000000000000000000000000fffdafc22010
  | 1, 5 => 0xb697dbbddfff0000000000000000000000000000000000000000000000000000ffffffdaa1320000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000000000255ecd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 6 => 0x2048aa0525c0000000000000000000000000000000000000000000000000000fffff57fffef0000000000000000000000000000000000000000000000000000fc49207f80800000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000fffffffffc9900000000000000000000000000000000000000000000000000000006da800376
  | 1, 7 => 0x5bfdafe77edd0000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000fff9257ffc89000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000fffb757ffdab0000000000000000000000000000000000000000000000000000fffdaffffc99
  | 1, 8 => 0xf7bfdffdffff000000000000000000000000000000000000000000000000000003b00f807c190000000000000000000000000000000000000000000000000000ff6ffec220100000000000000000000000000000000000000000000000000000ffffffdaa1320000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000fc4ff07fdfef00000000000000000000000000000000000000000000000000000000003d83e6000000000000000000000000000000000000000000000000000003b00f807018
  | 1, 9 => 0xfffb757ffdab0000000000000000000000000000000000000000000000000000ef6efec220100000000000000000000000000000000000000000000000000000ffffffffa3f60000000000000000000000000000000000000000000000000000bed7fbbfdfff0000000000000000000000000000000000000000000000000000109101050c810000000000000000000000000000000000000000000000000000f7bfdffdffff00000000000000000000000000000000000000000000000000005bfdafe2725c0000000000000000000000000000000000000000000000000000ffffffe77edd
  | 1, 10 => 0x5bffffe77fff0000000000000000000000000000000000000000000000000000fffdaffffedd0000000000000000000000000000000000000000000000000000ffffffdaa13200000000000000000000000000000000000000000000000000000002500001220000000000000000000000000000000000000000000000000000fffb757ffdab0000000000000000000000000000000000000000000000000000fffffffffc990000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000018d121070c81
  | 1, 11 => 0xfffffffaf37e0000000000000000000000000000000000000000000000000000fc4ff07f83e6000000000000000000000000000000000000000000000000000049682442200000000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000b691013ddfef0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000048a800254
  | 1, 12 => 0xb697dbbddfff0000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000e72edef8f37e000000000000000000000000000000000000000000000000000059f925472c810000000000000000000000000000000000000000000000000000fcdff17f8fe700000000000000000000000000000000000000000000000000000006da8003760000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000a40250000000
  | 1, 13 => 0x6da8003760000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000ffffffe77edd0000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000ffffffe77c990000000000000000000000000000000000000000000000000000ffffffffa3f600000000000000000000000000000000000000000000000000000006da800376
  | 1, 14 => 0xffffffc2201000000000000000000000000000000000000000000000000000004968244220000000000000000000000000000000000000000000000000000000b697dbbddc9900000000000000000000000000000000000000000000000000005bfdafffffff0000000000000000000000000000000000000000000000000000a4000018800000000000000000000000000000000000000000000000000000000006da80025400000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 15 => 0xfffffffaa37600000000000000000000000000000000000000000000000000005bfdafe77edd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcdff17f8fe70000000000000000000000000000000000000000000000000000184120070080000000000000000000000000000000000000000000000000000018d7fb870ff70000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000e72edef8a376
  | 2, 0 => 0xa4025018812200000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000ffffffc2237600000000000000000000000000000000000000000000000000000006da8000100000000000000000000000000000000000000000000000000000fffdafe77edd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000e72edef8ff7f
  | 2, 1 => 0xff6ffefaf37e0000000000000000000000000000000000000000000000000000e72edef8f37e00000000000000000000000000000000000000000000000000000000003ddfef000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000ed6a745aa12200000000000000000000000000000000000000000000000000000006da8003760000000000000000000000000000000000000000000000000000fffdaffffedd0000000000000000000000000000000000000000000000000000e72edef8f37e
  | 2, 2 => 0x18d121070c8100000000000000000000000000000000000000000000000000005bffffc220100000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000496efec220100000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000ffffffe77edd0000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000000000005c09
  | 2, 3 => 0xfd6ff47fa3e60000000000000000000000000000000000000000000000000000a40250188122000000000000000000000000000000000000000000000000000008402002000000000000000000000000000000000000000000000000000000005bf925677c8900000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000f7bfdffdffff00000000000000000000000000000000000000000000000000005bf9257ffc890000000000000000000000000000000000000000000000000000b697dbbddfff
  | 2, 4 => 0xfffdaffffedd00000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000000000005c09000000000000000000000000000000000000000000000000000000000a8000100000000000000000000000000000000000000000000000000000bc47f03f83e60000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000fffdaffffedd00000000000000000000000000000000000000000000000000000006da800376
  | 2, 5 => 0xe72edef8f37e0000000000000000000000000000000000000000000000000000ffffffe77c990000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000fffdaffffedd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffc72c910000000000000000000000000000000000000000000000000000fff9257ffc89
  | 2, 6 => 0xe72edef8f37e0000000000000000000000000000000000000000000000000000fc4ffaff83f600000000000000000000000000000000000000000000000000000006d00003660000000000000000000000000000000000000000000000000000000000050c810000000000000000000000000000000000000000000000000000b407d03ddfef00000000000000000000000000000000000000000000000000004968244220000000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000ffffffc22010
  | 2, 7 => 0x5bfdafe77edd0000000000000000000000000000000000000000000000000000fc4ff07f83e600000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000fc4ff07f83e600000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 8 => 0xb697dbbddfff00000000000000000000000000000000000000000000000000000006da80037600000000000000000000000000000000000000000000000000004968244220000000000000000000000000000000000000000000000000000000ffffffc22c110000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005bfdafe77fff0000000000000000000000000000000000000000000000000000ffffffdaa010
  | 2, 9 => 0xe72c8ef8f25c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000fff9257ffdab0000000000000000000000000000000000000000000000000000fff9257ffc8900000000000000000000000000000000000000000000000000004968244220000000000000000000000000000000000000000000000000000000fc4ff07f83e60000000000000000000000000000000000000000000000000000fffffffffc99
  | 2, 10 => 0xffffffc22010000000000000000000000000000000000000000000000000000003b00f807c1900000000000000000000000000000000000000000000000000000000000003660000000000000000000000000000000000000000000000000000a40250188122000000000000000000000000000000000000000000000000000018d121070c8100000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000009001000c01
  | 2, 11 => 0x3ddecd0000000000000000000000000000000000000000000000000000bcd3711f8da30000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000e72edefdffff000000000000000000000000000000000000000000000000000000000038d36e0000000000000000000000000000000000000000000000000000fff9257ffc8900000000000000000000000000000000000000000000000000000006da8003760000000000000000000000000000000000000000000000000000ffffffc22132
  | 2, 12 => 0xfd6ff47fa3e600000000000000000000000000000000000000000000000000004848204200000000000000000000000000000000000000000000000000000000b697dba55edd0000000000000000000000000000000000000000000000000000ffffffc223760000000000000000000000000000000000000000000000000000fc4ff07f83e6000000000000000000000000000000000000000000000000000003b00f807c190000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000000000003ddfef
  | 2, 13 => 0x5bfdafe722d400000000000000000000000000000000000000000000000000005bfda5677ecd00000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000000000001881220000000000000000000000000000000000000000000000000000b6958bbddedd0000000000000000000000000000000000000000000000000000fff9257fffef00000000000000000000000000000000000000000000000000000000003ddc89
  | 2, 14 => 0xe72edef8f37e00000000000000000000000000000000000000000000000000000006da80037600000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000a402501881220000000000000000000000000000000000000000000000000000ffffffdaa1320000000000000000000000000000000000000000000000000000fff9257ffc89
  | 2, 15 => 0xff6ffeffa3f60000000000000000000000000000000000000000000000000000ffffffc22010000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000ffffffc220100000000000000000000000000000000000000000000000000000ffffffe77edd0000000000000000000000000000000000000000000000000000f7bfdffdffff0000000000000000000000000000000000000000000000000000a40250188122
  | 3, 0 => 0xfff9257ffc890000000000000000000000000000000000000000000000000000b697dbbddfff000000000000000000000000000000000000000000000000000003b00f807c190000000000000000000000000000000000000000000000000000fff9257ffc89000000000000000000000000000000000000000000000000000003b00f807c1900000000000000000000000000000000000000000000000000005bffffe77fff0000000000000000000000000000000000000000000000000000fffffffffc990000000000000000000000000000000000000000000000000000fffb757ffdab
  | 3, 1 => 0x4968244220000000000000000000000000000000000000000000000000000000fffdaffffedd0000000000000000000000000000000000000000000000000000fffb757ffc890000000000000000000000000000000000000000000000000000fffffffffc990000000000000000000000000000000000000000000000000000fff9257ffc890000000000000000000000000000000000000000000000000000ff6ffec220100000000000000000000000000000000000000000000000000000fff9257ffc8900000000000000000000000000000000000000000000000000005bfdafe77edd
  | 3, 2 => 0xffffffc220100000000000000000000000000000000000000000000000000000fffffffaf37e0000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000f7bfdffdffff0000000000000000000000000000000000000000000000000000fff9257ffc8900000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000b697dbbddfff
  | 3, 3 => 0x3b00f807c190000000000000000000000000000000000000000000000000000ef6efefaf37e00000000000000000000000000000000000000000000000000004128044020000000000000000000000000000000000000000000000000000000fc4ff07f8fe700000000000000000000000000000000000000000000000000004968247fffef000000000000000000000000000000000000000000000000000018d12107008000000000000000000000000000000000000000000000000000000120040020000000000000000000000000000000000000000000000000000000fff9257ffc89
  | 3, 4 => 0x3ddfef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef6efefaf37e0000000000000000000000000000000000000000000000000000496efec223760000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000b697dbbddfff00000000000000000000000000000000000000000000000000000006da800376
  | 3, 5 => 0xffffffffffff0000000000000000000000000000000000000000000000000000e72edef8f37e0000000000000000000000000000000000000000000000000000496824422000000000000000000000000000000000000000000000000000000018d121070c810000000000000000000000000000000000000000000000000000fffffffaf0180000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000000000000003660000000000000000000000000000000000000000000000000000ffffffc22010
  | 3, 6 => 0xffffffc22010000000000000000000000000000000000000000000000000000049682442200000000000000000000000000000000000000000000000000000000000003ddfef00000000000000000000000000000000000000000000000000000000003dd3ee0000000000000000000000000000000000000000000000000000ffffffc2201000000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000b697dbbddfff0000000000000000000000000000000000000000000000000000e72edef8f37e
  | 3, 7 => 0xffffffc72c91000000000000000000000000000000000000000000000000000018d1210200000000000000000000000000000000000000000000000000000000ec4ef07a836600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7b9057dfc8900000000000000000000000000000000000000000000000000005bfdafe77edd0000000000000000000000000000000000000000000000000000000000000000
  | 3, 8 => 0xb697dbb8d37e0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b697d13ddfef0000000000000000000000000000000000000000000000000000fffff57fffef0000000000000000000000000000000000000000000000000000ffffffe77edd000000000000000000000000000000000000000000000000000018d121070c8100000000000000000000000000000000000000000000000000000000003ddfef0000000000000000000000000000000000000000000000000000a40250188000
  | 3, 9 => 0x3b00f8020100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffff57fa3e60000000000000000000000000000000000000000000000000000e60edaf8d37e0000000000000000000000000000000000000000000000000000ff6ffefff3fe0000000000000000000000000000000000000000000000000000fff9257fa0800000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000002900b805c19
  | 3, 10 => 0xfedffbff83f60000000000000000000000000000000000000000000000000000e728044020000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffda57ffecd0000000000000000000000000000000000000000000000000000b607dabdd3fe0000000000000000000000000000000000000000000000000000fffffffaf0180000000000000000000000000000000000000000000000000000fedffbffdfff0000000000000000000000000000000000000000000000000000fedff17fdfef
  | 3, 11 => 0xfffff54220000000000000000000000000000000000000000000000000000000ff6ff47ff3ee0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff9257af008000000000000000000000000000000000000000000000000000003b005007c090000000000000000000000000000000000000000000000000000e72ed478f36e0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffe2725c
  | 3, 12 => 0xfffff57fffef0000000000000000000000000000000000000000000000000000e72edee0725c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffedd0000000000000000000000000000000000000000000000000000f7bfdff8f37e000000000000000000000000000000000000000000000000000003200e8070180000000000000000000000000000000000000000000000000000fedffbffdfff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 13 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffe722d40000000000000000000000000000000000000000000000000000fffff57ffc890000000000000000000000000000000000000000000000000000f69fdbfddfff0000000000000000000000000000000000000000000000000000fffffffff3fe0000000000000000000000000000000000000000000000000000f7bfdfc020100000000000000000000000000000000000000000000000000000f72fdefdf3fe0000000000000000000000000000000000000000000000000000ff69247ff088
  | 3, 14 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b691010000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fedffbc20010
  | 3, 15 => 0xfed9217fdc890000000000000000000000000000000000000000000000000000ff6ffefff3fe0000000000000000000000000000000000000000000000000000fe4ffaffd3fe0000000000000000000000000000000000000000000000000000ffffffffa0900000000000000000000000000000000000000000000000000000a606da8000100000000000000000000000000000000000000000000000000000e72edef8f0180000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fedffbffdfff
  | 4, 0 => 0xa6000038d0080000000000000000000000000000000000000000000000000000ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 514 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 514 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 514 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 514 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 70
  | 7 => 63
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe6c2841ce64ec45bd961f15ed07e79037cac07e346663e1536a9369421abaae01504d43405c20389
  | 6, 0 => 0xea3b5d21e95e0499e4e004dedb2c04c2cdef7705c6fa342cc686746bc5627f99c2c2898fbebd2cbbba839583ba39020eb53b688ab2454cc9b194ccd3b0b62913b0167aacafa67aadae651889ad81abe0aa939139a4c46b8c9dccd3d09d1ecbc3958dbf9b90fb28698bc0dc3188b703e686149746852326687a2269da70259ab46fcecbca6c5e9d666b7905a669904ec95ec6a52c5a75721d5a2cc3f458d7e6844f852c6d48bfad1f419260b7417c5d423f8b2cfe3ebf5c103c3366fc37ee6b113628707530b17a1b2c05dd8b228dce7420c3fe2c2039fdd71fe205301d7550671d3ed48e1ca505a11bdc203c1411bdaa13b13c8e1274662d126c23b30d868744
  | 6, 1 => 0xfd76da79f7b797d3f61649e1f3c7c120f07657baea72c138
  | 7, 0 => 0xff33d146fee73185fcd4c3e5f303c3f4efb5a3deeeca28f2ec01c0ebebf3dd49e010dfbade7c5035dccedae9dc5b1b28dc06615adb7c6105d982c8fbd916e5cfd7fdd228ca94fea2c708d5a6c68acfd0c4cca2acc0a94172bb5f66ffb95ca379b8b93da7b37b151bb158ad0fb14a7c74b0bd8805af0a244eaa7319c3a42a80b8a3dc3944a022680c9de491ff966e67f091869cbe8302b3d679ff8fe96c96dad26bf88c4168c0f37f6608c41362df652162125aeb5eec2d24538ed0be5310cae851529dc44def43ed4d2f3c8a47e5621733513a60250869ae24c4815c24bad1af23bebf21212bd5321ed9435117a485a00f88aeee0402104d0346c6ec
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100000000010810000000001081000000000108100000000010810000000001081000000000108100000000010810000000001081000000000108100
  | 6, 0 => 0x10810000000001081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6, 1 => 0x10810000000000000000000000000000000000000000000000000000000000000000000
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 249 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 249 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1098 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1088 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1098 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528)))))) (range_split (range_split (range_split (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656))) (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))))) (range_split (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088)))))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 768 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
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

def target (x : Fin 6 → Bool) : Bool := (16908976460315279360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77207__k10_aux

theorem PEqualNP.Outside.V_meta_77207__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908976460315279360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908976460315279360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77207__k10_aux.upper, PEqualNP.Outside.V_meta_77207__k10_aux.lower⟩
