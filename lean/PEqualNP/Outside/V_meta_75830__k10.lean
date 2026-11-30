import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75830__k10_aux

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
def goal_31 : Nat := 0xc8808800c8808800c8808800c8808800c8808800c8808800c8808800c8808800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a8a8a880800000a8a8a8a880800000a8a8a8a880800000a8a8a8a880800000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a8a8c8808800e8a8a8a8c8808800e8a8a8a8c8808800e8a8a8a8c8808800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (7, 15), (7, 23), (9, 11), (10, 11), (13, 15), (14, 15), (14, 30), (19, 23), (19, 27), (21, 23), (22, 23), (22, 30), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31)]
def r1sG : List Nat := [3, 7, 7, 9, 10, 13, 14, 14, 19, 19, 21, 22, 22, 25, 26, 26, 28, 29]
def r2sG : List Nat := [11, 15, 23, 11, 11, 15, 15, 30, 23, 27, 23, 23, 30, 27, 27, 30, 30, 31]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [15423598630667]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36dd1a13
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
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
  | 0, 0 => 0x3ff000000000000000000000000000000000000000000000000000000000000031ce6000000000000000000000000000000000000000000000000000000000003e0f80000000000000000000000000000000000000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000000dbd7000000000000000000000000000000000000000000000000000000000002272f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff840000000000000000000000000000000000000000000000000000000000039de6000000000000000000000000000000000000000000000000000000000003f2fb0000000000000000000000000000000000000000000000000000000000039d84000000000000000000000000000000000000000000000000000000000003ffff0000000000000000000000000000000000000000000000000000000000026f7f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 35), (5, 37), (7, 23), (7, 39), (19, 23), (19, 51), (21, 23), (21, 53), (22, 23), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [3, 5, 7, 7, 19, 19, 21, 21, 22, 33, 33, 34, 36, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [35, 37, 23, 39, 23, 51, 23, 53, 23, 35, 37, 35, 37, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [53958027978019, 53906454815525]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000631ce000000000000000000000000000000000000000000000000000000000005293d000000000000000000000000000000000000000000000000000000000000c6ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7feab000000000000000000000000000000000000000000000000000000000007c1f4000000000000000000000000000000000000000000000000000000000006b5de0000000000000000000000000000000000000000000000000000000000056b7d000000000000000000000000000000000000000000000000000000000007ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (5, 37), (7, 15), (7, 23), (7, 39), (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (14, 30), (19, 23), (19, 27), (19, 51), (21, 23), (21, 53), (22, 23), (22, 30), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 14, 19, 19, 19, 21, 21, 22, 22, 25, 26, 26, 28, 29, 29, 33, 33, 34, 36, 38, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 35, 37, 15, 23, 39, 11, 11, 15, 45, 15, 30, 23, 27, 51, 23, 53, 23, 30, 27, 27, 30, 30, 31, 61, 35, 37, 35, 37, 39, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [7895057831691, 62797037118245, 53906624023331, 64017496155403, 59571315346206, 7929283349271, 45110531528483, 21016233714455, 59499190560023, 15518727548171, 62870706326309, 3479831451403, 15424137605899, 53906454815525, 64003922922270, 21136021595427, 21140736976139, 7928998136599, 59499140680471, 7929283355415, 63897187191582, 50775592346917]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 31
  | 5 => 263
  | 6 => 1294
  | 7 => 811
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec062a32d4244c4b5ad0b7c2
  | 4, 0 => 0xf712dcceefb003d6e31a256ee275f2bcdfededf7dab964e1d0b70a01cf770106c3524cf9bf9fd3bbbe58c8b4b8e3566cb738593db51fe521aec44a279781142a8d2d0d707f9f36436bc811286a758a5161bd14a44af7fadc44b555c83dbdaa643ca5e1823c6f29cf33bbe499209435b813d978e712a54811083cc182
  | 5, 0 => 0x4223d99b4072612240472c733f2fe16e3d9e13f03cf59fa738a7f7683817459f37b9bc98377c4b01355d1cd434e2ca323420ed10334e2ff733454b9f333a74762f67949d2ea665702d0b40032c79a9c22c70e5132c695f242c3140fb2bf88d5b2b22647e2a9f7c67299c872c282ce40227161fbe24db315124d0d24d23346ccd222d83832187b16c202215df2017003a1dc739761d7cc4e61a077bf218bfb067182099ff1742fb2017307d4415f074491444a237119d61a510bf3ec30f4770670d37fe9c0d213aee0ca3b5de09422dad0938533f0841c75707d74ce50784ed8806f3c1a406b491d9061946fe04bed5920184d650009937100097dd91008aa07b
  | 5, 1 => 0x871d2eb886344ed98348a17082ec5e848144f5ff807a6a3a7e0089aa7ddfc3857da07eb27d06b4c27a3557dc78f95c1f774f763876e3ba7675bc3e977370e0ec733208e772dfd70c702dbfb96fc6795d6deb724c6c3d2dd76c0e9d8f6bef7e7c6b006ef06a0153b269f3ba0c6852b4946663bc5865efa627645e406462b343356239ca005f78298c5e9adde95e8c8e4c5e83e5565e78c5045def06025d887c1d5d432f5f5d2f54be59df37c5585c3957579f2c3d5697595556326c73541f25c853d6988f52e8d1c950704f534fd96ef24e2bcf774d0bc2944bfd67074bb8e6144a92863f49a42f2b48f85b59486f832e471a3cdb4620119a457a8313423dba2c
  | 5, 2 => 0xccf85c3acc4c8453cc0f1fb0cba49ca0ca9a965ac8373744c77a450ec4f4d7a6c158c543c06dd164bf1f6ed0bb54bfbdbb4d91eabb421882bb4019aaba346190b64d672db434601db31d01a0b2553ffcaff35041ad3a2999aca48674ac95ce3eac882e07ac3d226eabbb1bf1ab23472da5eb93eca4bde303a2ff1743a28dc6c6a28289dba271a7bba1579e349f42ad6e9e4dc3ec9e47a52b9d7784d69d4539db9cc89ad59c9961f49c0c59cc9bf5d59b9afd2a619ac9f35e99bd0b2a98f6af1c975db56c958216549541b547945f5b489391052292dd43da923a5f4092089c549205f71b9098f8c38fa0f31c8f4176b68bfd171f8b68d7ef89eadd60881d8a71
  | 5, 3 => 0xfb963bbbfa7b49cdfa5a2ba8fa4f547ffa210620f8211cf9f737eee1f71c1030f712dccef701805bf62ddf58f0474d07f0303fc0eff5b543eebfc518ee13ed31ed3afeafeb099745eafec01cea822116ea52e835ea41a053e938945ce8cf9ae2e868a5dce820cb7ae7ea13c7e7e333b3e6bc4084e66a6e00e5fc05cee5c6177de594a9b6e580ee35e5623218e4d618a7e498c4b8e449d097e2fb3b88e2c6bae6e22d262ae14a8b63e0a520e0e00b8f5ae00b81fadff948f9de56981fde1b18c2dd1a5b1cdc48f09ddbea7146dbb39223d8a19c4cd7c182b5d644f8c9d449a65fd2b7ea94d2b7c76bd22a0552d214e2d1d1cd601dd11be032cde10426cd6394ee
  | 5, 4 => 0xfff6dc04ff63cf7eff383f48fe10597bfde19966fdd5a56ffb995864
  | 6, 0 => 0xae213d90acc6a910a5a9dcf0a4b7ec00a3edfed0a2388ec0a0d2c480a0aa76c0a07784409ea47b109d78ff109c4cc42097f4255095022a30933dd3c09296fa108eb11d108c0717608aa3eb608a714d3088b9c3708497536082a1dbb08161621076a3e3a073fa10a071ebcc6070b6e2706b6b9590630c5f6061ec7a905ff18740573298d0567fa510524aa2c04ad5dac0462e13504547ac40446c5820434951c03fe10b503f54c9103e8417903ca4ac603a9e6a0034974aa033ace8702d338cd028cdee1027b432e022760e60207ae47016a112501215bac0104b42a0104833000be393e00968b5f0084b00c00477616001492510012918d0010041b00073d34
  | 6, 1 => 0x17e5a7ad17941e37178f9dc81783d36c178028051766aa84175f8857172911e4170d28fa170095b5167b58e8165c837a163ccd4b15bbc2d2156ea404153cb61614f39302149a449b146dd678146a442614498cb913e889c513a7d65e1345e0f4133fdf231326ef1112f7fa83123d848e1223cd301182c6e9110c69a710fafe6d10ee966510d6ef0210bf3ec310baa588108dfb00107616da106d9edf1042be7e0feca8e60fd3d8060fd272470f886e6d0f39231c0f0a2ca10ed48efb0eccb7400ea563de0e615dc80e171c230dc576640da2053a0d5091710d24e0640d1f77070d1797570d15d59f0d0994b80ce919930c991db30c8310380c76b2fc0c39e7af
  | 6, 2 => 0x22b577c8223769d321f40ce021f0559321e3007621d6d258217ea90521447dac213777172137288f212acd6b21259d17210a657020e5fe2620de48f320d3d93220d35b4c20476526203f2ac8203a263f2014b8841fbf3ceb1faf4e611f97a2cb1f8d306c1f8294af1f6aeaa51eebcae41ed2190f1ecfabd91ea7e76f1e5ac1041df565bf1de8e6291d62fcac1d5946d41d491a0a1d21fe5f1ceeaed11cb356241c7283ac1ba8fd461b8989a61b62550a1af080381ae554351adda0ab1a7cfebb1a3d0b5f19f7a8a219ecd0ff19df7be219b9c86819b01e5c1996d3a0196a0dfb1932068f1916f75f18e2799218a1f77718917f9418667dc9185e1bcc185ae160
  | 6, 3 => 0x327f6bf232008a2931be31623176bc31315af5bb314fc4ae3140e9f6313394d930d6f4ba309887f3303692892fedf4002f4894ad2f364e4c2f1b57852f16dd022ee8372e2ee5b6912ea6c05d2e4f62622e3934a52e346ced2d82ca302d7eac952d6ecb4f2d581e152d4f74e82d47d4242cfd4cb22c9221e72c1701f52c03ea872baf016a2b8ad2742ad82ba32ab0804b2a8549b02a41149b2a410c0329eb82ef29c9f84529b5cb3829b30458298caa2529676491288e388827e213f727bf8f03274dbfde26f8336326f7b5b526512a18264570c02640d43826288e0a2608ac4426057a5825c76fe9254ee82f2547373224ec15a823a8da94232e87f2232a0c21
  | 6, 4 => 0x3f313b653e8ca9a13e87b5f23e74ebec3e68c0d13e51fe3b3e12c7723e0bcbab3d7b1e3a3d50f2843d3209773d1d8bad3cc117773cafee803c904c443c153f903bf920853bcc4b8e3bc2caa43bb597783b97b0ca3b7296e23b3a508c3ae2a9193abe3cd43aaa9ff03a728eb63a38fc6b39df606639a6d15b396e01d0396b594f395f96ae394fcac63948520438d4e1af3899aedb38650d423855e7e5384e102a382e099f380ca03537a5ab2f36d993083672ba243663445d3605c5e835ab71283582312935389f9735031cd034d6594234bd92e334b9efcf34636cc3344e166f340c055d33ccd7aa3395cf303385f826338232ca32c3ca6c32998b1f329818b0
  | 6, 5 => 0x4b3060ba4b225d2b4ad4adef4ac32b454aa0170c4a993d914a974fec4a70c6a14a4557164a0ed13749bb56c149a5c57f499b5245494735504926b51048ef7a5e48b02b11481c977a47b0d43a47a969a6479f38da479899714770bf934762397847610a6f4741da7547305cc346f8474e46706d7045eb319d45d63c9845c4616d4567b55844e3171544d2c58c44719914446a56444421a80f43cfd02243bcb8cd43b78a8843a5743a4387e7f6433fa33f4323f83b4307d93042ed00d242d567a842a9adf8424b4367421efd334215e9814197cdb141814761417ae7e740fb2d0a40d19f57407b06a440726122405380cd401912e63fda45403fd129013fa021c5
  | 6, 6 => 0x5a85e4375a1ac1b159cc583a592a4abf58ebe6a858bcfd23589b9a1a57856266577a36c0576d2bdd5745e0fb573605e956c1f2db56b21c845697767c56882d2e5630c6f7562b742b559b0952557f5c91557784d6553bc600552363f254aaacd3541f25c853b9ba0953b79f145336b8fd532b85a653206485528ae116527c935651c8734e518ce16f5166de9851667de45137dda550fcb6f250a15f1c508587c0506d52fe5052d77b5051ca7b4fd63c634f8a3cb44f5a6fd74f33e1574f21bd644ed591294ecd1a174e90018f4e8809704e7421054e6a9c174e4076434e2f66ed4d0203e74ce69ba94cad02654c3ac3c24c3100eb4c11abda4b7565ca4b333469
  | 6, 7 => 0x654da4786539ae4664ef0a7e648f1a2b6452eb0d641272976410c467632c349262d8cb5d62b51302629abba0628d2c4662874d60628562b16261cfa962563a996239ca0061c4a06261b265a161add0f6617feb5d6142b9b06130f73c60c081b760956ca7605add07604d29c5602bb2d3602b50d26014a9d05ff88ac55fae7b465f71edf25f3c4a0f5f16df6a5eab043a5e8475ba5e839c2d5e78c5045e71f8f65e656a0e5ddfd9db5dd029f45dc250ec5da62f275d9e8de65d915def5d3edab75d091eae5d03b9ec5cfc81f05cf2b5ff5c8e153c5c37300c5bef18b95bbe9a465bbb23a85b7342755b4dc5895b3a8c005b33f1f35b0f4bc15b0a17b25ad8fd48
  | 6, 8 => 0x758c4baf75300ff774e4160d74b13bf674391d8f7370e0ec7370aa5872d87a3471fe05ed71c71b6c715da114715349d8713c6a9e70dba58270ba280f7086eda0706fc19e701c3985701142477011161a6fa51e8b6f2dc9df6ef5db166ea26eb16e7d846d6e13b8366df384186dbf36646d5d4dc16d51290c6d40830a6d2627416cef22496cd3af3b6cd020406ca551256c1448fb6be8bb5c6b6871146b0bb80b6a62c5fb6a2c09ed6a20aca96a1eb4d069627b626921b280689eda76684ea6b86821124f6817ae0e67e474c967d35725676ecbc2675d9f52670627f366e4cb6d66cfa9b566c490a2667b89e26624a083661766a56602b0e765eefe6965baa7e5
  | 6, 9 => 0x8095c4a280861d00807da9b38038e4a07fefa5537fc490577fa1e4517f9e142e7f7faf457f6ccde87f5d02fb7ef23c477eed42a27ee2a92a7e6c2e5c7e6b005c7dd684707d9fe4397d9e80da7d73adbe7d05f6f57cc86c177ca1bd6f7c8d51b07c5a51ca7c355bb07c08e8a37bdfce387bb3936c7badea667b901b097b64dd5e7b3592ae7acc2fde7a98c0657a32935a7a1a3cad79a8eca5798d050b798ab2f4797ec6d17976ef16796125a878b54dc17891b1e4787346327854385f784a37a47840547578369b207814c6db77c76e4b779a8f9a776f51797768eef47736eea3772d50a87702de8176e41f8576b2bbb0764d3db5761580527603a2dd75d13e92
  | 6, 10 => 0x8b34a47b8b047cde8afd75c28ae435ad8a7a9db88a58178c8a519ddb8a4f9bed8a41daa18a26d99689f2d53c89e954c889cec5d1899602ba8990c85b8912300888fcfe5588f21cc988e8713588d6051288d133a788b1ba0b888a45368880453c880cdd5b87f329e787db0ef487c3da9587655b3e87475200872e7c1b868e67f0867ddada862eae4f8613cc8c85a4a126857ae7078577d88584fccbd1849fcae68492bb1f8490d64484689b4d83e4fe5d83db047683ae4b3c8341e6cc8337ad278330f52a8308306482f9f12e82e41c91827719248268127e823e560d82290e9781f06d1281d44e07819b4b088182b75981414c058103242c80f382ad80a23af1
  | 6, 11 => 0x998f80269962450c992c9f8b98e3b7e998b5e8a798773400985512b097951120976f95b197680ef19743be4a96dea6ab96bc370a95fdac1d95826379957f42b29570bdb9956a5a7b955d055e9522500394fb60b694ba7f1f946f1f6a9460030e93e16aa793910522934f2dc4934c359893475f6a933784ad9311a7b39309a0c392f9ae4292b50c7c923784189223dc85920a199591d7069f9180cfe5915e5498914101759129b3919124e26a90dd1c1090584bd49051029f903715b29020e8b38f8431c68f648a5d8f1475508f037d7a8eeea8918eaf4c9f8e348ce58e26e5f78e14f3748d36984c8ce6acb38cdb19438c0b847c8b866bf28b6e36028b4eeeb3
  | 6, 12 => 0xa6c7661ca6bf7766a6b8a354a677fb8ba6768364a5da4240a570f6d1a54674b0a51173f3a505814da4bc745ba4a14780a41a194fa406231da3f6d802a3bbbadca3a8571aa3a74f86a37f1985a35a4b36a2dee76ea2dcea33a2b12677a296fa28a28dc6c6a27c6a53a2753f31a26b989ca22d274ca1de28c2a1745b98a1087aab9fce969f9fad54a69f67cab99f6427a59f2064d99f18498f9efdaaf79ef536919eca4b0d9ea8900c9ea165819e4ba7fd9e3f0e019e31fd9a9e2dbe589c72a3fe9c029e899bc6cc179b726d579b5bb1f19b5a8a139b52b2589b5181319b27740c9af256799ae36f199adb35989aafff8f9aa6da719a4e0a2599cb321b99926f04
  | 6, 13 => 0xb25b0c10b23f27e3b22f7bd1b2295fe2b2003480b070d416b05441e1b03b1c5fafedb434afecda51afbb1ae4af7e4e4baf675737af5aa227af58ea2faf3e8a8faef145b2aee36e06aecae8e0aeb52edfaeb1faadae7d00e3ae7a07f8ae4f062dae3841bcae129a99ade4d713ade211dcadd5ff5eadce3011adc8f520ad40cc1bad2c0b55ad119a48ad00a6ffacffc048ac9e215dac637b96ac1b6bd3ac142108ac12c789ac058a73abc33861ab71c5fcab42051eab253e7aab16eba0aaf860f8aadedeb1aab60831aaab1e76aaa346bbaa9b5389aa4ba25ea99125dda940276aa8fc3611a8cc5a0fa89a1b07a8255610a76b4f4da714d76aa6e386d1a6dd46a1
  | 6, 14 => 0xbf61e8f5bef5f0dfbdca9c5bbd9c56e8bd575833bd462f5abd15572dbcf80b4bbcecec10bcaf6157bc8b9d4cbc4585d5bc43d74abc2cc1e6bc11166ebb969c62bb9554cdbb2c83cfbadaa50dbac25a5fb9ce2fa6b9aeb3f6b9a1b450b9859354b9720104b8459233b80a3c48b7ebde0ab792a617b77f8cc1b75e26bbb749d50ab6c99751b6c6722fb6c22164b6bbe3b0b6b24ed4b63bc650b6187b80b5ed3c51b5a0c1abb5a0a8acb58fee69b58cdd66b574c2ceb573cf5eb533f09fb4f26a23b4c0b2cfb4be85ccb44ffd55b40eed2eb40a363cb4081b57b3fbf387b3ed3d8fb3b8f888b36aadb2b356b780b34b2de9b312af53b2a179deb2a00218b28e9da0
  | 6, 15 => 0xc955416bc949a14ac92eff1fc8f7aedec8bf4a13c89d7b8fc89b3aa8c8897092c87d69bec85246a6c82744dbc803b5f7c802f5cdc7e9128dc7d9c888c7516275c74f6e12c74cba13c7468b4cc72b1105c6efaa1ec6d23c35c6b0bde5c6aebb1ec65e5153c5ee501dc58c5ab3c576664ec55adcc7c4fd7d28c4f943eac4f074e4c4c73bebc4bc64c2c4af04e0c48fce6ec484c5f5c463bb14c45a118bc430c904c406c3f6c3a85e1ec39b83f7c34c616fc3409628c3248b03c2d474bfc2ade63fc2a53d12c29d9c4ec23ae89fc1fd94bec19cda02c1960affc1438dfbc131fbacc12a8239c0dd4001c0c5fa01c0c020cbc0aefa8cc060a091c0507b35bfb9dd08
  | 6, 16 => 0xd6d828a2d6c8ee69d69d4e76d69b579cd67e68c5d61a665fd5e9551cd59bfc3bd51552b6d507fe44d4fbf187d4d98ad4d4ab712ad4703e56d43a869fd436cf52d3ca8f6fd39be04fd38af76bd2b65212d27d8efbd23889ebd222218ed21b972fd214e2d1d1835524d1793065d1256833d11892ced094225ed04bbc45d03db7cad02ede41d0122555d000bef7cfa9f353cf933ecbcf7ef188cf6ae6fbcf352890cf171212cefa0b6acef233afce978d00ce6a62a9ce4f4ae3cdb5173bcd9670cccd56adafcd029b64cd0101bccccc8a9ecc5529d5cc43ba15cc377310cc334abecbf6981bcb7a0fdfcb4b1321cb079048cad7f953cad5cd5cca2c216cca011952
  | 6, 17 => 0xe608e051e5c6177de59a4bdce542f83be4c1186ee4ae5858e43c008fe3e26edde3d77857e3963e6de38763b5e34e74c9e3168b9fe2e68f6fe274cbf1e219894fe1d78511e1c1513be1989ce6e17ef874e164f719e1559b8fe142fc6ee0e97a9be0cb2df4e0b0c46fe0a41ba4e05f7a46e00e982bdf9bd708df8e4de3defa87b6de7de989ddecd9b0dd8b140bdd580b4fdd4101c9dd0b82d8dcf7b9f8dccc86d3dc5faaf1dc51961fdc240b61da383ba1da3781fdda288db6da14db38d9b480aad997ff92d96a2915d951adb5d9245039d8bdf00cd854acfdd83420ded80fde76d8093b49d8078597d7ebcf0bd7bf8d9ad7a2db09d78489b0d74eaf49d7328f67
  | 6, 18 => 0xf2ab5983f2962ebaf26433dbf1dfc445f1d74cd0f1c56054f12bd3c4f0ffaaaef0d41a31f0939f61f02ec572f0089112efa703a7ef959e75ef6fa907ef3bc699ef12d323ef0b3300eeb6c0aeee5322d1edf3b601edb8a424ed9ec393ed8ac93fed3d6e13ed2e695fed14e65eecdb2a90ec9aa4e8ec5c173bec579746ec55cda9ec41d777ec3118e7ec2d5726ec047f79ebf6128debf5ef64ebed4b1aebd12c0feb9e1ad9eb8ecbc3eb813c55eb72acb8eb32daeeeb1a9bc8eaaacb66ea9e13d3ea70387aea5dbf5eea4ab080ea012874e9e1f97be9c4d5cfe9bd95f2e9827d08e9200cc7e918fde8e8d6a521e83e85a5e8197b1de7fc7670e7d82b47e74d65a6
  | 6, 19 => 0xfd93ab53fd774b2efd545cb4fd4fe7fafd484f2dfd380cd7fd03f230fca6220bfc9e8bcffc5ecb6afc35ce8ffc02cecffbf1c7fdfbeb394bfba0428cfb964055fb7bd62efb6d2ecffb5458eafad792e2fad3ffe0facffe47facfb439fa99b34efa9321d7f9f5fb7ff9eddb67f9e348d9f9d4a4e0f9a6b96ff9668c91f93770f2f9156a32f914bcf6f8fa5e1ef8d3116bf8cfc7b4f80adb2cf7e6dd35f794c018f770cfeff760f6a9f6b5bc52f6a701aef65e2a99f6045146f5ece40cf585ad9ef54e52eff528993ff524d273f4fbad49f4938c9ef459523df3ea6d26f3bb4b9ff3ad7a56f3ad4233f378519af36d449cf361f2c7f34bcd0cf3181916f30425ec
  | 6, 20 => 0xff99db15ff7df0b5ff3a2dc7ff2ee50eff0d80a2fe777aaafe6faf54fe63bbc1fe2c1ca4fe165c89fdf4a2a0fdbbdf89fdaefc54fda96cb5
  | 7, 0 => 0x144456111435991e14352eb4141f8fdd140ddc3213ec0a3313b478a213a260fd131d3b5411f546a611c9fc59108cbea210739a89106602d20feca8e60f741bf20edcd7070ed48efb0ecd7e060eccb7400e62c7b30e56808d0de1f81f0db6ae630db3a33c0d4e01930d359d660d31a8270cf973980c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806fed3e006d33f7406c8af810626d891058c8cb80566de440544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a03edab4903a5f4b302fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f00f26ece002f4827
  | 7, 1 => 0x257200952521fe0624f1d90e242a74e0241a19e7235a193a2358f6eb22f2b39022ce1c6622af2a83225227cd2232fccd21f40ce021da3c20216845b420c3fe2c20bd10b42039fdd7201138cd1f97a2cb1eebcae41eb180c41dbf2e791d4bffee1d26fbc01d0c61251c7f660e1c1d526b1c1160c61c02e4e51bd38e271bb0c3a11b9b06e31b96e8611b6588df1ae554351adb28201a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be186b8f5c17c2485d17941e371780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a147387c8
  | 7, 2 => 0x3ba453603b8c25f93aefec363ac6befb3a9cdd1a3a2919be3913ae5c38d4e1af3889bf72386dc6753849566837f14df137c160c6376a4f69375c328c3661bf2535db2393358f846f35895b043578c84e35031cd034d1c21a34bd92e333ac49493387c5c431c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e2308358cd300da5172ffd69612ff00c9c2f1086872ee8372e2ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2c4612372bcffa712b61f5292b5379482ad82ba32ad2a9b42aa9504829b5cb38292e66d928f2496d28f185fd28b52a3028a5bcb42880e0ed2818739c280c081526c74c0626b60929
  | 7, 3 => 0x4c50a0f34c11abda4c1021324c02950f4b5b950a4b550f714b36c4a04b0d465449d837ae49c137dd48be36e948a30f48485c142b47f7376147c0936847b0d43a477294e6470ecdb246f3f1d646e757da46cd9c504621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd02243a4ce57432830454323f83b42ea7fa942d860fb42a809fe42676272417604ab4125de8a40c92568409f8ab4408d4406407b06a44027bccd4004728e400015073ff9d5ab3fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73cc117773cb817103ca49d893c5cd0913c394efb3c153f903bcc4b8e
  | 7, 4 => 0x6014a9d06013f45560124fe06001d5a75fecffb25faaa4325f10dd595ed2ab605e4f53365e4e7aea5db7a25f5d3edab75d017f515cfc81f05bff01595b8b47325b1760205ab5abb15a910ab55a24f22f5a0f56b1595bb8d458bcfd2358871ddb57f3a3ab57c4634856713ef9563a3637561e30b3560409b255fdc57d55eed0d955bf66c7555e780a54bb1162545c920b537f76e65320648552b2351452652dd55264f30151d26b815166de985164663950c1bb7d509f8ca3509cfade508587c050429db55015e3964fddd8694fb0e21d4f85907a4f2308104f1c75a54ef3597f4eb1e7524e14e5134dabcdca4d2885244cd3f7294cae6cf64c8d80f44c8364a3
  | 7, 5 => 0x748bed82742cc55d739f2b397278be2071e3fb2171cfa26f71cce639717e297e7128b497711403f870f1504670bc658b705ab05b7011161a6f7a8d556f36b6b86f014b916ef5db166ee55b736e7107e06e13b8366e0cb12c6d7b8cdc6d5d4dc16cb455396bbf6b7e6afb3f026af4746f6ad542766a75398c69da458569c6068069904ec96986998d69415288690b0d3968f8c50e6874221a686021f667e36ec267d35725679e3ab8679b211f6722ad0067108e5267103ec56689a5d1664a2e4d6640f86d655e0be16525ac4a64bb1a68644d15206448c29f6438425e6430b85d63ff7f4763d8096f62a89ff761b0ce8d6107040460c081b7608a602b603fd012
  | 7, 6 => 0x895dd9a188c8f8608863d05b878389bf872e52158726336286b04c3f868acfaf8682d83b861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777852f6aa28507f4ca84fccbd184d2c17584689b4d84613cd484135e9584013fe783b31a7d83490ab082843189824f20f6824ebd7681f06d1281c952838130b34b8128f3f380cebde180b185228077f719804dee4d7f2d59fd7dd7bdf57dc3c7c37db0481d7c42909f7c3a52057b901b097b7c8fb07ac3e1087a98c0657a6d1da77a5ac63379fc07f6795af53878e4f5a278ba6f2e77cffac577cbd18277b25d08776f5179773a3b4c770282c076abcfae768e6365764d3db575a3370774e4160d
  | 7, 7 => 0x9ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b8d905f9b4c7f429b0e75849b0132a19a7f96a99a6daa2d9a31aaa699d4553f9972845b98fd6fd79839f57d97e4107296f519d9967edfc895feb81b956af0e4956a5a7b955d055e95546bd0952bd6ec9504611494ea215094dbd1b494acc9529492ddb29460030e9437159c941af691935864a69353153f9311a7b392a935379244de839242763791ffdd0791410175911bcb6190dec3a290943691902d5b0c8ff96af68f8b65ae8f0950aa8f0252678ed4acb68e6a85208d8425078cac4f718c29f8e18c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d89e954c8
  | 7, 8 => 0xb53fb63ab52d978cb4659c05b40748eeb34b2de9b275c1e6b2554b98b19e29acb1838f47b0b62913b0b06ff8b03b1c5fb0316723b0049811af99e6ccaf359018aeec9bcaae3841bcae08364cadf62d26adf473f8ad7136f2acd99b96ac840cc0aba7945fab7128a0aad9bca3aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7a77550a7a6ea9da8a6d91c97a6bea662a64e8b36a6183f77a5ef21d7a5dd0329a54349f0a4234630a3bebdf8a3ac4ce7a37ea8d1a32c9765a304b735a2753f31a258df4ea1f4e361a14d2a6ca10a5eb9a0c6aa12a07a6a93a039bc459ea1cca49e60f45a9deb9d439cee05e0
  | 7, 9 => 0xc972257ac90dcec6c8e27018c8d430ccc8357a45c82a4e78c7abb727c77e7691c6b0bde5c66c1ee5c629c73fc5ee501dc5ca4838c58c5ab3c58557c3c5825014c43bc065c3827a75c3753fb4c3254894c2d474bfc2ade63fc28c98a4c2157f87c18ac36bc182a07dc169a7a0c11b76cfc060a091c02871dec026c9e4c001045bbf75efa6bebd2cbbbebc9721bead66f1be769f18be620e8cbdb86e86bd15572dbc327097bc1d1430bbc6218bbb969c62bab4727aba47a138ba427f45ba2b822dba11faf3b97ac3e0b9653685b9534e08b90cbe98b8db3bf4b7f96484b7aa7e56b7794bf6b749d50ab6c9277eb68d3f41b63bc650b5e0fc76b5c668b8b58fee69
  | 7, 10 => 0xdf47c1a2df1b03fddeae0fc1de53bb01ddb2f137dd88a1d8dd44ebefdcf66048dc851221db2c04c2db27b5cbdae1e332dada05f9dac958abdabcacbbdab6ff36da288db6da067d68d98ea32ed97c8480d8dedc62d80e38fad7ca020fd7c3a15ed77ae2dbd71460e3d6a4388cd6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d205b6aad175aa0ed16613ead11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cf352890cedaf033ce16f6e3cdef810bcdef7705cdc8ba32cda49f1acd52d7cdcbd6d1cbcbbcb7cecb78c448cad8ea57cad7f953caccec61ca86cefdca62e07fca2c216cc9d81675c9ad816cc98e47ff
  | 7, 11 => 0xf1dccc71f0e79e0ef08a2e90f04782b3f0457ffef02ec572f00c28baef2e9b0fee9b0dd6ee82c328ee18b783ee12c54dedbd194fedacebaced6973f8ece046c1ecdb2a90ec663512ec58a0dbec4ae460ebed4b1aeb8ecbc3eb7c0bb4eb406b8feace13c6eac36ef1eab44034eaac3b0bea5d0618ea2a9a5cea15c0d4ea079399e9e3dfc4e9a9cac8e9a376e3e9877a69e9430aa7e8dba282e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e59e6d1ae50d18f3e4e004dee45de151e44ff14fe4386609e3c8fa22e3963e6de2afe6ece2760958e1f09bdde1edd638e183f5d5e173acfee0cb2df4e0c63e71e061e7bddf8e4de3
  | 7, 12 => 0xffb3f673ff18459fff123350ff0a3806fee14d72febb539efe7f2f72fe777aaafe3ef46efdf4a2a0fdbbdf89fda9c5a0fd76da79fd2dc956fd1304b1fc4e4806fbc9cfcffbba9448fbadfa39fba0a51cfb6d2ecffab21684faa3a2ccfa359d84f9a8b337f9554771f92dd199f8ec2452f8d80eccf879cc89f80adb2cf8037aa5f75ba0adf61649e1f5b500def56a71faf54e52eff542c7dcf46969daf3caa704f3c7c120f3181916f29bf981
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c9311a7b38ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d0566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ffaaffaaff00ff000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000e0e0a0a0c0c00000000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xcccc0000cccc0000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000eaeaaaaac0c000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaa88008800
  | 0, 3 => 0x1155115533ff33ff000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0
  | 0, 4 => 0xe0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 5 => 0xff000000ff000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000000000000f0f5f5f0f0fffff000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 0, 6 => 0x33ff33ff33ff33ff000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00
  | 0, 7 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff0000ffff0000ff00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0
  | 0, 8 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffffaaaa00000000
  | 0, 9 => 0xf0ff0f00f0ff0f0000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000cc33cc33cc33cc330000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000000f0fcfcf0f0fcfcf00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000003333333333333333
  | 0, 10 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ff33ff33ff33ff330000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000ecececececececec
  | 0, 11 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000cccc8888cccc8800000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000a8a8a8a80000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffaaffaacc00cc000000000000000000000000000000000000000000000000003333cccc3333cccc
  | 0, 12 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa5555
  | 0, 13 => 0xaaaaaaaa55555555000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000ffff00000000ffff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000003030303ffffffff000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000f0f03030f0f00000
  | 0, 14 => 0xf00ff00ff00ff00f000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ccc0cc00ccc0cc00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f0f02020f0f020200000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8
  | 0, 15 => 0xee00ee00cc00cc000000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000ff00ff0000ff00ff0000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 1, 0 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000e0e00000e0e0000000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000aa55aa55aa55aa55
  | 1, 1 => 0x5555aaaa5555aaaa000000000000000000000000000000000000000000000000c800c800c800c800000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000c8c80000c8c80000000000000000000000000000000000000000000000000000aaaaaaaaa0a00000
  | 1, 2 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000fc00cc00fc00cc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f3f33333f3f333330000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ffff0000cccc0000
  | 1, 3 => 0xffff0000cccc000000000000000000000000000000000000000000000000fffffffff0f000000000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f0f0f0f0f0f000000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 1, 4 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 1, 5 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000ffff0000ffcc0000
  | 1, 6 => 0xffff2222ffff2222000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000fffc0000fffc000000000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000cfcf0000cfcf0000
  | 1, 7 => 0xaa00ffffaa00ffff000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000cc00cc00ffffffff000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffff0033ffff0033
  | 1, 8 => 0xfffff0f0fffff0f00000000000000000000000000000000000000000000000003f3fffff3f3fffff0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000303ffff0303ffff
  | 1, 9 => 0xffff00ffffff00000000000000000000000000000000000000000000000000005555ffff5555ffff0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000ffffffffc0c000000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000
  | 1, 10 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000dd00dd00dd00dd00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000cfcf0f0fcfcf0f0f00000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000000fffff000fffff
  | 1, 11 => 0xf0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000ff33ff00ff33ff000000000000000000000000000000000000000000000000000505ffff0505ffff000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cc00ff00cc00ff00000000000000000000000000000000000000000000000000cccccccccccc88880000000000000000000000000000000000000000000000005555555500000000
  | 1, 12 => 0xfff00000fff000000000000000000000000000000000000000000000000000000055ffff0055ffff000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ff00ff0000000000
  | 1, 13 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000ff0fff0fff00ff000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ffa0ff00ffa0ff0000000000000000000000000000000000000000000000000055555555777777770000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0
  | 1, 14 => 0xafafafaf0000000000000000000000000000000000000000000000000000000032323232323232320000000000000000000000000000000000000000000000003030f0f03030f0f0000000000000000000000000000000000000000000000000ffff0000c0c00000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 1, 15 => 0xf000f000f000f00000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ff33ff33ff00ff00000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000cccccccccccc0000
  | 2, 0 => 0xfcf00000fcf00000000000000000000000000000000000000000000000000000f3f30000f3f30000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000ffff3f3fffff3f3f0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 2, 1 => 0xf5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000faf0aa00faf0aa00
  | 2, 2 => 0xf0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000dddd0000dddd0000000000000000000000000000000000000000000000000000f5f50000f5f50000000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ff03ff03ff03ff030000000000000000000000000000000000000000000000000000eeee0000eeee
  | 2, 3 => 0xcccc8800cccc88000000000000000000000000000000000000000000000000000055005500ff00ff000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000ffff0a0affff0a0a0000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000ffccccccffcccccc
  | 2, 4 => 0xcf00cf00cf00cf00000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000ff30ff30ff30ff300000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffff3300ffff3300
  | 2, 5 => 0xee00aa00ee00aa00000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fafa0000f0f000000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff
  | 2, 6 => 0xffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffff0000ffaa00000000000000000000000000000000000000000000000000000f0f0f0f0f0fffff0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000f0f00000c0c00000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaa00
  | 2, 7 => 0xfffff0f000000000000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000fccc0000fccc0000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | 2, 8 => 0xcccc0000c0c00000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 2, 9 => 0xf0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000ccccffffccccffff0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf00000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000005555555544444444000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000aaffaaff00ff00ff
  | 2, 10 => 0xf0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000cc008800cc0088000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000fff00000f0f00000000000000000000000000000000000000000000000000000faaa0000faaa000000000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000fcfc0000cccc0000
  | 2, 11 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000ecec0000ecec00000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000333322223333222200000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000cc880000cc880000
  | 2, 12 => 0xffffffff00005555000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000000055ff000055ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000cc000000cc000000
  | 2, 13 => 0xee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000ff00ffffff00ff00000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000ffff0000ffff33330000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 2, 14 => 0xfff0ff00fff0ff0000000000000000000000000000000000000000000000000033337777333377770000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ff00ff00ff33ff33
  | 2, 15 => 0xffff0f00ffff0f000000000000000000000000000000000000000000000000000000c0c00000c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa00000ffa00000
  | 3, 0 => 0xffff0000ffff0f0f000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000fefe0000fefe0000
  | 3, 1 => 0xffc00000ffc0000000000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000033ffff0033ffff000000000000000000000000000000000000000000000000cc888888cc888888000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f00000000000000000000000000000000000000000000000005454545454545454
  | 3, 2 => 0xffff0505ffff05050000000000000000000000000000000000000000000000000000ffff0000f0f0000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffee0000ffee000000000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffffffffffffff00
  | 3, 3 => 0xccccddddccccdddd000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a00000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f
  | 3, 4 => 0xffff3333ffff00000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a00000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000eaea0000eaea000000000000000000000000000000000000000000000000000000fc00fc00fc00fc000000000000000000000000000000000000000000000000cccccccccc88cc88
  | 3, 5 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ccddccddccddccdd
  | 3, 6 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000aaaaffffaaaaffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000ff880000ff8800000000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ccc00000ccc00000
  | 3, 7 => 0x88880000888800000000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000ff00ff55ff00ff55
  | 3, 8 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 3, 9 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffff0000ff000000
  | 3, 10 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f000000000000000000000000000000000000000000000000000ff00ff00000000
  | 3, 11 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 3, 12 => 0xffffffffffffcccc000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 3, 13 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffff0000aaaa0000
  | 3, 14 => 0xff00ff00000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 3, 15 => 0xaaaaaaaaa0a0a0a00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60280cc080201980802003
  | 4, 0, 0 => 0x301422004020201c03402008220040b808380340d82434034048140619404860020040b8202c03404014061540481028034098200a0340902022104040141e034040380200406830160a40482002074
  | 4, 0, 1 => 0x48200a0341282c42004048200a2440685c420a40685c040340302c3803404820461040486822104048500200404888221040682c4220404820061f4040300a0340407822104040143a004
  | 5, 0, 0 => 0x240a11000654000d0b8206600500034121719001400090b82062075000341208118c14000d17820222e500024102d0581d400090402c382c50005c100f0e0ad40009040a8160350006c1222088014000d0b844002950005c101d0e00d40009040a038035000342e0c1380d400170403c06265
  | 5, 0, 1 => 0x342e0c0882940009040a850035000347808088014002506044003b500034740b00065400090400438035000341217088e54000d0b8e04015500024101c018dd4001701044001c50006c1208118014001b0486822005000342e0c1b0d54000d0407416005000342e3408801400080782c38035
  | 5, 0, 2 => 0x9418110580142e4706044003060002408080881d4000d0485c4e24500020161c01855400460482002005000348a0c0888140017041101e1c50004c100b0e00d4001b0482086035001002e42088014000d0b90442005001002e081f8f94000d0403c162050005c100e0e00d400091e8205a075
  | 5, 0, 3 => 0x5c10520e00d4000d0485c4e035000bc10110e1454000d0b830a00350005c104b0e00d4000d0b844004f500010100e08801400170300038485000342e4e1c0814000d048209a00500034121710131400171283022205000342e4b1380d4000d0b800904a5000342e06089254000d0b8d092485
  | 5, 0, 4 => 0x24b20808801400090402c2003500024161c018654000d048200a0350002410050580d4000d0b82000585000242e18188014000d0b8207e57500024302d058014000d2b0d022005000342e08078294000d0485c28035000201e01000714000d0485c70555000242e5408801400170414c1e035
  | 5, 0, 5 => 0x342e0c08881400170403c38245000341238100ed40017040a896035000342e082f0014000d0b8d000485000242e380e0814002522830220050005c185d088014000d0486816035000341217089714000d20830160050005c18111016d400090b8e0405a500094100f058014000d0485c6c355
  | 5, 0, 6 => 0x342e6508801400090402c0626500024c8220898940009020602200500034120b1c0814000d090202230500024106300801400091104438625000341217019854000d0b82022605000342e270780d40017128302249500024be110e0d5400091e8605a0050002410110007d400080601422005
  | 5, 0, 7 => 0x342e2701855400060882c001c50005c1811001a94000d17820d200500024c808119894000d0b9a000485000242e181681d4004033820223e5000342e0f1b0d5400090408c386250006c240808801400090b9986c355000241005089254000608800383b50005c10210e00d400170403c38035
  | 5, 0, 8 => 0x34ac340012140017040b41e0750005c68110016940017040a81e0350005c4a0c088014000d0b830dc355000342e0c1c0814000d0485c700a50005c103f0e0f9400170880038295000241043088414006d0b82022005000342e421f8014000d0b80822005000342e11101b14000d0485c6c6b5
  | 5, 0, 9 => 0x34ce080895d40009040142203506820ea113a001800091282c7000500024104405871400093982022105000203a0b000714000d1a044003b5000342e7208801400171a044001c50003412451c081400170407006715000342e0c089c14000d0b8d86a155000242e08089bd4000d0b8201c035
  | 5, 0, 10 => 0x5c18110016d4000d0485c107b500034103a05801400090b8200a035000342e0c10121400173d0302200500034f20b108014000d1a04416005000342e781f8f94000d0b81800485000342e211a80d4000d049dc2200500020180b0e00d400090b89470205000342e7608801400090401422005
  | 5, 0, 11 => 0x341227018ed400090b89c38035000200a11078014000d048202280500024107f0e00d4000d0485c007e5000242e381016d400090b89c065a50003412170d00d400040403c380350005c0c110e1254000d0485cfa035000341208058294001712844006c500034100f00801400093e02022005
  | 5, 0, 12 => 0x341217042114000d0489c1603500034180b1a80d400090401438035000242e361a9694000d0485c6a835000342e0c08955400090b85038035000341217410d54000d0485cdc3550002410050000d4000d0485c7020500024100b0e0914000923a0416005000342e1110881400091291470005
  | 5, 0, 13 => 0x342e11001294000d0b8d0224950002408083180d4000d0b9f41e035000341222119894006409020226250005c6800241694000d3390822005000242e08430014001712830004850003412361a8ed400120404438625000342e274280d400090b8d83835500034125f1b0d5400170787006195
  | 5, 0, 14 => 0x242e2a1380d4000d03044003b5000346800240ed4000d0b9c8004850005c68000e121400170304438035000200a11000554006704044383e50002516110e2294000902050220050004c1005088014000d0b8d9123550005c18111016942e470604400886000342e871b0d5400090402c38035
  | 5, 0, 15 => 0x342e0f1c081400900b8205a075000340c11058014000d1a02c00485000342e0808a3d4000d0488822305000341236470d54000d048a04e0350000012080280d000090423416035002302e0c088014000904014004850005c1016088014000d0482c6c355000341811100ed400170604438205
  | 5, 1, 0 => 0x807870063b500024cc5f088d5400171284442005000341811058814000d0b8e042205000342e92002454001b0407822005
  | 6, 0, 0 => 0x10100c0880038c000685c109a2580d800090ba54221c1ab0001a090b84400996000352e080880076c000685c103644801800090b82000484c30001a0920820160060025c2e080880038c0006a58100c088018000d04a54be111ab000121704044405b60003528170012032c000485c301100169800930b91c22000ab0001a170888400196
  | 6, 0, 1 => 0x35442f0404492c00069cc1011310558000d0485c101150b0001aa00403c16006000342e08088013ec000685cf011000f98000d0481010002430013c090b91c22006000342e08088013ac00068201800240ed8000d0485c109c0030001a6704030220060003410110782c92c000b82018000e1218000d0b82136110030001a094a8446a3b6
  | 6, 0, 2 => 0x2ac2e0808800b4c00068242e08550018000d04868220b0030001a090404400a960003550170404400c00068248a08089258000d0ba550e111ab0001a090c044003b6000242e180880038c0053a982e0808801800930485c8e002430001a173c8e000156000352e17088014ac00048948a08088018000d0485d48110030001aa30b82000486
  | 6, 0, 3 => 0x3412170404440c00068248411058018000d0485d5e110030001a090b8215c036000355a170404400c000684c2e06088018000d5605c22000cb0001a900b860220060005c102a2584400c00068241023058018000d0b8d022002430001a090402c064960005c101124854b4c000685c1000389218000d0482016360030001a170421422006
  | 6, 0, 4 => 0x3412175d0e000c0006ae410110780181a1704030227400380080090b8207e0060003570170404400c0006adc2e080880196c0d0b8201e0001b8001a092b04400196002d42e080883c92c005a0242e08088018000d0b82022b30030001ab20b82022006000341011002c42ac00068241011248dd8000d049cc10622430001a17042c022006
  | 6, 0, 5 => 0x3556080880076c000b820221c24855800000685c68110028001a970404416006000242e0824920b4c0006824103647001800be0485c10110e3001561704044001c60003412173c04400c005e85c1011078718000904045780b003000261704044384960003412175d84400c00048202200130ed800b50485c10110030001a090b82134036
  | 6, 0, 6 => 0x3412176204400c000d85c1011000558000d0485d86006130001a170400090c16000342e080880180c00068209628088018000d04820004858b0001a080602c00486000342e11000d4d8c00069e4100f0580181a170403022004438001a170403c6a0360003412950882c6ac000682022491d8558000d0b82022005fb00012171282022496
  | 6, 0, 7 => 0x242e080e12490c000b820220f001698000d6499c10111f300190a60b84400196000358e170604400c0006824301105801800090b820222d03b00012040404438496000242e080887058c00200241011000ed8000d0485c220030b0001a17040fc1e006000242e081504406c000685c1011003198000d0b89c220f0030001a170404492c56
  | 6, 0, 8 => 0x342e0808801a0c0006b3c1011000ed800940b82000482d30002e0808884005a6000359217040459cc0006958100f001218000d0985c22000cb0001a090402c00cd60033012170404400c006585c101107801800170604400192d300012662f820220060003412082492076c0006824ce0808925800b50485c10110e30001a17040447cca6
  | 6, 0, 9 => 0x242e110006530c000485c10110034d8000d04b48100b0030001a090410c1603600034be080883c00c000685c1822088018000d0b93810002430008c09040b4003b60003528170404492c000d8242e08001218000d0485c4e0001b0019617040444200600024cc080880076c000685c22000c8558001704044001c68b0001a792283022006
  | 6, 0, 10 => 0x341011059242ac000b9990e08088018000d55820220b0030002e0c0880038196002d4121704045b0c0006b5c2e08001218000d04821ac1124b0001a080883c003b6000342e0c08800d6c006a8242e47088018000d0bb5022000cb0002e080883c001c60003424170400090c000b820220f0e00d800464805c102d00300012080882c00266
  | 6, 0, 11 => 0x3412dd0400090c000685c1011003718000d0485c00480cb0001a9404000903b60003410111080076c0006a80100b000558009e5305c1011003001281704000384860003412040880032c000b820222100071800db0485c10110030001a17040443a0060003412080580048c000683022000c8ed8000d04045b4000ab0001a090b821b2006
  | 6, 0, 12 => 0x35c2170604400c005b380101107801800092b02022002d30008009040441600600034e61204044c4c000685c2200388658000d0b82022493630001a090bb7c22006000342e79270e000c000685c220036315800090b820701c01b0001a173c830224960003412de0400090c00068242e7900131800173c8941811003000c817040441e006
  | 6, 0, 13 => 0x3412177404400c0006ae41011000558000d7385c10110030001a172383022496002d81217040440ec0004998101105801800b50b82022490ab00036080604416006000342e0808801ccc000685c100c088018000d0b821ca110030001a090b821c80060003412730898832c000685c10e3078018000d0482016492430001ae20b83c00196
  | 6, 0, 14 => 0x3410110782c00c0006825d608088018000d0485c1011753000125604044001c6000342e080608c00c00068242eba088d58000d0b8201836003000121708924325a6001181217040c400c000685c1e00018658000d0b84474000cb0001a970b80090196002f42e08088702ac00068242e08003a58000d4a05c100f0030008c09040b416006
  | 6, 0, 15 => 0x352e170604400c000685c104b089258000d0485c441124b0001a097684400196000342e110006582c005a8242e08249218000d4a02016002430001a080882c420060010012173c04400c000682422000cac58000d0604416000cb001900d338202200600034240808800c4c00068242e36000d58000d0b90818110030001a170404400ec6
  | 6, 1, 0 => 0x3412112486476c0004bc91611001698000d04820160001b000121708870921960005c101100054b4c0006bc42e08088018000d0b820220f1030001a177803022006002f412170407090c000685c10ae0780d8000d0485dde111ab0001a17040fc00156000342e087704400c00068247a18088018000d04ae410002430001a171384400156
  | 6, 1, 1 => 0x3214c080880076c00068242e08003d98000d0b83000352430001a090b820220760006c12170880032c0006b89720807801800b50b820220f0030001a17042681e036000342e0808801eac000699c1011000f98000d04a2c22004530001a560400090156000342e95060446ac0006bd02e080880196c0d0b83022001ab8001af30b83022006
  | 6, 1, 2 => 0x5c10110e00c2ac000485c1000241698000d0905c22000cb0001a170c030220060003412fa0400090c000684c1011000ed800f90485c10110030001a090b82070206000201811000ecb4c000985c10110e00d8000d2f82022000ab0001a09043e016006000342e4e0880032c00068242e27001218000d0b9e0220f003000121708bdc00196
  | 6, 1, 3 => 0x358e1708800d8c0006824100b0e00d8001b04820220b24b0001a17620441e0060005dfc080880038c00068242e08089258000d0485c10117eb0001afc0403022006000359217040447cc000685c1811000818000d7d85c10110030001a090404402006000341011000ec2ac0006b5c2e1100065800097922c22000e30002e080880038156
  | 6, 1, 4 => 0x5c100c088004cc000481010110e00d8000d0485c103624b000100c08800383b6003882e0807800b4c0006824be08001218000d04820226281b0001b020b830220060003602170400090c000685c10110031580000068242e2701a800c81704044001560005c1011001c4b4c000b8205411078018000904044003b4c30001a098004400ff6
  | 6, 1, 5 => 0x360e080882c00c000485cf238001698000d0484416490cb0001a170403822006000342f060404400c005b3801011000558000d0482000481db0013c1704414220060003412172104492c00068242e08089c18000d8205c1011003000127304044c45a6000242e080007090c000485c101c01921800938085c8e110030001a090b82046496
  | 6, 1, 6 => 0x3214c080882c00c00068202200388ed8000d4a05c10110030001a090bc3c230e6002d82e470604400c0006c342e0808c318001704044001c38b00012640b8200048600118123d040b400c000485c101185871800170403c00032d300214170404401096000342f080404400c00498248e11000ed8000d04a8016000cb0001a900b82000486
  | 6, 1, 7 => 0x2d812e00400090c000685e240c088018000d0485c301103b0001a130404416006001002e080604400c00068262208088018000939820221c313000120808801625a6000347a080883c00c0004030220b001698000d040a0220f0030001a970b8202249600035c4080780076c000685c1011004418000d0ba1c1000243001c4170403c001c6
  | 6, 1, 8 => 0x24e66404044c4c00068242f1708801800173302018110030002e080780038036000242e08088022cc000685c111508925800b50485c22490cb0001a092b02016006000342f140404492c0006824f238000ed8000d0485e261100300012173c8e0001c6000342e080612490c0006820220b000558000d0b83c00480cb0002e0808801825a6
  | 6, 1, 9 => 0x2410110007162c000685c1011100558000d0b8202200363000100c0882c001c60011812040404400c005e8242e110e065800090b81822000e30001a173c830220060003630170403c00c002305c100c168018000d0485c301124b0001a09040a0000360003412b90880032c000482022491d9698000d0403c00031db00012080882c00986
  | 6, 1, 10 => 0x342e080780056c0006c6c2e1100065800120b82022002d30016a170404400156000342e084d00c2ac00498248e11058018000d4a05c68110030001a090b844011a6000001a090b8d86aa00068242f1908801800172702022002d30001a080880076c160005c10060880038c0006824100b001218001704044001c60b0001a170407822006
  | 6, 1, 11 => 0x341217280e000c000485c301116801800090b82238002430001aab0b8202249600035c4080782c00c000485c22000c9698000d0485c10202430001a090b8fc001960685c100c089b800e0006820220b001c5800090b820222624b0001a1708884003560003412080580058c0004820221c248ed8000d0b9e022000ab001ae1704044005a6
  | 6, 1, 12 => 0x348a080883c00c000b8205411000558000d0485c4411003000241704044001c6002d412170400090c0006824f20b1c0018000d9005c10002430001a17040463e006000349c080880076c00068241011004798000d0485c703501b0001a090bc74220060685c100c0880060e000b9381011000718000d5b85c10002430001a092b00090196
  | 6, 1, 13 => 0x1181217040b40ec00200242e08089258000d0485c700091300012080882c925a600034100f0580006c00000342e0608801400000685c68002428001a092f84400196003248017040447cc006b85c101100071800090b8200a110030001b010b844001960003412173c00090c00068481011000ed801210485c10110030001a170412c22006
  | 6, 1, 14 => 0x1a170604440a000685c1052088018000d0485cf2381030001a1749020220060003412171108c00c0006820220f000dd800640905c10110030001a0908800323b6000364c170604400c00068242f2508801800b60684810110030001a1704044012460003413230404400c000485c22000e065800090b84438030cb00012a00402c005a6
  | 6, 1, 15 => 0x5c100f00120b4c0006b1c2e0c00121800460485c102d24b0008009338202200600024c8170880032c000485c102a00121800970b84400192d30001217330202249600025c0080880252c0006a402e11000658000d2b0201811003000121704044001060003410110580182c00068bc1011004a18000d04c9c22000cb0001a17040441e076
  | 6, 2, 0 => 0x2d812e00880032c000685e5a08088018000d0b90418110030001a17040441e496000347a08088002ac00068241000018dd800095002016000e30001a0814044001560003412173e84400c000685c112c078018000d9585c10110030001a1777820223e6000342e870880032c0004820220b0e125800179502022000e30002e25040441e006
  | 6, 2, 1 => 0x3424080882c00c00068242e1a088018000d9885c10111f30002e080780038486000352e110006476c0002020220f00071800970b844001c0cb0001a4e04044160060003660170404400c0006a502e08249218000d044bc220f0030001a17040444249600025720808800b4c000685c1811248658000d0b80090190ab0001a17044b822006
  | 6, 2, 2 => 0x242e2708800b4c005a8241011248ed800170604400352d30001a090882c001960003412087182c92c00068242e11004cd8000d0485c84110030001a17044c82200600034123d0400090c00068242e08118018000d0482050002430341217040c400037000341217040d800c00068201e00240ed800b60485c30110030001a67040441e006
  | 6, 2, 3 => 0x3412170888032c0006cdc2e08088018000d4b85c1011003000125604000905a6000242e47088026cc000005c100f0e00d400170403022004c30017a0904044383b600035e4e74584400c0006cd42e0808801800090b8207e002d30001a090b84401346000342e0c0880122c0006bc8188b08801800095c82022000e30001a172702022206
  | 6, 2, 4 => 0x342f140404400c000685cf211001b18000d0604400351db000121713844001c6004042e0808800b4c000685c100c001218001706044001c1ab0001a092b020224960003412179d84400c00068242e34088018000d0bac022000cb0001a0404030220060003412174a8446ac0004820fe11000718000d9d02022009cb0001b381782022006
  | 6, 2, 5 => 0x342e082203c00c00068242e0808cf58000904044003b2d30001a4504044001560003412174a8d86ac000685c1115088018000d0b820681100300126172383022006002d412170880032c00068242e9a018658000d048207e001db0001217040fc001c600035ce170400090c00068244e11000ed8000d0bcf01011003000125f04044005a6
  | 6, 2, 6 => 0x3684170403c00c000685c8e11001b18000d0485c1011a0b0001a090b84470206000242e083187006c00068268008088018000d0403c1600243001201704044005a6000367e170604400c0006b242e0808945800092b020001c2430001a099f02022006000341217040445cc00068201600018558000d0485c30110030001a970882c00196
  | 6, 2, 7 => 0x3528560404400c000685cf20c1c0018000d0bd1410110030001b440b820220060005d0e0808800b4c000485c281100071800092f82022000e30001b0104044003b6000342e080881c2ac005a824101105925801430485c101124b002021704044001c600034121704044aac00069cc100c089898000d0404400370ab0001aa21782000486
  | 6, 2, 8 => 0x342e0808d1c00c0006b242e080895d800170403022492d30002e2504044001560005c100024054b4c000485c101101899800170883c00192d30017a0904044161c60002410110007076c0004820221c018ed800c85305c101124b0001a090b820860360003412450400090c000485c5411000658000d0485e8c111ab0001a170c4c822006
  | 6, 2, 9 => 0x342e220883c00c00049901011000ed8000d04030220058b0001a872f82022006000341208000dc90c0006825e48b089258000d0b82022490ab0001a1704044014b6000341208058d406c0006a401011000ed8000d5585c1011003001201704044001c60003412170404694c000684c2e08089258000da485c1011003000120808d20001c6
  | 6, 2, 10 => 0x242e0808802a2c000685ea008088018000d0485e9e110030001a170453800c16000242e080887056c0006824103f058018000d0485c1000a6b00026170400038486000242e080892530c0006a1c1011000ed8000da6030220b0030001a091384416006000341811058006ac000ba1c101100071800090401422000e30001a090b8200e486
  | 6, 2, 11 => 0x359217040f890c0006826a808088018000d0403022491db0001a091404400196000341000240ec2ac0006824f2451c0018001704030221c24b0001a67040440015600034220f0006476c0006d4c2e0808801800090b894100024300012080882c005a60005c10000e1202ac000b8441e000e0658000d0bd48101100300008080880038156
  | 6, 2, 12 => 0x345e0808800a2c000485c1011101698000d0485c2200abb0001a170404400d160003602080882c00c000685c8208078018000d0b820004862b00126090b91c224960006c2e080604400c0006824103fab0018000d4a05c1000aab0001a170412c000360003412170412490c000685c4e85088018000d048f422000cb0001a090202022496
  | 6, 2, 13 => 0x34128b08802b8c00068bc1011ad801800090b99810360030001a17830200048600034121704002b4c0006b882e08079258000d0b8302200acb0001a0933820004860002410110580038c00068242e9a1380d8000904044161c01b00012040418c22006000342e0808924e2c000685cfa11078018000d0b820235800300012040400038486
  | 6, 2, 14 => 0x342e08af04400c0006a502e08001218000d0b82022210030001a090b9e470496000242e088587090c000685c1023ac001800090b9e022002d30001a1706044001960003520080882c00c000005c4a0c08801400090b82134032d30001a1704044015d60006c10110782c00c00068242e781f8018000d0b820220f00300012173c89470006
  | 6, 2, 15 => 0x36c20808d8000c000d824100b0000d8000d2711410110030002e0808acc001c6000242e2a1384400c000685c8411078018000d0b8302200afb0001a170403c46006000342e080780c92c00068241011100ed8000d43820220b0030001a170403c6c006000242e080887040c000985c0c11000718000d7385c22000cb00012640404416006
  | 6, 3, 0 => 0x31c2e0c08800b4c000485cf011000718000d0b820224960b0001aa21784400196002d412080880076c0006824109a018ed8000d50020180b00300012174a99822356068242e08088c006e000682410e3058018001704046c4000ab0001a090404492b16000242e084d07006c00068201811059258000d0402c00480ab0001a110782c00196
  | 6, 3, 1 => 0x342e950883c6ac0006824160001865800170880032152d30001af10b84400196000342e0800120d8c0006da02e0c08801801670485c10110030001a170459822006000342eba0604400c000685c1011005958000d048202200b230001a170630c22006000342e790600090c00068248a1100065800a60b8202200b1b0001a093c044003b6
  | 6, 3, 2 => 0x342e470600090c000685c4411000558000d0485c22070cb0018e1706044001c600024102a0880076c0006a502e34001218001b0485c101124b0001a091409c220060000012080284400a00048211a11058018000d0495810110030001a09088006e1960011812170c0b400c000b8949c08088018000d0b8202200b4b00012170402c38036
  | 6, 3, 3 => 0x35ae170404492c000b844001c0c8558000d04820220b1030017a1704030221c6000242e0024064b4c00068482e0808925800130b844001c0cb000123d04044005a6000342e180883c00c0006ae4100c0880180009040a022002d30001b6a0b8202200600020220f000ecb4c0006b1c1811000ed8000d0b938101124b0016a170403022496
  | 6, 3, 4 => 0x36da08088002ac00068242e2200121800b504820220b0030001a0904268160360050c12170404400c00068242e95089ad8000d0bc1c10110030001a090b8204e0360003412170892432c00068242f6c088018000d0485c116b0030001ac90b8447c1960003422000c8ec2ac000685c100f00335800090b89422000cb0001a178783022496
  | 6, 3, 5 => 0x3412171c00040c000481022000e0658000d0b820183f0030002e0808874001c6000247a080880038c00068241011005bd8000d0b820186e003000120814044001c6000342e0c1384400c000b820220f000998000d049e0220b003000101107800383b6000242e0808802dcc000685c22000cb158000d0b8201e0060b0001a170412c00486
  | 6, 3, 6 => 0x36ee083a84400c00068242e08005d9800090b89422380030001a170403c0024600034125604002eac005385c1011ba0018000d0480090191db0001a0933844001960005c100c08800b4c0006dcc2e08078018000d04c8c10002430001a170404401726000242e080891038c000485c001c240658000d0b8302200b8b0001a09b802022006
  | 6, 3, 7 => 0x3528170880032c00642982e420880180009040a8220b0030001a09398882262600036c22f0404400c000d820220b000558000d2b02018002430001a1704044001560003412a00402c92c0006826f28b08801800cb0b8201811003000121704044388a6000342e920400090c007385c1011001698000dbc05c10110030001a901e82022006
  | 6, 3, 8 => 0x342e086a04400c000685c1023000558000d4b85c22490cb0001a1704044017e600034121704046fac000685c103600055800400b820220f0030001a5f0403022006000242e0808870a2c00040441e0b001698000d63830220b0030001217040440098600034121704046f8c00068242e08bd801800090b820221cbd30001a177f02022006
  | 6, 3, 9 => 0x342f120888400c000685c5e4208801801840485c22000cb0001a1105800321560039c2e080880038c00068201811000ed8000d04e0c1011c1300302090b8202249600034125f088006ac000685c841100055800170403022000e30001a170403c92486000342f800404400c000b82018110e00d800a21782022002d30001b7f0b84400196
  | 6, 3, 10 => 0x242e084d0a806c00068244411001898000d040b41e0b00300010110782c001c6001902e080604400c002305c102d078018000d04ae4101124b000120805800065a6000342f86088018ac0006a8c2e0808801800092282022002d30002e66040441e006000370a170404400c000d824100b001218000d7382022001db0001a090b82000486
  | 6, 3, 11 => 0x248a080880038c000685c1800242458000d0482c00480cb0016ce00403022006000242e080881cb4c000685d0e11000d58000d7105c100f0030001a174a8446a156000341217040d86ac00068242e4200121800a21782022000e30001a17040c41e006000241011000dcb4c000685cf211108018000d0b844006c0cb0001a170404400716
  | 6, 3, 12 => 0x342e08088e800c0006a5c2e08001218000d0b86022000ab0019217040447c5a6000341217040fc92c000685c8e1110801800080880076152d30001a17c483022006000354417040fc00c000482016000e00d8000d6485c103f1f30001a090b820238860003412171384492c00068242e791c0018000d0b830223524b0001b870b82022006
  | 6, 3, 13 => 0x3412170304400c00068242e3400121800090b82022070e30342e080883c003070003424171104400c000685c1011006358009e0b91c18110030001a090b823180060003412174a8d490c00c58242e08088018000904044001c1bb0001ac90b908220060003412730408cc4c00068242e11c55c5800090b82022492d30001a170403c00036
  | 6, 3, 14 => 0x352017040440ec000982022000e0ed8000d0b8206800243003200d1782022006000341267040fc00c0006e3c2e08088018000d0b820220060b0001ae70404416006000242e08088731cc00068241011002c58000d04030220b0030001a0904268500360003412080881c76c000b8202200629698000d0b820420001b0001a092b02092486
  | 6, 3, 15 => 0x3242e08088707cc00068242e1800121800170404400260ab000120808804001c6000244a080880076c0006e4c2e08088018000808800383b0ab0001a092f820224960003412170604440c000482000481d969800093382022002d30001a0904044019260003722170404400c000685c9611000658000d8085c101124b0001a170401822006
  | 6, 4, 0 => 0x342e08088032cc00048205428088018000d04044003b62b0001a900b820224960005c1011000718ac00068241023001898000d0b8201e1c01b001281704044005a600034ac080883c00c0006e542e08088018000d0be50100f0030001a1704030222060003412080892476c00068242e0808829800090b820221c24b0001ac9040447c3b6
  | 6, 4, 1 => 0x342e870404492c000685cf00c088018000d0485c10e3c73000120800070903b6000342f4f088002ac000499c1011000718000d0485c110b66b0001a172702022006000342e08570447cc005a85c100c088018000d0b820189a01b0001a090b8440198600024c8170404492c0006a50ac08001218000dcb85c10110030001a17ca02042006
  | 6, 4, 2 => 0x3412170466c00c000685c100038b05800940b82022000e30001a170412490156000342e110792432c005b025c008089258000d5585c10002430001a178783022006000001a090b8e040a00cd05c1011078018000d0485f3211003000801704044001560003424170404400c000404416000a969800170403822000e30001217040004c486
  | 6, 4, 3 => 0x1182e08168002ac0006824e608088c1800130404416000e30001a17ce020220060005c100c1504400c000d8241043088018001704044006c2d30001a120b820460060005ccc08088002ac000b9e41811001698000d04b7410110030001a0922820222060003412080882c0ec000d824220b000658000d0485c22000cb0001a9404044003b6
  | 6, 4, 4 => 0x685c100c0888c00e00068242e08d00018000d64820220b1f3001900d0b8207e0060003412171180032c00068242e08cf801800400485c100024300012250404416006000342e0c088033cc00068242e3600065800080882c001c0ab0001a090b9047000600024100b00120b4c0006e742e0808801812170411c22001838001a096f02022006
  | 6, 4, 5 => 0x342fa40604400c00068202200360ed800090b89410111030001a090402c01a360005c101100070d8c00069e41811000ed8000d0b82344110030002e080883c009860005cf20c0880038c0006820220b00315800090b99810002430001a090404401a1600035e48b0883c00c00068241011059258000d0bca8101100300012170403c38036
  | 6, 4, 6 => 0x2d012170404492c000b8209611001698000d0b8202200d3b000121711044005a6000341208088034cc000485c10110e0918000d0b8207e001f30001a3d0403022006000342e080780090c00068242fa500245800090b91c22810030001a08060a0220060003408080883c00c000685c9627088018000d4b85c22000cb00012080580038486
  | 6, 4, 7 => 0x342f4f0880182c0000024100b0e00d4000d7105c100038b000121100064765a60006c12730404400c00068242e78089258000d5105cf0110030001a090b82023a960003592173c0447cc005a8242e08089258000d4a020220b0030001a090b82350006000342e081080090c004985c8e11078018000d2383022001db0001a170600090196
  | 6, 4, 8 => 0x5f58080604400c000005c0c1100071400090404416008b30001a09339e022006000342e79078e000c00068209611000ed8000d0485f56111ab0001a0911044003b600034ac08088002ac000b820961100071800090b88822000e30001a73040441e62600036ee2f0404400c0006ea82e08001218000d0485c105001b000120808800391e6
  | 6, 4, 9 => 0x358e170604492c005b0341222088018000d0b9e470210030001a17a6030220060003412170420800c00068242e08370018000d0485c4e110030001a090b89c22036000342e08078035ac000685c1811000d58000d8d85c10110030001a17060446a036000342e080000ce2c000485c102a089258000d0b830a01100303412170404460357
  | 6, 4, 10 => 0x3556170880032c0006bac100c088018000d0485c114601b0001a080f044160060033012170404492c000b820a61107801800170414822000e30001a09041101600600034101105800d8c000485c220013065800093205c44110030001a090b8207e0060002422000e06476c00069e41811058018000d0b89418110030002e080883c925a6
  | 6, 4, 11 => 0x341217d884400c000485c1023001698000d0b82023b00030001217040d8005a6000342e790604440c000691c1811058018000d0485c106301b0001a090b82000836000341217088035ec000685c1011006b98000d0495810002430001a091e82022076000342e11248642ac00658242e08088018000d040441e0058b0001a170604401226
  | 6, 4, 12 => 0x242e080887006c0006820180b0000d800400485c22000cb0001a09040a02249600024220b00064b4c0006820220f248ed8000d0485c28110030001a1777830223560005c10110787092c0006914100c08801800090b90822002d30001a17040476db56000342fb40604400c0006ecc2e08088018000d8085c10110030001a090b84401b26
  | 6, 4, 13 => 0x34104b0882c00c000485ccc11000658000d0b820181103b0001a0911044160060003413b80404400c0006a402e08088018000d0403022001bb0001a092f8206c0060006c2e080883c00c0006bc91611000558000d0485c92480cb0001a171126c22006000341217041a400c0006a815608058018000d0485f6e110030001a091e82022496
  | 6, 4, 14 => 0x3412420880076c000685d0e08088018000d048200a110030008c090b8b4001960003412170426848c000485c841100071800090ba5422352d30001a090408c003b6003214c170400090c000b82022000aa61800090b82046000e30001a09040d8003b6000242e250604400c00048200a1105801800970b82022002d30001217040d8001c6
  | 6, 4, 15 => 0x700121708802bec000685c10ae08efd8000d0b82022890030001a170438c1e496002d81a090408c00c0006810101100055800090b8205a00df30001a130b82000486000342eef040477ac000b894100c08801800c80685cf0110030001a090b82007bc60005c100c00120b4c000484416000e065801bb0485c1000dd300012170404401b96
  | 6, 5, 0 => 0xd7385c101124b0001a090b8446c356000342e87040d800c00068242e110070d800090b8202200e130001a1704030224960003412f24580090c0004820220b00041800093205c10230030001a170604400c56000342e08001202ac000685c220f000658000d0485c2235e0b0001a090420416006
  | 7, 0, 0 => 0x1a0904044160060003413830b82022007000342e080604470007000342e0806044000370003412170400091ba70003788090b820220070003412f204044003b7003201a17178202200700025e41704044001c7000341217d5820220070003412170404400517003201a17040440015700034121704044017a7002d81a090b82000487000342e084d04400157006ec1a090b82000487
  | 7, 0, 1 => 0x341217e302022007000342e08088007c157000001a090b82022206002f41a090b82022497007141a090b82022007003201a090b820004870003412170404400577000364c090b820220070003412170426800487000242e0808800c45a7000342e080882c00157000342e0806044005a7000358e170404400157000341217088e00035700034121704046b60070003540ab0b82022007
  | 7, 0, 2 => 0x242e080880038627000016a090b820220060003544090b84400197000001a090b821340360003412170402c00487000342e0806044001c7000358e090b820004870003412080880076b17000342ee00404400157000342f940403022007000342e0845844001570003412170404502007000342eef04030220070003412170404400987000342e2f04044003e7000341217088b400197
  | 7, 0, 3 => 0x3412170422c00487000354017040441e007001181a091e82022007000341217e382022007000242e9504044005a7000341217040440007700035c4090b820224970003412f204044160070032012a60b82022007000341217040007c48700034121704044921970003412172082022007003201ac90b820220070003412730b82022497000001a090b9e0220060024c1a17040441e007
  | 7, 0, 4 => 0x35921704044003e70003412170404401cb70003412170472822007000002e080883c005a6000001ac70b830220060003412170404401c17000341217e4820220070029c1a090b820220070003412170404400157000001217040a8220060003413c80b8202200700034121704044018e70003426090b820220070003412177002000487000242e0806044005a70003674170404400157
  | 7, 0, 5 => 0x34121704044925a70003798090b82022007000242e9504044001c7000001a170880032156000342e080604401bd7000341217040471400700034121704044009170003412952f8202200700034121704044704970003412f20422c220070003412170404446007000341217040440129700034121704044004970003412170404406497000341217040446c007000242e08088006a5a7
  | 7, 0, 6 => 0x341208088006a3b7000001a09040a022006000242e080880038357000001a080883c003b6000002e080883c001c6002d81a090b84400197000342e08a704400157000342f12040441e007001181a170403022007000379a090b8202200700034120806044003b7000342e080883c01bf700034129504044003b700034121708800323b7000242e0806044001c700036ee170403022007
  | 7, 0, 7 => 0x3413610b82022007000342e080883c420070003412174d044001970003592090b820220070003412080880077d07000379e09040441600700035c4090b8201e0070003412170404438497000342e080604400487000342e79040441e007000379c090b820220070024c12170411c22007000001a090b800901960003412170404400717000342e954382022007000001a091e82022006
  | 7, 0, 8 => 0x34129504044160070003412170882c00197000001ae70b82022006000358e090b844001970003412170404492d87000001a1704030220060003412173c820700070003412170404400cd70003412170403c00037000342e080883ec000700288121704044005a7000242e0831844001c7000342e08238441e007000242fd104044001c7003201a090b844001970006c1a090b82022007
  | 7, 0, 9 => 0x341217040440024700034134c04044160070003412080882c0035700288121704044001c700036e6090b820220070003412730b88822007000001a080883c16006000341217088007c197000341208088b4003b70003412170410c220070003412170404400c170003412d20b820220070003413d20b820220070024c1a170404400157001181a090b820220770003412080604416007
  | 7, 0, 10 => 0x242e0808800765a7002f41a090b820220070003413d30b820220070003412172702022007000001a090402c000360003412170404401b57000002e08088002a5a60024c1a090b82000487000001a092282022006001181a090b82022497000341217700440019700035401704044001570003412174584400197002781a090b82022007000001aa2178202200600035440904044003b7
  | 7, 0, 11 => 0x3412730b82022007001181217040445a007007541a090b8202200700000261704044001c6006401a090b82022007000341217040440159700035e4e70b82022007000001a090b82022076002d8121704044005a70003412a00b8200048700035ae090b8202200700035e4170403022007000001a09040440037600034121704044924870003412120b8202200700034121704047a8007
  | 7, 0, 12 => 0x2d8121704044001c7000342e79040440015700035c4090b82022007000242e084d044005a7000001a090b820224960003412170404462007000001ac90b820223e6000242e0808800383b70003412170404400197000001a080880076156000341208088b4160070003412174d09c22007002d41a090b820224970000012171282022006000002e08088003815600000121704000905a6
  | 7, 0, 13 => 0x342e0806044006270000012170400038486000342e080883c00497000354c17040441e0070003412170880032ff700000120404044001c6000361a090b82022497000342e2f040441e007000352817040440048700320121704044005a7002d81a0904044003b7000001a170404400c560003412730b820460070029c1a17040441e007000342e080883c001570003544090404416007
  | 7, 0, 14 => 0x3412175d020220070003412170403c004870003412170430c220070003412173c820004870003412084d044003b7000242e084d044001c7000352e090b84400197000342e082384400157000242e080882c005a70032480090b8202200700034121704044700070031c121704044005a70003412170404400037000341217d282022007000001a0904000903b6000001a093382022006
  | 7, 0, 15 => 0x3412170411c00487000001a080882c00156003541a090b820220070031c121704044001c7000342e080883c00717000341217c3020220070003412170404400c27000242e0845844005a70003413d60b8202200700034121704045f0007000242e08088007c5a7003201a0904044003b7000352e17040440019700320121704044001c700036d0090b82022007000001a940b82022006
  | 7, 1, 0 => 0x7601a090b82022007000242e0808800383e7002d81a090404416007000342e95040302200700034121787820224970003412170475c2200700034121704044930e700036c217040441e007002d88c090b820220070003412170404438037000359217040441e007000341217ca020220070003412177782022007000358e0904044003b70003412f20b82022497000242e080882c001c7
  | 7, 1, 1 => 0x2d81a090422c220070003412a00b844001970003412170409c22007000342e0806044003570003413310b82022007000001a090402c0048600037b4090b82022007007001a090b84400197000242e0845844001c70003412170604400357000001a1704044006c60003412174a84400357000341208088007c3b70003413d90b820220070024c1a090b84400197000001a173c83022006
  | 7, 1, 2 => 0x3413de0b820220070003412170404401bd700034121704044930c7000341217040440155700034121704044015c70003413010b8202200700000121708800325a60003412170404401dd7003201a09040441600700034121704044c449700034121704044017170003412170404401dc70003412084d044160070003412170476c22007000342e08088002b097000001a172383022006
  | 7, 1, 3 => 0x12170880038196000342e0808800921570003412080882c003e7000354c1704044001570003413000b84400197002f81a090b82022007002f41a17040441e007000342e792702022007000342e2f04044001570003412900b820220070003412560b82022007000001a170412c22006001181a090b82022007000001a090b88822006000358e0904044160070003413770b82022007
  | 7, 1, 4 => 0x3412170404401e07000341217178200048700034e617040441e00700034121704030224970003412174a82022497000354417040302200700034121704000901570003412170404400a570003412170883c001970003412173c8440019700034121704044004870003412174382022007000342e08060445a007000001a0908800323b60077c1a090b82022007004281a090b82022007
  | 7, 1, 5 => 0x1a090b82022006000341217040476c00700034121723844001970003412080880077e37000341217040446a49700035c417040441e00700034121704788220070003412170404401e17000001a17040441e4960003412170400090917002d41a090b8202200700034121704000924870003412a60b82000487000242e084d0a822007000342e080883c0019700034121704044002c7
  | 7, 1, 6 => 0x1181a090b86022007000001a090b908220060003412170400091757000342e080883c70007000001a090b82046006000342e080883c000370003412170404401ad7000001a090b8206c006000361a090b820220070003412173c84470007007901a090b82022007068242e08060440003800035921704044001570024c121704044005a7000341217c4820220070000036090404416006
  | 7, 1, 7 => 0x341217040e000037002d81a170403022007000342e08088002ac170024c1a0904044003b70003592090b820004870003412040b820220070024c121704044001c7000342e0806044003b70003412172384470007007941a090b820220070003412084d0a022007000342e08088e042007000342e080883c005a7000001a090882c001960024c1b010b8202200700025401704044005a7
  | 7, 1, 8 => 0x34121704044010e7000342e08088002b3970003413e60b820220070003544090b82022497000341217041e022007000342e0806044006c70003412f20b82022007000342e080883c001c7000001a1704030004860003412a004044003b70003413790b820220070003412170400090cd700025401704044001c7000001a090ba5422356000341217040445a497000001a970b82022006
  | 7, 1, 9 => 0x3412170880032157000342e08060441600700034121704044019e70079c1a090b82022007000358e1704030220070003412170438c22497000242e080883c005a7000358e090b83022007000242e7904044005a7003201a170403022007002f41a170404400157000001a090b86022006000342e08088002bb57000341217878202200700000120808800765a6000342e080626822007
  | 7, 1, 10 => 0x242e080883c001c7000242e7904044001c7000001a17040449215600034121708e2800197000001aab0b82022006000342e0806044003e700034121708800921970003412a60b84400197000342e080880032157002f41a090b82000487000001217040440026600034e6170404400157000341217178440019700000120808800383b60024c1a0904044160070003412170404400b17
  | 7, 1, 11 => 0x3412730b82000487002d81a090b820224970003412174584400357000379e090b82022007000342ee004030220070003412170469022007000342e080622c220070003412a00404416007001181a17040441e00700034121704044923b70003412080883c003b700034121704044010c700034127904044003b70003413e80b8202200700035c41704044001570003412170404493827
  | 7, 1, 12 => 0x3412174a8202200700034121704268224975b034121704044000380003592090b844001970000012173302022006000342e08088002a5a700035c4090b82000487000342e080883c00487000001a090b82092486000342e08088e000157000342e08088000615700034120823844003b70003413e90b8202200700034121704000901970000080090b820220060000012080882c005a6
  | 7, 1, 13 => 0x1a1706044001960003412170404400357000341217040446a0370003412174a8206c0070003412170414022007000001a17040441e006000341217040e0004870003412170400006487000341217d282000487000342f8604044001570000012080882c001c60003412e70b82022007003201a090b82022497000242e0808800b4987000008c090b8205a0060003412170403022007
  | 7, 1, 14 => 0x341217040447c497000341217040447e00700034121704044012270003544091782022007000341217040461600700037d6090b820220070003412170404416497000001a940b82000486000001a170404442006007a81a090b820220070003412080883c160070003412790404416007000358e090b82022497000342e080880038157000341217a60202200700034121704000905a7
  | 7, 1, 15 => 0x341217f6820220070003412170418c22007000341217e882022007000242e2f04044005a7000341217046d0220070003412170400038487000341217700202249700034125604044004870003412170422c224970003412170404400307000242e08088002a5a70003412173c8202220700034120823844160070003412170451822007000341273040440062700037d8090b82022007
  | 7, 2, 0 => 0x1181a170404400157000242e2f04044001c700034e6120b820220070003412080880076157000001a092b02022006000242e080880038157007bc1a090b8202200700035e417040441e0070004c121704044001c700034121704044013670003412170404400ce7002f41a090b84400197000342e08061d42200700037dc090b82022007000242e0808800925a7000242e0808800b5cb7
  | 7, 2, 1 => 0x324121704044005a70003413f00b8202200700034121704044004c700034121704000915570003412170404401bc70003592090b8207e007004281a170404400157002d81a0917820220070003412170404400c570003412730b844001970024c1a17040302200700034120808800923b70003412a604044003b7000242e0808800384970003544090b820220070003592090b820223e7
  | 7, 2, 2 => 0x1a130b82022006000002e0806044005a6007c41a090b82022007000342e084d12c220070003528090b8202200700034121704044016370000190a60b82022006000342e080883c0062700034121708800335f70003412560b820004870003540170403022007001181a090b820004870003412170438c2200700035c4090b84400197000342e080880090157000001a090b84492196
  | 7, 2, 3 => 0x3412080882c004970003412a60404416007000242e953302022007002d81a090b820220070000012170404400986006ec1a090b820220070003412080882c00157000341217618440019700034121708800325a7000001a097922c2200600035920904044003b7000001a170404400156000342e0808ed80015700324121704044001c7000341217088e0001970003412170880006197
  | 7, 2, 4 => 0x2f4121704044005a7000342e08060441e0070000126090b91c22006000342e790403022007000342e95040441e007000341217088003819700037e6090b8202200700034121704044006c7007c81a090b82022007000001a090b820004860003412173c83022007000001a090202022006000001a0806044003b60003412170880032c27000341217042b822007000002e0806044001c6
  | 7, 2, 5 => 0x3412a00b82022497000001a093982022626000342e082383022007002d41217040440049700035e41704044001570003412170404401037000342e080883c00357000001ae20b8201e0060003412172383022007003201a090b82022007000342e080604442007000001a1704044007160024c1a090b82022497000341217042682200700035c4095c820220070003412170426822037
  | 7, 2, 6 => 0x34121704044003e70003412170412c2200700388121704044005a7000341279228202200700000121704044925a6000001a170403c000360006c1a090404416007002f41a0904044003b7000242e0808800325a7003201a090b90822007002f4121704044001c70003412170880033717000001a090b9e470006000358e090b8202200700024e61704044005a70003592090404416007
  | 7, 2, 7 => 0x242e08088e0005a7000242e0808800065a7000242e080880038197000341208218441600700034121704044006b700034127304044003b7001181a090b8440019700024e61704044001c7000001a170404400c1600037ec090b8202200700034121704047ea007000001a090404400b160003412170408822007000001a0806044160060003412f20b82000487007d01a090b82022007
  | 7, 2, 8 => 0x36090b8202200600034133a0b82022007000354417040441e0070003412170880090197000242e79128202200700024e6640b8202200700035c40904044003b7002d81a093982022007000001a0904044923b600388121704044001c70003592090b9e022007000342e08088b41e00700000121704044384960003412170404401be7000342e0808800c415700034120808800323b7
  | 7, 2, 9 => 0x7e01a090b82022007000242e0808800b5f770003413180b82022007000001ad70b82022006000341208088e0003b7002f41a090404416007000001a120b8202200600034120808800063b7000242e08088e0001c700034121704000c4487000242e08088003803700035c2090b82022007000001a1727020220060003412170880032a57000341217040441e4970003412173c82022497
  | 7, 2, 10 => 0x1a0904044164960003413830b82022497000342e080604400497000354c1704030220070003412080882c0019700034121704044002b7000342e2f0403022007000341217041082200700034127304044160070003412170453822007000342e080604400157000342e9504044001570003412170404401287000001a090b8440019600034120808800765a70003412170411c22497
  | 7, 2, 11 => 0x342e08570441e0070003412174a820223575b0341217040440035800035e6090b820220070003412170403000487002d81a17040441e0070003412174a8200048700034121778020220070003412170404401e37000001a095002016006000352e090b82022007000342e08088006a157000342e080883c003b700035c4090404416007000242e0808800b5dc700034120808800383b7
  | 7, 2, 12 => 0x1a095c82022006000341217040602200700035921704030220070003412170442c00487000342e084d0441e007000016a090b820224960003412080882c005a70003412f20b84400197000341217040006a487000341217047e82200700118121704044005a7007e41a090b82022007000001a170403c004860003412080882c700070003412080882c00037000001a970b84400196
  | 7, 2, 13 => 0x3412170426800037000358e17040441e0070003413020b82022007001181a0904044003b70003413380b8202200700118121704044001c7000341217044b022007007001a090b82022007000342e08088b400157000242e0808800905a7000017a090b820221c60003413fb0b8202200700034121704044002070024c1a090b82022007003201a17040441e0070003412080880077dd7
  | 7, 2, 14 => 0x1a090b8207e00600034121717820224970003412170404401fd700037f8090b82022007000001a090b89c22006000001a170604400356001181a900b8202200700034121704044921570003544170404400157000242e0808800b5e070003412a00b820220070003412ab0b8202200700034121704044938e7000342e080883c16007000342e080883ee80070003412080882c001c7
  | 7, 2, 15 => 0x3544090b82000487002781a170403022007000342ee0040441e007002d812170411c220070003412170402c00037000001a092b02000486000342e08458441e00700034120808800903b7000341217040b400487000242e0808800384870003412a60b8202249700000121704044005a6000342e080883c003e700034121708800c4197000342e08088002ac570003412170404401a37
  | 7, 3, 0 => 0x3592090b82022497001181a0904044160070003544c90b82022007000001a900b82022006000342e0808800761570003412170404401fe7000001a0904044003b6002f41a17040302200700000121704044001c600000121704044380360003413000b820220070003412080880077e170003412178902022007000001a092f82022006000001b010b820220060003412170404401bf7
  | 7, 3, 1 => 0x24081704044001c7000016c097002022006000342e080604400197000341217040448800700025e41704044005a700034e6170403022007000342e0806414220070003528090b820004870003412170404442007000001a174382022006002d81a17040440015700034121706044001970003412174a844001970000012640b82022006000341217040441e0070003412173c82022007
  | 7, 3, 2 => 0x3684090b8202200700035c417040302200700034121704000903b70003412170404400ca7000341217088006a19700034121704044008a70003412080882c00487000001a1704030224960003592093382022007000001a170400090156000001a170883c00196
  | 8, 0, 0 => 0x68242e080880038e0d0485c101100169c1a090b82022380038341217040440003706b8812170404400e00068242e080892581a090b82022000cb83412730b820220075e83412170404400e000685c100c0880181ac90485c101100383412170404400497068254c170404400e0d0485c5e0808801c1a090b82022000ab8001a090404416006
  | 8, 0, 1 => 0x68242e084d04400e00068242e080012196c0d0485c1011003834121704044003b7000342e08088002ac0d510242e0808801c1a090b820222d00383412170404400357000342e080883c00c0d0485c100c08801c1a090ba5410110038341217040440062706825e4170404400e00068242e080880181a090b82022002439181a090b82022007
  | 8, 0, 2 => 0xd0485c104708801c1a090b820220f00383412173c820220070003412080880076c000485c101100071800090b82022002d303412a00b820220074983412170404400e00068242e110006581a090bb80101100383412170422c22007068242e08088007ce0d0485c101105801c1ac70485c1011003b201a090b82022007
  | 9, 0, 0 => 0x1a090b82022006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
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
  | 0, 0 => 0xc30c600703b0000000000000000000000000000000000000000000000000000c38001c7800000000000000000000000000000000000000000000000000000003c3dc6300c800000000000000000000000000000000000000000000000000000fc3fc7f80fc0000000000000000000000000000000000000000000000000000000000000703b00000000000000000000000000000000000000000000000000000300000600000000000000000000000000000000000000000000000000000000300d00300c8000000000000000000000000000000000000000000000000000000c30c789f37f
  | 0, 1 => 0x33400036700000000000000000000000000000000000000000000000000000003f70c63670000000000000000000000000000000000000000000000000000000fffffe0000000000000000000000000000000000000000000000000000000000c38001c780000000000000000000000000000000000000000000000000000000300d00300c80000000000000000000000000000000000000000000000000000000000000703b0000000000000000000000000000000000000000000000000000fff001fff0000000000000000000000000000000000000000000000000000000c38e31c78f3c
  | 0, 2 => 0xfc0fc1f80fc000000000000000000000000000000000000000000000000000000f30c60600000000000000000000000000000000000000000000000000000000000ffe000fff0000000000000000000000000000000000000000000000000000030c20060c380000000000000000000000000000000000000000000000000000fff0c7fff0000000000000000000000000000000000000000000000000000000fc3001f9f0000000000000000000000000000000000000000000000000000000334d28367cbb00000000000000000000000000000000000000000000000000000c30c6000000
  | 0, 3 => 0xc3c239cff37f00000000000000000000000000000000000000000000000000003c3001b9f000000000000000000000000000000000000000000000000000000033400036700000000000000000000000000000000000000000000000000000000c30c60000000000000000000000000000000000000000000000000000000000fffffe300c800000000000000000000000000000000000000000000000000000000c01818f3c00000000000000000000000000000000000000000000000000003c71ce3870c30000000000000000000000000000000000000000000000000000c38e30060c38
  | 0, 4 => 0x30c21878f3c0000000000000000000000000000000000000000000000000000f3cf39ffffff0000000000000000000000000000000000000000000000000000f3cf380000000000000000000000000000000000000000000000000000000000ffffffff8fc40000000000000000000000000000000000000000000000000000300d00307cbb0000000000000000000000000000000000000000000000000000c00e01c18f3c0000000000000000000000000000000000000000000000000000030000060000000000000000000000000000000000000000000000000000000000000181f33f
  | 0, 5 => 0xfc0001f8000000000000000000000000000000000000000000000000000000000c30c789f3400000000000000000000000000000000000000000000000000000334d2800000000000000000000000000000000000000000000000000000000000c00c188737b00000000000000000000000000000000000000000000000000000c300189f03b00000000000000000000000000000000000000000000000000003f7dee00000000000000000000000000000000000000000000000000000000003c7ffe387fff00000000000000000000000000000000000000000000000000003c0dc1b80fc0
  | 0, 6 => 0xcff2ffcff37f0000000000000000000000000000000000000000000000000000030c20067c3b000000000000000000000000000000000000000000000000000000000181833c0000000000000000000000000000000000000000000000000000c38211c7830400000000000000000000000000000000000000000000000000003342d636734400000000000000000000000000000000000000000000000000000f3ce60e0c780000000000000000000000000000000000000000000000000000334d28300c8000000000000000000000000000000000000000000000000000000c30c7880340
  | 0, 7 => 0x33400036703b00000000000000000000000000000000000000000000000000000c300189f0000000000000000000000000000000000000000000000000000000fc0fc0300c800000000000000000000000000000000000000000000000000000fc003ff8003f000000000000000000000000000000000000000000000000000003f03e07f03f00000000000000000000000000000000000000000000000000003341083670830000000000000000000000000000000000000000000000000000cfbef64e7c430000000000000000000000000000000000000000000000000000030c20060c38
  | 0, 8 => 0xc38e300000000000000000000000000000000000000000000000000000000000fffffe367cbb0000000000000000000000000000000000000000000000000000f00f01f00f800000000000000000000000000000000000000000000000000000334d2800703b00000000000000000000000000000000000000000000000000003c3dc7b9ffff0000000000000000000000000000000000000000000000000000c38e31c780000000000000000000000000000000000000000000000000000000f3cf38367cbb0000000000000000000000000000000000000000000000000000fff0c6000000
  | 0, 9 => 0x3c7e30387f3c0000000000000000000000000000000000000000000000000000f3c001f7f000000000000000000000000000000000000000000000000000000030bd16318c840000000000000000000000000000000000000000000000000000fcf3dff9f3c700000000000000000000000000000000000000000000000000003f7001bff00000000000000000000000000000000000000000000000000000003c7dee387cfb0000000000000000000000000000000000000000000000000000f3cf38760c800000000000000000000000000000000000000000000000000000ccb2d7c98344
  | 0, 10 => 0xc30c789f0000000000000000000000000000000000000000000000000000000fcbfd7f98fc40000000000000000000000000000000000000000000000000000fffffe7e0cc00000000000000000000000000000000000000000000000000000c38e303870c300000000000000000000000000000000000000000000000000003f70c600000000000000000000000000000000000000000000000000000000003f700036700000000000000000000000000000000000000000000000000000000c30c189f3400000000000000000000000000000000000000000000000000000334d29b7ffbf
  | 0, 11 => 0xcc0ec1c80f4000000000000000000000000000000000000000000000000000003340003670000000000000000000000000000000000000000000000000000000334d280000000000000000000000000000000000000000000000000000000000304109b183bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000fc3fc6300c800000000000000000000000000000000000000000000000000000ccbd29c98cbb
  | 0, 12 => 0xfc00c1f803400000000000000000000000000000000000000000000000000000cfbef60000000000000000000000000000000000000000000000000000000000c38001c783000000000000000000000000000000000000000000000000000000fc3fc600000000000000000000000000000000000000000000000000000000003f7dee367cbb00000000000000000000000000000000000000000000000000000c00c18803400000000000000000000000000000000000000000000000000000fcf3de7870c300000000000000000000000000000000000000000000000000000c3f3989fc80
  | 0, 13 => 0xc30c6760c80000000000000000000000000000000000000000000000000000003000006703b0000000000000000000000000000000000000000000000000000fff000000fff00000000000000000000000000000000000000000000000000003c7ffe387fff0000000000000000000000000000000000000000000000000000fffffe7e7cc300000000000000000000000000000000000000000000000000000c30c7ffffff0000000000000000000000000000000000000000000000000000334d28367c800000000000000000000000000000000000000000000000000000c38211c78000
  | 0, 14 => 0xc07e0fc07f030000000000000000000000000000000000000000000000000000c381cfc780c30000000000000000000000000000000000000000000000000000c00001c000000000000000000000000000000000000000000000000000000000330d00360c800000000000000000000000000000000000000000000000000000fc3fc7f9ffff0000000000000000000000000000000000000000000000000000c38001c783040000000000000000000000000000000000000000000000000000ccbfffc98fff00000000000000000000000000000000000000000000000000000c300189f33f
  | 0, 15 => 0x3c0dc0300c800000000000000000000000000000000000000000000000000000f0c319f1f387000000000000000000000000000000000000000000000000000003000187833c0000000000000000000000000000000000000000000000000000fc0fc007f03f0000000000000000000000000000000000000000000000000000c0821040703b0000000000000000000000000000000000000000000000000000c38e300000000000000000000000000000000000000000000000000000000000f3cf39f7ffbf0000000000000000000000000000000000000000000000000000c38001c7833c
  | 1, 0 => 0xcfb001cff0000000000000000000000000000000000000000000000000000000334d29c98344000000000000000000000000000000000000000000000000000003000187800000000000000000000000000000000000000000000000000000003f7defbf8fc40000000000000000000000000000000000000000000000000000fcf3dff983c40000000000000000000000000000000000000000000000000000000c00007c3b0000000000000000000000000000000000000000000000000000334d28060c3800000000000000000000000000000000000000000000000000000fc0f98e0340
  | 1, 1 => 0xf3c0c676037f0000000000000000000000000000000000000000000000000000000c00000c0000000000000000000000000000000000000000000000000000003c3dc60000000000000000000000000000000000000000000000000000000000ffff380000000000000000000000000000000000000000000000000000000000c00e01c00f0000000000000000000000000000000000000000000000000000000c00c189837c000000000000000000000000000000000000000000000000000003000006700000000000000000000000000000000000000000000000000000000c30c7818000
  | 1, 2 => 0xfff1cffff0c30000000000000000000000000000000000000000000000000000f00d01f00c800000000000000000000000000000000000000000000000000000cfbef7cfff7f0000000000000000000000000000000000000000000000000000fff2d7fff3440000000000000000000000000000000000000000000000000000ffffffc78f3c0000000000000000000000000000000000000000000000000000cfb2d7cf83440000000000000000000000000000000000000000000000000000c08211c183040000000000000000000000000000000000000000000000000000fff000367000
  | 1, 3 => 0xffe000cbb0000000000000000000000000000000000000000000000000000ffffffc780000000000000000000000000000000000000000000000000000000000fe8000ffb0000000000000000000000000000000000000000000000000000334d28367cbb0000000000000000000000000000000000000000000000000000c00001c1800000000000000000000000000000000000000000000000000000003f7defbfffff00000000000000000000000000000000000000000000000000003c71ce387000000000000000000000000000000000000000000000000000000000000189f37f
  | 1, 4 => 0xfffffe3670000000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000000000003c70003870000000000000000000000000000000000000000000000000000000c38e31c78fff0000000000000000000000000000000000000000000000000000fff211fff3040000000000000000000000000000000000000000000000000000ffffc1ffffc000000000000000000000000000000000000000000000000000000c00c189f37f0000000000000000000000000000000000000000000000000000ff4fe9fe7ffb
  | 1, 5 => 0xc38e31c60f3800000000000000000000000000000000000000000000000000003f70c7bff37f0000000000000000000000000000000000000000000000000000fff00ffff0030000000000000000000000000000000000000000000000000000fff1cffff0000000000000000000000000000000000000000000000000000000ff4001fe70000000000000000000000000000000000000000000000000000000334d00367cbb000000000000000000000000000000000000000000000000000003f00607f03f0000000000000000000000000000000000000000000000000000fff001fe7000
  | 1, 6 => 0xfff0c7fff3440000000000000000000000000000000000000000000000000000fffffff80fc00000000000000000000000000000000000000000000000000000fffffe760c800000000000000000000000000000000000000000000000000000fffffe360c8000000000000000000000000000000000000000000000000000000c3ffe000fff0000000000000000000000000000000000000000000000000000ffc001fff000000000000000000000000000000000000000000000000000000003402806703b00000000000000000000000000000000000000000000000000003f70003e7000
  | 1, 7 => 0xc0fff880fff0000000000000000000000000000000000000000000000000000fffffe00703b0000000000000000000000000000000000000000000000000000ffffff89f37f0000000000000000000000000000000000000000000000000000300d01ffffff0000000000000000000000000000000000000000000000000000c38e01c78f3c0000000000000000000000000000000000000000000000000000c38e31c7ff3f0000000000000000000000000000000000000000000000000000fc0d01f80c800000000000000000000000000000000000000000000000000000fff017fff004
  | 1, 8 => 0xfffe31ffff3c0000000000000000000000000000000000000000000000000000fcfffff9ffff0000000000000000000000000000000000000000000000000000000e30000f3c0000000000000000000000000000000000000000000000000000c38e3006000000000000000000000000000000000000000000000000000000003f7dee3e7cfb00000000000000000000000000000000000000000000000000003041083070830000000000000000000000000000000000000000000000000000000d28000cbb00000000000000000000000000000000000000000000000000000c3ffe080fff
  | 1, 9 => 0xfff03ffff0000000000000000000000000000000000000000000000000000000f3cffe760fff00000000000000000000000000000000000000000000000000000c30c78983440000000000000000000000000000000000000000000000000000fffffe460c000000000000000000000000000000000000000000000000000000fffffe0600000000000000000000000000000000000000000000000000000000000f38000c800000000000000000000000000000000000000000000000000000fff0c7fff37f0000000000000000000000000000000000000000000000000000fffffffff000
  | 1, 10 => 0xfff0c1fff3400000000000000000000000000000000000000000000000000000f00f00700c800000000000000000000000000000000000000000000000000000fffffe060c3800000000000000000000000000000000000000000000000000003f71ce3e70c30000000000000000000000000000000000000000000000000000000001cfff7f0000000000000000000000000000000000000000000000000000fc0fc1f87ffb0000000000000000000000000000000000000000000000000000000f38000fff0000000000000000000000000000000000000000000000000000007ffe007fff
  | 1, 11 => 0xc38e31c78f000000000000000000000000000000000000000000000000000000fc3fc7f98fc40000000000000000000000000000000000000000000000000000fcbfc1f98fc00000000000000000000000000000000000000000000000000000304ffe300fff0000000000000000000000000000000000000000000000000000fffffe4000000000000000000000000000000000000000000000000000000000300fc0300fc00000000000000000000000000000000000000000000000000000334d2836703b0000000000000000000000000000000000000000000000000000f3cf38000000
  | 1, 12 => 0xff8001ff8000000000000000000000000000000000000000000000000000000003cffe060fff0000000000000000000000000000000000000000000000000000c38001c783000000000000000000000000000000000000000000000000000000330d20367cbb0000000000000000000000000000000000000000000000000000f3cf38767cbb0000000000000000000000000000000000000000000000000000fffd29fffcbb0000000000000000000000000000000000000000000000000000ffff39ffffbf0000000000000000000000000000000000000000000000000000fc0fc0000000
  | 1, 13 => 0xcfb0c7cff37f0000000000000000000000000000000000000000000000000000c30001c600000000000000000000000000000000000000000000000000000000fc7fcff80fc00000000000000000000000000000000000000000000000000000000fc6000fff0000000000000000000000000000000000000000000000000000fc0fc1f98fc00000000000000000000000000000000000000000000000000000f3cf39ff8fc40000000000000000000000000000000000000000000000000000cff2ffcf83440000000000000000000000000000000000000000000000000000c38e31c18f3c
  | 1, 14 => 0x3c71ce0000000000000000000000000000000000000000000000000000000000ccb2d7c983440000000000000000000000000000000000000000000000000000c08e31c18f3c0000000000000000000000000000000000000000000000000000fff0000600000000000000000000000000000000000000000000000000000000fffe31fff0000000000000000000000000000000000000000000000000000000ff8ff1ff8ffc0000000000000000000000000000000000000000000000000000fff109fff0830000000000000000000000000000000000000000000000000000cfbe31cfff3c
  | 1, 15 => 0x3c01c03800c00000000000000000000000000000000000000000000000000000cfb0c7c7800000000000000000000000000000000000000000000000000000000c30c789f37f0000000000000000000000000000000000000000000000000000cc00c1c803400000000000000000000000000000000000000000000000000000fff001cff0000000000000000000000000000000000000000000000000000000fcbfd7f80fc00000000000000000000000000000000000000000000000000000fffffe0600000000000000000000000000000000000000000000000000000000334d28367000
  | 2, 0 => 0xf38001f780000000000000000000000000000000000000000000000000000000cfb001cf80000000000000000000000000000000000000000000000000000000c380000000000000000000000000000000000000000000000000000000000000fff3dffff3c7000000000000000000000000000000000000000000000000000003c0380600000000000000000000000000000000000000000000000000000000ff8e31ff8f3c0000000000000000000000000000000000000000000000000000fff001c780000000000000000000000000000000000000000000000000000000fc7fcff87fc3
  | 2, 1 => 0xf3cf39f78fbc0000000000000000000000000000000000000000000000000000c38e30460c000000000000000000000000000000000000000000000000000000ffff39fffc800000000000000000000000000000000000000000000000000000f3c0007600000000000000000000000000000000000000000000000000000000ccb2d7c9f37f0000000000000000000000000000000000000000000000000000fffffe000fff0000000000000000000000000000000000000000000000000000000ffe0000000000000000000000000000000000000000000000000000000000cf80c1cf8340
  | 2, 2 => 0xc30e21c78f3c0000000000000000000000000000000000000000000000000000000001cff37f0000000000000000000000000000000000000000000000000000f3c0007670000000000000000000000000000000000000000000000000000000f3c001f780000000000000000000000000000000000000000000000000000000c3ce39c78f3c0000000000000000000000000000000000000000000000000000f3ce31f7ff3c0000000000000000000000000000000000000000000000000000fc3fc7f80fc00000000000000000000000000000000000000000000000000000000dee000fff
  | 2, 3 => 0x334000367000000000000000000000000000000000000000000000000000000003c03807f03f0000000000000000000000000000000000000000000000000000c00001c1833c0000000000000000000000000000000000000000000000000000ccb2d60000000000000000000000000000000000000000000000000000000000fff0c7fff04300000000000000000000000000000000000000000000000000003c71cff9f3c70000000000000000000000000000000000000000000000000000c38e31cf8f7c0000000000000000000000000000000000000000000000000000ff4d29fe7cbb
  | 2, 4 => 0x3c0dc0380cc00000000000000000000000000000000000000000000000000000fffe31c78f3c0000000000000000000000000000000000000000000000000000c38f39c78fbc0000000000000000000000000000000000000000000000000000000ef6000f7f0000000000000000000000000000000000000000000000000000fc8fd1f98fc400000000000000000000000000000000000000000000000000000c30c60800400000000000000000000000000000000000000000000000000000fffffe0800400000000000000000000000000000000000000000000000000000fff2c1fff340
  | 2, 5 => 0x3c00c1b8034000000000000000000000000000000000000000000000000000003f4001be70000000000000000000000000000000000000000000000000000000c38001c7f00000000000000000000000000000000000000000000000000000003f7d29bffcbb0000000000000000000000000000000000000000000000000000fff211fff0000000000000000000000000000000000000000000000000000000cfb001c78000000000000000000000000000000000000000000000000000000000000007f03f000000000000000000000000000000000000000000000000000000003e00003f
  | 2, 6 => 0xfff0c7fff04000000000000000000000000000000000000000000000000000000000003870c30000000000000000000000000000000000000000000000000000fff001f9f00000000000000000000000000000000000000000000000000000003c71ce387fff00000000000000000000000000000000000000000000000000003c70c63870430000000000000000000000000000000000000000000000000000c380000600000000000000000000000000000000000000000000000000000000fc30c7f9f37f0000000000000000000000000000000000000000000000000000fff0c7fff340
  | 2, 7 => 0xfffe300000000000000000000000000000000000000000000000000000000000fc0fd7f80fc400000000000000000000000000000000000000000000000000000c30c789f03b0000000000000000000000000000000000000000000000000000f34001f670000000000000000000000000000000000000000000000000000000c38e31878f3c0000000000000000000000000000000000000000000000000000fc0ffff80fff0000000000000000000000000000000000000000000000000000000fc0000fc00000000000000000000000000000000000000000000000000000fc3fc1f9ffc0
  | 2, 8 => 0x33400006000000000000000000000000000000000000000000000000000000000f3ce78fff7f0000000000000000000000000000000000000000000000000000cf8001cf80000000000000000000000000000000000000000000000000000000ff40003670000000000000000000000000000000000000000000000000000000fffffe7600000000000000000000000000000000000000000000000000000000fffd28367cbb00000000000000000000000000000000000000000000000000000c30c781f33f0000000000000000000000000000000000000000000000000000fc8fd1f80fc0
  | 2, 9 => 0xc38f39c78fbf0000000000000000000000000000000000000000000000000000334ffe367fff0000000000000000000000000000000000000000000000000000cc32c7c983440000000000000000000000000000000000000000000000000000f38f31f78fbc0000000000000000000000000000000000000000000000000000000ff0000ffc0000000000000000000000000000000000000000000000000000f3cf38360c800000000000000000000000000000000000000000000000000000fff001ff800000000000000000000000000000000000000000000000000000000ff0fe07f03f
  | 2, 10 => 0x3c71ce30708300000000000000000000000000000000000000000000000000003000003000000000000000000000000000000000000000000000000000000000ccb001c980000000000000000000000000000000000000000000000000000000fc4fc9f80fc00000000000000000000000000000000000000000000000000000ff8001c780000000000000000000000000000000000000000000000000000000cc3001c9f0000000000000000000000000000000000000000000000000000000000001f7ffbf0000000000000000000000000000000000000000000000000000f3c000367000
  | 2, 11 => 0x3c71ce0000000000000000000000000000000000000000000000000000000000334001b7f0000000000000000000000000000000000000000000000000000000000f38000fbf000000000000000000000000000000000000000000000000000000700e0070030000000000000000000000000000000000000000000000000000334d00367c800000000000000000000000000000000000000000000000000000ccb0c7c9834400000000000000000000000000000000000000000000000000000001ce0000c30000000000000000000000000000000000000000000000000000300000307000
  | 2, 12 => 0xfffffe000c8000000000000000000000000000000000000000000000000000003f40c1be73400000000000000000000000000000000000000000000000000000000f3e000cbf000000000000000000000000000000000000000000000000000003b03607f03f0000000000000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000c3ffe0000000000000000000000000000000000000000000000000000000000ff4fc1fe7fc00000000000000000000000000000000000000000000000000000300000300000
  | 2, 13 => 0x3702e07f03f0000000000000000000000000000000000000000000000000000000001fff37f0000000000000000000000000000000000000000000000000000fc0ffff80fc00000000000000000000000000000000000000000000000000000c38c21c78f3c0000000000000000000000000000000000000000000000000000334d28360cb80000000000000000000000000000000000000000000000000000fff001fff3440000000000000000000000000000000000000000000000000000c08ffe400fff0000000000000000000000000000000000000000000000000000fff001fff33c
  | 2, 14 => 0xff8fc1ff8fc00000000000000000000000000000000000000000000000000000ccbfffc98fc40000000000000000000000000000000000000000000000000000cc02c1c8034000000000000000000000000000000000000000000000000000003340000000000000000000000000000000000000000000000000000000000000fff001fff03b0000000000000000000000000000000000000000000000000000304d28307cbb00000000000000000000000000000000000000000000000000000c30c60870430000000000000000000000000000000000000000000000000000fc0fc1f98fc4
  | 2, 15 => 0xfff1c1fff0c00000000000000000000000000000000000000000000000000000000c20000c3800000000000000000000000000000000000000000000000000000c30c789837c00000000000000000000000000000000000000000000000000000c30c7c9f37f0000000000000000000000000000000000000000000000000000334d28067c3b0000000000000000000000000000000000000000000000000000000000760c800000000000000000000000000000000000000000000000000000fc0fc1f98ffc0000000000000000000000000000000000000000000000000000fc0001f98000
  | 3, 0 => 0xfff001fff0c30000000000000000000000000000000000000000000000000000c38fffc78fff0000000000000000000000000000000000000000000000000000fff039fff0000000000000000000000000000000000000000000000000000000fffffe3800c00000000000000000000000000000000000000000000000000000ffcff9fe0fc00000000000000000000000000000000000000000000000000000f00f00700c800000000000000000000000000000000000000000000000000000fffffe700c800000000000000000000000000000000000000000000000000000fff001fff000
  | 3, 1 => 0xff0001fe00000000000000000000000000000000000000000000000000000000334d28360c80000000000000000000000000000000000000000000000000000000bffe018fff000000000000000000000000000000000000000000000000000030000030703b0000000000000000000000000000000000000000000000000000fffffe30008000000000000000000000000000000000000000000000000000003c71cfb9f3ff0000000000000000000000000000000000000000000000000000f3cf39c78f3c0000000000000000000000000000000000000000000000000000f3cf38760c80
  | 3, 2 => 0xfff109fff0800000000000000000000000000000000000000000000000000000000ffe000f3c0000000000000000000000000000000000000000000000000000ffb001fff0000000000000000000000000000000000000000000000000000000f3cd29f7fcbb0000000000000000000000000000000000000000000000000000ff7001fff000000000000000000000000000000000000000000000000000000003f02807f03b0000000000000000000000000000000000000000000000000000fff001f7f0000000000000000000000000000000000000000000000000000000ffffffffffc0
  | 3, 3 => 0x334f38367cbb00000000000000000000000000000000000000000000000000000c300189f33c0000000000000000000000000000000000000000000000000000fff001bff0000000000000000000000000000000000000000000000000000000f3c001c780000000000000000000000000000000000000000000000000000000334c20367c3b0000000000000000000000000000000000000000000000000000fffffe3000000000000000000000000000000000000000000000000000000000c38e31c7833c00000000000000000000000000000000000000000000000000003c7ffe387cc3
  | 3, 4 => 0xfffc98fff000000000000000000000000000000000000000000000000000003f03e06703b0000000000000000000000000000000000000000000000000000cfbef7cf8f7c0000000000000000000000000000000000000000000000000000c38e3181833c000000000000000000000000000000000000000000000000000000b01601800400000000000000000000000000000000000000000000000000000f30018ff000000000000000000000000000000000000000000000000000000003c03807f03f0000000000000000000000000000000000000000000000000000334d28307cbb
  | 3, 5 => 0x3c31c63870c30000000000000000000000000000000000000000000000000000000ffe387fff00000000000000000000000000000000000000000000000000000002d60003440000000000000000000000000000000000000000000000000000cfb0c60000000000000000000000000000000000000000000000000000000000cc3ec7c9ff7f0000000000000000000000000000000000000000000000000000fff2d7fff00000000000000000000000000000000000000000000000000000000c30c788737b000000000000000000000000000000000000000000000000000033cd38367cbb
  | 3, 6 => 0xc38e31c78c3800000000000000000000000000000000000000000000000000000c3fff89ffff00000000000000000000000000000000000000000000000000000000c600037f0000000000000000000000000000000000000000000000000000c38e31c00f000000000000000000000000000000000000000000000000000000fc0001f8700000000000000000000000000000000000000000000000000000003ff1fe3e70c30000000000000000000000000000000000000000000000000000c38e31c78f3c0000000000000000000000000000000000000000000000000000330000360000
  | 3, 7 => 0x70000000000000000000000000000000000000000000000000000000000001c9834400000000000000000000000000000000000000000000000000000000018180000000000000000000000000000000000000000000000000000000c082104000000000000000000000000000000000000000000000000000000000ffffffc983440000000000000000000000000000000000000000000000000000ccb2d60000000000000000000000000000000000000000000000000000000000000001f9ffff0000000000000000000000000000000000000000000000000000fc0ff9f80fc0
  | 3, 8 => 0xffffffffffff0000000000000000000000000000000000000000000000000000cfbef789f37f0000000000000000000000000000000000000000000000000000ffffffcfff7f0000000000000000000000000000000000000000000000000000fffe01ffff0000000000000000000000000000000000000000000000000000003c71ce3870c30000000000000000000000000000000000000000000000000000000001bfffff00000000000000000000000000000000000000000000000000003041083000800000000000000000000000000000000000000000000000000000fffffe3870c3
  | 3, 9 => 0xfffd01fffc800000000000000000000000000000000000000000000000000000fffc21fffc380000000000000000000000000000000000000000000000000000fffef7ffff7f0000000000000000000000000000000000000000000000000000ffffc1f80fc00000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000c30e21c60f380000000000000000000000000000000000000000000000000000cf8ef1cf8f7c0000000000000000000000000000000000000000000000000000fff001f80000
  | 3, 10 => 0x3f7def89f37f0000000000000000000000000000000000000000000000000000ff4fe9f80fc00000000000000000000000000000000000000000000000000000ffffff89f0000000000000000000000000000000000000000000000000000000330d20360cb80000000000000000000000000000000000000000000000000000fc3fc789f37f0000000000000000000000000000000000000000000000000000ff4fe8367cbb0000000000000000000000000000000000000000000000000000cfbef7c78f3c000000000000000000000000000000000000000000000000000003f03e000000
  | 3, 11 => 0xffffffbfffff0000000000000000000000000000000000000000000000000000ffbff7ffffff000000000000000000000000000000000000000000000000000003f00007f0000000000000000000000000000000000000000000000000000000000000367cbb0000000000000000000000000000000000000000000000000000c38e01c78f000000000000000000000000000000000000000000000000000000ffffc7ffffff0000000000000000000000000000000000000000000000000000ff7fefffffff0000000000000000000000000000000000000000000000000000ffffff81833c
  | 3, 12 => 0xfffffffffcbb0000000000000000000000000000000000000000000000000000ff8ff1c78f3c0000000000000000000000000000000000000000000000000000ffffffc00f000000000000000000000000000000000000000000000000000000fffffffff37f000000000000000000000000000000000000000000000000000003803007803c00000000000000000000000000000000000000000000000000003f4de9be7ffb000000000000000000000000000000000000000000000000000000300601f03f0000000000000000000000000000000000000000000000000000000001c78f3c
  | 3, 13 => 0xffffff8803400000000000000000000000000000000000000000000000000000ffffc1fff0000000000000000000000000000000000000000000000000000000f34f29f67fbb0000000000000000000000000000000000000000000000000000fffd29fff0000000000000000000000000000000000000000000000000000000fff0c789f37f0000000000000000000000000000000000000000000000000000ffffffff8ffc0000000000000000000000000000000000000000000000000000ff8ff1f80fc00000000000000000000000000000000000000000000000000000fff00189f000
  | 3, 14 => 0x1f80fc00000000000000000000000000000000000000000000000000000fffdefffffff0000000000000000000000000000000000000000000000000000334c20367c380000000000000000000000000000000000000000000000000000ffffffffff3c0000000000000000000000000000000000000000000000000000fffff1fffffc0000000000000000000000000000000000000000000000000000fffffff7ffbf0000000000000000000000000000000000000000000000000000fffffff9ffff0000000000000000000000000000000000000000000000000000ffcff9ffffff
  | 3, 15 => 0xc30c781833c00000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000ffffe9fffffb0000000000000000000000000000000000000000000000000000ff0fe1fe0ff80000000000000000000000000000000000000000000000000000c38c21c78c380000000000000000000000000000000000000000000000000000fffffff800000000000000000000000000000000000000000000000000000000fffffffe7ffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5df7ff9bf7ff0000000000000000000000000000000000000000000000000000ebaeb5e79a340000000000000000000000000000000000000000000000000000fffffffd6fef0000000000000000000000000000000000000000000000000000fffffffd6fef000000000000000000000000000000000000000000000000000015556a9af5fb0000000000000000000000000000000000000000000000000000ebaeb5e79a340000000000000000000000000000000000000000000000000000b75d6afc6deb00000000000000000000000000000000000000000000000000005df7ff9bf7ff
  | 0, 1 => 0xb75800fef8100000000000000000000000000000000000000000000000000000fffffffffa360000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000b60d40fc2dc900000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000ebaeb5e79f3c
  | 0, 2 => 0xfe0fc1fc2fc90000000000000000000000000000000000000000000000000000ffffffe7da3600000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000fffffffffa360000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000b75d6afefdfb00000000000000000000000000000000000000000000000000005df7ff9967ef
  | 0, 3 => 0x290100000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000b75d6afef83200000000000000000000000000000000000000000000000000005df7ff0142260000000000000000000000000000000000000000000000000000fffffffd6fef0000000000000000000000000000000000000000000000000000ebaeb5e79f3c000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000ebaeb5e79f3c
  | 0, 4 => 0xebaeb5e79f3c0000000000000000000000000000000000000000000000000000a20800febdd90000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000eaaa95650a040000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000a30800e6981000000000000000000000000000000000000000000000000000005df7ff9bf7ff
  | 0, 5 => 0xfe0801fc280000000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000b75d6a00402200000000000000000000000000000000000000000000000000005d57eb9af7fb00000000000000000000000000000000000000000000000000005df56b9bf5fb0000000000000000000000000000000000000000000000000000ffffff014226000000000000000000000000000000000000000000000000000014514a1865cb0000000000000000000000000000000000000000000000000000fe0fc1fc2fc9
  | 0, 6 => 0x49f2bf03d2360000000000000000000000000000000000000000000000000000b75d6afefdfb000000000000000000000000000000000000000000000000000049a6b583973c0000000000000000000000000000000000000000000000000000ebaa95e79a140000000000000000000000000000000000000000000000000000b75a94fefa140000000000000000000000000000000000000000000000000000a30c20e69d380000000000000000000000000000000000000000000000000000b75d6afc6deb00000000000000000000000000000000000000000000000000005df7ff9967ef
  | 0, 7 => 0xb75d6afefdfb00000000000000000000000000000000000000000000000000005df0019bf0100000000000000000000000000000000000000000000000000000fe0fc1fc2fc90000000000000000000000000000000000000000000000000000fe083ffc2826000000000000000000000000000000000000000000000000000001f03e03d0360000000000000000000000000000000000000000000000000000b7594afef8d30000000000000000000000000000000000000000000000000000b6594a7c68c30000000000000000000000000000000000000000000000000000a30c20e69d38
  | 0, 8 => 0xebaeb50102240000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe0fc1fc2fc90000000000000000000000000000000000000000000000000000b75d6a9af5fb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaeb5e79a340000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff014226
  | 0, 9 => 0x1456b418672c0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000b6ad54fd2dcd00000000000000000000000000000000000000000000000000005cf3df1962c70000000000000000000000000000000000000000000000000000fff801fff810000000000000000000000000000000000000000000000000000014556a1865eb0000000000000000000000000000000000000000000000000000a20800640800000000000000000000000000000000000000000000000000000048a295010204
  | 0, 10 => 0x5df7ff9bf2360000000000000000000000000000000000000000000000000000feafd5fd2fcd0000000000000000000000000000000000000000000000000000a208006408000000000000000000000000000000000000000000000000000000ebaeb51922e50000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000fff801fff81000000000000000000000000000000000000000000000000000005df7c19bf7d90000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 11 => 0xfe0fc1fc2fc90000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000ffffff014226000000000000000000000000000000000000000000000000000049a6b583973c00000000000000000000000000000000000000000000000000005df7ff0142260000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000fffffffd6fef000000000000000000000000000000000000000000000000000048a56b0105eb
  | 0, 12 => 0xfe0fc1fc2fc90000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005c07c19827c9000000000000000000000000000000000000000000000000000014514a1860c300000000000000000000000000000000000000000000000000005df0019bf010
  | 0, 13 => 0x5df7ff654a260000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000fff8010145c900000000000000000000000000000000000000000000000000001457fe1867ef0000000000000000000000000000000000000000000000000000b6594a7c68c30000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000ebaa95e79a14
  | 0, 14 => 0xea5e8be44f0a0000000000000000000000000000000000000000000000000000eba94be798d30000000000000000000000000000000000000000000000000000ea0801e408000000000000000000000000000000000000000000000000000000b70d40febdd90000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaa95e79a14000000000000000000000000000000000000000000000000000048a7ff0107ef00000000000000000000000000000000000000000000000000005df7ff9bf7ff
  | 0, 15 => 0xfe0fc1fc2fc900000000000000000000000000000000000000000000000000005cf3df1962c70000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000fe0fc1029210000000000000000000000000000000000000000000000000000015556a9af5fb0000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaeb5e79f3c
  | 1, 0 => 0xfff801fff8100000000000000000000000000000000000000000000000000000b75d6a0040220000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000eaaa95650a04000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000b75d6ae6dd3a00000000000000000000000000000000000000000000000000005c07c19827c9
  | 1, 1 => 0xa20ffe640fef0000000000000000000000000000000000000000000000000000b60d40fc2dc90000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ea0e81e40f0800000000000000000000000000000000000000000000000000005da7f59bb7fd0000000000000000000000000000000000000000000000000000b75800fef81000000000000000000000000000000000000000000000000000005df7ff83d236
  | 1, 2 => 0xfff94bfff8d30000000000000000000000000000000000000000000000000000fe0d41fc2dc90000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffa95fffa140000000000000000000000000000000000000000000000000000ffffffe7df3e0000000000000000000000000000000000000000000000000000ebaa95e79a14000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000fff801fff810
  | 1, 3 => 0x7fe0007ef0000000000000000000000000000000000000000000000000000ffffffe7da3600000000000000000000000000000000000000000000000000000007ea0007eb0000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000014514a18600200000000000000000000000000000000000000000000000000000000009ab5d9
  | 1, 4 => 0xfffffffffa360000000000000000000000000000000000000000000000000000fff80101400000000000000000000000000000000000000000000000000000001450001860000000000000000000000000000000000000000000000000000000ebaeb5e79ffd0000000000000000000000000000000000000000000000000000fffa95fffa140000000000000000000000000000000000000000000000000000ffffc1ffffd900000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000ff5febfefffb
  | 1, 5 => 0xebaeb5e79f3c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff80bfff8120000000000000000000000000000000000000000000000000000fff94bfff8120000000000000000000000000000000000000000000000000000ff5801fef8100000000000000000000000000000000000000000000000000000b75d6afefdfb000000000000000000000000000000000000000000000000000001f03e03d0360000000000000000000000000000000000000000000000000000fff801fff810
  | 1, 6 => 0xfffa95fffa140000000000000000000000000000000000000000000000000000fffffffd6fef0000000000000000000000000000000000000000000000000000ffffff654a260000000000000000000000000000000000000000000000000000ffffff654a2600000000000000000000000000000000000000000000000000005df7ff0147ef0000000000000000000000000000000000000000000000000000fff801fff810000000000000000000000000000000000000000000000000000001502a02d0320000000000000000000000000000000000000000000000000000b75800fef810
  | 1, 7 => 0x5c07ff9827ef0000000000000000000000000000000000000000000000000000ffffff9bf7ff0000000000000000000000000000000000000000000000000000ffffff9bf7ff0000000000000000000000000000000000000000000000000000b60d40febdd90000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe0d41fc2dc90000000000000000000000000000000000000000000000000000fff815fff814
  | 1, 8 => 0xfffeb5ffff3c00000000000000000000000000000000000000000000000000005cf7ff1967ef00000000000000000000000000000000000000000000000000000006b400072c0000000000000000000000000000000000000000000000000000ebaeb5e79a340000000000000000000000000000000000000000000000000000b75d6afefdfb000000000000000000000000000000000000000000000000000014514a1860c3000000000000000000000000000000000000000000000000000000056a0005eb00000000000000000000000000000000000000000000000000000007fe0007ef
  | 1, 9 => 0xfff83ffff8360000000000000000000000000000000000000000000000000000a20ffe640fef000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000ffffff654a260000000000000000000000000000000000000000000000000000ffffffe7da3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffa36
  | 1, 10 => 0xffffc1ffffd90000000000000000000000000000000000000000000000000000b60d40fc2dc90000000000000000000000000000000000000000000000000000ffffffe7df3e0000000000000000000000000000000000000000000000000000b7594afef8d30000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000ff5febfefffb00000000000000000000000000000000000000000000000000000000000005c900000000000000000000000000000000000000000000000000000057fe0047ef
  | 1, 11 => 0xebaeb5e79f3c0000000000000000000000000000000000000000000000000000feafd5fd2fcd0000000000000000000000000000000000000000000000000000feafc1fd2fc900000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000b60fc0fc2fc90000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000a20800000000
  | 1, 12 => 0xffa801ffb81000000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000ebae81e79f180000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000fffd6bfffdfb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe0fc1000200
  | 1, 13 => 0xffffffffffff0000000000000000000000000000000000000000000000000000eb0801e698100000000000000000000000000000000000000000000000000000fe5fcbfc6fcb00000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000ffafc1ffbfd90000000000000000000000000000000000000000000000000000a20800640800000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000ebaeb5e79f3c
  | 1, 14 => 0x5df7ff014226000000000000000000000000000000000000000000000000000048a295010204000000000000000000000000000000000000000000000000000048a6b501072c0000000000000000000000000000000000000000000000000000fff801e7d8100000000000000000000000000000000000000000000000000000fffeb5fffa340000000000000000000000000000000000000000000000000000ffaff5ffbffd0000000000000000000000000000000000000000000000000000fff94bfff8d30000000000000000000000000000000000000000000000000000fffeb5ffff3c
  | 1, 15 => 0x1401401820c10000000000000000000000000000000000000000000000000000ffffffe7da3600000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000fe0fc1fc2fc90000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000feafd5fd2fcd0000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000b75d6afef832
  | 2, 0 => 0xffa801ffb8100000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000eba8010100000000000000000000000000000000000000000000000000000000fffbdffffad700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffaeb5ffbf3c0000000000000000000000000000000000000000000000000000fff801e7d8100000000000000000000000000000000000000000000000000000fe5fcbfc6fcb
  | 2, 1 => 0xebaeb5e79f3c0000000000000000000000000000000000000000000000000000a208006408000000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000a2080064080000000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000ffffff0147ef00000000000000000000000000000000000000000000000000000007fe0002260000000000000000000000000000000000000000000000000000ffafc1ffbfd9
  | 2, 2 => 0xebaeb5e79f3c00000000000000000000000000000000000000000000000000000000000290100000000000000000000000000000000000000000000000000000b75800fef8100000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000fffeb5ffff3c0000000000000000000000000000000000000000000000000000fe0fc1fc2fc900000000000000000000000000000000000000000000000000000007fe0007ef
  | 2, 3 => 0xb75d40fefdd900000000000000000000000000000000000000000000000000000000000290100000000000000000000000000000000000000000000000000000ebaeb5e79f3c00000000000000000000000000000000000000000000000000005df7ff0142260000000000000000000000000000000000000000000000000000fff94bfff8d3000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000ff5d6bfefdfb
  | 2, 4 => 0xb60d40fc2dc90000000000000000000000000000000000000000000000000000fffeb5e7df3c0000000000000000000000000000000000000000000000000000ebaeb5e79f3c00000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000feafd5fd2fcd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000fffa81fffa10
  | 2, 5 => 0xfe0fc1fc2fc90000000000000000000000000000000000000000000000000000ff5801fef8100000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000fffd6bfffdfb0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000fff801e7d8100000000000000000000000000000000000000000000000000000000000029010000000000000000000000000000000000000000000000000000000003e000026
  | 2, 6 => 0xfff801fff81000000000000000000000000000000000000000000000000000000000001820c10000000000000000000000000000000000000000000000000000fff801fff810000000000000000000000000000000000000000000000000000014514a1865cb000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000eba801e798100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 7 => 0xfffeb50142240000000000000000000000000000000000000000000000000000fe0fd5fc2fcd00000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000ff5801fef8100000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000fe0ffffc2fef00000000000000000000000000000000000000000000000000000007c00007c90000000000000000000000000000000000000000000000000000ffffc1ffffd9
  | 2, 8 => 0xb75800e6d8100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffa801ffb8100000000000000000000000000000000000000000000000000000ff5801fef8100000000000000000000000000000000000000000000000000000ffffff654a260000000000000000000000000000000000000000000000000000fffd6bfffdfb00000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000fe0fc1fc2fc9
  | 2, 9 => 0xebafffe79fff0000000000000000000000000000000000000000000000000000b75ffefeffff000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000ffaff5ffbffd00000000000000000000000000000000000000000000000000000007f40007ed0000000000000000000000000000000000000000000000000000a208006408000000000000000000000000000000000000000000000000000000fff801fff81000000000000000000000000000000000000000000000000000005df7ff03d236
  | 2, 10 => 0x14514a1860c30000000000000000000000000000000000000000000000000000b60d40fc2dc9000000000000000000000000000000000000000000000000000048a0010100000000000000000000000000000000000000000000000000000000fe0fc1fc2fc90000000000000000000000000000000000000000000000000000ffa801e798100000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000fff801fff810
  | 2, 11 => 0x14514a0040020000000000000000000000000000000000000000000000000000fff801fff81000000000000000000000000000000000000000000000000000000007fe0007ef000000000000000000000000000000000000000000000000000000500a0040020000000000000000000000000000000000000000000000000000b75d40fefdd9000000000000000000000000000000000000000000000000000048a295010204000000000000000000000000000000000000000000000000000000014a0000c30000000000000000000000000000000000000000000000000000b75800fef810
  | 2, 12 => 0xffffff0142260000000000000000000000000000000000000000000000000000ff5fc1feffd9000000000000000000000000000000000000000000000000000000003e000026000000000000000000000000000000000000000000000000000001f03e03d03600000000000000000000000000000000000000000000000000000000000005c900000000000000000000000000000000000000000000000000005df7ff0142260000000000000000000000000000000000000000000000000000ff5fc1feffd90000000000000000000000000000000000000000000000000000b60800fc2800
  | 2, 13 => 0x1f03e03d0360000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000fe0ffffc2fef0000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000fff801fff81000000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000fffeb5ffff3c
  | 2, 14 => 0xffafc1ffbfd9000000000000000000000000000000000000000000000000000048a29501020400000000000000000000000000000000000000000000000000004802810002000000000000000000000000000000000000000000000000000000b758000040000000000000000000000000000000000000000000000000000000fffd6bfffdfb000000000000000000000000000000000000000000000000000014556a1865eb000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000fe0fc1fc2fc9
  | 2, 15 => 0xfff941fff8d1000000000000000000000000000000000000000000000000000000042000052800000000000000000000000000000000000000000000000000005df7ff9bf7ff00000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000b75d6afefdfb00000000000000000000000000000000000000000000000000000000006408000000000000000000000000000000000000000000000000000000ffaff5ffbffd0000000000000000000000000000000000000000000000000000ffa801ffb810
  | 3, 0 => 0xfff801fff8d10000000000000000000000000000000000000000000000000000ebafffe79fff0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000ffffff1962e70000000000000000000000000000000000000000000000000000fe0fc1fc2fc90000000000000000000000000000000000000000000000000000a208006408000000000000000000000000000000000000000000000000000000ffffff654a260000000000000000000000000000000000000000000000000000fff801fff810
  | 3, 1 => 0xff0801feb8100000000000000000000000000000000000000000000000000000a20800640800000000000000000000000000000000000000000000000000000000a7fe0107ef0000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000ffffff01422600000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000ffffffe7df3e0000000000000000000000000000000000000000000000000000a20800640800
  | 3, 2 => 0xfff801fff81000000000000000000000000000000000000000000000000000000007fe00072e0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000fffd6bfffdfb0000000000000000000000000000000000000000000000000000fff801fff810000000000000000000000000000000000000000000000000000001f02a03d0320000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 3 => 0xb75d6afefdfb00000000000000000000000000000000000000000000000000005df6b59bf73c0000000000000000000000000000000000000000000000000000fff801fff8100000000000000000000000000000000000000000000000000000fff801e7d8100000000000000000000000000000000000000000000000000000b75d6afefdfb0000000000000000000000000000000000000000000000000000fffffffd6a260000000000000000000000000000000000000000000000000000ebaeb5e79f3c000000000000000000000000000000000000000000000000000014514a1860c3
  | 3, 4 => 0x7fe0007ef000000000000000000000000000000000000000000000000000001f03e03d0360000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000ebaeb583973c000000000000000000000000000000000000000000000000000000a0140100040000000000000000000000000000000000000000000000000000fff801fff810000000000000000000000000000000000000000000000000000001f03e03d0360000000000000000000000000000000000000000000000000000b75d6afefdfb
  | 3, 5 => 0x14514a1860c300000000000000000000000000000000000000000000000000000007fe1827ef00000000000000000000000000000000000000000000000000000002940002040000000000000000000000000000000000000000000000000000ffffff0142260000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffa95fffa1400000000000000000000000000000000000000000000000000005df7ff9bf7ff0000000000000000000000000000000000000000000000000000b75d6afefdfb
  | 3, 6 => 0xebaeb5e79f3c00000000000000000000000000000000000000000000000000005df7ff9bf7ff00000000000000000000000000000000000000000000000000000007fe0007ef0000000000000000000000000000000000000000000000000000ebaeb5e50f2c0000000000000000000000000000000000000000000000000000ff5801fef810000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000ebaeb5e79f3c0000000000000000000000000000000000000000000000000000b70800feb810
  | 3, 7 => 0x1550009af0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049a00183901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff014226000000000000000000000000000000000000000000000000000048a2950102040000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000fe0fc1fc2fc9
  | 3, 8 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffff9bf7ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffe81ffff18000000000000000000000000000000000000000000000000000014514a1860c30000000000000000000000000000000000000000000000000000000000febdd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff1962e7
  | 3, 9 => 0xfffd41fffdd90000000000000000000000000000000000000000000000000000fffc21fffd380000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffc1fd6fc90000000000000000000000000000000000000000000000000000000000feb8100000000000000000000000000000000000000000000000000000eb0ea1e69f380000000000000000000000000000000000000000000000000000ffaff5ffbffd0000000000000000000000000000000000000000000000000000fff801fd6800
  | 3, 10 => 0xffffff9bf7ff0000000000000000000000000000000000000000000000000000ff5febfc6feb0000000000000000000000000000000000000000000000000000ffffff9bf2360000000000000000000000000000000000000000000000000000b70d60febdf90000000000000000000000000000000000000000000000000000ffffff9bf7ff0000000000000000000000000000000000000000000000000000ff5febfefffb0000000000000000000000000000000000000000000000000000ffffffe7df3e000000000000000000000000000000000000000000000000000001f03e014026
  | 3, 11 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001f00003d0100000000000000000000000000000000000000000000000000000000000febdd90000000000000000000000000000000000000000000000000000ebae81e79f180000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff83d73e
  | 3, 12 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffaff5e79f3c0000000000000000000000000000000000000000000000000000ffffffe54f2e0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001a0340390340000000000000000000000000000000000000000000000000000ff5febfefffb000000000000000000000000000000000000000000000000000001f03e03d0360000000000000000000000000000000000000000000000000000000000e69d18
  | 3, 13 => 0xffffff9967ef0000000000000000000000000000000000000000000000000000ffffc1fffa100000000000000000000000000000000000000000000000000000ff5febfefffb0000000000000000000000000000000000000000000000000000fffd6bfff8320000000000000000000000000000000000000000000000000000ffffff9bf7ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffaff5fd2fed0000000000000000000000000000000000000000000000000000fff8019bf010
  | 3, 14 => 0xfc2dc90000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75c20fefd380000000000000000000000000000000000000000000000000000ffffffffff3e0000000000000000000000000000000000000000000000000000fffff5fffffd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 15 => 0x5df7ff83d73e00000000000000000000000000000000000000000000000000000104208295380000000000000000000000000000000000000000000000000000ffffebfffffb0000000000000000000000000000000000000000000000000000ff0fe1febff90000000000000000000000000000000000000000000000000000ebac21e79d380000000000000000000000000000000000000000000000000000fffffffd6a260000000000000000000000000000000000000000000000000000ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 511 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 511 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 511 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 511 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | 6 => 188
  | 7 => 131
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb719122ea5dbf5ee30612b19b1050848601111d7f6de80177777eed5e839c2d4a252f2d375aafd6374d7312
  | 6, 0 => 0x4f852c6d4b8302974aed9eef49ee7a4947c8c8b246c1b2c846a5a3af43b89a5d43a4ce5742676272417c5d42409f53bf40710ef03f8b2cfe3ebf5c103d4cb9023c394efb3b0fb5c53ac6befb37c160c6371fff3136287075347977813387c5c4336f124e334f6f9430b17a1b2c05dd8b2bf0eb492baecc1d2a4abc0b283a5cab2732949c25c57df720f0ba5620c3fe2c2039fdd71fe205301fbbaa661f511eb71d7550671d3ed48e1cc96ab41bdc203c1b30be7f1840c5c117f426001658ec561411bdaa13e23a6c13b13c8e1274662d126c23b30d8687440ca917e20c5be1980c12d1f909ebbc85073b32ce06a5dad805ecc2ee05eb79380566de440330b353
  | 6, 1 => 0xb53b688ab0b62913b0167aacaf81c9c5af06e4c4aeec9bcaae651889ad81abe0ad209d4facd99b96ac638bfaac1a3638ab94a992aa939139a8509654a70aed3fa4c46b8ca419dafba402fa5b9ed629319dccd3d09d1ecbc39c6f84c19c20890297f22063958dbf9b955a31f7931555ff902d5b0c8e6a85208d5a4cea8a7a9a9d88dd4a2e87c3af73861497468577e03685232668828431897f5b88137de64f3c7a2269da78b9448076c3c04673fbe2cc736c3eab71a877d970259ab46ff442ca6fa794de6fa458616ddc46256c5e9d6669c6068069904ec964f83f645ef5b1065e8bb1c25a75721d5a2cc3f458d7e684587a0b7455eed0d955e2737254306802
  | 6, 2 => 0xffe602bdfd76da79fba10950f9a8b337f9963cc4f94426f2f7b797d3f75d89f6f61649e1f56a71faf3c7c120f2cd7906ef8bcdfbee12c54dec6f887bebb11d6bea72c138ea3b5d21e95e0499e6527f1ce64c55b1e4e004dee4db98e8e458c67ce3676c3be1c8f40ade3480bcdde79403dcc9e4eedb2c04c2da71475dda337b5dd6985041d205b6aacfd6e79ecfd29977cf812201cec12179cdef7705cd9720e3cd4d4423c8b74ff0c7e07e8ac6fa342cc4d78a53c4374b3ac346522ec2c2898fc0c14aaebebd2cbbbd31a824bcd4bababc2067d6bbf07120bb3f33faba39020eb9653685b95247afb878f4a0b68d3f41
  | 7, 0 => 0x8eda536f8b8c33598a713de3831991368302b3d679ff8fe97831aaa375d4877f6f1f7e7a6c96dad26bf88c416bee9c076724e6de6608c41364f1090062df652162615f4b62125aeb5eec2d245bcd8fcd59bf3e13563d6c9d55e7a0d6538ed0be5310cae852e2f8d7526f455b51529dc450d632f74e31041e4def43ed4d2f3c8a4cfebf194c6505a34b8b4c2a47e56217479295b946d957714433319840fd5c893f1911403c05e1c63bbd9fd83b9517d933513a602cbbaac62563fe19250869ae25029ba324c4815c24bad1af23bebf21212bd5321ed943511c91f0b51957081117a485a0122bc8a90f88aeee0f52f7e705a02dba0402104d0346c6ec0122554d
  | 7, 1 => 0xfcd4c3e5f303c3f4f071128bf05ab396efb5a3deeee8ad45eeca28f2ec01c0ebebf3dd49eb781bb7e8f3ed30e7311744e3412cc1e010dfbade7c5035dd21c15adccedae9dc5b1b28dc06615adb7c6105db4ac3adda5e734ed982c8fbd916e5cfd7fdd228d2b37aa2ca94fea2c87c4895c708d5a6c68acfd0c4cca2acc3101f35c0a94172c09467eac08ae272c088584abfb0bb14bb5f66ffb8b93da7b6e02c80b37b151bb158ad0fb14a7c74b0bd8805afe37ca7af0a244eac584a90aa7319c3a86c13e6a5312b42a42a80b8a3dc3944a0e18795a022680c9f1d56679de491ff9dd97e959b2df4969b0a60c197941ecf966e67f094ffe11f938d511f91869cbe
  | 7, 2 => 0xff33d146fee73185fe971ab2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1081000000000108100000000010810000000001081000000000108100000000010810000000001081000000000108100000000010810000000001081000000000108100
  | 6, 0 => 0x10000000000001000000000000000000000000010000000000001000000000000100000000000000000000090100000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000010810000000000000000000000000000000000000000000000000000010000000000000
  | 6, 1 => 0x10000000000000000000000000100000000000000000000108100000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000108100000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001
  | 6, 2 => 0x100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000108100000000010810000000000000000000000000000
  | 6, 3 => 0x10000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000001081000000000000000000000000000000000000000010000000000000
  | 6, 4 => 0x1000000010810000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000001081000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000001081000000000000000
  | 6, 5 => 0x100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000010810000000000000000000000000001
  | 7, 0 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000
  | 7, 1 => 0x10000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001
  | 7, 2 => 0x10000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001
  | 7, 3 => 0x10000000000001000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000
  | 7, 4 => 0x100000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 263 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 263 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1294 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1280 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1294 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 811 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 811 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764835055758510080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75830__k10_aux

theorem PEqualNP.Outside.V_meta_75830__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764835055758510080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764835055758510080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75830__k10_aux.upper, PEqualNP.Outside.V_meta_75830__k10_aux.lower⟩
