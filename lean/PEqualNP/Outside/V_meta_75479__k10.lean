import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75479__k10_aux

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
def goal_31 : Nat := 0xe0a0a080e0a0a080e0a0a080e0a0a080e0a0a080e0a0a080e0a0a080e0a0a080
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a888e0a0a080e8a8a888e0a0a080e8a8a888e0a0a080e8a8a888e0a0a080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 13), (5, 21), (6, 7), (9, 13), (11, 15), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (20, 21), (22, 23), (22, 30), (25, 29), (26, 30), (27, 31), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 5, 5, 6, 9, 11, 12, 14, 14, 17, 19, 20, 22, 22, 25, 26, 27, 28, 28]
def r2sG : List Nat := [7, 7, 13, 21, 7, 13, 15, 13, 15, 30, 21, 23, 21, 23, 30, 29, 30, 31, 29, 30]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [5558159412487]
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
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000f83e000000000000000000000000000000000000000000000000000000000000c739e0000000000000000000000000000000000000000000000000000000000036b510000000000000000000000000000000000000000000000000000000000028c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0800000000000000000000000000000000000000000000000000000000000fc3e400000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000b6b53000000000000000000000000000000000000000000000000000000000006bdff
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 13), (5, 21), (6, 7), (9, 13), (11, 15), (11, 43), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (19, 51), (20, 21), (22, 23), (22, 30), (25, 29), (26, 30), (27, 31), (27, 59), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 5, 6, 9, 11, 11, 12, 14, 14, 17, 19, 19, 20, 22, 22, 25, 26, 27, 27, 28, 28, 33, 34, 37, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 35, 7, 13, 21, 7, 13, 15, 43, 13, 15, 30, 21, 23, 51, 21, 23, 30, 29, 30, 31, 59, 29, 30, 35, 35, 39, 45, 53, 39, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [40880406664461, 64017496149283, 66168888297246, 5614482039559, 40940401986837, 40914867064071, 30881438573342, 62905066070805, 59571820637470, 66220764368158, 15510104056583, 5614481515271, 5558597727501, 40940536206605, 40880406660877, 40880509424903, 66087636837133, 40914632181525, 40841668403981, 66203247511326, 62870706332429, 66087283394334, 3458407795975, 40730135043335, 40743068372231, 66168889218334, 40914313414421, 40914632183061, 40764493204743, 66087620381982, 59490567070471, 40841534186261, 40880408761613, 40879953676045]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 50
  | 5 => 375
  | 6 => 1141
  | 7 => 629
  | 8 => 37
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfaf159a9f93db9f7f4c5e98ee172ccf3deec9156d6ddce88d5a8f32bd3b20e91d2d1c51ecebdc361cca2e9b4bdb01a70bc8dba05ba626883b4d048769f5984039ca977829af5d7d087f7bb9182eced5b6ca8e24269c2466667fc627c64eb70b3620d175d60f94ca660613a5d5e3993ac5d7456b3552836c0532a558c4affe0b8463352f0419c273f40b473bc3fe8878d2d3c1ea02cce5eb12a5b78381b8113551ad2d54c19f8a755194073a218602a2f179c3bf00b8bb5f00a474046033e7f81021c1f1601b5c64d
  | 5, 0 => 0x274444eb270f0469266aac4c255b804d2507c2402478c81e239a041a23887ba02383583022d159c322bde31921f08d0920be19b3202215df201294251f1a107b1efd07ca1ef14fef1ebfba641d1a7d271b46bce91a926e3c1a4e37cd1a3ffdfb1a077bf219a7744418bfb067178df05a1702ee6916e47b0015d8d50f15c93a02156ea0c515544c29154f3edc146498cd1460125a1444a237127be1f011376c461124d13d1062f14610295d8c0f4ac8170d213aee0ca3b5de0c8f111a0afe27690aa3c04f0a2f86a30a28b39b0a238761093d9691090c4b1607093d2d06773f37062a2fc90287b243026b420c021c1f1601351ec30097dd91003c7e04001d12e5
  | 5, 1 => 0x4723daa646c8c1cc4640c26d4620119a45e314e345dae25645c744da457a831345518b2c45483ec344e6116044672700442698d14260e32442409963423deb95410febee40726122403327793e09e4493d0fcad53cf59fa73c9ac8103c7b26c03b8ebc5c3a3606e2397be51f394b9e7838f02e4438c90184389265da37b9bc983778e6a0355d1cd43544b6e634de5e1d34bb6d9f344c333c3420ed103402727433be8ab1339643973345b60632a9cc70327d5f7032429275320f06b230db56922e6e64012e281ddb2c878aec2c79a9c22c15e1a42c0119222bf34de62bdf50122bbb623c2b062a0a2a2d2ac72922bfcc28d7c188284f812027eb457027d59ad1
  | 5, 2 => 0x6cd2a9fc6ca8e2426c9d697a6bef7e7c6b66317b6b006ef06ae9e55e6a9627516a0153b269da4022686d9fcd685fbed4684e487f677ef21a67684d856755c4d566f2ffb06663bc5866604d64653603de640e433d63bf1ff1620b803f6042160b5f35d9555e3929085e2b8f705def06025d78924f5c9a46cd5c1d2cfc5bce23165ba574625afdb4565ae2b13a59df37c55926af8658b4d59657e9caf257e239dc5697595555b7c29d5523d782541f25c853b7ebcd5386328952044c1b513145d0509390355086f52c503225604fb718ac4db5585c4d0bc2944d05b0524cb0d6704c4554714bb894da4a81369d4a279e1449fe0af2488ae7494878325e47c00ac6
  | 5, 3 => 0x953ebe58942872f393edfbea9343bd6d92941563916f097f90eaaef490a8d8888f4176b68e7ab27e8d2a0d948cb23fb78c05c0668bcf277e8b6947678a9f11578a6d870d88cc35f6881d8a718794db2f875e654f871d2eb8863c04e4853ddfdb84c5c2df82f1deff817810f27f8736af7f8618617ef58d707e7e93557e20caeb7de467da7d77cdd27d2619c67c7518bc7bef51887be1a41c7b7a0ef77b30462f7a6958477a27951379fea032793eb5f378f95c1f77e6b10877bb07e3779ab57d76b27eac761753e974d2eb717470086d7447807b7400c9fa73cd00aa73b682ec7181b2f7712b5eb170d7f85d70d385a070948f1b6f6487a36eb124dd6cf2d8fe
  | 5, 4 => 0xc7c7e975c77a450ec764cedcc74ae4fdc56f7466c5300b50c4f4d7a6c38d2e4dc37de605c1dac15ec1087408c0beab40bfb5fa24bdd46967bc8dba05bbc07476bb54bfbdb99aefc4b897abfcb6816719b5a82bdcb434601db433ffc9b2ef8a1fb1eab012b1e2cc83b09f8979af68a533aec3b2bbae6a3eeead7aea03ad0831cbac882e07ac12ec11aac468efaa5e1026a7fed1d9a7b3694aa6cd8341a6502496a52e20eca4bde303a49c84e4a4034949a3fa1b0ea31a860fa2ff1743a227538ba0f34066a0c993849e68c2879d6e33679d6059709c800ffd9ba51f349ac9f35e9abf36939aad70ea99bd0b2a97b7913397a4e28997599805971fa0b396aeaeb3
  | 5, 5 => 0xfc7f7e85fbb6158efb3b5065faf159a9f93db9f7f5b0c4ecf2e7a72df0ebdb4ef08bdf91f047fa88ed3afeafec59630ee7f97a17e73d9162e5dcbd56e31c375ce22d262ae20ae290e1461f4edff948f9de56981fde1f4bc7ddde6f4cddcdfa88dd3dbd7fdd2f7e08dd1a5b1cdc3d13c4da8dcbd8d98bab6ad8a19c4cd8468259d7c182b5d608822dd57db245d576a88ad454e27bd41fedccd409178fd3f58b25d324c559d2b7c76bd214e2d1d1942577d077c500d04ac4cad02d7668cfe03bb4cf05734bcc4c8453cbe548a0cb9dee1bca5427f0ca218943c8373744
  | 6, 0 => 0x9296fa1090c4b1608fbb0f208e5298e08c0717608a714d308497536084071e00825945d08024c2607bf15ee079816f4071ebcc6070b6e2706b6b9590630c5f60573298d0567fa510544534b05406e200524aa2c051f8cb804a185c904547ac40438fa7d03f54c9103f082e203e8417903ca4ac603a5fe2f0390cf2f038afb13034974aa033ace8703380789032a2ffe02f5b12502d338cd02cb43c002c256eb02a877cd0295662e027b432e0240b0b9022760e602249c4401eb76ea01ccc7a901b7dd26018f91e4016a1125011fd1d6010598620104b42a00cc52f700be393e00b05d430084b00c007eb3880073a6c00047761600171e630010041b0005d6b3
  | 6, 1 => 0x133fdf2313067eaa127be1f0126c23b31212edd912126c6c11f4ba6d11e343ee1184e4d21182c6e91166e33211376c461113b361110c69a710fafe6d10d6ef0210d22585108dfb0010770cab0feca8e60fcbd60f0f97bb250f892d350f47b66e0f3c20c30f39231c0f2aadde0f156b9a0f0a2ca10ef689a20ed5b3350ed48efb0ecde01c0eccb7400ec214200ea563de0e3592780df4e02a0dc576640d8f57470d8687440d15d59f0cf9e6b40ce919930cdced490c8b4e210c76b2fc0c10da480bac83940b8dbacc0b486ca20b46444b0ae213d90a762c270a4b7ec00a3edfed0a28b39b0a0d2c480a077844097f42550962d24b095e84ee095641d2093f465f
  | 6, 2 => 0x1bcdde601b8989a61b4bbe1f1af080381ae554351adaf36e1ad82dc91a96d8ae1a9137701a3d0b5f1a16091a19d4ac3119d3a88a19b9c86819b22bfc1932068f19276f5218e2799218a1f77718917f94188b0b5618667dc9185e1bcc185ae160184ec8a0184d71d41841966d1840c5c1182d023218055b8e17f4260017e5a7ad17e26c3217dd0a3d178f9dc81789bd0c1783d36c178028051765f31f1763a33b1747cdcf173fcca6170095b516e53d6716b3fb31169c33e6167b58e816541029156f69b2153cb616148feb9a1487069a146dd678145e7f4914498cb914353874142f817c13e889c513e23a6c13cc3ac313b734db13b13c8e135afce01344de6f
  | 6, 3 => 0x25c76fe925c57df725b515bc25999f732553bf41253f8be524ad60e1243c4f6223e77ca623a8da942351182022e7c9ee22de102d22cb4d0d22b577c822a81639228dce74227eb023225a76ca222f74ff21f40ce021d6d25821bc88db219084bb218c77bb217ea9052142aef3212acd6b20f66ce220e5fe2620de48f320d3d93220b4a5ca2078670c2039fdd7201d075f2014b884200ea0b5200229dc1fe205301fbf3ceb1fb567301fa3d4321f6fe7501f154dd91f05ad4c1ed2190f1ec054711ea65d111e2957a11df565bf1de8e6291daf23d21d815c911d7550671d62fcac1d21fe5f1ceeaed11cdca4e31cc1c7601cb356241c4478291c05c4e21bdc203c
  | 6, 4 => 0x32e39889329818b03268995b32008a2931e578e531cf9c5931ce515f31be316231747fcf314fc4ae310d147d30d6f4ba30b17a1b3084bfb5307de0e03022a2f93020be7a2f7567432f4894ad2f364e4c2f299ce72f0761fb2ee5b6912ee44ebd2ee197fb2ea773e12e7df5f42e7596672e70df342e5a07312e3934a52e346ced2e2d1f6d2e281ddb2e00a7792dc3a2552d7eac952d47d4242cfd4cb22c9221e72c32b8762c05dd8b2baf016a2b48e6342b1dc0e02b1b09a12ad82ba32a410c032a2d2ac729b30458298caa2529676491292d1308285367de281cd8d627bf8f0327a2b1ad279dd7492726dd2e26c80b1626b4e9aa266faabc26288e0a26057a58
  | 6, 5 => 0x3e26d9273e12c7723dff82f63df392da3df2e0503d7b1e3a3d3209773d1009e13ccba3f23cc117773cafee803c904c443c153f903bcc4b8e3bc9815f3bc2caa43b8728983b3a508c3b1c0a203ae2a9193abe3cd43a728eb63a0064ae39f48b3c39f45ca439eff24439df606639d929c339d4ef2839a6d15b39955ad53980deed396b594f395f96ae394fcac6388da0e23822e8b537e92e0f37da38fa37a5ab2f378c998b36948cac36287075361820e735f050a63595bc223582312935389f9734d6594234d0681d34bd92e33456a4b4344e166f340c055d3408816d33f5467333eeb11b33be8ab133b311e93395cf3033888b013387c5c43385f8263342c8b8
  | 6, 6 => 0x4935818e4920d3dc48ef7a5e480017ee47ac8bfa47a969a647a37985479899714762397846706d70466a8462458feefb45542bf24554099d453591d2452859d6451d780b44fa104944e3171544de910e44d4d4f544a1d770446a5644441e71a943d5dff243cfd02243c7f36a43bcb8cd43a4ce57439f427d436b52c0433fa33f4323f83b42ed00d242d567a842a5c751421efd334215e98141f44f354197cdb1419260b741814761417e6812417c5d42411448a14103154f40f1111b40d19f57409f53bf40726122405d83e2404d2c624042a65f3fe05a443fd129013f4b285f3f313b653f12d8e73ebf5c103eb076c03ea34f7a3e832efd3e8136503e51fe3b
  | 6, 7 => 0x55e63f9755b40b45559b09525586900f557f5c91557784d655034bc254d7e45d547db453547d4b20547ca7b2544d5c36541f25c853b79f1453ac12f05383453b531b68d552e1023b522cd75c51f33a3851a3e3b1519c8994518ce16f514d96cf50fcb6f250d4a95c50337b984ff05f954fd63c634fb718ac4f6064b84ed591294ecd1a174eb4e2dd4eb232304e91b96f4e740dbe4e455e984e4076434e2ee3624d1090324d05b0524cf748a54cee62974cdd3a234cad02654c9e5ede4c3ac3c24be7f4694b3060ba4b2d2a544b225d2b4ab453ea4aa4fd714aa0170c4a993d914a974fec4a48324d4a19e0d64a0e520d49fe0af249534563494d6eaf49473550
  | 6, 8 => 0x602bb2d360253dbf6014a9d05ff996d25fe924465f8feac15f734c1e5f3c4a0f5f16df6a5ef83f6a5ecd75065ecd39a25ec6a52c5e8bb1c25e71f8f65df3c6e45ddfd9db5dd275755dc250ec5da62f275d9e8de65d9c46c95d915def5d03b9ec5cf2b5ff5c8e153c5bbb23a85b5840ee5b4dc5895b3a8c005b1d545e5b0f4bc15b0d29f55a85e4375a306ec759fa0c7559d2d77959cc583a59c39d8559af2fc25901f2e358fb905e58d7e68458bcfd23589b9a1a5884b1ee58814a3c57d2f2fe57be80f7578562665782006357480c425745e0fb5723a7df56f5484356d8587356c25b215697767c568c269a56882d2e563267f65630c6f7562b742b562333dc
  | 6, 9 => 0x6c5e9d666c39e43b6c195fe56c1448fb6be43f456ba2e3c56b7905a66b4274146b0fc37d6ae3ca936a962b246a6f6dc96a3b0f4869fdfe6a698d9ae06907c708689eda766844759b68374551681ddbe96817ae0e67ed7c896740b072671f3f6366e4cb6d66cfa9b56684d1f3667b89e2664ccf856624a08365eefe6965837c6a6539ae46653603de6515d9bc64ef0a7e64d018f3648c9298646d81726452eb0d6437af456412729763877279632c349262ef45bf62d8cb5d62aa246e628562b1623f3195622643676218be6a6218058a61ede05661d2dd3a61b265a1618359c8617feb5d6130f73c6117005560e1902460cdeb9260956ca7606dc522605cf992
  | 6, 10 => 0x7d9e80da7d73adbe7d6b27ea7c9dd4fe7c2a65757c1d2c577bbdeb377a92b2b77a1fcd917a1a3cad79b3ad54797ec6d17976ef16796c4bf6796125a87900588178f874f278d9184b78b54dc17891b1e4784a37a4781b8ab1781889cd77c76e4b779a8f9a7751c4e1772d50a8764d3db5760b20f27603a2dd75f2a47875d13e92758f1c53758c4baf74391d8f742c02fe73bdd48373b682ec73a80f3a7356bdfb71fe05ed71c71b6c71ad405471a8d4f071921cdc715da11470ed466970dba5827086eda07076a8a9706fc19e6ff14a9a6fcecbca6f45fdfc6f2dc9df6efc35346e87a2866e13b8366df384186d5d4dc16ce2bb5c6cd020406cb2bd2e6c8c6b61
  | 6, 11 => 0x8b047cde8ae435ad8a7a9db88a303c818a16205689f2d53c89f0de6989eee83e89cec5d1892cc57588fcfe5588f0913588b3a7e4888a4536886fe80b880cdd5b880a9cf587b9eaef8786dcb98779fbe086eeafff868b27da863c04e4862eae4f85a4a1268577d885856ebf55854e5c4684fccbd184c5c787849fcae684075be383a54d4683a276fb8341e6cc8335432c82f3bceb82e41c918277192482572dd2819b4b08816e5790815e3307814f43be8103242c80f382ad807da9b380396006803127a97fa1e4517f9e142e7f85629c7f5d02fb7f3bfced7ef23c477eed42a27ee2a92a7e6b005c7e1ebc347e180c1c7e068bf87de64f3c7de467da7dd241b9
  | 6, 12 => 0x98b5e8a798a9cde6988d0e0398210bea97228fd396fa210b96f5e42396d79cfa96bc370a96b5f5cb95d47bb295ce122595b99e2f9588eb7e958263799544b70b952250039501ace7946f1f6a943e93bf938c990d936f6a24934f2dc4934c35989309a0c392faf10f92b3968a92941563923784189223dc8591d7069f918b20139180cfe59129b3919124d90190fb286990f92fdc8fcae3268f8431c68f7d1bab8f6a7ab58f648a5d8f5b968a8f40cfbb8ec5c3078eaae5848e26e5f78dae30668da568f38d99e0858d7ea7078d7584e38d5a4cea8d46e99c8d2c30e48ce6acb38cb334728c851cd58c7613ab8c36af918c0b847c8bece6c98ba4dddf8b75b3cb
  | 6, 13 => 0xa9c61456a940276aa90c26a0a8fc3611a8c7d6e7a898adeca87daad0a81e9b5aa7a33dfea76b4f4da768b603a7454648a714e07ba6e386d1a6ddc8e7a6bf7766a6768364a60eee3fa5cc4276a5c52577a4bc745ba4aa9c84a406231da339f649a2c49d16a296fa28a1e31c9fa1745b98a13a62f5a0c6eeada09a887ca059fd58a02f98839f6861d19f67cab99f576eec9f2bfd249f2bc1ec9f18498f9eeb47399edd46329ea8900c9e950e899e78ef7e9e29a62d9e1316ff9d254ca89ca340909c7675b69c72a3fe9c6e691e9c50c0329bc6cc179b9ffdd59b5bb1f19b27740c9aa6da719a6cd13e99e91fd099d170c5998e8693998bcfd19934296a992c9f8b
  | 6, 14 => 0xbc8b9d4cbbdddb3ebbc07476bb9554cdbb61a7a0ba7e3122ba31685fba0a9c8eb93e8312b8e5230cb8a6e04ab8110a2fb7edea51b792a617b78baa2eb749d50ab72081edb71d2d87b6ef168db6b24ed4b5a0c1abb533f09fb4f26a23b4e027bcb46b1603b4081b57b3ae3899b34b2de9b31acafcb2cbd13ab2c52d47b2aa4fc4b2a179deb2a00218b2295fe2b1a7c4f6b08cacd4b084d519b06b403fb03b1c5fb0167aacaffe63c8afa76697afa4481faf5aa227ae158a96adce3011ad84fd33ad669aecad2c0b55ad1cd224acbd3eedac9a31b2ac142108abac13d5ab42051eab3644beaac468efaa9b5389aa939139aa8a921aaa4ba25eaa3034f1a9f88fb9
  | 6, 15 => 0xd03db7cad0122555d000bef7cffd159fcf9d6ffdcf6ae6fbce978d00ce4103fecd216d2dcd054e22cc98182ccc7d1510cc68b3bfcc43ba15cc3dbb03cbebf870cb6de911cb5b9707cb1a2b04cb029112caeb844cca77f1c2ca2c216cc89b3aa8c895a397c8897092c80b3e80c802f5cdc6efaa1ec622b061c484c5f5c4596798c430c904c406c3f6c3ac2ab9c3a85e1ec3a6712dc37de605c33ab815c3248b03c2d474bfc28ba3fdc1438dfbc12a8239c11e285ec0f3e5dac0c5fa01c0c020cbc0aefa8cc060a091c0108af3c00bab3abfd21f4abfb9dd08bf7ce44dbf6741abbe94c2bcbe82db32bdfc9602bddaacddbd15572dbcf879d7bcecec10bc963733
  | 6, 16 => 0xeb8c1d7feb1a9bc8e978fceae96cba81e7e9b955e7d82b47e69cad5ce65553bee5dcbd56e5d562d3e5a19da1e51515c7e4ca0567e46bab43e407548fe3fc82ace3dba162e3963e6de3879866e2c5c287e2923d9de278506fe244b903e1d78511e1b1f42ae1909ee4e1682b62e0b13948e0b0c46fe05f7a46e03ecf96e00a1c14df029708defd89bbddfa236fddf16cd4ddcdfa88dd8b140bdd846967dd580b4fdc844934dc4d1629dc240b61db63c4b4db18e957dae5b725d9c1ea4bd854acfdd8468259d8078597d72af889d6aaf9fed63d5bf9d50b80bcd43a869fd403029ad2fb1f89d25267c8d2355385d214e2d1d213cfd8d20478bcd1ea4df1d1c4f305
  | 6, 17 => 0xff7df0b5ff2ee50eff0d80a2fe10dd6cfdaefc54fd93ab53fd73a413fd03f230fc7d7b9efc5a5f55fc02cecffbb6158efba0428cfad792e2fad3ffe0facfb439facf1ed1fab4414ef93770f2f914bcf6f7d668baf794c018f78944b0f77c0b91f71c9745f6b5bc52f6815d28f61f7c20f61b6f81f3cbf3d1f3c7c120f3498f0ef323ce2af2ab5983f1dfc445f0ffaaaef0c1c55bf018f72bef959e75ef09cb2ceeb6c0aeeeb60d1fee24acd8edf3b601edb77f93edad006bed5e15c5ed575de8ed2e695fec4e94caebf5ef64ebed4b1aebd12c0f
  | 7, 0 => 0x13b478a2132809e3131d3b5412cc21d111f546a611c9fc591113b361108cbea2106602d20feca8e60edcd7070ed48efb0ecd7e060eccb7400e62c7b30e56808d0e50224f0de1f81f0db6ae630db3a33c0d7862cc0d4e01930d359d660d31a8270cf973980c11c00d0c0c577e0b8bbf6b0b5d6d290b486ca20ae68dfb0ae213d90a5133e10a4a180909c8d28f093db680090c4b16084071e00801277907852a5a07540f0806fed3e006c8af810626d8910544cdf605152b6504b0d4b10499b2c1046cf47e0460bdd00451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c602b51b8801dd076b01c0cf2f0185e19d00f8abef00f26ece00a44afd002f4827
  | 7, 1 => 0x218c77bb2142aef3212bd53220bd10b42070a6002039fdd7201138cd1ed943511eb180c41dbf2e791d7d6fd81d26fbc01d0c61251cf1298c1cdca4e31cc9b3b41c4478291c1160c61c02e4e51bd38e271bb0c3a11b9b06e31b96e8611b92f38f1b6588df1af782c81ae554351adb28201a28899f19e4b47719c2d80519b22bfc19b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a485a01780280516ed244d16b3fb31169ad4dc168319a4167ebc1d1658ec56161ad833159b56a6155b070715303b8814c25be7147be17a147387c814445611141f8fdd141a2b17140ddc3213ec0a33
  | 7, 2 => 0x376a4f69375c328c3661bf2535ef337535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac49493387c5c433513a6031c32ec331b30d7c31b188cf315f0dca31438387313507a630cd8a4230c2219f30b17a1b30a941483092a0e22ffd69612f1086872ee5f83b2ee44ebd2e00a7792de5fa242dadaeb82d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28f185fd28a5bcb42880e0ed2862de56280c08152572009524f1d90e24c4815c24bad1af242a74e0241a19e723fc0e44237a559e2358f6eb2315feea22f2b390225227cd2232fccd2222d26421f40ce021da3c20
  | 7, 3 => 0x48a30f484864ec2d481af571480017ee47c656fb47c09368477294e646f3f1d646e757da4621c46945db640945d1eda14541e848452bb7f64514c0b444fa104944efaef644aae862448b58424488eff643cfd02243a4ce57436b52c0432830454323f83b42a809fe4299a56e424b4c73419260b7417604ab4133469f4027bccd400015073ff9d5ab3fe16c1f3fe05a443fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73d0508da3cf2ea2c3cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3b8c25f93b4067bb3aefec363a9cdd1a3a2919be3a1a9e383a0064ae3913ae5c3889bf72386dc6753849566837f14df1
  | 7, 4 => 0x63d8096f62a89ff762615f4b62125aeb61ede05661d2dd3a61b0ce8d618d5a7e60a42f02608a602b6014a9d06013f4555faaa4325ed2ab605e4f53365e4e7aea5dfdbd4f5dd532095db7a25f5d017f515bffbf115ab5abb15a910ab559af2fc2595bb8d4592b668a5901f2e358bcfd2357c4634856713ef95656782a563a3637560409b255bf66c7555e780a54bb1162538ed0be537f76e65310cae852e1023b52c780f052b2351452652dd551f33a3851d26b815164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54d2885244cae6cf64ca3de694c8d80f44c8364a34c50a0f34c1021324b550f714b36c4a049d837ae
  | 7, 5 => 0x7f1e4fa97e1339017db0481d7c3a52057b7c8fb07ac3e1087a5ac63379ff8fe979fc07f678e4f5a278ba6f2e781b8ab177cffac577cbd182773a3b4c76abcfae768e6365764d3db575f2a47875a337077547f2db748bed8272c1bc4471e3fb2171cce63971a8d4f0717e297e70f150466f7a8d556f36b6b86ee55b736e84119e6e160c566e13b8366d7b8cdc6d5d4dc16bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d69415288690b0d3968f8c50e68c0f37f688b91116874221a686021f668273a5d679e3ab8679b211f6722ad0067103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e6430b85d
  | 7, 6 => 0x96221b2195d47bb2956af0e495546bd094dbd1b494acc9529492ddb29437159c941af691935864a69353153f92a935379291ef969244de839242763791869cbe90943691902d5b0c8ff96af68fe353b78fcae3268f8b65ae8f0950aa8ed4acb68ec5c3078e6a85208d8425078d2c30e48c6c5e0d8c0b847c8b9a7c8c8b3625d88ae474e18ac1d3288a7a9a9d88c8f86088ac191587aae0e1872e52158726336286c3604986448212861a5c8185cf5b4385a3bc0f856ebf558507f4ca84fccbd184d2c17584135e9583b31a7d83490ab08302b3d682adecd882843189824f20f6824ebd7680cebde180b18522809d616c8077f71980346e0e7f82a65d7f2d59fd
  | 7, 7 => 0xb40748eeb3954d11b34b2de9b32747c9b2c52d47b275c1e6b19e29acb1838f47b03b1c5fb0049811af99e6ccaf359018acd99b96aba7945fab7128a0aad9bca3aabb0592aa6baa8ba9536d8da8fc3611a8aceb64a888922ba837e8f9a77db8c7a768b603a6ea9da8a6bea662a69e95f1a54349f0a4aa9c84a4234630a3dc3944a3ac4ce7a37ea8d1a32c9765a304b735a10a5eb9a0c6aa12a04f388ba039bc45a022680c9f33e81a9ec6680a9e950e899deb9d439dc0a26d9cee05e09ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b67b39d9ae5ef729a7f96a99a31aaa698d247e098a6ec6898210bea97e4107297228fd396f519d9967edfc8
  | 7, 8 => 0xdae5b725dabcacbbd7b87841d7a32b09d747a248d5f72ec6d4b5a9d7d43a869fd358ca24d24ac501d0e21cd5d0c9d227d0657b73ceca0d03cea8ef3bcdef810bcdc8ba32cd52d7cdcd216d2dcbd6d1cbcb6de911ca2c216cc9d81675c972257ac90dcec6c8e27018c8357a45c7bf284bc7abb727c5e292b9c47d69b0c4628c2dc3cb5e91c3827a75c37de605c2d474bfc18ac36bc169a7a0c11b76cfc0a94172c060a091bead66f1be620e8cbd15572dbbaec883bb5f66ffbb214498baf4e799bab4727aba47a138ba2b822dba11faf3b9653685b95ca379b8f04debb8db3bf4b7f96484b7d2f7b7b7aa7e56b7794bf6b749d50ab5e0fc76b46b1603b4659c05
  | 7, 9 => 0xff33d146fee14d72fd73a413fd1304b1fa359d84f92dd199f7f3cd67f7d668baf77c0b91f75ba0adf62f2c48f56a71faf3c7c120f3498f0ef303e5cdf29f8f19f1dccc71efb5a3deee9b0dd6ee82c328ee12c54dec663512ec58a0dbec4ae460ebed4b1aeac36ef1ea5d0618e9e3dfc4e9a376e3e8dba282e836ca65e7baf5ffe72b167be6527f1ce5f93c5de5f2c308e45de151e4386609e3963e6de1f09bdde183f5d5e173acfee00a1c14df1b03fddec06ac0de7c5035de355179dde38353dd5c7139dd44ebefdc5b1b28db27b5cbdb152e11
  | 8, 0 => 0xfe971ab2f92dd199f56a71faee12c54de5f2c308d43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec962a89ff75d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf1957081117a485a0167ebc1d0b486ca2
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 1 => 0xff000000ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f0000000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 0, 2 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc00f000f000000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000aaa8aaa8a0a0a0a0
  | 0, 3 => 0xaaaaaa00aaaaaa000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000f888f888f000f000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000575757575f5f5f5f000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000e8e8e8e8e0e0e0e00000000000000000000000000000000000000000000000008888888888888888
  | 0, 4 => 0x373737373f3f3f3f000000000000000000000000000000000000000000000000f8f80000f0f00000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cc888888cc888888
  | 0, 5 => 0xf0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ccccccccc080c080000000000000000000000000000000000000000000000000333333333f3f3f3f000000000000000000000000000000000000000000000000555555555f5f5f5f0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000008888888880808080000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 6 => 0xffffaaaaffffa0a0000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000a8a88888a8a88888000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccc8888c0c08080
  | 0, 7 => 0xcccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ccccccccc8c8c8c800000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0
  | 0, 8 => 0xf080f080f080f080000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffffffffe0e0e0e000000000000000000000000000000000000000000000000000ff00ff0fff0fff
  | 0, 9 => 0xececececa0a0a0a0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffffccccffffc0c0000000000000000000000000000000000000000000000000cccc0000c0c00000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 0, 10 => 0xffff0000fcfc0000000000000000000000000000000000000000000000000000cccc8888cccc8080000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 0, 11 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0a0f000f0a0f0000000000000000000000000000000000000000000000000000000ffff0000f0f0000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000005555555550505050000000000000000000000000000000000000000000000000ffff0000fff00000
  | 0, 12 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000ff0fff0ff000f000000000000000000000000000000000000000000000000000ccc8ccc8c0c0c0c0000000000000000000000000000000000000000000000000c8c8c8c8000000000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 0, 13 => 0xf0f0a0a0f0f0a0a00000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 14 => 0xfffcfffcf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ff88ff88f080f080000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000f000f000ff0fff0f000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000030303030f0f0f0f
  | 0, 15 => 0xfaaafaaa000000000000000000000000000000000000000000000000000000003333cccc3333cccc00000000000000000000000000000000000000000000000088888888000000000000000000000000000000000000000000000000000000000000ffff0f0fffff000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000eeee0000eaea0000
  | 1, 0 => 0xfafaaaaaf0f00000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaaa00ffaaaa00000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000aaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000000000ffffffff
  | 1, 1 => 0xf0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000aaaaa8a8a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffccffccf0c0f0c0000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 1, 2 => 0x3333333330303030000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000ccccccccc4c4c4c400000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffffaa00ffffa000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ffffff00ffffff00
  | 1, 3 => 0xaaaaaaaa55555555000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000eeee0000ecec0000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ff88ff88ff80ff80000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000eeeeeeeeecececec
  | 1, 4 => 0xaaaaaaaaafafafaf00000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000aaaaaaaaa2a2a2a2000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0a0f080f0a0f080000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f0000000000000000000000000000000000000000000000000f0fffff0000f0f0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000
  | 1, 5 => 0x3c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000070707070f0f0f0f000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000e000e000e000e00000000000000000000000000000000000000000000000000055aa55aa55aa55aa0000000000000000000000000000000000000000000000009999999999999999
  | 1, 6 => 0x3737373737373737000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c08080000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000ffaa0000ffa00000000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000cc000000cc000000
  | 1, 7 => 0xfffffffff000f000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000ffffffffa0a0a0a00000000000000000000000000000000000000000000000006666666666666666
  | 1, 8 => 0xf0a00000f0a00000000000000000000000000000000000000000000000000000fc00f000fc00f000000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffffffff0000f0f0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffaaff00ffaaff0000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000033333333ffffffff
  | 1, 9 => 0xff00f000ff00f000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ff00aa00ff00aa00
  | 1, 10 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000fffc0000fffc000000000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffff00ccffff00cc000000000000000000000000000000000000000000000000e0e00000e0e00000
  | 1, 11 => 0xf0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000f0f08080f0f08080000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffffff44444444
  | 1, 12 => 0xf500f500f500f5000000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000000000088888888000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000aa00ffffaa00ffff
  | 1, 13 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffff222222220000000000000000000000000000000000000000000000000303ffff0303ffff00000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000f0fff0fff0fff0ff
  | 1, 14 => 0x555500005555000000000000000000000000000000000000000000000000ffffffff77777777000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffff0f0fffff0f000000000000000000000000000000000000000000000000000000000ffccffcc0000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 1, 15 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000ffffffff50505050
  | 2, 0 => 0xfcfcccccf0f00000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ff00ee00ff00ee00
  | 2, 1 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000cc00ff00cc00ff00000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000bbbbbbbb333333330000000000000000000000000000000000000000000000005555555500000000
  | 2, 2 => 0x5050505050505050000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000ec00ec00ec00ec000000000000000000000000000000000000000000000000008888ffff8888ffff0000000000000000000000000000000000000000000000000f0fffff00000000000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ff33ff00ff33ff00
  | 2, 3 => 0xaaffaaff00000000000000000000000000000000000000000000000000000000ffa0ff00ffa0ff0000000000000000000000000000000000000000000000000055ff000055ff0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa0000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000faaa0000faaa0000
  | 2, 4 => 0x3232323232323232000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fffffffff0f0c0c0
  | 2, 5 => 0xff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000ff00ffccff00ffcc000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccff0000ccff0000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000afafafaf00000000
  | 2, 6 => 0xcccccccc000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ee00aa00ee00aa0000000000000000000000000000000000000000000000000044444444cccccccc000000000000000000000000000000000000000000000000ffffffff00ff00ff
  | 2, 7 => 0xeeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000f3f30000f3f30000
  | 2, 8 => 0xfff0fff000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000fffffffff0f0a0a0000000000000000000000000000000000000000000000000eccceccceccceccc
  | 2, 9 => 0xffff0a0affff0a0a000000000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000ff0fff0f00000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000ff003300ff0033000000000000000000000000000000000000000000000000003030303030303030
  | 2, 10 => 0xffffffff03030303000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000f0000000f0000000
  | 2, 11 => 0xff000000ff000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000ff0aff0aff0aff0a0000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000ffff8888000000000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 2, 12 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffccffccffc0ffc0000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fffffffff5f5f5f5000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000fff0fff00000000
  | 2, 13 => 0xff000000ff00000000000000000000000000000000000000000000000000f0f0f0f0fcfcfcfc000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000f0f00000ffffffff000000000000000000000000000000000000000000000000ececccccececcccc0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 2, 14 => 0xfcfccccc00000000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000ffffffccffffffcc0000000000000000000000000000000000000000000000007777000077770000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 2, 15 => 0xfcfcfcfc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffff8800ffff88000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000f000a000f000a000000000000000000000000000000000000000000000000000ffffffff55550000
  | 3, 0 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ffffffff00f000f0000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000f0f0f0f0fafafafa
  | 3, 1 => 0x55ff000055ff000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000000000005f5f5f5f000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000dddddddd55555555000000000000000000000000000000000000000000000000ffffffffc000c0000000000000000000000000000000000000000000000000000000fcfc0000fcfc
  | 3, 2 => 0xffffaaaa00000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000fffffffff3f3f3f300000000000000000000000000000000000000000000000000770077007700770000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 3, 3 => 0xffff0f0f00000000000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000c0c0c0c0cccccccc0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000a000a000a000a000
  | 3, 4 => 0x22222222222222220000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000ccccffff000000000000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000fffffffff0a0f0a0
  | 3, 5 => 0xf3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000cccc8888000000000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000dddddddddddddddd00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000c0c0c0c00000000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb
  | 3, 6 => 0xa0a0a0a00000000000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000dddddddd00000000000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000a0a0a0a0aaaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ccccccccc000c00000000000000000000000000000000000000000000000000022222222aaaaaaaa
  | 3, 7 => 0xf000f000000000000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000003333333300000000
  | 3, 8 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ff55ff55ff55ff55
  | 3, 9 => 0xffffff00ff00ff00000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffffaaaaffff0000
  | 3, 10 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000003333ffff3333ffff0000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 3, 11 => 0xffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 3, 12 => 0xffffffff88888888000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000f0f0fffff0f0ffff0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 3, 13 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000aaaaffffaaaaffff00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 3, 14 => 0x55005500550055000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 3, 15 => 0xcccccccc8888888800000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ffccccccffcccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x880c32184018242e1640880c1215401014180b40a00802044098080204401848180840881418104078380204401004080d401030160a401014120440101410074030140204401014020440180802004
  | 4, 0, 1 => 0x1898180b408830160d408814180b4018941217401890340b408814020b4118141808411084401f401848020440880c161e4088741817408870180b408814181b40880c1200409808180b40186816164
  | 4, 0, 2 => 0x1014082d40880c341b401014182c401014022b40880c54294078381808401030100d40880c500b40880c120b403014180840101418084088141607401014020840880c2e27408814340b40881412174
  | 4, 0, 3 => 0x880c340b40880c12174
  | 5, 0, 0 => 0x44760506021400221d0e4180450000c420c04059400380101418045000dc0621060d94001101884020450000c6a340605d44403010306617600044640c040bd4001101884620850000c420104059400000101402044000440621180114002201808541850004402041782940011018845c045
  | 5, 0, 1 => 0x440a01020bd400220101418085000440621228214001122084120450010c0621008114002201808501750004406210481140011018841007500044842100811400410880c5418500084040c040294001110804084050008806211f811400220880c7c0450004406211e82140011028302e3c5
  | 5, 0, 2 => 0x44062a29061400031c06808165000447005060ad40011018840251500088742128011400030113c1804500044064e0d0214001101884181b5000882203061354004c018841808500088061a000594004b018849404500124062124021400111a8141817500088044706011400110191802175
  | 5, 0, 3 => 0xc420c0416d400110283010175000440601040bd4002101014180850014c6421060214000310804561650016806210602140038098081804500044062100965400110101418085001600621008114005701884180850004406212b021400222a8841804500044a80c020294005310804080a5
  | 5, 0, 4 => 0x4406283105d4001101830102f50000c420c16059400220880c5461500044be440605d4001101884020b5000e8062106021400110197c121750017446050601140060018841808500044065f0605d40003118841808500008185e0b8294005d08970180450004406050602d400111908462045
  | 5, 0, 5 => 0x88c021061a1400220880c001e500044a8050601140011019501800501884a4480219d800531081402045000880666150614000312884180850004406210602d4001101884580750004464210619540011019485017500044701c060114001101948340b500044c80c020bd4001101884c6045
  | 5, 0, 6 => 0x80a0c021c5400220880c5418500044061a021c14000202830bc17500088066f0619d4002201830086e500044da21008114005f0101418045000440638020794001136084186b50010c060c040bd400110193812045001740405060214001101950d418500044066906021400220188c34005
  | 5, 0, 7 => 0x44060e060214001101884ea08500044065406021400220880c347950000c42780081140011018a81808500044ee050601140011019d8180450000c70240d0114005301884020850008806213a87d400113a0841804500044e601020bd40003108105a1650004470050081140011109c818045
  | 5, 0, 8 => 0xca826060114001101830582f500044760500811400031080408165000443821060214002201884087e50014c0621060214000312830bc175000440a0c0b9f54001119004082f50000c420c041f14007b019bc187a500044700506011400220890854185000440601158bd4001102830080b5
  | 5, 0, 9 => 0xc84202060214005d01014182b500088040500811400220880c188250000c4209020594002230084a06b5000881e210620540003108200e16500044061a002014002101004080a51103c1c0c0d011800220880c501750008822030d02d4001101884026550008822030485d400113f81418175
  | 5, 0, 10 => 0xd0e020605d400110e030bc175000440604168bd400111081418085001742203150614001101884340b50004406210485d400111c030080d5001300621008114001143084026b500044065f060554001101868bc0050004442050082140022428841804500044062142061400830880c34005
  | 5, 0, 11 => 0xc42010216d4000008814180b4000440a010205d400111c830bc6b500045182145811400220880c308a5000840405008114005319084020450008806210622540011019bc1808500088426644061400110101402045000440654060ad400570188402045001742205060014005301884022b5
  | 5, 0, 12 => 0x443a21060114000312084020450000c18081785940022088152217500089208f060114001101884188e50008822050d0014001101804082f5000e80621008114000202948340450000cbe0c0b8594001146814185e5001800621008114005301884182c50000c462100811400111c014180b5
  | 5, 0, 13 => 0x440a0c2f05d4002208a5818175000440609020bd40011018852a2b500044065f0600140011018200e2f500044420c040354001110830109450000c420c058594001110a20180850004470050d0114005301a4c180850004406351405d400110197c2e0750017422031405d400920188418085
  | 5, 0, 14 => 0x44064f0d0114000301030bc995000882203140554001110814182c5001740c050601140022018a830165001740405060114005301884082d5000180621060214001101885302950004406210581d400110188410975000444205008ad4440301030ce1760017404050081140011019a402045
  | 5, 0, 15 => 0x4406540481140011061782e0d500044e62106021400110e084020450014c0621008114001149814180850000c429d0602140038028300816500270062106011400114d8841808500044069a06021400110183802045000449c050602140011019500204500044062a00811400900788418085
  | 5, 1, 0 => 0xc040c5005d4000312084180b500044060c058bd4001110814082d5001741e0e060114005d01030080d50004484540601140022018a02e1650014c06210401d40011018a8307d50004406210627d400111c01408075000080a0c0202140011019505004500278062106021400210602014165
  | 5, 1, 1 => 0x88066f3a9e940011018e0500450004442050081140011018840200500088420c0229940011018852a0450004406870605d4001101830340b5000440621062954001101a903400500044060c0485d4001101884d4295000440a0c2902d4002208a8c180450008806a206011400031083008a15
  | 5, 1, 2 => 0x8822035586140022088a9541850004406210209d4001101950180b5000882221062a5400220880c42a8500044420504811400111081410075000440a0c021c14001102830bc1550004406520d00140011019bc0204500044062100a9d4001101884102d5000080a0c0081140011018e0342b5
  | 5, 1, 3 => 0x44060c022b9400110186800ad500044c821060114001101884500850008822050602d40011018841208500044062a0c2014001101950340450004406210602140011018302eac500044420102035400111080408945000444288008114001101a340204500000040506021000110188402085
  | 5, 1, 4 => 0x17404050201d40011019bd680450008822035985d400220880c34005000449c05008114001101884562d5002c8062106021400900788402045000440a0c040bd40011018856229500044062a2f061400112f81418175000440a5e0b81d400060188402045110841c0c58011800220880c08af5
  | 5, 1, 5 => 0x440621008ad40022480844004500160062106021400220880c42b850008402040505940011018682e7d50014c420c0402940011018a02e8050004406380d011400220880c2eb7500044061a0202d4001101ad8180850004442050602d4001101824081750004406b50605d400114d88402045
  | 5, 1, 6 => 0x4406460602d400b901014180450008978210607d4001101aec541850020c0405060114001101a4c02085000440621048ad4001101884182c50004406540605d400110188574045002e422031405d4001101950080750004406282f05d400220887050175000440621008b14001101824bc175
  | 5, 1, 7 => 0x2207af418045000440621020b540011018e0340b50000022030d02d000000880c121740017422030d00140011018854a075
  | 6, 0, 0 => 0x8864210103008c220188418480219dc002221884180405300044110283008156002e4220310830bcc000880c420403b05800110183008c017b000860310830085e6002fc4205060102cc00110448c1c0605d8001101948080717b08822be0283008177000440621060015ac00088841852020358005d01a4c18040b3000ba031080818086
  | 6, 0, 1 => 0xc4202021780ec001100c42c70601180011098841852023000ba4301830082f60008822c61083008c00110448c0c0b829800c501808180417b000441161084182b60031022031083008c000880c040c2f05d8002201884d4660c3000ba11019a418046000440646061782ec000880c42010201d8002261b08420c3d3000220506010bc2f6
  | 6, 0, 2 => 0x89200f1083056c0011218420c35859800110197c18040bb00022031c014180460008822031083196c0001884040c2f05d80011109483404053000440337830087a6002e42203230302ec00110840404038298005d08b28420c023000441101885920460008990210103008c002e8444205060ad800032f884040c02300044111081402046
  | 6, 0, 3 => 0x8806216803008c0000044062100811444116108418040c380044cf108081804600088220310b3808c0011044420c023358002208850420c15b000062101030a40460000c420206010e2c22088840a0c021a1c00bf088840a0403b000220310a1018046001742203498100ec001100c9c1a02059800222180c180466300022a40a08418046
  | 6, 0, 4 => 0x112401e210601030e0011044420c0235580022088840a0c023000220310830100a60008822031083000c000188418043e859800220880c42d40c300044d30188418046000000621060202ca0011348060c020bd8000310aeccc0c0230000621060ac2c8060001806210614808c0011344420c0202980011018e04201023000220306010102f6
  | 6, 0, 5 => 0x44065f061782ec001104406213506180022089cc420c15b0004411019a43404600089ba031083008c006e0440621060218007b0880c4275023000440310b6c180460008822da10811b2c006c0440621060118005d08b5c420c02300044d6018841804600044ee031083008c0008b08420c290118002208a18426b03b089200f1083034047
  | 6, 0, 6 => 0x17422030703008c000880c422b03a018005d0880c42750230004411019bc180460008822210294008c000880c70520d0118005d0880c540c02300044110188418a76002401e210614808c001104406df060118005d0180818040bb0004411108145004600044420c020f014c002e94c0621008118001101884180405b001bc110188418046
  | 6, 0, 7 => 0x88060c0205dccc0001808180417b95800000880c420902280044111083008e460038c22030201c5ec0008850420c290118005d08884020405300022031083008e26000440621021f40ec0011084182b05059800e10880c420c043000001101884100750004406381083008c001100c420c023818001101a90420c15b00006210617856166
  | 6, 0, 8 => 0x8822050601128c001100c420c15bc1800ef088c8420c0230004411018840208600088220377011dac00760440621060118002201884180475b0002203109a81808600174062106010f8c0011084cc8806011800220888418047530004405060102e166003a406210103008c0011045d00c02251800110188418173eb000441173884182b6
  | 6, 0, 9 => 0x17422321083010c220880c1c0c0205dc002261b20420c3d3000220310ad8a4046003d1e603060105ec00113c8060206011800222d00c420403b000ba110e084180460004476031080408c000880c420c023c58007b088841804053000441121084d418600174a6031083008c001110c420506011800220880c1804453000441119084182b6
  | 6, 0, 10 => 0x884202028100ec0001808180417a01800111a870420c0230004411108ac0e0a600044e6210614808c00110459021060ad800de0880c420c2f3000440310830f4f76003d822031083008c005f8440621060118001101bd4180417b0004490108316004600044065f1083056c00110448c050605d8002248320420c02300022031097856076
  | 6, 0, 11 => 0x4406217e94808c0011044062a020618002106148080a0b3000223510830080a600088060c020bc2cc00110440a040b81d8002208bf00a0c02300022031083116086003ec22031083008c001100c420c023e9800f20880c420c043001c60310808180460004442052906808c001130c0621063e58005d088841804053001f0110188418046
  | 6, 0, 12 => 0x3140621060102cc000880c420c041e98001101830082f60b000220310830090260040422031083008c00110459e21060ad8002208c00420c023000441121085160460008806021c83008c001100c46210201d8001101884185215b00022031083056716003fc22212901014c0011044062106021800c30188418523d300044117f08418046
  | 6, 0, 13 => 0x440621848100ec000880c4205060218002208885100c023000223210830a40460037822031083210c0001c1c4202060118001119084180438b00044118308418046000887403108100ec2201884040c020cdc001101884090503b0020811018841808600044060c008105ec00018841852023c1800223000c420403b00206110188418046
  | 6, 0, 14 => 0x88230f0283008c000880c4201021ad8001110948080705300022c810830a40460008822030201c5ec0011368428b020598010e0880c420403b000ba03108100e166000882221060101ac0062bcc062106011800220888418044a30021a11018841804600044070c1083010c0011008180417829800221083216040b300044110188614046
  | 6, 0, 15 => 0x88060c02399e0c0011044431406011800c50880c420403b000441101884089760017464210103008c001100c420c0244d800220884c420c023000222102830083c600168062106010fac0011044064e020798001139830082f72b000062106011cd1260008822da1c83008c00110462221060118002208c40420403b000222106011800a6
  | 6, 1, 0 => 0x22032f8302ea001100c421206011800220880c4316023000441143030d62f600044e60c020bd00c0008ba40621060ad80053018841804043000444901920082f600044060c158bdcac220880c420c3385dc005d088840a0102300023150188418046000884205060ac2cc2201884040c021a1c002201884182b73300044032708c34046
  | 6, 1, 1 => 0x8822730283008c0000044060c040bd4002208b08420c0230004411108145607600044060c158bd00c001110c0604038bd8011c01884185e0b3000441101884091b6001ec22210283008c0011046342106011800220880e320c023000451810814180460004406210617a2ec0008884180404029800220300c420c023001bc031083056166
  | 6, 1, 2 => 0x44420c8f81014c000880c4202008118002230084180435b0004411018a00817600174222106011aac000880c8c21008118002208c78420c023000ba1110814180460000c420c023942cc001100c420c024758005d0880c420c003000220306010fa2f60038c22031083056c1101884184802021c00220188404500230004411019a418176
  | 6, 1, 3 => 0x1742203108314ec001100c540c020598005d0880c426a0c3000440310998182b6003fc22210294808c00900440621060118002221084040c0230004411018e4182b60004406210617932c006f04406211581d800220880c701a023000f611019bc1804600089200f1083008c00089cc18042f0bd8002102830a4040b300022351081418046
  | 6, 1, 4 => 0x44060c2f0ac5ec007784406210081180003108300816403000445a01830082f60008807220103008c008e04406212f01d80011018e0420c05b00044116d084a00460038c22210201c14c000004406210602d400110188402040bb000441101c84181760017422033783008c00110442821060118002201884ea040b3001b8111908418046
  | 6, 1, 5 => 0x44060c940105ec007a3cc420c02029800220880c420493b000452601884180460017422031080410c000880c428d061798001110814180460300044110283009256000444205290100ec00110440621008ad8002208886480c023000440202830082f60004406210201dcac000880c19232f0bd8002208830562f053000223b0283008806
  | 6, 1, 6 => 0x4406390614808c00950440621060118005d7900c040c0230004411018843400600084040c0202900c0011070420c0205980022089cc420c023000220329068081760020c0621060102cc002e8446421060ad800220188c180417b0018a2101014180460008822321080408c0011044062a0201d8001101884180494b00082110188418046
  | 6, 1, 7 => 0x2e40621060102cc00110440621064b98002201014181a023000441196884180460014c06210600408c001130c0621061e9800224f00c420c023000220310832580460008806219583008c0011084180405059800221d00c180417b000223b02830085e60000c420c021782cc000880c420403a0180003109981852023000446001830082f6
  | 6, 1, 8 => 0x8822219903008c0000088220315061400110188402520230002221028300808600044062100810e2c002e8440621060218001110830080a60b000220c290105e0a600089e40306011ccc000880c420c024c58013008884180497b000441143084181f60008822031083058c0011045ce21060118005d01830082f0b3000441101884182b6
  | 6, 1, 9 => 0x440621021780ec002e94c069306011800220880c425015b0018a1101830082f6000882203108a056c001080818042f0298005d0880d1a0c023000920310920088060008822321083008c001104438210201d8005d018080a0c023000441110832693360004406381086808c004184406210201d8001110830020405300044530188408076
  | 6, 1, 10 => 0x44065f1082408c000880c420c2f05d80011019383404403000ba1110830089460880c420c29010d0e0008b680621060218002201ce0420c0230000621060102d3760017422214403008c00110444204038298013601884040c0230018a0310cd4180460008822c81083008c0048044062100811800110197c420c023000228610830d6806
  | 6, 1, 11 => 0x1742203108112ec007184442050201d800490188490042f3000220310830087160004406211418808c0011044073e0645d8013d0188418040b3000453c01884193b6000467403108100ec001100e7221060118002208908420c15b000ba11018100e2f60008886731083008c000897c882106011800b90880c420403b000ba1110830080d6
  | 6, 1, 12 => 0x440621290a008c006e04618210201d800110188408079bb0004403a280818046000882205060ac5ec001100e8821060118007b01884040c0230004411a188418046000450c2106178d6c0011508062106011800830880c9c1a023002821101884180460000022380283008a006200c420c02059800220880c4340023000440310830093f6
  | 6, 1, 13 => 0x882203a503008c00110469221060118013d0880c420403b001e8f31081418046001740c031083008c2208b680a0c0205dc00de0880c182b17b000b40310830088060004406212901290c000014c062106021400222d00c4275023000222102830094760004406212906856c00110440746060118001101884a450023000220327068085e6
  | 6, 1, 14 => 0x44064e1083010c000880c180417b958001101884194c15b00044210283008166000440a0c0205d00c002e845842106011800220188418000b300044c30188418676004702203061785ec000880c42010202980011210841852023000420202830088060008822214401030c000000c4201020594001139d2c420c02300022869d084186b6
  | 6, 1, 15 => 0x440621060129cc002e8449c050601180060018841804403000b40310830085e6003780621060102cc001100c426a0c0598001110814180460b000220323030a4176001267a031092008c00088141852020bd800220880c420416b000ba900788418046000004411018a02ea000188c420c0220180011018841804a6b001b8110188402046
  | 6, 2, 0 => 0xc7021060102cc00110440675020bd80022610841848023000420202830085e6000440621060f056c002e844282106011800e10880c4201023000ba1101a68180460004406321083010c001100cde0c02059844115f086a00c0238007403108300880600088b4210601014c001100c42480219d80022a780c180417b00022210283002046
  | 6, 2, 1 => 0x2e42205060102ec001104407560d0118005d0880c420115b0018a0301030081760000eaa21060102cc000880c43540201d8001101884d401023001c6110188418046000882221028100ec000881418042f05d8002208886a68b0230002203060105e806000882203108000ec000880c429306021800220880c4352023000455110d4018046
  | 6, 2, 2 => 0xe8062106010bcc0011044062106561800222980c180417b0004411019bc0807600088c0210601014c002e844e62106011801570880c420c02300006215d8300816600180062106010bcc006f04406210201d80022118841804053089200f10830081770008822030d05c30c0011044068f060118005d08a4c0a0c023000062310830085e6
  | 6, 2, 3 => 0x88062106012b8c000880c4201458118001101830085e17b000b55b01884180460004407071083008c220880c420c020cdc00bf088ec0a0c023000f61101884182b60008822030d012b4c005f80c420c0205980022248840a4802300022031c084080760008823591083008c00110e8420c020298002208870180417b001061101830082f6
  | 6, 2, 4 => 0x17422031083058c005c844060c020bd80022089380a1a023001d81101884080760017422031083056c0011044062100811800220880c9c1a0030018a5301884180460008822031c94008c009d1800621060118005d6180c420c3d30002203aa88408076001753c031083008c00115780602060118002208d74420c023000ba210601014166
  | 6, 2, 5 => 0x89e403010100ec000004442050602140022088a9540c023001fe1101884a42b600088e602060105ec00088840a0c15a018005d2980c420403b000233a01830082f60058822031083010c000880c42bb0201d8000310830a42b0b300022031a884182b6000880621060202cc0008c30420c0258580011108141804b03000440f10830095f6
  | 6, 2, 6 => 0x880604038bc2cc0008d980621008118002210830080d0b30002203060105f3760008807651083008c001108418044a0598005d08b20420c02300022031083002086000884288060102cc001104406ab060118001101c304201023000456401884180460058c22031083056c001100e4221061e9800031288418042f3000222102830087d6
  | 6, 2, 7 => 0x882221b4812d0c000880d48210d0118005d0880d260c0430004443060105e0a60004442050617856c009e844060c020bd8002208910420c023000441101884120460004406210614816c000880c420c15b018001101884a42b03b000227f108141804600044064e2f83008c001104406210401d8001101884a5670230002203109a8307d6
  | 6, 2, 8 => 0x8806231083000c001100c4202b581180011018a81804403000441101af4180460008822210601080c0011044420403835800220880c1804b530004411108100e9460004406540601030c00110440621280118002208885100403b000441101884500460031406210103056c00112f00621061e9844da0180818040bb80044905e08418046
  | 6, 2, 9 => 0x1744205060102cc0011044060c000bd8001101a4c180438b0002203b7084180460008874210283008c00000440601020bd40011018841808163000220310830102b60008876060283008c00115b40621060118000310db0040c0230004411210841804600044060f1083010c000880c42750220180022118840a0c023000443b0101418046
  | 6, 2, 10 => 0x440621061782ac00115d01e21060118001101884ea042f3000440601884080760004438210601100c000880c42520d0118005d0880c420416b000220315030085e60014c06210601100c001100c420c025cd800220880ee40c02300044110191818176005c422031083008c00115c0420c025bd8002208814180417b00044c20788418046
  | 6, 2, 11 => 0x88220310830a2c0011044060c0d0018001101884194c023000ba1110814080760038c2203108ac0ec002e8440621a901180011018e0180417b000220310830097560004406217714808c001104406461405d800c5088840a0c023001bc1101830082f6000882203350605ec0011044e60c158bd8002208884ea0405300022031083008706
  | 6, 2, 12 => 0xd0e210103008c0008870420c021798002229884180405308806210703090047005e022031083056c0041844062129011800530188418042f300044110188418796000890c2101030d6c00112401e210201d800031c090420c023001861101884180860000eee210103008c0011046ec21060118000008814185e0ba8002203aa830082f6
  | 6, 2, 13 => 0x4406380606808c009b044062106011800222c00c420c023000227306148082f60008822032f8302ec0001a90420c0205980003108100e1640300044c36108418046003d1e6031083056c002e8440621065618005d2980c180417b000223802830a40460004406bb060105ec0011044077b0605d8002201de8420c023000441137de418046
  | 6, 2, 14 => 0x470222102830bcc0011044e6210201d8001101830a42b17b000457d0188418046000882203060205ec002e80c420c04059800002e8080a0c022800233a10830080a600088681c1083008c00110447605060ad8005d0880c4201023001bc1110814182b6000880621060ac2cc000880c42b10081180022018841804be300044110188418596
  | 6, 2, 15 => 0x8823811083008c0011045100c020bd80022108100e0a0b300022da01884020460000cbe21060102cc000880d48210201d8001101e00420c02300022210283008e560000c42042f01c2cc000880c420c008ad80011018841804bfb0002203108049404600348060c020bdcac00110440621025f98002208cf80a0c15b00022031083056c16
  | 6, 3, 0 => 0x8822051503008c002e84406210401d8013d088841804053000441188830082f60008822be10a2c08c00110080a0c0205d8005d0880c420c023000458501884098460060c22210601128c001104406210602d8001101884180814b0004411060101a2f6000882203108ac0ec0011044180417a518000310830bc170b30004411c101418176
  | 6, 3, 1 => 0x880602060130ec0011044066a15061800110197c420403b00045510788418046001742203108a008c00088840a0c02201800220788418040fb00238110188418086000899e21060102cc000880c420c0020180022088141804c33000223b02830a40460000c420c290102cc000188418040b1c58005d0880d260c15b00044111081522046
  | 6, 3, 2 => 0x8822032706856c004184442050601180011019bc1804403000220310e28182b60000022032a03008a00c48444205060118001101884d4184030004403108300988600044064e5206808c000880cbe210605d8001101884bc1703b00000530188402045000440635108a008c001100e70210201d800222480c424815b002c6110188418046
  | 6, 3, 3 => 0x4406bb1503008c000880c9c21008118001101884187d15b0018a03108081804600044420506010bcc0011368c021060118001101884180817b000220310804080860004406210617800c00110452c21060118001101884a40403b003161101884180460004406210201ce2c0011308c02106011800220300c180417b000ba112108418046
  | 6, 3, 4 => 0x440621060131ac0011044de0c020298002208d24420403b0002203190840204600044066f06010bcc002480c425224011800224803c180417b0002203230d4181760004406213517830c00110471821060118005d0880c8c0c0bb00022031091408716001742205060105ec0001830082f72859800b9088840a0c02300044230a08418046
  | 6, 3, 5 => 0x8842020283056c001104722210601180003060105e16403000220310804082d60017422035b03008c00088840a0c024dd80022c800c040c023000220327148340460004406210606810c001100c420c0263d800110188418040430002203108301018600130062106010e2c000880c429300811800221a0840a0c023000458e1081418046
  | 6, 3, 6 => 0x440604038bd00c0008884180406a01800222980c420c043000222106011288060004442880601100c0011044e60c020bd80022790081804053000ba5310830080a60008822380283008c0011045102a060118002208814181715b0004403108300992600174220310830a2c000880c420c0420180011018100e2f72b001c6031083008166
  | 6, 3, 7 => 0x58822031080408c00110440621150618002208af84395023000441101830562f60065022031083008c002e80c420c15859800220188402040b3000220310830105e600174220310830b2c0011030082f05059800e30880c420403b00044111083009936000440621060105ac000880d480c020bd8005d2c00c420c023000060c021785e166
  | 6, 3, 8 => 0x44420c021781ac0011044061a020018001110830085e4a30018a1101884182b60008822210283000c0008885100c021798001102830a4040bb00022031083009976000440621060128ec0000044420500811401780880c420c02300044901083009966001742203060205ec0011044064606055800b90880c420c043000420202830a4046
  | 6, 3, 9 => 0x882203108f408c000880c420c2f66d8002208a18720c35b000ba1101a4c020460037822210283008c001104442053506180011018841804cd300044031083008166000882221cc830d6c001110ce60c020bd8005d0880c422b03b0002203061782e2f60001806210601100c000880cbe0c020bd8001101810bc0717b0004411c108419986
  | 6, 3, 10 => 0x44060f1080408c00089b0062106011800ff0880c420c0430000c0310830085e600088221c060102ec004803c420c0220180022a100c180417b000235510814180460004406210600408c001100c4228020598002208cf80a0c02300022031083008c160004406210667008c00088e04205060118001101830a40417b0002203060105e716
  | 6, 3, 11 => 0x2401e2106010bcc0020844062a06011800000880c42010428002203109a9761860008822031091408c00d0044063906011800031080818045030002273a5830082f60067c2203060105ec000880c4201020ad8001139884180472b000222102aec1804600044079e1083008c00116740621060118001101830345e0bb00044110188408076
  | 6, 3, 12 => 0x8822031503056c0011044064e0d0118002208a340a0c0230002203438841804600314062106011ccc00111300621060118001101887140c023002021110814180460004442050614856c00089cc420c0220180022088840a0c043000220310830120460008892031092008c000880c420c15b95800220880c42280bb00022031083010076
  | 6, 3, 13 => 0x8822031088008c001104406460b81d8002208814080717b003461101884180460030c22031080408c000004406210602140011018849e0c02300044110183247866000440621060ad00c0001887440c0205980021060101416403000449001884ea046004f406210103008c000880c420c020b1800226180c42753d300044110188419a16
  | 6, 3, 14 => 0x8842020283008c001104406210620580022298c8420c023000220310830103660004406210648cbcc000880c540c290118001101884185e15b000420c021781416611044060e0606808e00110443821060ad800830880c420c15b000445701884180460008822c8109d408c000880c421a02301800223000c720c023001c61101830082f6
  | 6, 3, 15 => 0x440621020f00ec001100cde0206011800220880c43abd530002203060105fa961104406215583008e00110440621d469d800220880c1804d3300022031c11818046000882205060102ec00110440a0c0b8618005d0880c182b17b000441101804082f60069422031083008c00110444250021ad800b90880c420c15b00022031083348046
  | 6, 4, 0 => 0x22031c06808a00110440628020bd80022a20841804053000441102830bc176001742203108f408c008e044062100811800220880c180417b0021c1101884180460004406210642408c0008870420c290118001101884182b9bb00000220880c340050004406210605c78c000880c4201020a58001101884180482b000445a2108418046
  | 6, 4, 1 => 0x17444020283008c002e84406212281180011018d4420c0bb00022a410814180460000022031080456a000880d48210600180011108140807403000441110a2c09ad6000440621008105ec001124022390601180011018d4420403b000220310948081e60004406210601158c002e84406210201d8001101884180414b00044110188758046
  | 6, 4, 2 => 0x440621023000ec006f0440621060ad8018b0880c420403b000220329068082f6000881e210703008c00088840a0cd881180011018841804d83001b01101884182b6000884202060101ac000880eaa0c021c5800221080818044a3000ba490188490046000882203d781290c00110840488060118001101884ebae023000441110814182b6
  | 6, 4, 3 => 0x20c22031080408c000880c42bb060ad8001101918420c043000220310830a40060004407551083056c00110440621ab06180011018841804d9b000220310804088060000022031083058a000880c7021060ad800e30880c425202300023b201884180860004406ee290105ec000880c42010d011800110188402040c3000ba110193834046
  | 6, 4, 4 => 0x1742203008105ec00da0440621060118005d108080a0c023000441101886f618600174a6321083008c000880c420c0405d800f80880c420c15b0002203108314e71600044062100810bcc000880c42b5060118001101884d4520c3000220306010782f6000440621020200ec0011044062159811800220880c540c0230004411018a818186
  | 6, 4, 5 => 0x88221c108a008c0011240435006011800b90880c420c023000220310824085e60008822031581c5ec00ca04406210201d800110197c420c0430002203060105fb760004406210d010fac0011044382106011800830880c420c023000220310a6018086000882203db03008c000880c422802201800220880c42045bb000220310ed4182b6
  | 6, 4, 6 => 0x6ec220306011cac000880c420c024dd8001101884a404dd3001fe1101884020460004406541083008c001104406210c6e5800000880c420416a801c6110188409b86003fc2203290105ec001104406213518580011019181817403000220310830a408600044062106020e2c000880c42280217980011018d4180417b000ba1101830082f6
  | 6, 4, 7 => 0x44110183050176000882203060137cc000880c420c026f5800900880c420c0430004411018302fbc6
  | 7, 0, 0 => 0x8aa2110188418047000882221028300807700088223b10830080a7000882203678841804700044760310830085e7000882203c10841804700088220310830081f7003d0440310830081670030c220310830a404700088220310830099b700370441101884080770008822da4308418047000027a110188418046000880621350300816700088222102efc180470038c44110188408077
  | 7, 0, 1 => 0x470441101884182b700588441101884180470008822031083009c270008abc110188418047000000011018840204500000062101030a4046000882203109a80807700044062106010d68070008806210622c081670008806210103008807000882203060680817700088220310833820470008823c0018841804700088062101030340470008806210103008187000882203108100fb87
  | 7, 0, 2 => 0x17422da018841804700089e4110188408077000882221060101568700088070c108300816700088227310830082f70008807c410808180470008806210283008167000882203108300204700088072110808180470008822031083008c1700088060f10830087a700088220306148082f7000882203e188418047000004411108141804600088062106010f41670000044110188418006
  | 7, 0, 3 => 0x88921101884182b7000002203aa88418046003d022f30188418047002fc4411108141804700088220310810f407700088220310830562f70000022031c08418046000882203e28841804700088228601884182b7000004411019bc1804600044062106010bc6b700001bc11018841804600089201101830082f700000441101884d418600088220310a2c0807700088062101030085e7
  | 7, 0, 4 => 0x882203e5884180470072844110188418047000882203108300816700000220310aec180460008823c901884180470008822031083009aa711045b40310830081780008b90110188418047000882203860840807700044062101030088070008ae00310830081670008822031081408077000882203e38841804700470220310830a404700044064610830088070008822031083009c67
  | 7, 0, 5 => 0x88220310830342b700088223b108141804700088220310830a0047000882203108300961700088220310830082b700088220310830302b70008822031083050047000440621060102e80700089860310830087a70008822031083009cd7000017e11018841804600088220310f301804700088220307884180470000044f201808180460008822031083009bc700000ba530188418046
  | 7, 0, 6 => 0x4411018841808600088224610830080a7000882203060105e0a700044062101030085e70008ba003108081804700088220310830568070008b9e11018841804700044062106148082f700044064610830085e70017422031083008087000004403060105e1660008806210103009ce7000882203108324604700088220310830094870008822460e0841804700000ba1110830080a6
  | 7, 0, 7 => 0x441110830080d600000441110830089460008822031083009d37000882221060102e0a7001742203190841804700000441110a201804600044062106010bc1770008822210622c086b700370441101830082f7000880621e90300816700124220310830a4047003fc440310808180470008ba2110188418047001742203108309004700000220310830a42b60017422032708418047
  | 7, 0, 8 => 0x8823d6018841804700088220335030082f7004c04411018841804700088222102830086b7000898611018841804700088222106010152f7110440621061200817800044062106148340470008892110188490047000440621061480818700088220310830bc2b70008baa11018841804700174220310a4c18047002e422031083008177000004411018100e2f60008822031083009d47
  | 7, 0, 9 => 0x88220310e64180470008822031083009da700088224201884180470008823d9018841804700174440310830081670008822030622c082f7000004406018841804600089e41101830082f7000882203108305708700088220327084340470008822031083009a7700088220310920081870024022031083008807000440621ec030085e700047ae0310830a404700044065f10830085e7
  | 7, 0, 10 => 0x89b4031083008167000882246108141804700088220302830082f700174220310830020470031444110188418047000004490078841804600089201110830080a7000882203108300861700240220310830085e7000882286018e41804700088220306010f42f700000ba111081418046000004411610841804600588ba110188418047000440621ed830a404700088222106148080a7
  | 7, 0, 11 => 0x8822031083056077000882260018841804700088220310832ce0470008822210283008177000440621060101480700470441101884180470008823dd018841804700088220311884180470008822031083009dc7000000621060102c80600174441101884080770000044110a0841804600088220310830096f7003fc441101884182b700088220386030082f70008822210101418047
  | 7, 0, 12 => 0x378441101884182b7000002203520841804600000062106010bc166000002203108100e806003fc220310830a404700174220307884180470077c441101884180470077844110188418047000882203108300987700174220310830081670000044113988418046000887606018841804700370220310830088070008822da018840807700088741101884180470008876031080818047
  | 7, 0, 13 => 0x8806210612008167000892011108311604700370220310830085e700000ba11018841808600088064e10830081670008892110188418047000440621350300880700000441101884182b600088220310833c00470000044c301884187a600044062106010bc0a700088220310830082f700174220310830082b70017422f301884180470000044210601014166000882203350a818047
  | 7, 0, 14 => 0x8822031083034047003c8220310830088070008822031083008187000882203d788418047000004411108100e0a600000441164084180460000022032f8841804600088062101030086b700000220310810bc076000882203060105fe1700088222102830a404711044060f108300817800000441119084180460008a781101884182b7000440621061480807700088228601884a0047
  | 7, 0, 15 => 0x3d0441110830080a700044063810830a404700000220310830a4046000002203108300871600175861101884180470008b20110188418047000882203348841804700088220310bb818047000882203270840807700044062135030085e7000892011108141804700088861101830082f700088062149830081670004406210622c088070030cf611018841804700000220310830bc176
  | 7, 1, 0 => 0x8823e3018841804700174441101830082f7002e4441101884180470008822039f084182b700088220310f6c180470008822031083057177000882203e20841804700089e41110830080a7000882242108300818700088223b01884182b70004406210622c085e700088220310a4c080770020c44110188418047000882203f1084180470008822031083008ed70008823d70188418047
  | 7, 1, 1 => 0x882203108381804700370441110814180470008822da01830082f7000882203108a81804700088230c10830080a70008822bc018841804700088222102830080a7000002203060105ee560038c220310830080770008bc8110188418047006ec441101830082f70000044210283008166000882203010300817700088220323030081770008822e810830080a700088222106010f40a7
  | 7, 1, 2 => 0x11044062106010d6188003d0441110814180470008823e50188418047003fc44110188418047000882221029a8180470008822031083009ce700088220310830573b700001c6110188418046000882253018841804700176381101884180470000044111081408076000002203060105e80600088220310830d62b7000882203108300986700044760310830a40470008822031083009377
  | 7, 1, 3 => 0x88220327030082f7000882203108300807700088222102831160470008822031083009e9700000ba1101884182b600000441101884020460008822031a0841804700044062106148086b700174220310830082f7007a04411018841804700000220306010bc2f600088062106010561670079c4411018841804700088064e118841804700088060f10830081670008823e60188418047
  | 7, 1, 4 => 0x17422031083034047000889203108309004700088220310d4c180470017422031083008187000882203108100f48700378441101884180470008822031081056077000440621352ec1804700088220310830086870008822031083009ea7000882221064d0080a7000882203078840807700088220310808182b700088220323084182b7000882203108100e1670008822031083008cc7
  | 7, 1, 5 => 0x44064610830a404700000441101884a00460008822031083009ed7000004411018845004600088223b01814180470008822032703034047007b044110188418047000898603108300816700174220310830088070008822031c08418047000004411018841804600088220310833d604700088220349830082f70008822210601014947000882203108302e2b700088230c1081418047
  | 7, 1, 6 => 0x45b40310830085e7000004411019181817600000441102830082f600088220310830a42b7002fc2203108141804700088220310868081870004406210614808177000898611018840807700174220310830085e7000004411210841804600088062101030080a70008822213522018047001744453018841804700045b4031083008807000882203108100fd3700044062101030a4047
  | 7, 1, 7 => 0x1124022031083008188000882221028332a04700044064e10830088070047044031083008167000880621060102ddc70008822039f08418047000882203108300917700088228601884186b7000880621060102d6f700089201101884182b7000882203109bc1804700000220310948340460008806210103008e6700088223b01884180470008822da10830080a7000882203108100fa77
  | 7, 1, 8 => 0x8822030648c082f700088220306010562f7000880621060105e167004704411018840807700088220310830086b700240220310830a404700000220310830083c6000890c03108300816700088220307830082f70008806210103116047000882203108300899700175fe110188418047007b84411018841804700088222102d4018047112402203108303404800088220310eac182b7
  | 7, 1, 9 => 0x8823f00188418047000882203108100e2f700000f611018841804600370441101884182b70008822c210830087a7001744411108141804700088070c108081804700088220310a34180470008892030788418047001742203108300807700088220310830560a700088220310830093b70008823ef018841804700000ba11018840204600044064e10830085e70000044031083056166
  | 7, 1, 10 => 0x4406210601100c1700001fe1101884a4046000882203108081804700044062106148080a700000222102830088060008822032308418047000882203109a8182b700089861101830082f700000062106148081660000022031a88418046000880621060102c80700000ba1101884180460008822da1081418047000004411018845607600088062106068081670008806210601030167
  | 7, 1, 11 => 0x22031083008c06000002203109480807600088220310831162b7003bc4411018841804700088062106010bc167000882203f888418047000882203108100e8070008822031083008177000882203108302e187000882203230845004700088220310d5818047000882203108680807700370220310830a40470008822031081030077000882203d7884080770008822031083009967
  | 7, 1, 12 => 0x8822032f8841804700044060f108300880700088220310a681804700088220310810bc07700088220386084182b700174223b018841804700088224e1081418047000882203270841800700088220310dec1804700044062135030a40470017444110188418087000018a03108081804600088220310830095a700000222102830085e600089201107884180470008822031083350047
  | 7, 1, 13 => 0x3fc4403108300816700044060f10830085e7000890c600188418047000882221060101416700720220310830085e70008822031083008717000882221498141804700470441101830082f7000882203f908418047000440621061491604700044062106010307d70000022031083008086000440621060105680700088220310830bc1770004406210601101cd700088220310f6018047
  | 7, 1, 14 => 0x3fc4411018840807700088220310eac18047000880621060100e16700000441101830562f60030c220310830088070008823f5018841804700088220310830081e70008822031083009b9700001c6110188408076007d0440310830081670008822031083008f0700174220310830086b700044062106010bc2b700000441139830082f600089201101884180470008822031083009f37
  | 7, 1, 15 => 0x3704411018841804700174220310808180470000022031083008c16001742203230841804700000220306148082f60038c4411018841804700088220377030082f7000882203060105e80700000440310830081660030c220310830085e700088220306068082f700088220306010302f700001e8f30188418046000882203060105ee570008823e5018840807700089b4031080818047
  | 7, 2, 0 => 0x174441101884182b7000882203109a818047000882203109a818187004702203108300880700000ba1101a4c1804600088220f1081418047003bcba11018841804700088220306010bc2f70008bec11018841804700174220310830081770008822031083008e6700384441101884180470000044110188408076000882203060105eed700000220310830020460004406461a88418047
  | 7, 2, 1 => 0x220310830087d6000882203109981804700000001101884180850000022031083056806000440621060105e80700470220310830085e7000882203060105f8670008822031083116047000004411019383404600378220310830082b70008822031083009f770000044490188490046000440621060105ee5700088220310da41804700088222102830082b70008920114308418047
  | 7, 2, 2 => 0x8823700188418047000882203060100e2f7000004411028300817600044064e5208418047000004421010141804600000220310830bc2b60008822031083009ba70004406210606808807000440621060103080700044062106010bc2f700088220310830081570017520110188418047003fc441101830082f7000898611108141804700174220310830a40470017422031083008717
  | 7, 2, 3 => 0xba110188408076000440621060110137700044064e10830a404700370ba110188418047004704411108141804700088220310830095f700045b4e9018841804700000441101830082f600088220310a4c182b70008823f80188418047000882203109483404700044062106068085e700044062106010bc18711240220310830081780020c2203108303404700088220327084182b7
  | 7, 2, 4 => 0x88220310ea00807700001bc1101884182b6000882203108102e077003fc22031083008807007e44411018841804700000441110814182b6000882203230841817700088222102830082f700088220310d40180470017444110188402047001742203109a81804700088228610814180470008822032308408077000882203108332a047000888611018841804700384ba110188418047
  | 7, 2, 5 => 0x88220307884182b70008822031083009fa70008ae8110188418047000004411018a8180460004406210601101ea70008822031083057aa7000882203109a80818700088230f0188418047003fc220310830085e70000022031083008e56006ec44110188418047000440621060100e80700002381101884185e60008822031083008007001744411018841804700088220310ad818047
  | 7, 2, 6 => 0x882203270841804700044062106148082b700000ba1101830082f60000172110188418046000882203108300808700044060f10830a404700000220310830085e60000044110e08418046000010611018841804611044060f108303404811044060f108300818800089201101884080770008822031083009fb7000882203109480807700044062106010bc0770000022031083008806
  | 7, 2, 7 => 0x8822031083160047000882203060102e2f7000002203108300937600088220310833f804700088220323030082f7
  | 8, 0, 0 => 0x7f88822031083008e220880c420c02179c0011018841852023088220310830088071104406210606808e220880c420c02061c44490880c420c023800441101884182b6110440621060105ef1c11044062106011c44c30880c420c023888220310830082b711045e6031083008e220880c1e2106011c44110188418040b380044111081418046
  | 8, 0, 1 => 0x882203060105ec220880c420c45811c441101884d40c023800441101884080766e08822031083008e001100c420c02059844900880c420c023888220310830a4047110440621060102ee220880c420206011c441101918420c023800ba11018841804611044062106010d6e22088ec062106011c00220880c420c02308822031083008077
  | 8, 0, 2 => 0x88220310a4c1804711044064e1083008e000880c420c021798001101884180440317444110188418047
  | 9, 0, 0 => 0x44110188418046
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xccb2ddc4925c0000000000000000000000000000000000000000000000000000ff8000ff80000000000000000000000000000000000000000000000000000000c00e00c00e0000000000000000000000000000000000000000000000000000000c30dd3471df0000000000000000000000000000000000000000000000000000fc0fc0fc0fc00000000000000000000000000000000000000000000000000000c38000c380000000000000000000000000000000000000000000000000000000334d22030c20000000000000000000000000000000000000000000000000000000001c30619f
  | 0, 1 => 0xfc0000fc00000000000000000000000000000000000000000000000000000000c38e00c38e0000000000000000000000000000000000000000000000000000003ff1ff3ff1ff0000000000000000000000000000000000000000000000000000334d223b6da3000000000000000000000000000000000000000000000000000000001c00001c000000000000000000000000000000000000000000000000000003f03f03f03f0000000000000000000000000000000000000000000000000000030c20030c2000000000000000000000000000000000000000000000000000000c30dd00001c
  | 0, 2 => 0x1c00001c0000000000000000000000000000000000000000000000000000000fff000fff0000000000000000000000000000000000000000000000000000ffffe3ffffe30000000000000000000000000000000000000000000000000000f00f00f80f800000000000000000000000000000000000000000000000000000f00f00c00e000000000000000000000000000000000000000000000000000000c38000c380000000000000000000000000000000000000000000000000000000fff000fff00000000000000000000000000000000000000000000000000000000c00dc00001c
  | 0, 3 => 0xc30c03471c00000000000000000000000000000000000000000000000000000fcf3dffcf3df0000000000000000000000000000000000000000000000000000c00e00c00e000000000000000000000000000000000000000000000000000000cc0ec0f40fc00000000000000000000000000000000000000000000000000000ffffe3ffffe30000000000000000000000000000000000000000000000000000030c20030c200000000000000000000000000000000000000000000000000000030c3c030c3c0000000000000000000000000000000000000000000000000000000000306183
  | 0, 4 => 0xfcf3dffcf3df0000000000000000000000000000000000000000000000000000c38000c380000000000000000000000000000000000000000000000000000000cfb000c380000000000000000000000000000000000000000000000000000000f3c000c380000000000000000000000000000000000000000000000000000000f3c000fbe0000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000c38e3cc38e3c0000000000000000000000000000000000000000000000000000300000386183
  | 0, 5 => 0x3c71c33c71c30000000000000000000000000000000000000000000000000000334d22000c000000000000000000000000000000000000000000000000000000ccb2ddfcf3df0000000000000000000000000000000000000000000000000000f3cf22ffffe30000000000000000000000000000000000000000000000000000f3cf22cb8e200000000000000000000000000000000000000000000000000000030c3c030c3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c20336da3
  | 0, 6 => 0xfff0ddfff01c00000000000000000000000000000000000000000000000000000c30000000000000000000000000000000000000000000000000000000000000cfbefd0000000000000000000000000000000000000000000000000000000000cfb000f7f00000000000000000000000000000000000000000000000000000000000003061830000000000000000000000000000000000000000000000000000fc0fc0c00e000000000000000000000000000000000000000000000000000000334d223b0da00000000000000000000000000000000000000000000000000000334000030000
  | 0, 7 => 0x3342dd3b625c00000000000000000000000000000000000000000000000000000f3ce1071c600000000000000000000000000000000000000000000000000000334d22336da30000000000000000000000000000000000000000000000000000f3cf22ffffff0000000000000000000000000000000000000000000000000000ff8ffcff8ffc0000000000000000000000000000000000000000000000000000fff0c0fff1c00000000000000000000000000000000000000000000000000000c00e1cc00e1c0000000000000000000000000000000000000000000000000000f3cf3ec38e3c
  | 0, 8 => 0xc00e00c00e000000000000000000000000000000000000000000000000000000cfbefdf7ffff0000000000000000000000000000000000000000000000000000334d223f7de30000000000000000000000000000000000000000000000000000cc0ec0c00e000000000000000000000000000000000000000000000000000000fff1c3fff1c30000000000000000000000000000000000000000000000000000fc0fc0fc6fc30000000000000000000000000000000000000000000000000000ffffff030c3c000000000000000000000000000000000000000000000000000003f03f3ff1ff
  | 0, 9 => 0x334d3e00001c0000000000000000000000000000000000000000000000000000f3cf3efbefbf0000000000000000000000000000000000000000000000000000cfbee1f7ffe30000000000000000000000000000000000000000000000000000fff000fff1c30000000000000000000000000000000000000000000000000000fffd22fffc2000000000000000000000000000000000000000000000000000003340000300000000000000000000000000000000000000000000000000000000fffd22fffda300000000000000000000000000000000000000000000000000003340003b6000
  | 0, 10 => 0xfff000fbe00000000000000000000000000000000000000000000000000000003340003b60000000000000000000000000000000000000000000000000000000fc003ffc003f0000000000000000000000000000000000000000000000000000c38e3cc38e3c0000000000000000000000000000000000000000000000000000fff000c380000000000000000000000000000000000000000000000000000000334d2200000000000000000000000000000000000000000000000000000000000c30dd30619f0000000000000000000000000000000000000000000000000000300d00386d83
  | 0, 11 => 0xcfbefdc38e3c00000000000000000000000000000000000000000000000000000c30dd0000000000000000000000000000000000000000000000000000000000ffffffc38e3c0000000000000000000000000000000000000000000000000000c00e00c00e000000000000000000000000000000000000000000000000000000000fff000e3c0000000000000000000000000000000000000000000000000000fff000fff1830000000000000000000000000000000000000000000000000000f3cf22c38e200000000000000000000000000000000000000000000000000000fff000ff8000
  | 0, 12 => 0xc300034718300000000000000000000000000000000000000000000000000003f70003f700000000000000000000000000000000000000000000000000000000c30dd3401dc0000000000000000000000000000000000000000000000000000fc7fc3c00e000000000000000000000000000000000000000000000000000000330d20030c200000000000000000000000000000000000000000000000000000030c200000000000000000000000000000000000000000000000000000000000ffffffcf9e7c0000000000000000000000000000000000000000000000000000fc3000fc7000
  | 0, 13 => 0xc3801cc3801c00000000000000000000000000000000000000000000000000003c7e3c3c7e3c0000000000000000000000000000000000000000000000000000fc0fc0f40fc00000000000000000000000000000000000000000000000000000fc3fddc00e1c00000000000000000000000000000000000000000000000000000c00c03401c000000000000000000000000000000000000000000000000000003f7dff3f7dff0000000000000000000000000000000000000000000000000000c38e3cf3efbf00000000000000000000000000000000000000000000000000000c00c03461c3
  | 0, 14 => 0xffcffec38e3c0000000000000000000000000000000000000000000000000000c38e3c3c71c300000000000000000000000000000000000000000000000000003340003b61830000000000000000000000000000000000000000000000000000fc0fc0c00e000000000000000000000000000000000000000000000000000000fc7fc3fc7fc30000000000000000000000000000000000000000000000000000c00e00fc7fc300000000000000000000000000000000000000000000000000000000003c71c300000000000000000000000000000000000000000000000000000c30c13c71c3
  | 0, 15 => 0xcc3edd0000000000000000000000000000000000000000000000000000000000ccbd22c49da300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff3c7fff0000000000000000000000000000000000000000000000000000fff0dd00000000000000000000000000000000000000000000000000000000000c30003470000000000000000000000000000000000000000000000000000000ffffe3cf9e6000000000000000000000000000000000000000000000000000003f7000377000
  | 1, 0 => 0xcfb0ddc380000000000000000000000000000000000000000000000000000000fc3fddfc7fdf0000000000000000000000000000000000000000000000000000fc30c0fc71c000000000000000000000000000000000000000000000000000003f7dff030c3c0000000000000000000000000000000000000000000000000000ffffff030c20000000000000000000000000000000000000000000000000000030411e08001c00000000000000000000000000000000000000000000000000000c30c03471c30000000000000000000000000000000000000000000000000000000000ffffff
  | 1, 1 => 0xc0001cc0001c00000000000000000000000000000000000000000000000000000c301c00001c0000000000000000000000000000000000000000000000000000c38e3c00001c0000000000000000000000000000000000000000000000000000ff4fe2c30e200000000000000000000000000000000000000000000000000000300d00380d800000000000000000000000000000000000000000000000000000fcf3c3fcf3c300000000000000000000000000000000000000000000000000000c3f22347e2000000000000000000000000000000000000000000000000000003c0dc03c0dc0
  | 1, 2 => 0xccb2ddc0821c0000000000000000000000000000000000000000000000000000c00e00f06f830000000000000000000000000000000000000000000000000000334d220b0c20000000000000000000000000000000000000000000000000000003803c03803c0000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000fff0c0fff0000000000000000000000000000000000000000000000000000000000c00306d830000000000000000000000000000000000000000000000000000ffffc0ffffc0
  | 1, 3 => 0xc30ddcb8e200000000000000000000000000000000000000000000000000000fff000f7f00000000000000000000000000000000000000000000000000000003f70003b60000000000000000000000000000000000000000000000000000000fff000000fff0000000000000000000000000000000000000000000000000000fc0fc0fc0fc00000000000000000000000000000000000000000000000000000c38e3cc00e0000000000000000000000000000000000000000000000000000000c301c34701c00000000000000000000000000000000000000000000000000003f7dff3b6dbf
  | 1, 4 => 0xc30dd3c71df000000000000000000000000000000000000000000000000000003ffc003ffc000000000000000000000000000000000000000000000000000000c30dd04105c0000000000000000000000000000000000000000000000000000f3cf3e0000000000000000000000000000000000000000000000000000000000c00e00c00e000000000000000000000000000000000000000000000000000000c381c3c381c300000000000000000000000000000000000000000000000000003c7fff000e3c00000000000000000000000000000000000000000000000000000c30dd000000
  | 1, 5 => 0xf0c31ef8e39f00000000000000000000000000000000000000000000000000003c71c33c71c3000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000003041023c71c3000000000000000000000000000000000000000000000000000003001c03001c0000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000f03f1dc87e1f0000000000000000000000000000000000000000000000000000c08200f0e383
  | 1, 6 => 0xfcf3dfcc925c0000000000000000000000000000000000000000000000000000c38e3c030c2000000000000000000000000000000000000000000000000000000f3cfd030c200000000000000000000000000000000000000000000000000000334d2203000000000000000000000000000000000000000000000000000000000300003361830000000000000000000000000000000000000000000000000000fc3000fc000000000000000000000000000000000000000000000000000000003f7dff377dff0000000000000000000000000000000000000000000000000000300000380000
  | 1, 7 => 0xffffffc00e000000000000000000000000000000000000000000000000000000f34f22fb6fa30000000000000000000000000000000000000000000000000000c38e20c38e200000000000000000000000000000000000000000000000000000fc30ddfc71df00000000000000000000000000000000000000000000000000003f7dff0000000000000000000000000000000000000000000000000000000000334d22c4925c0000000000000000000000000000000000000000000000000000ffffff00001c00000000000000000000000000000000000000000000000000003f7dff0f1c7c
  | 1, 8 => 0xc00000c000000000000000000000000000000000000000000000000000000000f00e00f80e000000000000000000000000000000000000000000000000000000ffffffc380000000000000000000000000000000000000000000000000000000ffffff000e3c0000000000000000000000000000000000000000000000000000fff0ddfff1df0000000000000000000000000000000000000000000000000000fc3fc0fc7fc000000000000000000000000000000000000000000000000000000000003471df0000000000000000000000000000000000000000000000000000ccb2ddffffff
  | 1, 9 => 0xfc0e00fc0e000000000000000000000000000000000000000000000000000000334d003b6d83000000000000000000000000000000000000000000000000000003f01d03f01f00000000000000000000000000000000000000000000000000003c70003c700000000000000000000000000000000000000000000000000000000c00dc3461df0000000000000000000000000000000000000000000000000000fc0fc0fc7fc30000000000000000000000000000000000000000000000000000334d223b6da30000000000000000000000000000000000000000000000000000fc00c0fc01c0
  | 1, 10 => 0xfc0fc0f80f800000000000000000000000000000000000000000000000000000ffc000ffe000000000000000000000000000000000000000000000000000000003f03f03803c00000000000000000000000000000000000000000000000000003f70dd3f71df0000000000000000000000000000000000000000000000000000fff003fff0030000000000000000000000000000000000000000000000000000fff1c3fff0000000000000000000000000000000000000000000000000000000fff022fff0230000000000000000000000000000000000000000000000000000030000030000
  | 1, 11 => 0xc38e1cc38e1c0000000000000000000000000000000000000000000000000000ffffffcb8e200000000000000000000000000000000000000000000000000000fff2c0fff2400000000000000000000000000000000000000000000000000000fffffffc0fc00000000000000000000000000000000000000000000000000000c38000c380000000000000000000000000000000000000000000000000000000ff4fe2ff6fe30000000000000000000000000000000000000000000000000000cff2ffc7f27f0000000000000000000000000000000000000000000000000000ffffff0b0c20
  | 1, 12 => 0xf00f00c80e0000000000000000000000000000000000000000000000000000003c7fff3c7fff00000000000000000000000000000000000000000000000000003c71c3000000000000000000000000000000000000000000000000000000000033f13f0bf03f0000000000000000000000000000000000000000000000000000ffffffc4925c00000000000000000000000000000000000000000000000000000000003061830000000000000000000000000000000000000000000000000000fffffffbefbf00000000000000000000000000000000000000000000000000000c0fff340fff
  | 1, 13 => 0xffffffff8ffc00000000000000000000000000000000000000000000000000003f7de33f7de300000000000000000000000000000000000000000000000000003041023861830000000000000000000000000000000000000000000000000000ffffff04105c00000000000000000000000000000000000000000000000000000c3fff041fff000000000000000000000000000000000000000000000000000003ff3f03fe3f0000000000000000000000000000000000000000000000000000ff4fe20000000000000000000000000000000000000000000000000000000000c3fe3fc3fe3f
  | 1, 14 => 0xf22000e200000000000000000000000000000000000000000000000000000ffffffcf9e7c00000000000000000000000000000000000000000000000000003f7de30000000000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fffe3cfffe3c0000000000000000000000000000000000000000000000000000000000ff6fe30000000000000000000000000000000000000000000000000000000e3c000e3c
  | 1, 15 => 0xffffff3b6da30000000000000000000000000000000000000000000000000000fc0fc03c0dc000000000000000000000000000000000000000000000000000003f7d223f7da30000000000000000000000000000000000000000000000000000c38c20c38c200000000000000000000000000000000000000000000000000000fffd22c38c200000000000000000000000000000000000000000000000000000007fff007fff0000000000000000000000000000000000000000000000000000f3cfffcb8fff0000000000000000000000000000000000000000000000000000ffffffc38e20
  | 2, 0 => 0xf3cd22c380000000000000000000000000000000000000000000000000000000fc0ec0fc0fc000000000000000000000000000000000000000000000000000000c30dd04105c0000000000000000000000000000000000000000000000000000fffffffffe3c0000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000f7ffff0000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000fc0dc0fc0dc0
  | 2, 1 => 0xff8e3cff8e3c0000000000000000000000000000000000000000000000000000ffffffc0821c0000000000000000000000000000000000000000000000000000ffffffc082000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000300fc0380fc00000000000000000000000000000000000000000000000000000334d223b61830000000000000000000000000000000000000000000000000000ccb2ddc4925c0000000000000000000000000000000000000000000000000000f3cf22000000
  | 2, 2 => 0xc38e20c38e200000000000000000000000000000000000000000000000000000330d203b6da30000000000000000000000000000000000000000000000000000ffbffdc38e3c0000000000000000000000000000000000000000000000000000300d00380d800000000000000000000000000000000000000000000000000000000fff306fff00000000000000000000000000000000000000000000000000003c7fff0000000000000000000000000000000000000000000000000000000000fc4fc2fc6fc30000000000000000000000000000000000000000000000000000fcbfc0fc9fc0
  | 2, 3 => 0xff0ff0000000000000000000000000000000000000000000000000000000000fc0fc0fc0fc00000000000000000000000000000000000000000000000000000f3f000cbf0000000000000000000000000000000000000000000000000000000ffffff3471df0000000000000000000000000000000000000000000000000000cff2ffc7927c0000000000000000000000000000000000000000000000000000fc0fc0fc0fc00000000000000000000000000000000000000000000000000000c38e3cc00e1c0000000000000000000000000000000000000000000000000000cc3000f47000
  | 2, 4 => 0xccb2ddc4925c0000000000000000000000000000000000000000000000000000fff0c0fff1c300000000000000000000000000000000000000000000000000000c00dc3401dc00000000000000000000000000000000000000000000000000000c0cc0340dc000000000000000000000000000000000000000000000000000003c71df3c71df0000000000000000000000000000000000000000000000000000cfbe3cf7fe3c0000000000000000000000000000000000000000000000000000cfb0ddf7f1df0000000000000000000000000000000000000000000000000000ffffffc38c20
  | 2, 5 => 0x3f03f00000000000000000000000000000000000000000000000000000000000c30dd3471df0000000000000000000000000000000000000000000000000000fc0fe2fc0fe30000000000000000000000000000000000000000000000000000334d22030000000000000000000000000000000000000000000000000000000033f0003bf0000000000000000000000000000000000000000000000000000000ffffff0380200000000000000000000000000000000000000000000000000000000000fcf3df00000000000000000000000000000000000000000000000000003c71df000000
  | 2, 6 => 0x3b6da30000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000c3800000000000000000000000000000000000000000000000000000000000000ff0ff37f1ff000000000000000000000000000000000000000000000000000000301d00701f00000000000000000000000000000000000000000000000000003c00c03c01c00000000000000000000000000000000000000000000000000000334d223b6da30000000000000000000000000000000000000000000000000000ffffff03f03f
  | 2, 7 => 0xdff000dff0000000000000000000000000000000000000000000000000000f3cf3ecb8e3c0000000000000000000000000000000000000000000000000000fffd220000000000000000000000000000000000000000000000000000000000ffff22fffe200000000000000000000000000000000000000000000000000000f3c000cb80000000000000000000000000000000000000000000000000000000fc3fdd0000000000000000000000000000000000000000000000000000000000cf80c0f781c00000000000000000000000000000000000000000000000000000cfb000c79000
  | 2, 8 => 0x3ff1ff0000000000000000000000000000000000000000000000000000c3ce3ec38e3c0000000000000000000000000000000000000000000000000000f3ce3cfbee3c0000000000000000000000000000000000000000000000000000c3f000c3f0000000000000000000000000000000000000000000000000000000fc3fc1fc1fc00000000000000000000000000000000000000000000000000000fff1c0fff1c00000000000000000000000000000000000000000000000000000ffffffc3801c0000000000000000000000000000000000000000000000000000334d223b6da3
  | 2, 9 => 0xfff0c1fff1c300000000000000000000000000000000000000000000000000000000003471c300000000000000000000000000000000000000000000000000000c30dd0000000000000000000000000000000000000000000000000000000000334d220b0c200000000000000000000000000000000000000000000000000000fc7fc30000000000000000000000000000000000000000000000000000000000c30e3cc30e3c0000000000000000000000000000000000000000000000000000fc02c0fc02400000000000000000000000000000000000000000000000000000c0821cc0821c
  | 2, 10 => 0xffffff0410400000000000000000000000000000000000000000000000000000334d3e3b6dbf0000000000000000000000000000000000000000000000000000c38e3cffffff0000000000000000000000000000000000000000000000000000ccb2dd00000000000000000000000000000000000000000000000000000000003f4de23f6de30000000000000000000000000000000000000000000000000000334d223b6c200000000000000000000000000000000000000000000000000000fffe00fffe000000000000000000000000000000000000000000000000000000c00000c00000
  | 2, 11 => 0x3f00003f0000000000000000000000000000000000000000000000000000fffe3cc38e3c0000000000000000000000000000000000000000000000000000fc3fc1fc7fc30000000000000000000000000000000000000000000000000000000efd000fff0000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000000000000c30c10410400000000000000000000000000000000000000000000000000000fc0e00c00e0000000000000000000000000000000000000000000000000000000c30dd34701c
  | 2, 12 => 0x330d203b0da00000000000000000000000000000000000000000000000000000ff4fe2ff0fe00000000000000000000000000000000000000000000000000000c38000f3e0000000000000000000000000000000000000000000000000000000fff200fff2000000000000000000000000000000000000000000000000000000ffffffcb8e3c0000000000000000000000000000000000000000000000000000fffffff7ffff000000000000000000000000000000000000000000000000000000000003f03f00000000000000000000000000000000000000000000000000003ff1ff000000
  | 2, 13 => 0xfc0000fc00000000000000000000000000000000000000000000000000000c38e3cfbefbf0000000000000000000000000000000000000000000000000000fff000fc70000000000000000000000000000000000000000000000000000000c38000ffffff0000000000000000000000000000000000000000000000000000334d223b6da300000000000000000000000000000000000000000000000000003c70c13c71c3000000000000000000000000000000000000000000000000000033fd3f3bfdbf0000000000000000000000000000000000000000000000000000034022036023
  | 2, 14 => 0xf3cd220000000000000000000000000000000000000000000000000000000000cc00c0f401c000000000000000000000000000000000000000000000000000000c30dd0000000000000000000000000000000000000000000000000000000000ffffe2ffffe30000000000000000000000000000000000000000000000000000fff000cf90000000000000000000000000000000000000000000000000000000c38e3c030c3c0000000000000000000000000000000000000000000000000000ffffff00901c0000000000000000000000000000000000000000000000000000fc0ffffc0fff
  | 2, 15 => 0xfbefbf0000000000000000000000000000000000000000000000000000cc32ddc4125c0000000000000000000000000000000000000000000000000000fff000fff1800000000000000000000000000000000000000000000000000000000ffc000ffc00000000000000000000000000000000000000000000000000000f3cfd377dff0000000000000000000000000000000000000000000000000000cf8000f780000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000000ffffffcb8000
  | 3, 0 => 0x1c30001c300000000000000000000000000000000000000000000000000000c30c13471c30000000000000000000000000000000000000000000000000000fff2ddfff25c0000000000000000000000000000000000000000000000000000ccb000c490000000000000000000000000000000000000000000000000000000ffffff03803c0000000000000000000000000000000000000000000000000000cc3eddf47fdf0000000000000000000000000000000000000000000000000000fc4fc2fc0fc00000000000000000000000000000000000000000000000000000c38e3cf7ffff
  | 3, 1 => 0xf3f000e3f0000000000000000000000000000000000000000000000000000fff000fff0000000000000000000000000000000000000000000000000000000000000ffffe30000000000000000000000000000000000000000000000000000fc0000fc00000000000000000000000000000000000000000000000000000000ffffffc490000000000000000000000000000000000000000000000000000000f3cf22cb8e200000000000000000000000000000000000000000000000000000ffffff000c000000000000000000000000000000000000000000000000000000000f3e000fbf
  | 3, 2 => 0xfff1df000000000000000000000000000000000000000000000000000003ffff03ffff0000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000ffffffc79e7c000000000000000000000000000000000000000000000000000003f03f03903c0000000000000000000000000000000000000000000000000000c08fffc08fff0000000000000000000000000000000000000000000000000000fc0fc0fc0fc00000000000000000000000000000000000000000000000000000fff01cfff01c
  | 3, 3 => 0xfff1c30000000000000000000000000000000000000000000000000000000000ffffffc38e3c0000000000000000000000000000000000000000000000000000fff022fff0200000000000000000000000000000000000000000000000000000030c203b6da30000000000000000000000000000000000000000000000000000000000cb8e20000000000000000000000000000000000000000000000000000000000038618300000000000000000000000000000000000000000000000000003c3ddd3c7ddf0000000000000000000000000000000000000000000000000000000000000000
  | 3, 4 => 0xc30dd04105c00000000000000000000000000000000000000000000000000003c7fe33c7fe30000000000000000000000000000000000000000000000000000ffffffc38e000000000000000000000000000000000000000000000000000000334d220000000000000000000000000000000000000000000000000000000000ffffff0800000000000000000000000000000000000000000000000000000000334fff0000000000000000000000000000000000000000000000000000000000f3cf22cb8e200000000000000000000000000000000000000000000000000000ffffffc00e1c
  | 3, 5 => 0xcfbefdc79e7c0000000000000000000000000000000000000000000000000000334000000000000000000000000000000000000000000000000000000000000000b01d00901c0000000000000000000000000000000000000000000000000000334f223b6fa30000000000000000000000000000000000000000000000000000f3cf22fbefa30000000000000000000000000000000000000000000000000000334d220b0c2000000000000000000000000000000000000000000000000000003041020000000000000000000000000000000000000000000000000000000000ccb2ddf4f3df
  | 3, 6 => 0xc30c10000000000000000000000000000000000000000000000000000000000c38e3cc38e3c0000000000000000000000000000000000000000000000000000f3cf220000000000000000000000000000000000000000000000000000000000ffffff030000000000000000000000000000000000000000000000000000000000001c3471df0000000000000000000000000000000000000000000000000000fc3fddfc0fdc0000000000000000000000000000000000000000000000000000334d22000c0000000000000000000000000000000000000000000000000000000c30dd3471df
  | 3, 7 => 0xc00e0000000000000000000000000000000000000000000000000000000000003c71c33c71c300000000000000000000000000000000000000000000000000000000003f7dff00000000000000000000000000000000000000000000000000003041020800000000000000000000000000000000000000000000000000000000ffffff3c71c30000000000000000000000000000000000000000000000000000000000c4925c0000000000000000000000000000000000000000000000000000c08200c082000000000000000000000000000000000000000000000000000000ccb2dd000000
  | 3, 8 => 0xffffffffffff00000000000000000000000000000000000000000000000000000c30dd3061830000000000000000000000000000000000000000000000000000f3cf3e3b6da30000000000000000000000000000000000000000000000000000f3cd22fbeda30000000000000000000000000000000000000000000000000000cfbefd3471df00000000000000000000000000000000000000000000000000000c30dd3470000000000000000000000000000000000000000000000000000000334d003b6d800000000000000000000000000000000000000000000000000000ffcfe2ff8fe0
  | 3, 9 => 0xffffc0fc0fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000c30e20c30e200000000000000000000000000000000000000000000000000000cf8efcf78ffc0000000000000000000000000000000000000000000000000000ffffff3b60000000000000000000000000000000000000000000000000000000fff000fc00000000000000000000000000000000000000000000000000000000fff0ddfff000
  | 3, 10 => 0xff4fe2fc0fc00000000000000000000000000000000000000000000000000000ff4fc0ff6fc00000000000000000000000000000000000000000000000000000fffc20fffc200000000000000000000000000000000000000000000000000000ccbfffc49fff0000000000000000000000000000000000000000000000000000cc02c0c402400000000000000000000000000000000000000000000000000000334fff3b6fff0000000000000000000000000000000000000000000000000000fffefdffffff0000000000000000000000000000000000000000000000000000ff8fc0ff8fc0
  | 3, 11 => 0xffffff3470000000000000000000000000000000000000000000000000000000ffffffffffc00000000000000000000000000000000000000000000000000000fc3fdd3471df00000000000000000000000000000000000000000000000000000000dd0001df00000000000000000000000000000000000000000000000000003f7dff3471df0000000000000000000000000000000000000000000000000000000d22000da30000000000000000000000000000000000000000000000000000ff4fe23b6da300000000000000000000000000000000000000000000000000003f7dff3b6da3
  | 3, 12 => 0xffffff3061830000000000000000000000000000000000000000000000000000fff0003b60000000000000000000000000000000000000000000000000000000fcbfddfc9fdc0000000000000000000000000000000000000000000000000000ffffddffffdf0000000000000000000000000000000000000000000000000000ff7fffff7fff0000000000000000000000000000000000000000000000000000c38fffc38fff00000000000000000000000000000000000000000000000000003c01c03c01c00000000000000000000000000000000000000000000000000000334d22380d80
  | 3, 13 => 0xfff0003470000000000000000000000000000000000000000000000000000000fffffffffda300000000000000000000000000000000000000000000000000000002dd00025c0000000000000000000000000000000000000000000000000000fffffffff1df00000000000000000000000000000000000000000000000000000c3fff347fff0000000000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000f3ff3fcbfe3f0000000000000000000000000000000000000000000000000000ffffff3f7dff
  | 3, 14 => 0x3c0220380200000000000000000000000000000000000000000000000000000fffffcfffffc0000000000000000000000000000000000000000000000000000ffcffeffefff0000000000000000000000000000000000000000000000000000ffffff000fff00000000000000000000000000000000000000000000000000000c00003400000000000000000000000000000000000000000000000000000000fc0d00fc0d800000000000000000000000000000000000000000000000000000f38f3cfb8fbc0000000000000000000000000000000000000000000000000000ff8ffcfc0fc0
  | 3, 15 => 0x334d22306183000000000000000000000000000000000000000000000000000000000030018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffc00000000000000000000000000000000000000000000000000000000ff4d22ff6da3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48a2984492580000000000000000000000000000000000000000000000000000ffa810ffb8100000000000000000000000000000000000000000000000000000ea0e88de0ec800000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000eba810dfb8100000000000000000000000000000000000000000000000000000b75d67bb6da700000000000000000000000000000000000000000000000000005df7ff75f7ff
  | 0, 1 => 0xfe0800fe08000000000000000000000000000000000000000000000000000000ebae98dfbed8000000000000000000000000000000000000000000000000000015f17721f1370000000000000000000000000000000000000000000000000000b75d67bb6da700000000000000000000000000000000000000000000000000005df7ff75f7ff000000000000000000000000000000000000000000000000000001f03701f0370000000000000000000000000000000000000000000000000000b75d67bb6da700000000000000000000000000000000000000000000000000005df7ff75f7ff
  | 0, 2 => 0x49a6bc55b6fd00000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000b65943aa49020000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000ebae98dfbed80000000000000000000000000000000000000000000000000000fff810fff81000000000000000000000000000000000000000000000000000005df7ff75f7ff
  | 0, 3 => 0x5df7d875f7d800000000000000000000000000000000000000000000000000005cf3db64d35a0000000000000000000000000000000000000000000000000000ff5feffe4fca0000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000a30c249b2ca50000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001555673165a7
  | 0, 4 => 0x48a2984492580000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000b75d67bb6da7
  | 0, 5 => 0x1451432041020000000000000000000000000000000000000000000000000000b75d67bb6da7000000000000000000000000000000000000000000000000000048a2984492580000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000ebaebcdfbefd00000000000000000000000000000000000000000000000000001555673165a70000000000000000000000000000000000000000000000000000b75d67bb6da7
  | 0, 6 => 0xffffffffffff00000000000000000000000000000000000000000000000000005df01075f0100000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000fff810fff81000000000000000000000000000000000000000000000000000005df57775f5b70000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000b75d67bb6da7
  | 0, 7 => 0xb75a88bb6a480000000000000000000000000000000000000000000000000000a30c249b2ca50000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000a20800dfbefd0000000000000000000000000000000000000000000000000000ffaffcffbffd0000000000000000000000000000000000000000000000000000ffffd8ffffd80000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 8 => 0xeb0eacdf2eed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000fff953fff9120000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001f03701f037
  | 0, 9 => 0xffffff75f7ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b65943aa49020000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fffd77fffdb70000000000000000000000000000000000000000000000000000b75800bb68000000000000000000000000000000000000000000000000000000fffd77fffdb70000000000000000000000000000000000000000000000000000b75800bb6800
  | 0, 10 => 0xfff810fff8100000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000fe0827fe08270000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000b75d6720410200000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000b75d67bb6da7
  | 0, 11 => 0xffffffffffff00000000000000000000000000000000000000000000000000005df7ff2041020000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebae98dfbed800000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000fffd77fffdb70000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000fff810fff810
  | 0, 12 => 0x5df57775f5b70000000000000000000000000000000000000000000000000000fff810fff81000000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000fe5fcbfe4fca0000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000b75d672041020000000000000000000000000000000000000000000000000000eaaa98ce9a580000000000000000000000000000000000000000000000000000fff810fff810
  | 0, 13 => 0xebaebcdfbefd00000000000000000000000000000000000000000000000000001456ac2046ed0000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005c07c87407c80000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005d57ef7567ef
  | 0, 14 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ebaebc0000000000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000fe5fcbfe4fca0000000000000000000000000000000000000000000000000000ea0e88de0ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 15 => 0xffffff204102000000000000000000000000000000000000000000000000000048a5774495b7000000000000000000000000000000000000000000000000000015556720410200000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000ffffff20410200000000000000000000000000000000000000000000000000005df01075f0100000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000fff810fff810
  | 1, 0 => 0xfffffffff9120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffd8ffffd80000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffbb6da7000000000000000000000000000000000000000000000000000049a6bc55b6fd00000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000000000dfbefd
  | 1, 1 => 0xebaebcdfbefd00000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000ebaebc55b6fd0000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000b60d40ba0d80000000000000000000000000000000000000000000000000000014514320410200000000000000000000000000000000000000000000000000005df01075f0100000000000000000000000000000000000000000000000000000fe0fc8fe0fc8
  | 1, 2 => 0x48a2984492580000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000b75d67bb6da7000000000000000000000000000000000000000000000000000001a03401b0350000000000000000000000000000000000000000000000000000ebaebc0000000000000000000000000000000000000000000000000000000000ffffd8ffffd80000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000ffffd8ffffd8
  | 1, 3 => 0x5df7ffaa49020000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff8102046ed0000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000ebaebcde0ec800000000000000000000000000000000000000000000000000005df6bc75f6fd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 4 => 0x5df7ff75f7ff000000000000000000000000000000000000000000000000000001f7d801f7d800000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000eba953dfb91200000000000000000000000000000000000000000000000000001457ef2047ef00000000000000000000000000000000000000000000000000005df7ff75f112
  | 1, 5 => 0x5cf3db64d35a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df7ff20410200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000ea0e88de0ec80000000000000000000000000000000000000000000000000000a3f8378bf83700000000000000000000000000000000000000000000000000001555673165a7
  | 1, 6 => 0x48a2984492580000000000000000000000000000000000000000000000000000ebaebc9b2ca50000000000000000000000000000000000000000000000000000ffffffbb6da70000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b60800ba0800
  | 1, 7 => 0xfffffffe4fca0000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000b75d6764d35a0000000000000000000000000000000000000000000000000000ffffff75f7ff0000000000000000000000000000000000000000000000000000eaaa98ce9a58
  | 1, 8 => 0xeba810dfb8100000000000000000000000000000000000000000000000000000fe0e88fe0ec80000000000000000000000000000000000000000000000000000fffffffff9120000000000000000000000000000000000000000000000000000ffffff2047ef0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffd8ffffd8000000000000000000000000000000000000000000000000000000000055b6fd000000000000000000000000000000000000000000000000000048a298dfbefd
  | 1, 9 => 0xfe0e88fe0ec80000000000000000000000000000000000000000000000000000b75d67bb6da7000000000000000000000000000000000000000000000000000001f03701f037000000000000000000000000000000000000000000000000000014500020400000000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000fe0fc8fe0fc8
  | 1, 10 => 0xfe0fc8fe0fc80000000000000000000000000000000000000000000000000000fff810fff810000000000000000000000000000000000000000000000000000001f03701f0370000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff813fff8120000000000000000000000000000000000000000000000000000fff953fff9120000000000000000000000000000000000000000000000000000fff837fff8370000000000000000000000000000000000000000000000000000eba810dfb810
  | 1, 11 => 0xebaebcdfbefd0000000000000000000000000000000000000000000000000000ffffffaa49020000000000000000000000000000000000000000000000000000fffa98fffa580000000000000000000000000000000000000000000000000000fffffffe4fca0000000000000000000000000000000000000000000000000000ebac34dfbcb50000000000000000000000000000000000000000000000000000ff5fefff6fef000000000000000000000000000000000000000000000000000049f2bf45f27f0000000000000000000000000000000000000000000000000000ffffffaa4902
  | 1, 12 => 0xea0e88de0ec800000000000000000000000000000000000000000000000000001457ef2047ef0000000000000000000000000000000000000000000000000000145143204102000000000000000000000000000000000000000000000000000001f03701f0370000000000000000000000000000000000000000000000000000ffffff64d35a00000000000000000000000000000000000000000000000000000000001124a50000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005c07ef7407ef
  | 1, 13 => 0xffffffffffff0000000000000000000000000000000000000000000000000000b75d67bb6da700000000000000000000000000000000000000000000000000001451432041020000000000000000000000000000000000000000000000000000ffffff64d35a00000000000000000000000000000000000000000000000000000007ef0007ef000000000000000000000000000000000000000000000000000001f03701f0370000000000000000000000000000000000000000000000000000ff5fef2041020000000000000000000000000000000000000000000000000000ebfebfdffeff
  | 1, 14 => 0xffffffeedb5a0000000000000000000000000000000000000000000000000000b75d672041020000000000000000000000000000000000000000000000000000fffffffff9120000000000000000000000000000000000000000000000000000fff8102040000000000000000000000000000000000000000000000000000000fffebcfffefd0000000000000000000000000000000000000000000000000000000000df2eed00000000000000000000000000000000000000000000000000000006ac0006ed
  | 1, 15 => 0xffffffbb6da70000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000fffd77fffdb70000000000000000000000000000000000000000000000000000ebac34dfbcb50000000000000000000000000000000000000000000000000000fffd77fffdb700000000000000000000000000000000000000000000000000000057ef0047ef0000000000000000000000000000000000000000000000000000a20fef8a0fef0000000000000000000000000000000000000000000000000000ffffffaa4902
  | 2, 0 => 0xfffd77fff9120000000000000000000000000000000000000000000000000000fe0fc8fe0fc800000000000000000000000000000000000000000000000000005df7ff64d35a0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff3165a70000000000000000000000000000000000000000000000000000000000dfbefd0000000000000000000000000000000000000000000000000000fffffffe49020000000000000000000000000000000000000000000000000000fe0fc8fe0fc8
  | 2, 1 => 0xffaebcffbefd0000000000000000000000000000000000000000000000000000ffffff64d35a0000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000fe0fc82001000000000000000000000000000000000000000000000000000000b60fc8ba0fc80000000000000000000000000000000000000000000000000000b75d67bb6da700000000000000000000000000000000000000000000000000005df7ff64d35a0000000000000000000000000000000000000000000000000000a20800000000
  | 2, 2 => 0xa208008a08000000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe0fc8fe0fc800000000000000000000000000000000000000000000000000001557ef3167ef00000000000000000000000000000000000000000000000000001457ef2041020000000000000000000000000000000000000000000000000000fe5fcbfe4fca0000000000000000000000000000000000000000000000000000feafd8fe9fd8
  | 2, 3 => 0x5df7ff2041020000000000000000000000000000000000000000000000000000ffafd8ffbfd80000000000000000000000000000000000000000000000000000a3f8108bf8100000000000000000000000000000000000000000000000000000ffffff75f7ff000000000000000000000000000000000000000000000000000048a2984492580000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000fff810fff810
  | 2, 4 => 0x48a2984492580000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005da7fc75b7fd0000000000000000000000000000000000000000000000000000fe0fc8fe0fc800000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000fffebcfffefd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffdb7
  | 2, 5 => 0x1f03700400200000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000fe0feffe0fef0000000000000000000000000000000000000000000000000000b75d67bb69020000000000000000000000000000000000000000000000000000b7f810bbf8100000000000000000000000000000000000000000000000000000ffffff204102000000000000000000000000000000000000000000000000000000000044925800000000000000000000000000000000000000000000000000005df7ff204102
  | 2, 6 => 0x9b2ca50000000000000000000000000000000000000000000000000000ffffff75f1120000000000000000000000000000000000000000000000000000eba81000000000000000000000000000000000000000000000000000000000005df7ff75f7ff000000000000000000000000000000000000000000000000000001f03701f0370000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000a208009b2ca50000000000000000000000000000000000000000000000000000ffffff21f137
  | 2, 7 => 0x7ef0007ef0000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000fffd772041020000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000ffafd8ffbfd80000000000000000000000000000000000000000000000000000eba810dfb810
  | 2, 8 => 0x1b0350000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000fffebcfffefd0000000000000000000000000000000000000000000000000000ebf810dff8100000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000fff950fff9100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ff5fefff6fef
  | 2, 9 => 0xfff953fff912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df7ff7447ca0000000000000000000000000000000000000000000000000000b75d67aa49020000000000000000000000000000000000000000000000000000fe5fcb2041020000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000fe0a88fe0a48000000000000000000000000000000000000000000000000000048a298449258
  | 2, 10 => 0xffffff2041020000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcdfbefd00000000000000000000000000000000000000000000000000005df7ff2041020000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000fffe98fffed80000000000000000000000000000000000000000000000000000ea0800de0800
  | 2, 11 => 0x270000270000000000000000000000000000000000000000000000000000fffebcfffefd0000000000000000000000000000000000000000000000000000fe5fcbfe4fca00000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000fffd7720410200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0e88fe0ec800000000000000000000000000000000000000000000000000005df7ff75f7ff
  | 2, 12 => 0xb70d64bb2da50000000000000000000000000000000000000000000000000000ff5fefff6fef0000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000001b035000000000000000000000000000000000000000000000000000015f177204102
  | 2, 13 => 0x7c80007c80000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000eba810dfbefd0000000000000000000000000000000000000000000000000000fffd77fffdb700000000000000000000000000000000000000000000000000001451432041020000000000000000000000000000000000000000000000000000b7fd77bbfdb70000000000000000000000000000000000000000000000000000015027016027
  | 2, 14 => 0xfffd772041020000000000000000000000000000000000000000000000000000fe0fc8fe0fc800000000000000000000000000000000000000000000000000005df7ff3165a70000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eaa810ce98100000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000ffffff20d1120000000000000000000000000000000000000000000000000000fe0feffe0fef
  | 2, 15 => 0xdfbefd000000000000000000000000000000000000000000000000000048a2984492580000000000000000000000000000000000000000000000000000fffd50fffd9000000000000000000000000000000000000000000000000000000007ec0007ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffa810ffb8100000000000000000000000000000000000000000000000000000ea0e88de0ec80000000000000000000000000000000000000000000000000000ffffffaa4902
  | 3, 0 => 0x14300010200000000000000000000000000000000000000000000000000001451432041020000000000000000000000000000000000000000000000000000fffa98fffa58000000000000000000000000000000000000000000000000000048a0104490100000000000000000000000000000000000000000000000000000ffffff21f1370000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe0fc8fe0fc80000000000000000000000000000000000000000000000000000ebaebcdfbefd
  | 3, 1 => 0x270000270000000000000000000000000000000000000000000000000000fffe98fffed800000000000000000000000000000000000000000000000000000000008a08000000000000000000000000000000000000000000000000000000fe0e88fe0ec80000000000000000000000000000000000000000000000000000ffffff64d1120000000000000000000000000000000000000000000000000000b75d67aa49020000000000000000000000000000000000000000000000000000ffffffba4d8200000000000000000000000000000000000000000000000000000007ef0007ef
  | 3, 2 => 0xdfbefd000000000000000000000000000000000000000000000000000001f7ff01f7ff0000000000000000000000000000000000000000000000000000a20c009a0c800000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000a01000901000000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000ff0fecff2fed0000000000000000000000000000000000000000000000000000fffebcfffefd
  | 3, 3 => 0xfff9532041020000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff810fff8100000000000000000000000000000000000000000000000000000a30c249b2ca500000000000000000000000000000000000000000000000000000000008a080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000004806885406c8
  | 3, 4 => 0x48a29844925800000000000000000000000000000000000000000000000000001451432041020000000000000000000000000000000000000000000000000000ffffffffffda0000000000000000000000000000000000000000000000000000b75d673165a70000000000000000000000000000000000000000000000000000ffffff2041020000000000000000000000000000000000000000000000000000b75fef2041020000000000000000000000000000000000000000000000000000a208008a08000000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 5 => 0xebaebcdfbefd0000000000000000000000000000000000000000000000000000b75d67204102000000000000000000000000000000000000000000000000000000a0100090100000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000b75d67bb6da70000000000000000000000000000000000000000000000000000a208008a0800000000000000000000000000000000000000000000000000000014514320410200000000000000000000000000000000000000000000000000005df7ff75f7ff
  | 3, 6 => 0x1451432041020000000000000000000000000000000000000000000000000000ebaebcdfbefd0000000000000000000000000000000000000000000000000000b75d672041020000000000000000000000000000000000000000000000000000ffffffbb6902000000000000000000000000000000000000000000000000000049a6bc55b6fd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75d67ba4d82000000000000000000000000000000000000000000000000000048a29855b6fd
  | 3, 7 => 0xea0e8800000000000000000000000000000000000000000000000000000000001451432041020000000000000000000000000000000000000000000000000000000000dfbefd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff20410200000000000000000000000000000000000000000000000000000000004492580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048a298000000
  | 3, 8 => 0xffffffffffff00000000000000000000000000000000000000000000000000005df7ff3165a70000000000000000000000000000000000000000000000000000ffffffbb6da70000000000000000000000000000000000000000000000000000fffd77fffdb70000000000000000000000000000000000000000000000000000ffffff75f7ff00000000000000000000000000000000000000000000000000005df7ff75f1120000000000000000000000000000000000000000000000000000b75d40bb6d800000000000000000000000000000000000000000000000000000fe0fc8fe0fc8
  | 3, 9 => 0xffffd8fe4fc8000000000000000000000000000000000000000000000000000049a01055b0100000000000000000000000000000000000000000000000000000000000dfb8100000000000000000000000000000000000000000000000000000eb0eacdf2eed0000000000000000000000000000000000000000000000000000ffaffcffbffd0000000000000000000000000000000000000000000000000000ffffffbb69020000000000000000000000000000000000000000000000000000fff810fe48000000000000000000000000000000000000000000000000000000fffffffff912
  | 3, 10 => 0xff5feffe4fca0000000000000000000000000000000000000000000000000000ff5fc8ff6fc80000000000000000000000000000000000000000000000000000fffc34fffcb5000000000000000000000000000000000000000000000000000048a7ff4497ff00000000000000000000000000000000000000000000000000004802884402480000000000000000000000000000000000000000000000000000b75fefbb6fef0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffafd8ffbfd8
  | 3, 11 => 0xffffff75f1120000000000000000000000000000000000000000000000000000ffffffffffda0000000000000000000000000000000000000000000000000000ffffff75f7ff00000000000000000000000000000000000000000000000000000007ef0007ef0000000000000000000000000000000000000000000000000000ffffff75f7ff00000000000000000000000000000000000000000000000000000005670005a70000000000000000000000000000000000000000000000000000ff5fefbb6da70000000000000000000000000000000000000000000000000000ffffffbb6da7
  | 3, 12 => 0xffffff3165a70000000000000000000000000000000000000000000000000000fff810bb68000000000000000000000000000000000000000000000000000000feafd8fe9fd80000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebafffdfbfff00000000000000000000000000000000000000000000000000001401402001000000000000000000000000000000000000000000000000000000b75d67ba4d82
  | 3, 13 => 0xfff81075f0100000000000000000000000000000000000000000000000000000fffffffffdb700000000000000000000000000000000000000000000000000000002880002480000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff75f7ff0000000000000000000000000000000000000000000000000000000000dfbefd0000000000000000000000000000000000000000000000000000a3f8378bf8370000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 14 => 0xfffffcfffffd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff2047ef00000000000000000000000000000000000000000000000000005c00007400000000000000000000000000000000000000000000000000000000fe0d40fe0d800000000000000000000000000000000000000000000000000000ffaffcffbffd0000000000000000000000000000000000000000000000000000ffaffcfe0fc8
  | 3, 15 => 0xb75d673165a7000000000000000000000000000000000000000000000000000014054030058000000000000000000000000000000000000000000000000000000104241124a50000000000000000000000000000000000000000000000000000fffffffe49020000000000000000000000000000000000000000000000000000ff5d67ff6da7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 509 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 509 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 509 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 509 then wireAt i else 0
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
  | 5 => 1
  | 6 => 95
  | 7 => 56
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x938c990d
  | 6, 0 => 0xab94a992a70aed3f9ed6293196221b21902d5b0c8e6a85208b7137ab8a7a9a9d8a2f0bc1896611f28284318978b94480736c3eab6ff442ca6fa4586169904ec9660234196552ddc964f83f645ef5b1065cf3f3cf5c624eb45a2cc3f455e2737254306802509b8e214e944b3c4bd5d5044b83029749ee7a49481af57146c1b2c8468e3af943df8d0243b89a5d40d790203d4cb9023c9dc9243c394efb3b113a1f371fff3132dfd22e316c6b9a2bf0eb492a4abc0b26bcb7da20f0ba561e09700e1c0015e91b30be7f1914119e184f715d1658ec5615459a96132809e30c5be1980c12d1f908a8672206a5dad805ecc2ee05eb79380330b35301766d8100f8abef
  | 6, 1 => 0xffe602bdfbcb785cf5f4fc2af56a71faf49b75c0ee12c54dec6f887bebb11d6be836ca65e6527f1ce4db98e8de3480bcdcc9e4eed76d37a2cfd29977cfba4a1ccec12179ce46ef54c3cb5e91bcd4bababc2067d6bbf07120b9695cedb9653685b62fce1db6231338b5b4c94fb187c3e5ad975e97ad209d4facd99b96
  | 7, 0 => 0xfe971ab2fb1c975df071128beee8ad45e8f3ed30e7311744dd21c15adb4ac3adda5e734ed2b37aa2cd7353edca94fea2c87c4895c3101f35c08ae272b8e919f6b6e02c80afe37ca7a86c13e6a5937c4ea0e187959f1f0e9294ffe11f8a713de3831991366f1f7e7a6bee9c076724e6de5bcd8fcd59bf3e1355e7a0d652e2f8d7526f455b4e31041e4cfebf194c6505a34b8b4c2a479295b946d957714433319840fd5c893f1911403c05e1c63bbd9fd83b9517d92cbbaac62563fe1925029ba323bebf211c91f0b519570811122bc8a90f52f7e705a02dba0346c6ec0122554d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_368 : ∀ i, 368 ≤ i → i < 375 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 375 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368)))))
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
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1141 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1136 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1141 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056)) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 629 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 629 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 37 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 37 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764834918724313216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75479__k10_aux

theorem PEqualNP.Outside.V_meta_75479__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918724313216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918724313216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75479__k10_aux.upper, PEqualNP.Outside.V_meta_75479__k10_aux.lower⟩
